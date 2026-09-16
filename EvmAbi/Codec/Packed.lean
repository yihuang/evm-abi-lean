import EvmAbi.Packed
import EvmAbi.Codec.ByteArray
import EvmAbi.ValBA

/-!
# EvmAbi.Codec.Packed

The runtime packed decoder, nested under `EvmAbi.Codec`: packed primitives
**at an offset in a `ByteArray`**, the packed offset walker, and the one
agreement family that ties them to the packed specification.

The runtime decoder is not a second decoder.  `decodePackedBAVal` is *defined*
as the packed specification decoder (`EvmAbi.decodePacked`) at the offset with
the payloads materialised as `ByteArray`s (`ValBA.ofList`), so its agreement
with the specification is the definition.  The offset walker in the middle of
the file (`decodePackedBAValFast` with its `GetBA` companions) is an
implementation: `decodePackedBAVal_eq_fast` is the `@[csimp]` swap that makes
compiled code run it, and the merged agreement family
(`decodePackedBAValFast_eq_spec`) is the proof that it computes the
definition — one family, against the specification directly.

Packed decoding is a linear layout: no offsets, no tails, so the walker
threads the tail cursor and the frontier untouched.  The walker recurses
structurally on the type wherever the packed specification's does, and the
specification's own walkers are untouched, so `by decide` keeps evaluating
packed decodes as before.
-/

namespace EvmAbi.Codec

open Ty
open Binary
open EvmAbi.Codec.ByteArray

/-! ## packed primitives at an offset

Each is its `EvmAbi.Packed` counterpart read out of a window (`windowList`,
one indexed walk, never a slice of the buffer), so the agreement is
`windowList_eq` and the clamped length arithmetic.  The payload ones return
packed windows (`windowBA`), the `ValBA` payload type. -/

/-- Packed `uintM` at an offset: the tight `m / 8`-byte window. -/
def decodeUintPackedBA (m : Nat) (ba : ByteArray) (off : Nat) : Option Nat :=
  if 0 < m ∧ m % 8 = 0 ∧ min (m / 8) (ba.size - off) = m / 8 then
    some (decodeBEU (windowList ba off (m / 8)))
  else none

theorem decodeUintPackedBA_eq (m : Nat) (ba : ByteArray) (off : Nat) :
    decodeUintPackedBA m ba off = decodeUintPacked m (ba.data.toList.drop off) := by
  simp only [decodeUintPackedBA, decodeUintPacked, take_length_drop_ba, windowList_eq]

/-- Packed `intM` at an offset. -/
def decodeIntPackedBA (m : Nat) (ba : ByteArray) (off : Nat) : Option Int :=
  (decodeUintPackedBA m ba off).map fun n =>
    if n < 2 ^ (m - 1) then (n : Int) else (n : Int) - ((2 ^ m : Nat) : Int)

theorem decodeIntPackedBA_eq (m : Nat) (ba : ByteArray) (off : Nat) :
    decodeIntPackedBA m ba off = decodeIntPacked m (ba.data.toList.drop off) := by
  simp only [decodeIntPackedBA, decodeIntPacked, decodeUintPackedBA_eq]

/-- Packed `bool` at an offset: one byte, read by index. -/
def decodeBoolPackedBA (ba : ByteArray) (off : Nat) : Option Bool :=
  match windowList ba off 1 with
  | 0 :: _ => some false
  | 1 :: _ => some true
  | _ => none

theorem decodeBoolPackedBA_eq (ba : ByteArray) (off : Nat) :
    decodeBoolPackedBA ba off = decodeBoolPacked (ba.data.toList.drop off) := by
  rw [decodeBoolPackedBA, windowList_eq, decodeBoolPacked_take (ba.data.toList.drop off)]
  rfl

/-- Packed `address` at an offset: the twenty bytes as one packed window. -/
def decodeAddressPackedBAVal (ba : ByteArray) (off : Nat) : Option ByteArray :=
  if min 20 (ba.size - off) = 20 then some (windowBA ba off 20) else none

theorem decodeAddressPackedBAVal_eq (ba : ByteArray) (off : Nat) :
    (decodeAddressPackedBAVal ba off).map (fun w => w.data.toList) =
      decodeAddressPacked (ba.data.toList.drop off) := by
  rw [decodeAddressPackedBAVal, decodeAddressPacked, take_length_drop_ba]
  by_cases h : min 20 (ba.size - off) = 20
  · rw [if_pos h, if_pos h]
    simp [windowBA_data_toList]
  · rw [if_neg h, if_neg h]
    rfl

/-- Packed `bytesN n` at an offset: the `n` bytes as one packed window. -/
def decodeBytesNPackedBAVal (n : Nat) (ba : ByteArray) (off : Nat) : Option ByteArray :=
  if min n (ba.size - off) = n then some (windowBA ba off n) else none

theorem decodeBytesNPackedBAVal_eq (n : Nat) (ba : ByteArray) (off : Nat) :
    (decodeBytesNPackedBAVal n ba off).map (fun w => w.data.toList) =
      decodeBytesNPacked n (ba.data.toList.drop off) := by
  rw [decodeBytesNPackedBAVal, decodeBytesNPacked, take_length_drop_ba]
  by_cases h : min n (ba.size - off) = n
  · rw [if_pos h, if_pos h]
    simp [windowBA_data_toList]
  · rw [if_neg h, if_neg h]
    rfl

/-! ## the packed `ValBA` walker

The same walk as the packed specification's, with the cursors as offsets into
one buffer and the payloads as packed windows.  Every clause mirrors its
`EvmAbi.Packed` counterpart, and the agreement family below says so; array
elements are the standard padded slots, so the element walker *is* the
standard codec's `decodeElemsBAVal`. -/

/-- The `ValBA` packed `uint` read at a width bound: the `Nat` reader's answer
as the word `ValBA` carries (`UInt256.ofNat`, whose `toNat` is the remainder
— the bound is below `2 ^ 256`, so there is none). -/
private theorem toNat_ofNat_of_lt {m : Width} {n : Nat} (h : n < 2 ^ m.bits) :
    (UInt256.ofNat n).toNat = n := by
  rw [UInt256.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by omega) (by simp [Width.bits]; omega))

/- A `none` answer transported across a run equality, and a `some` answer
unpacked into its value — the two shapes a composed run needs.  (`decode_rest`
has no packed counterpart: a packed step is a plain run equality, so the
value is read straight off it.) -/
private theorem run_of_map_some {α β : Type} {o : Option α} {f : α → β}
    {rhs : Option β} {r : α} (h : o.map f = rhs) (hr : o = some r) :
    rhs = some (f r) := by
  rw [← h, hr]
  rfl

private theorem run_of_map_none {α β : Type} {o : Option α} {f : α → β}
    {rhs : Option β} (h : o.map f = rhs) (hr : o = none) : rhs = none := by
  rw [← h, hr]
  rfl

mutual
/-- Read one packed component at an offset in a `ByteArray`, `ValBA` values.
The tail cursor and frontier are inert in packed layouts. -/
def decodePackedElemBA (t : Ty) : GetBA (ValBA t) := ⟨fun ba ho to E =>
  match t with
  | .uint m => match decodeUintPackedBA m.bits ba ho with
      | some n => if h : n < 2 ^ m.bits then
          some ⟨⟨UInt256.ofNat n, by
            rw [UInt256.toNat_ofNat, Nat.mod_eq_of_lt]
            · exact h
            · exact Nat.lt_of_lt_of_le h
                (Nat.pow_le_pow_right (by omega) (by simp [Width.bits]; omega))⟩,
            ho + m.bits / 8, to, E⟩
        else none
      | none => none
  | .int m => match decodeIntPackedBA m.bits ba ho with
      | some i => if h : -((2 ^ (m.bits - 1) : Nat) : Int) ≤ i ∧
            i < ((2 ^ (m.bits - 1) : Nat) : Int) then
          some ⟨⟨i, h⟩, ho + m.bits / 8, to, E⟩
        else none
      | none => none
  | .bool => match decodeBoolPackedBA ba ho with
      | some b => some ⟨b, ho + 1, to, E⟩
      | none => none
  | .address => match decodeAddressPackedBAVal ba ho with
      | some bs => if h : bs.size = 20 then some ⟨⟨bs, h⟩, ho + 20, to, E⟩ else none
      | none => none
  | .bytesN m => match decodeBytesNPackedBAVal m.bytes ba ho with
      | some bs => if h : bs.size = m.bytes then some ⟨⟨bs, h⟩, ho + m.bytes, to, E⟩ else none
      | none => none
  | .fixedArray t n _ => match t.isStatic with
      | true => match (decodeElemsBAVal t n).run ba ho (ho + n * t.headSize) (n * t.headSize) with
          | some r => some ⟨r.val, ho + n * t.headSize, to, E⟩
          | none => none
      | false => none
  | .tuple h0 tail =>
      let hsz := h0.packedSize + packedSizeSum tail
      match (decodePackedElemBA h0).run ba ho (ho + hsz) hsz with
      | none => none
      | some r =>
          match (decodePackedTupleBA tail).run ba r.head r.tails r.frontier with
          | none => none
          | some s => some ⟨(r.val, s.val), ho + hsz, to, E⟩
  | .bytes | .string | .array _ => none⟩

/-- Read a packed tuple at an offset, consuming components sequentially by
their packed sizes. -/
def decodePackedTupleBA : (ts : List Ty) → GetBA (TupleValBA ts)
  | [] => pure ()
  | t :: ts => do
      let v ← decodePackedElemBA t
      let vs ← decodePackedTupleBA ts
      pure (v, vs)
end

/-- Packed decoder over a `ByteArray`, `ValBA` values: reads one packed value
at the offset through the walker, discarding the advanced cursor. -/
def decodePackedBAValFast (t : Ty) (ba : ByteArray) (off : Nat) : Option (ValBA t) :=
  match t.isStatic with
  | true => match (decodePackedElemBA t).run ba off (off + t.packedSize) t.packedSize with
      | some r => some r.val
      | none => none
  | false => none

/-! ## agreement with the packed specification

Each definition above is its `EvmAbi.Packed` counterpart read at an offset,
under `ValBA.toList`-shaped maps.  The lemmas say so, and everything after
them is a rewrite. -/

mutual
/-- **Agreement**, per component: the walker is the packed specification's
element walker at the same offset, under the denotation. -/
theorem decodePackedElemBA_eq (t : Ty) (ba : ByteArray) (ho to E : Nat) :
    ((decodePackedElemBA t).run ba ho to E).map
        (fun r => ⟨ValBA.toList t r.val, ba.data.toList.drop r.head,
          ba.data.toList.drop r.tails, r.frontier⟩) =
      (decodePackedElem t).run (ba.data.toList.drop ho) (ba.data.toList.drop to) E := by
  cases t with
  | uint m =>
      simp only [decodePackedElemBA, decodePackedElem, decodeUintPackedBA_eq]
      rw [drop_drop_ba]
      unfold ValBA.toList
      grind [toNat_ofNat_of_lt]
  | int m =>
      simp only [decodePackedElemBA, decodePackedElem, decodeIntPackedBA_eq]
      rw [drop_drop_ba]
      unfold ValBA.toList
      grind
  | bool =>
      simp only [decodePackedElemBA, decodePackedElem, decodeBoolPackedBA_eq]
      rw [drop_drop_ba]
      unfold ValBA.toList
      grind
  | address =>
      simp only [decodePackedElemBA, decodePackedElem]
      rw [drop_drop_ba]
      unfold ValBA.toList
      grind [decodeAddressPackedBAVal_eq ba ho, List.data_toByteArray,
        List.size_toByteArray, ByteArray.size_eq_toList_length]
  | bytesN m =>
      simp only [decodePackedElemBA, decodePackedElem]
      rw [drop_drop_ba]
      unfold ValBA.toList
      grind [decodeBytesNPackedBAVal_eq m.bytes ba ho, List.data_toByteArray,
        List.size_toByteArray, ByteArray.size_eq_toList_length]
  | bytes => rfl
  | string => rfl
  | array t => rfl
  | fixedArray t n _ =>
      simp only [decodePackedElemBA, decodePackedElem]
      cases hs : t.isStatic
      · rfl
      · dsimp only
        rw [drop_drop_ba]
        cases he : (decodeElemsBAVal t n).run ba ho (ho + n * t.headSize) (n * t.headSize) with
        | none =>
            rw [run_of_map_none
              (decodeElemsBAVal_eq_spec t n ba ho (ho + n * t.headSize) (n * t.headSize)) he]
            simp only [Option.map_none]
        | some r =>
            have hh := run_of_map_some
              (decodeElemsBAVal_eq_spec t n ba ho (ho + n * t.headSize) (n * t.headSize)) he
            rw [hh]
            simp only [Option.map_some]
            unfold ValBA.toList
            rfl
  | tuple h0 tail =>
      dsimp only [decodePackedElemBA, decodePackedElem]
      have hde := decodePackedElemBA_eq h0 ba ho (ho + (h0.packedSize + packedSizeSum tail))
        (h0.packedSize + packedSizeSum tail)
      rw [drop_drop_ba]
      cases h1 : (decodePackedElemBA h0).run ba ho (ho + (h0.packedSize + packedSizeSum tail))
          (h0.packedSize + packedSizeSum tail) with
      | none =>
          rw [run_of_map_none hde h1]
          simp only [Option.map_none]
      | some r =>
          have hh := run_of_map_some hde h1
          rw [hh]
          dsimp only
          cases h2 : (decodePackedTupleBA tail).run ba r.head r.tails r.frontier with
          | none =>
              rw [run_of_map_none
                (decodePackedTupleBA_eq tail ba r.head r.tails r.frontier) h2]
              simp only [Option.map_none]
          | some s =>
              have hh2 := run_of_map_some
                (decodePackedTupleBA_eq tail ba r.head r.tails r.frontier) h2
              rw [hh2]
              simp only [Option.map_some]
              simp only [ValBA.toList.eq_10]
termination_by 8 * sizeOf t

/-- **Agreement**, tuples. -/
theorem decodePackedTupleBA_eq : (ts : List Ty) → (ba : ByteArray) →
    (ho to E : Nat) →
    ((decodePackedTupleBA ts).run ba ho to E).map
        (fun r => ⟨TupleValBA.toList ts r.val, ba.data.toList.drop r.head,
          ba.data.toList.drop r.tails, r.frontier⟩) =
      (decodePackedTuple ts).run (ba.data.toList.drop ho) (ba.data.toList.drop to) E
  | [], ba, ho, to, E => by simp [decodePackedTupleBA, decodePackedTuple]
  | t :: ts, ba, ho, to, E => by
      simp only [decodePackedTupleBA, decodePackedTuple, GetBA.bind_run, Get2.bind_run,
        GetBA.pure_run, Get2.pure_run]
      rw [← decodePackedElemBA_eq t ba ho to E]
      cases h : (decodePackedElemBA t).run ba ho to E with
      | none => rfl
      | some r =>
          simp only [Option.map_some]
          rw [← decodePackedTupleBA_eq ts ba r.head r.tails r.frontier]
          cases (decodePackedTupleBA ts).run ba r.head r.tails r.frontier <;>
            simp [TupleValBA.toList_cons]
termination_by ts => 8 * sizeOf ts + 1
end

/-- **Agreement**: the walker is the specification decoder at the same offset,
under the denotation. -/
theorem decodePackedBAValFast_eq_spec (t : Ty) (ba : ByteArray) (off : Nat) :
    (decodePackedBAValFast t ba off).map (ValBA.toList t) =
      EvmAbi.decodePacked t (ba.data.toList.drop off) := by
  rw [decodePackedBAValFast, EvmAbi.decodePacked]
  cases hs : t.isStatic
  · rfl
  · dsimp only
    rw [drop_drop_ba]
    have hmap := decodePackedElemBA_eq t ba off (off + t.packedSize) t.packedSize
    cases h : (decodePackedElemBA t).run ba off (off + t.packedSize) t.packedSize with
    | none =>
        rw [run_of_map_none hmap h]
        rfl
    | some r =>
        rw [run_of_map_some hmap h]
        rfl

/-! ## the runtime packed decoder, defined as the specification

The walker above is an *implementation*, not the definition: `decodePackedBAVal`
is the packed specification decoder at the offset, with the payloads
materialised as `ByteArray`s.  The merged family is its whole correctness
argument, and the `@[csimp]` swap is what makes compiled code run the walker in
its place. -/

/-- **Runtime packed decoder**: the packed specification (`EvmAbi.decodePacked`)
at the offset, with `ValBA` payloads. -/
def decodePackedBAVal (t : Ty) (ba : ByteArray) (off : Nat) : Option (ValBA t) :=
  (EvmAbi.decodePacked t (ba.data.toList.drop off)).map (ValBA.ofList t)

/-- The runtime packed decoder over the whole buffer. -/
def decodePackedBA (t : Ty) (ba : ByteArray) : Option (ValBA t) := decodePackedBAVal t ba 0

/-- Two answers that *denote* the same thing are equal: `ValBA.toList` is
injective, so the denotation is a faithful reading of a runtime answer. -/
private theorem eq_of_map_toList {t : Ty} {o₁ o₂ : Option (ValBA t)}
    (h : o₁.map (ValBA.toList t) = o₂.map (ValBA.toList t)) : o₁ = o₂ := by
  cases o₁ with
  | none =>
      cases o₂ with
      | none => rfl
      | some q => simp [Option.map_none] at h
  | some p =>
      cases o₂ with
      | none => simp [Option.map_none] at h
      | some q =>
          simp only [Option.map_some, Option.some.injEq] at h
          rw [ValBA.toList_injective t h]

/-- The walker is the definition: both denote the specification's answer. -/
theorem decodePackedBAValFast_eq : @decodePackedBAValFast = @decodePackedBAVal := by
  funext t ba off
  refine eq_of_map_toList ?_
  rw [decodePackedBAValFast_eq_spec t ba off, decodePackedBAVal]
  cases hd : EvmAbi.decodePacked t (ba.data.toList.drop off) with
  | none => rfl
  | some v =>
      simp only [Option.map_some, ValBA.toList_ofList]

/-- **The swap the compiler acts on**: in compiled code the specification
composition is replaced by the offset walker. -/
@[csimp] theorem decodePackedBAVal_eq_fast : @decodePackedBAVal = @decodePackedBAValFast :=
  decodePackedBAValFast_eq.symm

end EvmAbi.Codec
