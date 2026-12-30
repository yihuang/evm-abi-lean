import EvmAbi.Spec
import EvmAbi.Spec.Strict
import EvmAbi.ValBA

/-!
# EvmAbi.Codec.ByteArray

The runtime decoder internals, nested under `EvmAbi.Codec`: primitive reads
**at an offset in a `ByteArray`**, the offset walker compiled code runs, and
the single agreement family that ties the two together.  The public runtime API
(`encode`, `decode`, `decodeStrict`, `IsCanonical`) lives in `EvmAbi.Codec`.

The runtime decoder is not a second decoder.  `decodeBAVal` is *defined* as
`Spec.decode` at the offset with the payloads materialised as `ByteArray`s
(`ValBA.ofList`), so its agreement with the specification is the definition,
and the theorems above it transport by rewrite.  The offset walker in the
middle of the file (`decodeBAValFast`, whose array clauses pick a fused element
walk through `runElems`) is an implementation: `decodeBAVal_eq_fast` is the
`@[csimp]` swap that makes compiled code run it, and the merged agreement family
(`decodeBAValFast_eq_spec` with its `GetBA` companions) is the proof that it
computes the definition — one family, against the specification directly,
rather than a hand-written list-level decoder plus two transports.

The `t.Val`-level `decodeStrictBA` is the specification on the buffer's bytes,
with `decodeStrictBAFast` (one packed walk, then `ValBA.toList`) swapped in the
same way, so the list-valued API keeps the offset reader instead of slicing.

Every primitive is paired with an agreement lemma against its `EvmAbi.Spec`
counterpart under the translation `offset off ↦ ba.data.toList.drop off`, so
anything proved about the list primitives transports.
-/

namespace EvmAbi.Codec.ByteArray

open Ty
open Binary
open EvmAbi.Spec

/-! ## windows

The list-valued primitives in this file are *statements*: a window of the
buffer read as a list at an offset, which the packed readers are proved
against.  Nothing compiled calls them — the readers that run return the
window packed (`windowBA`). -/

/-- The `len` bytes at `off`, as a list: what `windowBA` denotes.  `take`
clamps to the buffer on the list side, as the packed window clamps its
`extract`. -/
def windowList (ba : ByteArray) (off len : Nat) : List UInt8 :=
  (ba.data.toList.drop off).take len

@[simp] theorem windowList_eq (ba : ByteArray) (off len : Nat) :
    windowList ba off len = (ba.data.toList.drop off).take len := rfl

/-- Dropping to `off` and then to `k` more is dropping to `off + k`. -/
theorem drop_drop_ba (ba : ByteArray) (off k : Nat) :
    (ba.data.toList.drop off).drop k = ba.data.toList.drop (off + k) := by
  rw [List.drop_drop, Nat.add_comm]

/-- The length of a clamped window is arithmetic — `min len (ba.size - off)`
— so a decode can check that a `len`-byte payload fits without building the
list (a list build is the value itself, not the check). -/
@[simp] theorem take_length_drop_ba (ba : ByteArray) (off len : Nat) :
    ((ba.data.toList.drop off).take len).length = min len (ba.size - off) := by
  rw [List.length_take, List.length_drop, ← ByteArray.size_eq_toList_length]

/-- Walk `[off, off + n)` checking every byte is zero, one indexed read at a
time: `ba[off]!` is the `ByteArray` extern (`lean_byte_array_fget`, O(1)) and
allocates nothing, where the list check it replaces materialises the window
as a cons list — `ba.data.toList` builds the whole buffer as boxed bytes —
only to compare it against a `replicate` it also has to build.

The caller ensures `off + n ≤ ba.size`, so every read is in bounds.  That
precondition is not decoration: out of bounds `ba[off]!` is `default`, which
for `UInt8` is `0`, so an unguarded walk past the end would report the
padding *valid*.  `allZerosBA` is the guarded entry point. -/
def allZerosBA.loop (ba : ByteArray) (off n : Nat) : Bool :=
  match n with
  | 0 => true
  | n' + 1 => if ba[off]! = 0 then allZerosBA.loop ba (off + 1) n' else false

/-- Every byte of the window at `off` of length `len` is zero — checked by
index, so a padding check builds no list.  The window must fit: a clamped
window shorter than `len` is not the `replicate len 0` the spec's check
demands, and `len` comes off the wire, so this is the check that keeps
`allZerosBA.loop`'s reads in bounds. -/
def allZerosBA (ba : ByteArray) (off len : Nat) : Bool :=
  if min len (ba.size - off) = len then allZerosBA.loop ba off len else false

theorem allZerosBA.loop_eq (ba : ByteArray) : ∀ (off n : Nat), off + n ≤ ba.size →
    (allZerosBA.loop ba off n = true ↔
      (ba.data.toList.drop off).take n = List.replicate n 0) := by
  intro off n
  induction n generalizing off with
  | zero => intro _; simp [allZerosBA.loop]
  | succ n ih =>
      intro h
      rw [Binary.window_peel ba off n (by omega), List.replicate_succ]
      grind [allZerosBA.loop, ih (off + 1) (by omega)]

/-- The indexed zero-check agrees with the list check: `allZerosBA` is true
exactly when the window is the zero run. -/
theorem allZerosBA_eq (ba : ByteArray) (off len : Nat) :
    allZerosBA ba off len = true ↔ windowList ba off len = List.replicate len 0 := by
  rw [allZerosBA]
  by_cases hfit : min len (ba.size - off) = len
  · rw [ite_eq_left hfit, windowList_eq]
    -- the `len = 0` case is not vacuous: `off` may be past the end, and then
    -- `hfit` holds without `off + len ≤ ba.size`.
    rcases Nat.eq_zero_or_pos len with h0 | hpos
    · subst h0; grind [allZerosBA.loop]
    · have hb : off + len ≤ ba.size := by
        have h1 : len ≤ ba.size - off := hfit ▸ Nat.min_le_right len (ba.size - off)
        omega
      grind [allZerosBA.loop_eq ba off len hb]
  · rw [ite_eq_right hfit]
    grind [windowList_eq, take_length_drop_ba, List.length_replicate]

/-! ## primitives at an offset

The numeric ones all funnel through `natAt buf 0`, so they funnel through
`natAtBA` here and inherit `natAtBA_eq`.  The payload ones read a window. -/

/-- `uintM` at an offset. -/
def decodeUintBA (ba : ByteArray) (off : Nat) : Option Nat := natAtBA ba off

theorem decodeUintBA_eq (ba : ByteArray) (off : Nat) :
    decodeUintBA ba off = decodeUint (ba.data.toList.drop off) := natAtBA_eq ba off

/-- `intM` at an offset. -/
def decodeIntBA (ba : ByteArray) (off : Nat) : Option Int :=
  (decodeUintBA ba off).map fun (n : Nat) =>
    if n < 2 ^ 255 then (n : Int) else (n : Int) - 2 ^ 256

theorem decodeIntBA_eq (ba : ByteArray) (off : Nat) :
    decodeIntBA ba off = decodeInt (ba.data.toList.drop off) := by
  rw [decodeIntBA, decodeInt, decodeUintBA_eq]

/-- `bool` at an offset. -/
def decodeBoolBA (ba : ByteArray) (off : Nat) : Option Bool :=
  match decodeUintBA ba off with
  | some 0 => some false
  | some 1 => some true
  | _      => none

theorem decodeBoolBA_eq (ba : ByteArray) (off : Nat) :
    decodeBoolBA ba off = decodeBool (ba.data.toList.drop off) := by
  simp only [decodeBoolBA, decodeBool, decodeUintBA_eq]
  grind

/-- `address` at an offset. -/
def decodeAddressBA (ba : ByteArray) (off : Nat) : Option (List UInt8) :=
  match decodeUintBA ba off with
  | some n => if _ : n < 2 ^ 160 then some (encodeBEU 20 n) else none
  | none => none

theorem decodeAddressBA_eq (ba : ByteArray) (off : Nat) :
    decodeAddressBA ba off = decodeAddress (ba.data.toList.drop off) := by
  simp only [decodeAddressBA, decodeAddress, decodeUintBA_eq]
  grind

/-- `bytesN` at an offset: one word's window is all it looks at. -/
def decodeBytesNBA (n : Nat) (ba : ByteArray) (off : Nat) : Option (List UInt8) :=
  decodeBytesN n (windowList ba off 32)

theorem decodeBytesNBA_eq (n : Nat) (ba : ByteArray) (off : Nat) :
    decodeBytesNBA n ba off = decodeBytesN n (ba.data.toList.drop off) := by
  simp only [decodeBytesNBA, windowList_eq, decodeBytesN, List.take_take, Nat.min_self]

/-- Dynamic `bytes` at an offset, list-valued: the length word, then the
payload as a window.  The length check is arithmetic (a clamped window at
`off + 32` has exactly `len` bytes iff `min len (ba.size - (off + 32)) = len`)
and the padding check is `allZerosBA`, exactly as in the packed reader
`decodeBytesPrefixBAVal`, so the two differ only in the payload. -/
def decodeBytesPrefixBA (ba : ByteArray) (off : Nat) : Option (List UInt8 × Nat) :=
  (natAtBA ba off).bind fun len =>
    let pad := (32 - len % 32) % 32
    if len < 2 ^ 64 ∧ min len (ba.size - (off + 32)) = len ∧
       allZerosBA ba (off + 32 + len) pad then
      some (windowList ba (off + 32) len, 32 + len + pad)
    else none

theorem decodeBytesPrefixBA_eq (ba : ByteArray) (off : Nat) :
    decodeBytesPrefixBA ba off = decodeBytesPrefix (ba.data.toList.drop off) := by
  simp only [decodeBytesPrefixBA, decodeBytesPrefix, natAtBA_eq, allZerosBA_eq, windowList_eq,
    drop_drop_ba, take_length_drop_ba, Nat.add_assoc]

/-! ## the `ValBA` payloads

The reads that run.  A payload is the window itself, one `extract` (a memcpy)
instead of a cons list, and each `read*BA` is the only definition of its type's
one-word read: the walker's clause, the fused element walk and the compiled
decoder's leaf all call it.  Each denotes its `…BA` counterpart above. -/

/-- The `len` bytes at `off`, as a packed `ByteArray` — the `windowList`
analog for `ValBA` payloads.  Clamped exactly like `windowList`; the
caller checks the clamp before extracting a payload. -/
def windowBA (ba : ByteArray) (off len : Nat) : ByteArray :=
  ba.extract off (min (off + len) ba.size)

/-- A packed window denotes the list window. -/
theorem windowBA_data_toList (ba : ByteArray) (off len : Nat) :
    (windowBA ba off len).data.toList = windowList ba off len := by
  rw [windowBA, windowList_eq, ByteArray.data_extract, Array.toList_extract]
  grind [List.length_drop, ByteArray.size_eq_toList_length, List.take_of_length_le]

theorem size_windowBA (ba : ByteArray) (off len : Nat) (h : off + len ≤ ba.size) :
    (windowBA ba off len).size = len := by
  have hlen : ba.data.toList.length = ba.size := (ByteArray.size_eq_toList_length ba).symm
  rw [ByteArray.size_eq_toList_length, windowBA_data_toList, windowList_eq,
    List.length_take, List.length_drop, hlen]
  rw [Nat.min_eq_left (by omega)]

/-- Dynamic `bytes`/`string` at an offset: the same length word, clamp and
padding checks as `decodeBytesPrefixBA`, with the payload as one packed
window instead of a cons list. -/
def decodeBytesPrefixBAVal (ba : ByteArray) (off : Nat) : Option (ByteArray × Nat) :=
  (natAtBA ba off).bind fun len =>
    let pad := (32 - len % 32) % 32
    if len < 2 ^ 64 ∧ min len (ba.size - (off + 32)) = len ∧
       allZerosBA ba (off + 32 + len) pad then
      some (windowBA ba (off + 32) len, 32 + len + pad)
    else none

/-- The packed prefix decoder denotes the list one. -/
theorem decodeBytesPrefixBAVal_eq (ba : ByteArray) (off : Nat) :
    (decodeBytesPrefixBAVal ba off).map (fun p => (p.1.data.toList, p.2)) =
      decodeBytesPrefixBA ba off := by
  rw [decodeBytesPrefixBAVal, decodeBytesPrefixBA]
  cases natAtBA ba off <;> simp [windowBA_data_toList]

/-- The spec's `decodeBytesN` on the clamped 32-byte window is the packed,
list-free condition: the word is present (`off + 32 ≤ ba.size`), the
payload fits (`n ≤ 32`), and the rest of the word is zero padding. -/
private theorem decodeBytesN_window_eq (n : Nat) (ba : ByteArray) (off : Nat) :
    decodeBytesN n (windowList ba off 32) =
      if off + 32 ≤ ba.size ∧ n ≤ 32 ∧ allZerosBA ba (off + n) (32 - n) then
        some (windowList ba off n)
      else none := by
  -- a clamped window is idempotent under `take 32`
  have hW : (windowList ba off 32).take 32 = windowList ba off 32 := by
    simp [windowList_eq, List.take_take]
  -- the packed padding check is exactly the window's tail
  have hz : allZerosBA ba (off + n) (32 - n) = true ↔
      (windowList ba off 32).drop n = List.replicate (32 - n) 0 := by
    rw [allZerosBA_eq, windowList_eq, windowList_eq, ← drop_drop_ba, ← List.drop_take]
  -- the spec's two checks are the three packed guards: the padding halves
  -- are `hz`, and the length halves are `min` arithmetic, which `omega`
  -- decides once the window is named
  have hiff : ((windowList ba off 32).take n).length = n ∧
        (windowList ba off 32).drop n = List.replicate (32 - n) 0 ↔
      off + 32 ≤ ba.size ∧ n ≤ 32 ∧ allZerosBA ba (off + n) (32 - n) := by
    grind [windowList_eq, take_length_drop_ba, drop_drop_ba, List.drop_take,
      List.length_replicate]
  unfold decodeBytesN
  rw [hW]
  grind [windowList_eq, Nat.min_eq_left]

/-- One `bytesN`: the word is present and the rest of it is zero padding, which
a full word has none of.  The payload is one packed `extract`. -/
@[inline] def readBytesNBA (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.bytesN m)) :=
  let n := m.bytes
  if h : off + 32 ≤ ba.size ∧ (n == 32 || allZerosBA ba (off + n) (32 - n)) then
    some ⟨windowBA ba off n, size_windowBA ba off n (by have : n ≤ 32 := m.bytes_le; omega)⟩
  else none

theorem readBytesNBA_eq (m : Width) (ba : ByteArray) (off : Nat) :
    (readBytesNBA m ba off).map (fun v => v.val.data.toList) = decodeBytesNBA m.bytes ba off := by
  have hle := m.bytes_le
  have hfull : m.bytes = 32 → allZerosBA ba (off + m.bytes) (32 - m.bytes) = true := fun h => by
    rw [allZerosBA_eq, h]; rfl
  rw [decodeBytesNBA, decodeBytesN_window_eq]
  grind [readBytesNBA, windowBA_data_toList]

/-- One `address`: the twelve leading bytes of the word must be zero, and the
address is the twenty that follow.  By `decodeAddress_eq_window` that is all the
list decoder's round trip through a `Nat` says of them. -/
@[inline] def readAddressBA (ba : ByteArray) (off : Nat) : Option (ValBA .address) :=
  if h : off + 32 ≤ ba.size ∧ allZerosBA ba off 12 then
    some ⟨windowBA ba (off + 12) 20, size_windowBA ba (off + 12) 20 (by omega)⟩
  else none

/-- The spec's `decodeAddress` on the clamped window is the packed, list-free
condition: the word is present (`off + 32 ≤ ba.size`) and its first twelve
bytes are zero. -/
private theorem decodeAddressBA_window_eq (ba : ByteArray) (off : Nat) :
    decodeAddressBA ba off =
      if off + 32 ≤ ba.size ∧ allZerosBA ba off 12 then
        some (windowList ba (off + 12) 20)
      else none := by
  have hlen : 32 ≤ (ba.data.toList.drop off).length ↔ off + 32 ≤ ba.size := by
    rw [List.length_drop, ← Binary.ByteArray.size_eq_toList_length]; omega
  have hpre : ((ba.data.toList.drop off).take 32).take 12 = windowList ba off 12 := by
    rw [windowList_eq, List.take_take]; simp
  have hpay : ((ba.data.toList.drop off).take 32).drop 12
      = windowList ba (off + 12) 20 := by
    rw [windowList_eq, List.drop_take, drop_drop_ba]
  rw [decodeAddressBA_eq, decodeAddress_eq_window, hpre, hpay]
  by_cases h1 : off + 32 ≤ ba.size
  · by_cases h2 : allZerosBA ba off 12 = true
    · rw [ite_eq_left ⟨hlen.mpr h1, (allZerosBA_eq _ _ _).mp h2⟩, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right (fun h => h2 ((allZerosBA_eq _ _ _).mpr h.2)),
        ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 (hlen.mp h.1)), ite_eq_right (fun h => h1 h.1)]

theorem readAddressBA_eq (ba : ByteArray) (off : Nat) :
    (readAddressBA ba off).map (fun v => v.val.data.toList) = decodeAddressBA ba off := by
  rw [decodeAddressBA_window_eq]
  grind [readAddressBA, windowBA_data_toList]

/-- One `bool`: a word that is exactly `0` or `1`. -/
@[inline] def readBoolBA (ba : ByteArray) (off : Nat) : Option (ValBA .bool) := decodeBoolBA ba off

/-- The word at `off`, if `ok` accepts it — whatever check `P` needs.  The limbs
stay a word: only the denotation (`ValBA.toList`) builds a `Nat` or an `Int`. -/
@[inline] def readWordBA {P : UInt256 → Prop} (ok : UInt256 → Bool) (hok : ∀ w, ok w = true → P w)
    (ba : ByteArray) (off : Nat) : Option { w : UInt256 // P w } :=
  if h : off + 32 ≤ ba.size then
    let w := UInt256.ofBEByteArrayAt ba off h
    if hw : ok w then some ⟨w, hok w hw⟩ else none
  else none

/-- One `uintM` at width 256, where every word is in range. -/
@[inline] def readUintBAWide (m : Width) (hm : 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    Option (ValBA (.uint m)) :=
  readWordBA (fun _ => true) (fun w _ => toNat_lt_two_pow_of_le w hm) ba off

/-- One narrower `uintM`: the limb check. -/
@[inline] def readUintBANarrow (m : Width) (ba : ByteArray) (off : Nat) :
    Option (ValBA (.uint m)) :=
  readWordBA (uintFits m) (fun w => (uintFits_true m w).mp) ba off

/-- One `intM` at width 256, where every word is in range. -/
@[inline] def readIntBAWide (m : Width) (hm : 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    Option (ValBA (.int m)) :=
  readWordBA (fun _ => true) (fun w _ => toInt_bounds_of_le w hm) ba off

/-- One narrower `intM`: the signed limb check. -/
@[inline] def readIntBANarrow (m : Width) (ba : ByteArray) (off : Nat) :
    Option (ValBA (.int m)) :=
  readWordBA (signedFits m) (fun w => (signedFits_true m w).mp) ba off

/-- A one-word read as a decoder clause: the value, and the word it consumed. -/
@[inline] def leaf {t : Ty} (read : ByteArray → Nat → Option (ValBA t)) (ba : ByteArray)
    (off : Nat) : Option (ValBA t × Nat) :=
  match read ba off with
  | some v => some (v, 32)
  | none => none

/-- Read a `uintM`. -/
def decodeUintBAVal (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.uint m) × Nat) :=
  if hm : 256 ≤ m.bits then leaf (readUintBAWide m hm) ba off else leaf (readUintBANarrow m) ba off

/-- Read an `intM`. -/
def decodeIntBAVal (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.int m) × Nat) :=
  if hm : 256 ≤ m.bits then leaf (readIntBAWide m hm) ba off else leaf (readIntBANarrow m) ba off

theorem decodeUintBAVal_eq (m : Width) (ba : ByteArray) (off : Nat) :
    (decodeUintBAVal m ba off).map (fun p => (ValBA.toList (.uint m) p.1, p.2)) =
      (decode (.uint m) (ba.data.toList.drop off)).map (fun p => (p.1, p.2.1)) := by
  rw [decode, ← decodeUintBA_eq, decodeUintBA, ← map_toNat_wordAtBA]
  unfold decodeUintBAVal leaf readUintBAWide readUintBANarrow readWordBA wordAtBA
  grind [ValBA.toList, toNat_lt_two_pow_of_le, uintFits_true]

theorem decodeIntBAVal_eq (m : Width) (ba : ByteArray) (off : Nat) :
    (decodeIntBAVal m ba off).map (fun p => (ValBA.toList (.int m) p.1, p.2)) =
      (decode (.int m) (ba.data.toList.drop off)).map (fun p => (p.1, p.2.1)) := by
  have hmap : decodeIntBA ba off = (wordAtBA ba off).map UInt256.toInt := by
    rw [decodeIntBA, decodeUintBA, ← map_toNat_wordAtBA, Option.map_map]
    rfl
  rw [decode, ← decodeIntBA_eq, hmap]
  unfold decodeIntBAVal leaf readIntBAWide readIntBANarrow readWordBA wordAtBA
  grind [ValBA.toList, toInt_bounds_of_le, signedFits_true]

/-! ## the `ValBA` decoder

The offset walker and what it is built from: the packed `bytes`/`string`
readers, the fused element walks, then the walker itself.  The agreement
family further down says it reads what `Spec.decode` reads. -/

/-- The packed `bytes` payload at an offset, carrying its 64-bit bound. -/
def decodeBytesBAVal (ba : ByteArray) (off : Nat) : Option (ValBA .bytes × Nat) :=
  match hp : decodeBytesPrefixBAVal ba off with
  | some (bs, n) =>
      some (⟨bs, by
        have hma : decodeBytesPrefixBA ba off = some (bs.data.toList, n) := by
          rw [← decodeBytesPrefixBAVal_eq ba off, hp]
          rfl
        have hlist : decodeBytesPrefix (ba.data.toList.drop off) = some (bs.data.toList, n) := by
          rw [← decodeBytesPrefixBA_eq ba off]
          exact hma
        simpa [← ByteArray.size_eq_toList_length] using length_lt_of_decodeBytesPrefix hlist⟩, n)
  | none => none

/-- The packed `string` payload at an offset, carrying its 64-bit UTF-8 bound. -/
def decodeStringBAVal (ba : ByteArray) (off : Nat) : Option (ValBA .string × Nat) :=
  match hp : decodeBytesPrefixBAVal ba off with
  | some (bs, n) =>
      match hs : String.fromUTF8? bs with
      | some s =>
          some (⟨s, by
            have hma : decodeBytesPrefixBA ba off = some (bs.data.toList, n) := by
              rw [← decodeBytesPrefixBAVal_eq ba off, hp]
              rfl
            have hlist : decodeBytesPrefix (ba.data.toList.drop off) = some (bs.data.toList, n) := by
              rw [← decodeBytesPrefixBA_eq ba off]
              exact hma
            have hs' : String.fromUTF8? (bs.data.toList.toByteArray) = some s := by
              rw [dataToList_toByteArray]
              exact hs
            exact size_toUTF8_lt_of_decodeBytesPrefix hlist hs'⟩, n)
      | none => none
  | none => none

/-! ### the fused element walks

The walker's own element loop costs ~eight allocations per element to read one
word.  The walks here read the element and cons the value: `decodeStaticElems`
for every one-word type (the `read`er is a `@[specialize]`d parameter) and
`decodeDynElems` for `bytes`/`string`.  The walker's array clauses pick one
through `runElems`, so an array is fused at any depth. -/

/-- Read `k` consecutive static elements at the head cursor `ho`, one word
each. -/
@[specialize] def decodeStaticElems {t : Ty}
    (read : ByteArray → Nat → Option (ValBA t)) (ba : ByteArray) :
    (k ho : Nat) → Option { vs : List (ValBA t) // vs.length = k }
  | 0, _ => some ⟨[], rfl⟩
  | k + 1, ho =>
      match read ba ho with
      | some v =>
          match decodeStaticElems read ba k (ho + 32) with
          | some ⟨vs, hl⟩ => some ⟨v :: vs, by simp [hl]⟩
          | none => none
      | none => none

/-- `k` static elements as the walker's loop reports them: `decodeStaticElems`'
values, the head advanced by a word each. -/
@[inline] def staticRun {t : Ty} (read : ByteArray → Nat → Option (ValBA t))
    (ba : ByteArray) (k ho to E : Nat) :
    Option (GetBA.Result { vs : List (ValBA t) // vs.length = k }) :=
  match decodeStaticElems read ba k ho with
  | some vs => some ⟨vs, ho + 32 * k, to, E⟩
  | none => none

/-! #### dynamic payloads

A `bytes`/`string` element is an offset word plus a payload at the tail cursor,
so its walk threads three cursors instead of one — but the element read is the
packed-payload helper the walker's leaf clause calls (`decodeBytesBAVal` /
`decodeStringBAVal`), bound proof included.  The step (`elemAt`) returns a
`GetBA.Result` because the walker's step does, which makes the run lemma an
equality of options with no arithmetic. -/

/-- One dynamic component: its head word must equal the tail frontier `E`, and
the value itself is read at the tail cursor `to`.  The head advances by the
word alone; tail and frontier advance by the bytes the value consumed. -/
@[inline] def elemAt {t : Ty} (read : ByteArray → Nat → Option (ValBA t × Nat))
    (ba : ByteArray) (ho to E : Nat) : Option (GetBA.Result (ValBA t)) :=
  match natAtBA ba ho with
  | none => none
  | some o =>
      if o = E then
        match read ba to with
        | some (v, n) => some ⟨v, ho + 32, to + n, E + n⟩
        | none => none
      else none

/-- Read `k` consecutive dynamic elements at the head cursor `ho`, the tail
cursor `to` and the frontier `E`; returns the list and the three cursors the
run reached. -/
@[specialize] def decodeDynElems {t : Ty}
    (read : ByteArray → Nat → Option (ValBA t × Nat)) (ba : ByteArray) :
    (k : Nat) → (ho to E : Nat) →
      Option (GetBA.Result { vs : List (ValBA t) // vs.length = k })
  | 0, ho, to, E => some ⟨⟨[], rfl⟩, ho, to, E⟩
  | k + 1, ho, to, E =>
      match elemAt read ba ho to E with
      | none => none
      | some r =>
          match decodeDynElems read ba k r.head r.tails r.frontier with
          | none => none
          | some s =>
              some ⟨⟨r.val :: s.val.val, by simp [s.val.property]⟩,
                s.head, s.tails, s.frontier⟩

/-- The elements of an array clause: the fused walk for the element type where
there is one, the walker's loop (`generic`) otherwise.  `@[inline]`, so the
`Ty` match is resolved in the clause, once per array, and `generic` is a
direct call. -/
@[inline] def runElems (t : Ty) (k : Nat)
    (generic : ByteArray → Nat → Nat → Nat →
      Option (GetBA.Result { vs : List (ValBA t) // vs.length = k }))
    (ba : ByteArray) (ho to E : Nat) :
    Option (GetBA.Result { vs : List (ValBA t) // vs.length = k }) :=
  match t, generic with
  | .uint m, _ =>
      if hm : 256 ≤ m.bits then staticRun (readUintBAWide m hm) ba k ho to E
      else staticRun (readUintBANarrow m) ba k ho to E
  | .int m, _ =>
      if hm : 256 ≤ m.bits then staticRun (readIntBAWide m hm) ba k ho to E
      else staticRun (readIntBANarrow m) ba k ho to E
  | .bool, _ => staticRun (t := .bool) readBoolBA ba k ho to E
  | .address, _ => staticRun readAddressBA ba k ho to E
  | .bytesN m, _ => staticRun (readBytesNBA m) ba k ho to E
  | .bytes, _ => decodeDynElems decodeBytesBAVal ba k ho to E
  | .string, _ => decodeDynElems decodeStringBAVal ba k ho to E
  | _, g => g ba ho to E

/-! ### the walker

Every sibling takes the buffer and the cursors as arguments: a `GetBA`-valued
definition would compile to a function returning a closure.  The `GetBA` forms
after the block are defined from these, and are what the theorems are stated
over. -/

mutual
/-- **Canonical decoder over a `ByteArray`, `ValBA` values**: reads one
canonical value of type `t` at offset `off`. -/
def decodeBAValFast : (t : Ty) → ByteArray → Nat → Option (ValBA t × Nat)
  | .uint m, ba, off => decodeUintBAVal m ba off
  | .int m, ba, off => decodeIntBAVal m ba off
  | .bool, ba, off => leaf (t := .bool) readBoolBA ba off
  | .address, ba, off => leaf readAddressBA ba off
  | .bytesN m, ba, off => leaf (readBytesNBA m) ba off
  | .bytes, ba, off => decodeBytesBAVal ba off
  | .string, ba, off => decodeStringBAVal ba off
  | .array t, ba, off =>
      match natAtBA ba off with
      | none => none
      | some k => if hb : k < 2 ^ 64 then
          match runElems t k (decodeElemsRun t k) ba (off + 32)
              (off + 32 + k * t.headSize) (k * t.headSize) with
          | some r => some (⟨r.val.val, by rw [r.val.property]; exact hb⟩, 32 + r.frontier)
          | none => none
        else none
  | .fixedArray t n _, ba, off =>
      match runElems t n (decodeElemsRun t n) ba off (off + n * t.headSize)
          (n * t.headSize) with
      | some r => some (r.val, r.frontier)
      | none => none
  | .tuple head tail, ba, off =>
      let hsz := head.headSize + headSizeSum tail
      match decodeElemRun head ba off (off + hsz) hsz with
      | none => none
      | some r =>
          match decodeTupleRun tail ba r.head r.tails r.frontier with
          | none => none
          | some s => some ((r.val, s.val), s.frontier)
termination_by t => (sizeOf t, 0)

/-- Read one component at its head slot: inline if it is static, behind an
offset word that must equal the frontier if it is not. -/
def decodeElemRun (t : Ty) (ba : ByteArray) (ho to E : Nat) :
    Option (GetBA.Result (ValBA t)) :=
  match t.isStatic with
  | true => match decodeBAValFast t ba ho with
      | some (v, n) => some ⟨v, ho + n, to, E⟩
      | none => none
  | false => elemAt (decodeBAValFast t) ba ho to E
termination_by (sizeOf t, 1)

/-- Read `k` consecutive canonical elements. -/
def decodeElemsRun (t : Ty) : (k : Nat) → ByteArray → Nat → Nat → Nat →
    Option (GetBA.Result { vs : List (ValBA t) // vs.length = k })
  | 0, _, ho, to, E => some ⟨⟨[], rfl⟩, ho, to, E⟩
  | k + 1, ba, ho, to, E =>
      match decodeElemRun t ba ho to E with
      | none => none
      | some r =>
          match decodeElemsRun t k ba r.head r.tails r.frontier with
          | none => none
          | some s =>
              some ⟨⟨r.val :: s.val.val, by simp [List.length_cons, s.val.property]⟩,
                s.head, s.tails, s.frontier⟩
termination_by k => (sizeOf t, k + 2)

/-- Read a canonical tuple. -/
def decodeTupleRun : (ts : List Ty) → ByteArray → Nat → Nat → Nat →
    Option (GetBA.Result (TupleValBA ts))
  | [], _, ho, to, E => some ⟨(), ho, to, E⟩
  | t :: ts, ba, ho, to, E =>
      match decodeElemRun t ba ho to E with
      | none => none
      | some r =>
          match decodeTupleRun ts ba r.head r.tails r.frontier with
          | none => none
          | some s => some ⟨(r.val, s.val), s.head, s.tails, s.frontier⟩
termination_by ts => (sizeOf ts, 2)
end

/-! ### the walkers as `GetBA` programs

The form every theorem is stated in, with the equations of the `do` programs
they denote: proofs unfold `decodeElemsBAVal_succ` / `decodeTupleBAVal_cons`. -/

/-- Read one component at its head slot, `ValBA` values. -/
def decodeElemBAVal (t : Ty) : GetBA (ValBA t) := ⟨decodeElemRun t⟩

/-- Read `k` consecutive canonical elements, `ValBA` values. -/
def decodeElemsBAVal (t : Ty) (k : Nat) : GetBA ({ vs : List (ValBA t) // vs.length = k }) :=
  ⟨decodeElemsRun t k⟩

/-- Read a canonical tuple, `ValBA` values. -/
def decodeTupleBAVal (ts : List Ty) : GetBA (TupleValBA ts) := ⟨decodeTupleRun ts⟩

@[simp] theorem decodeElemBAVal_run (t : Ty) (ba : ByteArray) (ho to E : Nat) :
    (decodeElemBAVal t).run ba ho to E = decodeElemRun t ba ho to E := rfl

@[simp] theorem decodeElemsBAVal_run (t : Ty) (k : Nat) (ba : ByteArray) (ho to E : Nat) :
    (decodeElemsBAVal t k).run ba ho to E = decodeElemsRun t k ba ho to E := rfl

@[simp] theorem decodeTupleBAVal_run (ts : List Ty) (ba : ByteArray) (ho to E : Nat) :
    (decodeTupleBAVal ts).run ba ho to E = decodeTupleRun ts ba ho to E := rfl

theorem decodeElemsBAVal_zero (t : Ty) : decodeElemsBAVal t 0 = pure ⟨[], rfl⟩ := by
  apply GetBA.ext_run
  funext ba ho to E
  rw [decodeElemsBAVal_run, decodeElemsRun]
  rfl

theorem decodeElemsBAVal_succ (t : Ty) (k : Nat) :
    decodeElemsBAVal t (k + 1) = (do
      let v ← decodeElemBAVal t
      let ⟨vs, h⟩ ← decodeElemsBAVal t k
      pure ⟨v :: vs, by simp [List.length_cons, h]⟩) := by
  apply GetBA.ext_run
  funext ba ho to E
  rw [decodeElemsBAVal_run, decodeElemsRun]
  grind [GetBA.bind_run, GetBA.pure_run, decodeElemBAVal_run, decodeElemsBAVal_run]

theorem decodeTupleBAVal_nil : decodeTupleBAVal [] = pure () := by
  apply GetBA.ext_run
  funext ba ho to E
  rw [decodeTupleBAVal_run, decodeTupleRun]
  rfl

theorem decodeTupleBAVal_cons (t : Ty) (ts : List Ty) :
    decodeTupleBAVal (t :: ts) = (do
      let v ← decodeElemBAVal t
      let vs ← decodeTupleBAVal ts
      pure (v, vs)) := by
  apply GetBA.ext_run
  funext ba ho to E
  rw [decodeTupleBAVal_run, decodeTupleRun]
  grind [GetBA.bind_run, GetBA.pure_run, decodeElemBAVal_run, decodeTupleBAVal_run]

/-! ## agreement with the list decoder

Each definition above is its `EvmAbi.Codec` counterpart read at an offset.
The lemmas say so, and everything after them is a rewrite. -/

/- The `array` clause of each decoder reads its length word with a
*dependent* match, so neither scrutinee can be rewritten in place.  These
four lemmas resolve the match once, against a known length word, leaving a
plain one — the same device as `decode_bytes_pos`. -/

private theorem decode_array_none {t : Ty} {buf : List UInt8}
    (hk : natAt buf 0 = none) : decode (.array t) buf = none := by
  simp only [decode]
  grind

private theorem decode_array_pos {t : Ty} {buf : List UInt8} {k : Nat}
    (hk : natAt buf 0 = some k) (hb : k < 2 ^ 64) :
    decode (.array t) buf =
      match (decodeElems t k).run (buf.drop 32) (buf.drop (32 + k * t.headSize))
          (k * t.headSize) with
      | some ⟨vs, _, rest, E⟩ =>
          some (⟨vs.val, by rw [vs.property]; exact hb⟩, 32 + E, rest)
      | none => none := by
  simp only [decode]
  grind

/-- Above the length bound both decoders reject, so the agreement proofs
dispose of that branch without touching the element walk. -/
private theorem decode_array_big {t : Ty} {buf : List UInt8} {k : Nat}
    (hk : natAt buf 0 = some k) (hb : ¬ k < 2 ^ 64) : decode (.array t) buf = none := by
  simp only [decode]
  grind

theorem decode_rest (t : Ty) (v : t.Val) (buf rest : List UInt8) (n : Nat)
    (h : decode t buf = some (v, n, rest)) : rest = buf.drop n := by
  obtain ⟨hb, hn⟩ := decode_sound t v buf rest n h
  rw [← hb, hn, List.drop_left]

/-! ## the strict API, on the buffer's bytes

`decodeStrictBA` reads the buffer's bytes through the specification, so its
agreement lemma is `rfl` and the capstones below are the `Spec` ones with one
rewrite.  What runs for users is the `ValBA` decoder; this list-valued decoder
exists for the `t.Val` API and the benchmark baseline. -/

/-- Strict decode of a `ByteArray` to specification values: the list decoder
on the buffer's bytes. -/
def decodeStrictBA (t : Ty) (ba : ByteArray) : Option t.Val :=
  Spec.decodeStrict t ba.data.toList

/-- A buffer is a canonical encoding of `t`. -/
def IsCanonicalBA (t : Ty) (ba : ByteArray) : Prop :=
  (decodeStrictBA t ba).isSome = true

instance (t : Ty) (ba : ByteArray) : Decidable (IsCanonicalBA t ba) := by
  unfold IsCanonicalBA
  infer_instance

/-- **Agreement**: reading the buffer's bytes *is* the specification — by
construction, not by a case analysis. -/
theorem decodeStrictBA_eq (t : Ty) (ba : ByteArray) :
    decodeStrictBA t ba = decodeStrict t ba.data.toList := rfl

theorem isCanonicalBA_eq (t : Ty) (ba : ByteArray) :
    IsCanonicalBA t ba ↔ IsCanonical t ba.data.toList := by
  rw [IsCanonicalBA, IsCanonical, decodeStrictBA_eq t ba]


/-! ## the fused walks are the walker's loop

A fused walk repeats a read that is the walker's own clause at that type, so it
is the walker's loop (`decodeStaticElems_run`, `decodeDynElems_run`) and so is
the dispatch (`runElems_eq`).  The array clauses are then restated with the loop
in place (`decodeBAValFast_array`, `decodeBAValFast_fixedArray`), which is the
form everything else uses. -/

/-- Static elements never touch the tail cursor or the frontier, so the run only
advances the head — by 32 per word. -/
theorem decodeStaticElems_run {t : Ty} (hs : t.isStatic = true)
    {read : ByteArray → Nat → Option (ValBA t)}
    (hread : ∀ ba off, leaf read ba off = decodeBAValFast t ba off) (ba : ByteArray) (k : Nat) :
    ∀ ho to E, (decodeElemsBAVal t k).run ba ho to E = staticRun read ba k ho to E := by
  induction k with
  | zero => intro ho to E; simp [decodeElemsBAVal_zero, decodeStaticElems, staticRun]
  | succ k ih =>
      intro ho to E
      rw [decodeElemsBAVal_succ]
      simp only [GetBA.bind_run, decodeElemBAVal_run, decodeElemRun, hs, ← hread]
      grind [ih (ho + 32) to E, GetBA.pure_run, decodeStaticElems, staticRun, leaf]

/-- The dynamic walk: the same option, and the same three cursors. -/
theorem decodeDynElems_run {t : Ty} (hs : t.isStatic = false)
    {read : ByteArray → Nat → Option (ValBA t × Nat)}
    (hread : ∀ ba off, read ba off = decodeBAValFast t ba off) (ba : ByteArray) (k : Nat) :
    ∀ ho to E, (decodeElemsBAVal t k).run ba ho to E = decodeDynElems read ba k ho to E := by
  have hstep : ∀ ho to E, decodeElemRun t ba ho to E = elemAt read ba ho to E := fun ho to E => by
    rw [decodeElemRun, hs, funext fun ba => funext (hread ba)]
  induction k with
  | zero => intro ho to E; simp [decodeElemsBAVal_zero, decodeDynElems]
  | succ k ih =>
      intro ho to E
      rw [decodeElemsBAVal_succ, decodeDynElems]
      simp only [GetBA.bind_run, decodeElemBAVal_run, hstep, ih]
      grind [GetBA.pure_run]

/-! At a known width the `uint`/`int` clause is one reader. -/

theorem leaf_uint_wide (m : Width) (hm : 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    leaf (readUintBAWide m hm) ba off = decodeBAValFast (.uint m) ba off := by
  rw [decodeBAValFast, decodeUintBAVal, dite_eq_left hm]

theorem leaf_uint_narrow (m : Width) (hn : ¬ 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    leaf (readUintBANarrow m) ba off = decodeBAValFast (.uint m) ba off := by
  rw [decodeBAValFast, decodeUintBAVal, dite_eq_right hn]

theorem leaf_int_wide (m : Width) (hm : 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    leaf (readIntBAWide m hm) ba off = decodeBAValFast (.int m) ba off := by
  rw [decodeBAValFast, decodeIntBAVal, dite_eq_left hm]

theorem leaf_int_narrow (m : Width) (hn : ¬ 256 ≤ m.bits) (ba : ByteArray) (off : Nat) :
    leaf (readIntBANarrow m) ba off = decodeBAValFast (.int m) ba off := by
  rw [decodeBAValFast, decodeIntBAVal, dite_eq_right hn]

/-- **The dispatch is the walker's loop**: whichever walk `runElems` picks, it
answers what `decodeElemsBAVal` answers. -/
theorem runElems_eq (t : Ty) (k : Nat) (ba : ByteArray) (ho to E : Nat) :
    runElems t k (decodeElemsRun t k) ba ho to E =
      (decodeElemsBAVal t k).run ba ho to E := by
  cases t with
  | uint m =>
      simp only [runElems]
      split
      · exact (decodeStaticElems_run rfl (leaf_uint_wide m ‹_›) ba k ho to E).symm
      · exact (decodeStaticElems_run rfl (leaf_uint_narrow m ‹_›) ba k ho to E).symm
  | int m =>
      simp only [runElems]
      split
      · exact (decodeStaticElems_run rfl (leaf_int_wide m ‹_›) ba k ho to E).symm
      · exact (decodeStaticElems_run rfl (leaf_int_narrow m ‹_›) ba k ho to E).symm
  | bool | address | bytesN m =>
      exact (decodeStaticElems_run rfl (fun _ _ => by rw [decodeBAValFast]) ba k ho to E).symm
  | bytes | string =>
      exact (decodeDynElems_run rfl (fun _ _ => by rw [decodeBAValFast]) ba k ho to E).symm
  | array _ | fixedArray _ _ _ | tuple _ _ => rfl

/-- The `array` clause, read with the walker's loop in place of the dispatch. -/
theorem decodeBAValFast_array (t : Ty) (ba : ByteArray) (off : Nat) :
    decodeBAValFast (.array t) ba off =
      match natAtBA ba off with
      | none => none
      | some k => if hb : k < 2 ^ 64 then
          match (decodeElemsBAVal t k).run ba (off + 32) (off + 32 + k * t.headSize)
              (k * t.headSize) with
          | some r => some (⟨r.val.val, by rw [r.val.property]; exact hb⟩, 32 + r.frontier)
          | none => none
        else none := by
  rw [decodeBAValFast]
  simp only [runElems_eq]

/-- The `fixedArray` clause, likewise. -/
theorem decodeBAValFast_fixedArray (t : Ty) (n : Nat) (hn : 0 < n) (ba : ByteArray)
    (off : Nat) :
    decodeBAValFast (.fixedArray t n hn) ba off =
      match (decodeElemsBAVal t n).run ba off (off + n * t.headSize) (n * t.headSize) with
      | some r => some (r.val, r.frontier)
      | none => none := by
  rw [decodeBAValFast, runElems_eq]

/-- The `tuple` clause, read through the `GetBA` forms. -/
theorem decodeBAValFast_tuple (head : Ty) (tail : List Ty) (ba : ByteArray) (off : Nat) :
    decodeBAValFast (.tuple head tail) ba off =
      match (decodeElemBAVal head).run ba off (off + (head.headSize + headSizeSum tail))
          (head.headSize + headSizeSum tail) with
      | none => none
      | some r =>
          match (decodeTupleBAVal tail).run ba r.head r.tails r.frontier with
          | none => none
          | some s => some ((r.val, s.val), s.frontier) := by
  rw [decodeBAValFast]
  rfl

/- The `array` clause matches its length word dependently, so the scrutinee
cannot be rewritten in place — the same device as `decode_array_none`/`_pos`
resolves it once, against a known length word. -/

private theorem decodeBAValFast_array_none {t : Ty} {ba : ByteArray} {off : Nat}
    (hk : natAtBA ba off = none) :
    decodeBAValFast (.array t) ba off = none := by
  rw [decodeBAValFast_array]
  grind

private theorem decodeBAValFast_array_pos {t : Ty} {ba : ByteArray} {off k : Nat}
    (hk : natAtBA ba off = some k) (hb : k < 2 ^ 64) :
    decodeBAValFast (.array t) ba off =
      match (decodeElemsBAVal t k).run ba (off + 32) (off + 32 + k * t.headSize)
          (k * t.headSize) with
      | some r => some (⟨r.val.val, by rw [r.val.property]; exact hb⟩, 32 + r.frontier)
      | none => none := by
  rw [decodeBAValFast_array]
  grind

/-- Above the length bound both decoders reject, so the agreement proofs
dispose of that branch without touching the element walk. -/
private theorem decodeBAValFast_array_big {t : Ty} {ba : ByteArray} {off k : Nat}
    (hk : natAtBA ba off = some k) (hb : ¬ k < 2 ^ 64) : decodeBAValFast (.array t) ba off = none := by
  rw [decodeBAValFast_array]
  grind

/-- `String.fromUTF8?` is injective on the same bytes: the packed window
and its list denotation give the same string. -/
private theorem fromUTF8?_data_eq {b : ByteArray} {l : List UInt8} {s s' : String}
    (hb : b.data.toList = l)
    (h1 : String.fromUTF8? b = some s)
    (h2 : String.fromUTF8? l.toByteArray = some s') : s = s' := by
  have hb' : b = l.toByteArray := by
    grind [ByteArray.data_inj, Array.toList_inj, List.toList_data_toByteArray]
  grind

/-- …and a `some` on one side cannot meet a `none` on the other. -/
private theorem fromUTF8?_some_ne_none_data {b : ByteArray} {l : List UInt8} {s : String}
    (hb : b.data.toList = l)
    (h1 : String.fromUTF8? b = some s)
    (h2 : String.fromUTF8? l.toByteArray = none) : False := by
  have hb' : b = l.toByteArray := by
    grind [ByteArray.data_inj, Array.toList_inj, List.toList_data_toByteArray]
  grind

/-- …and the mirror image. -/
private theorem fromUTF8?_none_ne_some_data {b : ByteArray} {l : List UInt8} {s : String}
    (hb : b.data.toList = l)
    (h1 : String.fromUTF8? b = none)
    (h2 : String.fromUTF8? l.toByteArray = some s) : False := by
  have hb' : b = l.toByteArray := by
    grind [ByteArray.data_inj, Array.toList_inj, List.toList_data_toByteArray]
  grind

/-! ## one agreement family: the walker against the specification

What the `@[csimp]` swap has to close: the offset walker reads what
`Spec.decode` reads, at the same offset, under the denotation.

A leaf clause rewrites the specification back to the walker's own primitive
(`← decodeBoolBA_eq`, `← readAddressBA_eq`, …), which puts the *same term* under
both matches for `grind` to split.  The others are explicit case splits.
`bytes`/`string` match their length word *dependently*, so that scrutinee cannot
be rewritten; and a compound clause applies a sibling's *map* equality over a
`GetBA` run, which `grind` cannot case under the map, so
`run_of_map_some`/`run_of_map_none` read the specification's answer off the
walker's. -/

/-- Reading a `…_eq_spec` map equality at a `some`: the specification's answer
is the sibling's answer, mapped.  This is how a clause reads the specification
out of the walker's own result, and the same shape serves the top-level option
and the three `GetBA` runs. -/
private theorem run_of_map_some {α β : Type} {o : Option α} {f : α → β}
    {rhs : Option β} {r : α} (h : o.map f = rhs) (hr : o = some r) :
    rhs = some (f r) := by
  rw [← h, hr]
  rfl

/-- …and at a `none`. -/
private theorem run_of_map_none {α β : Type} {o : Option α} {f : α → β}
    {rhs : Option β} (h : o.map f = rhs) (hr : o = none) : rhs = none := by
  rw [← h, hr]
  rfl

/-- Helper agreement: the packed `bytes` reader denotes the specification
decoder at the same offset. -/
private theorem decodeBytesBAVal_eq_spec (ba : ByteArray) (off : Nat) :
    (decodeBytesBAVal ba off).map (fun p => (ValBA.toList .bytes p.1, p.2)) =
      (decode .bytes (ba.data.toList.drop off)).map (fun p => (p.1, p.2.1)) := by
  rw [decodeBytesBAVal, decode]
  have hpe := decodeBytesPrefixBAVal_eq ba off
  have hpe2 := decodeBytesPrefixBA_eq ba off
  split <;> split <;> grind [ValBA.toList]

/-- Helper agreement: the packed `string` reader denotes the specification
decoder at the same offset. -/
private theorem decodeStringBAVal_eq_spec (ba : ByteArray) (off : Nat) :
    (decodeStringBAVal ba off).map (fun p => (ValBA.toList .string p.1, p.2)) =
      (decode .string (ba.data.toList.drop off)).map (fun p => (p.1, p.2.1)) := by
  rw [decodeStringBAVal, decode]
  have hpe := decodeBytesPrefixBAVal_eq ba off
  have hpe2 := decodeBytesPrefixBA_eq ba off
  repeat' split
  all_goals (simp_all [ValBA.toList]; try (obtain ⟨rfl, rfl⟩ := hpe); simp_all)
  all_goals
    first
    | exact fromUTF8?_data_eq hpe.1 (by assumption) (by assumption)
    | exact fromUTF8?_some_ne_none_data hpe.1 (by assumption) (by assumption)
    | exact fromUTF8?_none_ne_some_data hpe.1 (by assumption) (by assumption)

mutual
/-- **Agreement**: the walker is the specification decoder at the same
offset, under the denotation. -/
theorem decodeBAValFast_eq_spec (t : Ty) (ba : ByteArray) (off : Nat) :
    (decodeBAValFast t ba off).map (fun p => (ValBA.toList t p.1, p.2)) =
      (decode t (ba.data.toList.drop off)).map (fun p => (p.1, p.2.1)) := by
  cases t with
  | uint m =>
      rw [decodeBAValFast]
      exact decodeUintBAVal_eq m ba off
  | int m =>
      rw [decodeBAValFast]
      exact decodeIntBAVal_eq m ba off
  | bool =>
      simp only [decodeBAValFast, decode, ← decodeBoolBA_eq]
      grind [ValBA.toList, leaf, readBoolBA]
  | address =>
      simp only [decodeBAValFast, decode, ← decodeAddressBA_eq, ← readAddressBA_eq]
      unfold ValBA.toList
      grind [leaf, Binary.ByteArray.size_eq_toList_length]
  | bytesN m =>
      simp only [decodeBAValFast, decode, ← decodeBytesNBA_eq, ← readBytesNBA_eq]
      unfold ValBA.toList
      grind [leaf, Binary.ByteArray.size_eq_toList_length]
  | bytes =>
      simp only [decodeBAValFast]
      exact decodeBytesBAVal_eq_spec ba off
  | string =>
      simp only [decodeBAValFast]
      exact decodeStringBAVal_eq_spec ba off
  | array t =>
      cases hk : natAtBA ba off with
      | none =>
          rw [decodeBAValFast_array_none hk, decode_array_none (by rw [← natAtBA_eq]; exact hk)]
          rfl
      | some k =>
          by_cases hb : k < 2 ^ 64
          case neg =>
              rw [decodeBAValFast_array_big hk hb,
                decode_array_big (by rw [← natAtBA_eq]; exact hk) hb]
              rfl
          rw [decodeBAValFast_array_pos hk hb,
            decode_array_pos (by rw [← natAtBA_eq]; exact hk) hb]
          rw [drop_drop_ba, drop_drop_ba, ← Nat.add_assoc]
          cases he : (decodeElemsBAVal t k).run ba (off + 32) (off + 32 + k * t.headSize)
              (k * t.headSize) with
          | none =>
              rw [run_of_map_none
                (decodeElemsBAVal_eq_spec t k ba (off + 32) (off + 32 + k * t.headSize)
                  (k * t.headSize)) he]
              simp only [Option.map_none]
          | some r =>
              have hh := run_of_map_some
                (decodeElemsBAVal_eq_spec t k ba (off + 32) (off + 32 + k * t.headSize)
                  (k * t.headSize)) he
              rw [hh]
              simp only [Option.map_some]
              unfold ValBA.toList
              rfl
  | fixedArray t n _ =>
      simp only [decodeBAValFast_fixedArray, decode]
      rw [drop_drop_ba]
      cases he : (decodeElemsBAVal t n).run ba off (off + n * t.headSize) (n * t.headSize) with
      | none =>
          rw [run_of_map_none
            (decodeElemsBAVal_eq_spec t n ba off (off + n * t.headSize) (n * t.headSize)) he]
          simp only [Option.map_none]
      | some r =>
          have hh := run_of_map_some
            (decodeElemsBAVal_eq_spec t n ba off (off + n * t.headSize) (n * t.headSize)) he
          rw [hh]
          simp only [Option.map_some]
          unfold ValBA.toList
          rfl
  | tuple head tail =>
      rw [decodeBAValFast_tuple, decode]
      have hde := decodeElemBAVal_eq_spec head ba off (off + (head.headSize + headSizeSum tail))
        (head.headSize + headSizeSum tail)
      simp only [drop_drop_ba]
      cases h1 : (decodeElemBAVal head).run ba off (off + (head.headSize + headSizeSum tail))
          (head.headSize + headSizeSum tail) with
      | none =>
          rw [run_of_map_none hde h1]
          simp only [Option.map_none]
      | some r =>
          have hh := run_of_map_some hde h1
          rw [hh]
          dsimp only
          cases h2 : (decodeTupleBAVal tail).run ba r.head r.tails r.frontier with
          | none =>
              rw [run_of_map_none
                (decodeTupleBAVal_eq_spec tail ba r.head r.tails r.frontier) h2]
              simp only [Option.map_none]
          | some s =>
              have hh2 := run_of_map_some
                (decodeTupleBAVal_eq_spec tail ba r.head r.tails r.frontier) h2
              rw [hh2]
              simp only [Option.map_some]
              simp only [ValBA.toList.eq_10]
termination_by 8 * sizeOf t

/-- **Agreement**, per component. -/
theorem decodeElemBAVal_eq_spec (t : Ty) (ba : ByteArray) (ho to E : Nat) :
    ((decodeElemBAVal t).run ba ho to E).map
        (fun r => ⟨ValBA.toList t r.val, ba.data.toList.drop r.head,
          ba.data.toList.drop r.tails, r.frontier⟩) =
      (decodeElem t).run (ba.data.toList.drop ho) (ba.data.toList.drop to) E := by
  rw [decodeElemBAVal_run, decodeElemRun, decodeElem]
  cases hs : t.isStatic
  · simp only [elemAt]
    rw [natAtBA_eq]
    cases hnat : natAt (ba.data.toList.drop ho) 0 with
    | none => rfl
    | some o =>
        simp only []
        by_cases hoE : o = E
        · rw [ite_eq_left hoE, ite_eq_left hoE]
          cases hw : decodeBAValFast t ba to with
          | none =>
              rw [Option.map_eq_none_iff.mp (run_of_map_none (decodeBAValFast_eq_spec t ba to) hw)]
              simp only [Option.map_none]
          | some p =>
              obtain ⟨v, n⟩ := p
              have hh := decodeBAValFast_eq_spec t ba to
              rw [hw] at hh
              cases hd : decode t (ba.data.toList.drop to) with
              | none => rw [hd] at hh; simp at hh
              | some q =>
                  obtain ⟨v', n', rest⟩ := q
                  grind [decode_rest t v' _ rest n' hd, drop_drop_ba,
                    Option.some.injEq, Prod.mk.injEq]
        · rw [ite_eq_right hoE, ite_eq_right hoE]; rfl
  · simp only []
    cases hw : decodeBAValFast t ba ho with
    | none =>
        rw [Option.map_eq_none_iff.mp (run_of_map_none (decodeBAValFast_eq_spec t ba ho) hw)]
        simp only [Option.map_none]
    | some p =>
        obtain ⟨v, n⟩ := p
        have hh := decodeBAValFast_eq_spec t ba ho
        rw [hw] at hh
        cases hd : decode t (ba.data.toList.drop ho) with
        | none => rw [hd] at hh; simp at hh
        | some q =>
            obtain ⟨v', n', rest⟩ := q
            grind [decode_rest t v' _ rest n' hd, drop_drop_ba,
              Option.some.injEq, Prod.mk.injEq]
termination_by 8 * sizeOf t + 1

/-- **Agreement**, element runs. -/
theorem decodeElemsBAVal_eq_spec (t : Ty) (k : Nat) (ba : ByteArray) (ho to E : Nat) :
    ((decodeElemsBAVal t k).run ba ho to E).map
        (fun r => ⟨⟨r.val.val.map (ValBA.toList t), by simp [r.val.property]⟩,
          ba.data.toList.drop r.head, ba.data.toList.drop r.tails, r.frontier⟩) =
      (decodeElems t k).run (ba.data.toList.drop ho) (ba.data.toList.drop to) E := by
  induction k generalizing ho to E with
  | zero => simp [decodeElemsBAVal_zero, decodeElems]
  | succ k ih =>
      simp only [decodeElemsBAVal_succ, decodeElems, GetBA.bind_run, Get2.bind_run,
        GetBA.pure_run, Get2.pure_run]
      rw [← decodeElemBAVal_eq_spec t ba ho to E]
      cases h : (decodeElemBAVal t).run ba ho to E with
      | none => rfl
      | some r =>
          simp only [Option.map_some]
          rw [← ih r.head r.tails r.frontier]
          grind [GetBA.Result.toList]
termination_by 8 * sizeOf t + 2

/-- **Agreement**, tuples. -/
theorem decodeTupleBAVal_eq_spec : (ts : List Ty) → (ba : ByteArray) →
    (ho to E : Nat) →
    ((decodeTupleBAVal ts).run ba ho to E).map
        (fun r => ⟨TupleValBA.toList ts r.val, ba.data.toList.drop r.head,
          ba.data.toList.drop r.tails, r.frontier⟩) =
      (decodeTuple ts).run (ba.data.toList.drop ho) (ba.data.toList.drop to) E
  | [], ba, ho, to, E => by simp [decodeTupleBAVal_nil, decodeTuple]
  | t :: ts, ba, ho, to, E => by
      simp only [decodeTupleBAVal_cons, decodeTuple, GetBA.bind_run, Get2.bind_run,
        GetBA.pure_run, Get2.pure_run]
      rw [← decodeElemBAVal_eq_spec t ba ho to E]
      cases h : (decodeElemBAVal t).run ba ho to E with
      | none => rfl
      | some r =>
          simp only [Option.map_some]
          rw [← decodeTupleBAVal_eq_spec ts ba r.head r.tails r.frontier]
          cases (decodeTupleBAVal ts).run ba r.head r.tails r.frontier <;>
            simp [TupleValBA.toList_cons]
termination_by ts => 8 * sizeOf ts + 3
end

/-! ## the runtime decoder, defined as the specification

The walker above is an *implementation*, not the definition: `decodeBAVal`
is the specification decoder at the offset, with the payloads materialised as
`ByteArray`s.  The merged family is its whole correctness argument, and the
`@[csimp]` swap is what makes compiled code run the walker in its place. -/

/-- **Runtime decoder**: `Spec.decode` at the offset, with `ValBA` payloads. -/
def decodeBAVal (t : Ty) (ba : ByteArray) (off : Nat) : Option (ValBA t × Nat) :=
  (decode t (ba.data.toList.drop off)).map (fun p => (ValBA.ofList t p.1, p.2.1))

/-- Two answers that *denote* the same thing are equal: `ValBA.toList` is
injective, so the denotation is a faithful reading of a runtime answer. -/
private theorem eq_of_map_toList {t : Ty} {o₁ o₂ : Option (ValBA t × Nat)}
    (h : o₁.map (fun p => (ValBA.toList t p.1, p.2)) =
         o₂.map (fun p => (ValBA.toList t p.1, p.2))) : o₁ = o₂ := by
  cases o₁ with
  | none =>
      cases o₂ with
      | none => rfl
      | some q => simp [Option.map_none] at h
  | some p =>
      cases o₂ with
      | none => simp [Option.map_none] at h
      | some q =>
          obtain ⟨p1, p2⟩ := p
          obtain ⟨q1, q2⟩ := q
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [ValBA.toList_injective t h.1, h.2]

/-- The walker is the definition: both denote the specification's answer. -/
theorem decodeBAValFast_eq : @decodeBAValFast = @decodeBAVal := by
  funext t ba off
  refine eq_of_map_toList ?_
  rw [decodeBAValFast_eq_spec t ba off, decodeBAVal]
  cases hd : decode t (ba.data.toList.drop off) with
  | none => rfl
  | some q =>
      obtain ⟨v, n, rest⟩ := q
      simp only [Option.map_some, ValBA.toList_ofList]

/-- **The swap the compiler acts on**: in compiled code the specification
composition is replaced by the offset walker. -/
@[csimp] theorem decodeBAVal_eq_fast : @decodeBAVal = @decodeBAValFast :=
  decodeBAValFast_eq.symm

/-- **List-valued fast path**: one packed walk, with the payloads denoted back
to the lists `t.Val` calls for.  This is what keeps `decodeStrictBA` — the
`t.Val`-level decoder, and the benchmark's baseline — off the buffer-slicing
path `Spec.decodeStrict` takes. -/
def decodeStrictBAFast (t : Ty) (ba : ByteArray) : Option t.Val :=
  match decodeBAValFast t ba 0 with
  | some (v, n) => if n = ba.size then some (ValBA.toList t v) else none
  | none => none

/-- **The `t.Val` swap**: the specification-on-the-bytes definition and the
packed walk with the payloads denoted agree.  The two exact-consumption checks
are the same test once `decode_sound` relates the spec's remainder to the byte
count. -/
@[csimp] theorem decodeStrictBA_eq_fast : @decodeStrictBA = @decodeStrictBAFast := by
  funext t ba
  rw [decodeStrictBAFast, decodeStrictBA, decodeStrict, decodeBAValFast_eq, decodeBAVal,
    List.drop_zero]
  cases hd : decode t ba.data.toList with
  | none => rfl
  | some q =>
      obtain ⟨v, n, rest⟩ := q
      have hs := decode_sound t v ba.data.toList rest n hd
      have hbuf : encode t v ++ rest = ba.data.toList := hs.1
      have hlen : n = (encode t v).length := hs.2
      have hlen' : (encode t v).length + rest.length = (ba.data.toList).length := by
        rw [← List.length_append, hbuf]
      simp only [Option.map_some, ValBA.toList_ofList]
      by_cases hn : n = ba.size
      · have hrest : rest = [] := by
          rw [← hlen, hn, ← Binary.ByteArray.size_eq_toList_length] at hlen'
          exact List.eq_nil_of_length_eq_zero (by omega)
        simp only [ite_eq_left hn, ite_eq_left hrest]
      · have hrest : rest ≠ [] := by
          intro hnil
          rw [hnil, List.length_nil, Nat.add_zero, ← hlen,
            ← Binary.ByteArray.size_eq_toList_length] at hlen'
          exact hn hlen'
        simp only [ite_eq_right hn, ite_eq_right hrest]

/-- **Strict `ValBA` decode**: canonical layout, consumed exactly, packed
values. -/
def decodeStrictBAVal (t : Ty) (ba : ByteArray) : Option (ValBA t) :=
  match decodeBAVal t ba 0 with
  | some (v, n) => if n = ba.size then some v else none
  | none => none

/-- **Agreement**: the strict `ValBA` decode denotes the strict list decode of
the same bytes.  With the decoder defined as the specification, this is one
`grind` on the soundness of `Spec.decode`. -/
theorem decodeStrictBAVal_eq (t : Ty) (ba : ByteArray) :
    (decodeStrictBAVal t ba).map (ValBA.toList t) = decodeStrictBA t ba := by
  rw [decodeStrictBAVal, decodeStrictBA, decodeStrict, decodeBAVal, List.drop_zero]
  cases hl : decode t ba.data.toList with
  | none => rfl
  | some q =>
      obtain ⟨v, n, rest⟩ := q
      have hs := decode_sound t v ba.data.toList rest n hl
      have hbuf : encode t v ++ rest = ba.data.toList := hs.1
      have hlen : n = (encode t v).length := hs.2
      simp only [Option.map_some]
      by_cases hn : n = ba.size
      · have hrest : rest = [] := by
          have h1 : (encode t v).length + rest.length = (ba.data.toList).length := by
            rw [← List.length_append, hbuf]
          rw [← hlen, hn, ← Binary.ByteArray.size_eq_toList_length] at h1
          exact List.eq_nil_of_length_eq_zero (by omega)
        simp only [ite_eq_left hn, ite_eq_left hrest, Option.map_some, ValBA.toList_ofList]
      · have hrest : rest ≠ [] := by
          intro hnil
          have h1 : (encode t v).length + rest.length = (ba.data.toList).length := by
            rw [← List.length_append, hbuf]
          rw [hnil, List.length_nil, Nat.add_zero, ← hlen,
            ← Binary.ByteArray.size_eq_toList_length] at h1
          exact hn h1
        simp only [ite_eq_right hn, ite_eq_right hrest, Option.map_none]

/-! ## capstones, `ByteArray` end to end -/

/-- **Canonical roundtrip**: what `encodeByteArray` writes, the offset
decoder reads back. -/
theorem decodeStrictBA_encodeByteArray (t : Ty) (v : t.Val)
    (hb : (encodeByteArray t v).size < 2 ^ 256) :
    decodeStrictBA t (encodeByteArray t v) = some v := by
  rw [size_encodeByteArray] at hb
  rw [decodeStrictBA_eq t, data_toList_encodeByteArray]
  exact decodeStrict_encode t v hb

/-- **Canonical uniqueness**: a strictly decodable buffer *is* the encoding
of its decoded value. -/
theorem encodeByteArray_of_decodeStrictBA (t : Ty) (ba : ByteArray)
    (v : t.Val) (h : decodeStrictBA t ba = some v) : encodeByteArray t v = ba := by
  rw [decodeStrictBA_eq t] at h
  grind [Binary.ByteArray.data_inj, Array.toList_inj, data_toList_encodeByteArray,
    encode_of_decodeStrict]

/-- **Image characterization** (capstone). -/
theorem isCanonicalBA_iff (t : Ty) (ba : ByteArray)
    (hb : ba.size < 2 ^ 256) :
    IsCanonicalBA t ba ↔ ∃ v, encodeByteArray t v = ba := by
  rw [isCanonicalBA_eq t ba]
  rw [ByteArray.size_eq_toList_length] at hb
  rw [isCanonical_iff t _ hb]
  constructor
  · rintro ⟨v, he⟩
    refine ⟨v, ?_⟩
    grind [Binary.ByteArray.data_inj, Array.toList_inj, data_toList_encodeByteArray]
  · rintro ⟨v, he⟩
    exact ⟨v, by grind [data_toList_encodeByteArray, Array.toList_inj,
      Binary.ByteArray.data_inj]⟩

/-- **Strict-decoder characterization** (capstone). -/
theorem decodeStrictBA_eq_some_iff (t : Ty) (ba : ByteArray)
    (v : t.Val) (hb : ba.size < 2 ^ 256) :
    decodeStrictBA t ba = some v ↔ encodeByteArray t v = ba := by
  constructor
  · exact encodeByteArray_of_decodeStrictBA t ba v
  · intro he
    rw [← he]
    exact decodeStrictBA_encodeByteArray t v (by rw [he]; exact hb)

end EvmAbi.Codec.ByteArray
