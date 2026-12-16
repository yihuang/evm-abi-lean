import EvmAbi.Compile

/-!
# EvmAbi.Compile.Decode

The **decoder half of the compiler's target language**, in `namespace
EvmAbi.Compile.Decode`: readers that a compiled decoder is assembled
from, each proved once against the offset walker `decodeBAValFast`
(`EvmAbi.Codec.ByteArray`) — the implementation `@[csimp]` runs for the
runtime `decodeBAVal`, which is the specification decoder itself.

The generic decoder is interpretive in exactly the way the encoder was:
`decodeBAVal` matches on the `Ty` at every value, `decodeElemBAVal` asks
`t.isStatic` at every component *and every array element* (a walk over the
type, not a test), and `decodeElemsBAVal`/`decodeTupleBAVal` rebuild their
`GetBA` programs as they go.  For a fixed type all of it is known at compile
time.

The readers below are the compiled forms.  `elemStatic`/`elemDyn` read one
component — inline at the head cursor, or behind an offset word that must
equal the frontier — and are the only place that choice survives compilation:
`cons` chains one onto the reader for the remaining components, so a compiled
tuple is a nest of combinators with no `Ty` left in it, and `elems` runs one
per array element.
`readArray`/`readFixedArray`/`readTuple` are the three compound clauses of
`decodeBAVal` with their head sizes taken as *parameters* — the emitter
passes numerals, and the lemmas demand a proof that the numeral is the real
head size, so nothing is assumed.

`Reads t g` is the contract: `g` answers what the offset walker answers — the
form its clause equations unfold in, which is what the emitted `rfl` proofs
need.  `reads_decode` and `runStrict_eq` carry that back to the user-facing
`decode` / `decodeStrict` through the swap lemma `decodeBAValFast_eq`.
-/

namespace EvmAbi.Compile.Decode

open Ty Binary
open EvmAbi.Codec
open EvmAbi.Codec.ByteArray

/-- A compiled decoder for `t` reads what the generic decoder reads. -/
def Reads (t : Ty) (g : ByteArray → Nat → Option (ValBA t × Nat)) : Prop :=
  ∀ ba off, g ba off = decodeBAValFast t ba off

/-- Two `GetBA` programs that run the same are the same. -/
private theorem getBA_ext {α : Type} {x y : GetBA α} (h : x.run = y.run) : x = y := by
  cases x; cases y; congr

/-! ## the leaves

One reader per primitive clause of `decodeBAVal`.  The `bytes` and `string`
clauses carry the payload's `< 2 ^ 256` bound inside the value they return;
that bound is extracted here as a lemma so the reader can state it in one
line (and so the emitter never has to print a proof). -/

/-- Read a `uintM`. -/
def readUint (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.uint m) × Nat) :=
  match wordAtBA ba off with
  | some w =>
      if hm : 256 ≤ m.bits then
        some (⟨w, toNat_lt_two_pow_of_le w hm⟩, 32)
      else if hfit : uintFits m w then
        some (⟨w, (uintFits_true m w).mp hfit⟩, 32)
      else none
  | none => none

theorem reads_uint (m : Width) : Reads (.uint m) (readUint m) := by
  intro ba off; rw [decodeBAValFast.eq_1]; rfl

/-- Read an `intM`. -/
def readInt (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.int m) × Nat) :=
  decodeIntBAVal m ba off

theorem reads_int (m : Width) : Reads (.int m) (readInt m) := by
  intro ba off; rw [decodeBAValFast.eq_2]; rfl

/-- Read a `bool`. -/
def readBool (ba : ByteArray) (off : Nat) : Option (ValBA .bool × Nat) :=
  match decodeBoolBA ba off with
  | some b => some (b, 32)
  | none => none

theorem reads_bool : Reads .bool readBool := by
  intro ba off; rw [decodeBAValFast.eq_3]; rfl

/-- Read an `address`. -/
def readAddress (ba : ByteArray) (off : Nat) : Option (ValBA .address × Nat) :=
  match decodeAddressBAVal ba off with
  | some bs => if h : bs.size = 20 then some (⟨bs, h⟩, 32) else none
  | none => none

theorem reads_address : Reads .address readAddress := by
  intro ba off; rw [decodeBAValFast.eq_4]; rfl

/-- Read a `bytesN`. -/
def readBytesN (m : Width) (ba : ByteArray) (off : Nat) : Option (ValBA (.bytesN m) × Nat) :=
  match decodeBytesNBAVal m.bytes ba off with
  | some bs => if h : bs.size = m.bytes then some (⟨bs, h⟩, 32) else none
  | none => none

theorem reads_bytesN (m : Width) : Reads (.bytesN m) (readBytesN m) := by
  intro ba off; rw [decodeBAValFast.eq_5]; rfl

/-- Read dynamic `bytes`: the packed payload reader, whose bound proof rides
along. -/
def readBytes (ba : ByteArray) (off : Nat) : Option (ValBA .bytes × Nat) :=
  decodeBytesBAVal ba off

theorem reads_bytes : Reads .bytes readBytes := by
  intro ba off; rw [decodeBAValFast.eq_6]; rfl

/-- Read a `string`: the packed payload reader, UTF-8 check included. -/
def readString (ba : ByteArray) (off : Nat) : Option (ValBA .string × Nat) :=
  decodeStringBAVal ba off

theorem reads_string : Reads .string readString := by
  intro ba off; rw [decodeBAValFast.eq_7]; rfl

/-! ## components

`decodeElemBAVal` decides static-vs-dynamic per component *and* per array
element.  `elemStatic`/`elemDyn` are its two branches with the sub-decoder
taken as a parameter, and they are the only place that distinction survives
compilation: the tuple chain and the element loop below are each written once,
against whichever reader they are handed. -/

/-- Read a static component inline at the head cursor.  `@[inline]`: the
element loop calls it once per element, and the reader it builds is a
structure the compiler can fold into the loop body. -/
@[inline] def elemStatic {t : Ty} (d : ByteArray → Nat → Option (ValBA t × Nat)) :
    GetBA (ValBA t) :=
  ⟨fun ba ho to E =>
    match d ba ho with
    | none => none
    | some (v, n) => some ⟨v, ho + n, to, E⟩⟩

/-- Read a dynamic component: its offset word must equal the frontier, and the
value itself is read at the tail cursor. -/
@[inline] def elemDyn {t : Ty} (d : ByteArray → Nat → Option (ValBA t × Nat)) :
    GetBA (ValBA t) :=
  ⟨fun ba ho to E =>
    match natAtBA ba ho with
    | none => none
    | some o =>
        if o = E then
          match d ba to with
          | none => none
          | some (v, n) => some ⟨v, ho + 32, to + n, E + n⟩
        else none⟩

theorem elemStatic_eq {t : Ty} {d : ByteArray → Nat → Option (ValBA t × Nat)}
    (hs : t.isStatic = true) (hd : Reads t d) : elemStatic d = decodeElemBAVal t := by
  refine getBA_ext ?_
  funext ba ho to E
  grind [elemStatic, decodeElemBAVal, hd ba ho]

theorem elemDyn_eq {t : Ty} {d : ByteArray → Nat → Option (ValBA t × Nat)}
    (hs : t.isStatic = false) (hd : Reads t d) : elemDyn d = decodeElemBAVal t := by
  refine getBA_ext ?_
  funext ba ho to E
  grind [elemDyn, decodeElemBAVal, hd ba to]

/-! ### the tuple chain -/

/-- Read one component, then the rest — `GetBA`'s bind written flat, so a
compiled tuple costs no closure per component.  Like `elems` it takes the
*maker* (`elemStatic`/`elemDyn`) and the component's decoder rather than the
built reader: with both `@[inline]`, the chain that remains reads the
component directly instead of through a field. -/
@[inline] def cons {t : Ty} {ts : List Ty}
    (mk : (ByteArray → Nat → Option (ValBA t × Nat)) → GetBA (ValBA t))
    (d : ByteArray → Nat → Option (ValBA t × Nat)) (k : GetBA (TupleValBA ts)) :
    GetBA (TupleValBA (t :: ts)) :=
  ⟨fun ba ho to E =>
    match (mk d).run ba ho to E with
    | none => none
    | some r =>
        match k.run ba r.head r.tails r.frontier with
        | none => none
        | some r' => some ⟨(r.val, r'.val), r'.head, r'.tails, r'.frontier⟩⟩

/-- The end of a tuple: nothing to read. -/
def consNil : GetBA (TupleValBA []) := pure ()

theorem consNil_eq : consNil = decodeTupleBAVal [] := by
  rw [decodeTupleBAVal.eq_1]; rfl

theorem cons_eq {t : Ty} {ts : List Ty}
    {mk : (ByteArray → Nat → Option (ValBA t × Nat)) → GetBA (ValBA t)}
    {d : ByteArray → Nat → Option (ValBA t × Nat)} {k : GetBA (TupleValBA ts)}
    (he : mk d = decodeElemBAVal t) (hk : k = decodeTupleBAVal ts) :
    cons mk d k = decodeTupleBAVal (t :: ts) := by
  subst hk
  rw [decodeTupleBAVal.eq_2]
  refine getBA_ext ?_
  funext ba ho to E
  grind [cons, GetBA.bind_run, GetBA.pure_run]

/-! ### the element loop -/

/-- Read `k` consecutive elements, each with `mk d` — `elemStatic` or
`elemDyn`, applied to the element type's decoder.  Taking the *maker* rather
than the reader is what lets `@[specialize]` compile the loop against the
reader the compiler chose, instead of calling it through a field. -/
@[specialize] def elems {t : Ty}
    (mk : (ByteArray → Nat → Option (ValBA t × Nat)) → GetBA (ValBA t))
    (d : ByteArray → Nat → Option (ValBA t × Nat)) :
    (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k })
  | 0 => pure ⟨[], rfl⟩
  | k + 1 => do
      let v ← mk d
      let ⟨vs, h⟩ ← elems mk d k
      pure ⟨v :: vs, by simp [List.length_cons, h]⟩

theorem elems_eq {t : Ty} {mk : (ByteArray → Nat → Option (ValBA t × Nat)) → GetBA (ValBA t)}
    {d : ByteArray → Nat → Option (ValBA t × Nat)} (he : mk d = decodeElemBAVal t) :
    ∀ k, elems mk d k = decodeElemsBAVal t k
  | 0 => by rw [decodeElemsBAVal]; rfl
  | k + 1 => by rw [decodeElemsBAVal, elems, elems_eq he k, he]

/-- The static-element version of `elems`: the component is read inline by `d`
and the loop threads only the head cursor, with no `GetBA` bind per element. -/
@[specialize] def elemsStatic {t : Ty}
    (d : ByteArray → Nat → Option (ValBA t × Nat)) :
    (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k })
  | 0 =>
      ⟨fun _ ho to E => some ⟨⟨[], rfl⟩, ho, to, E⟩⟩
  | k + 1 =>
      ⟨fun ba ho to E =>
        match d ba ho with
        | none => none
        | some (v, n) =>
            match (elemsStatic d k).run ba (ho + n) to E with
            | none => none
            | some r =>
                some ⟨⟨v :: r.val.val, by simp [r.val.property]⟩,
                  r.head, r.tails, r.frontier⟩⟩

theorem elemsStatic_eq_elems (d : ByteArray → Nat → Option (ValBA t × Nat)) :
    ∀ k, elemsStatic d k = elems elemStatic d k
  | 0 => rfl
  | k + 1 => by
      apply getBA_ext
      funext ba ho to E
      simp only [elemsStatic, elems, elemStatic, GetBA.bind_run, GetBA.pure_run]
      rw [elemsStatic_eq_elems d k]
      cases h : d ba ho with
      | none => simp
      | some p =>
          obtain ⟨v, n⟩ := p
          dsimp only
          cases hk : (elems elemStatic d k).run ba (ho + n) to E with
          | none => rfl
          | some r => simp only

theorem elemsStatic_eq {t : Ty} {d : ByteArray → Nat → Option (ValBA t × Nat)}
    (he : elemStatic d = decodeElemBAVal t) :
    ∀ k, elemsStatic d k = decodeElemsBAVal t k := by
  intro k
  rw [elemsStatic_eq_elems]
  exact elems_eq he k

/-- A `GetBA` wrapper around `decodeStaticElems` with a direct (pair-free)
element reader: the fused static-element loop.  `@[inline]`: `read` is a
parameter, so the loop can only be specialised where the emitter supplies it. -/
@[inline] def readerGetBA {t : Ty} (read : ByteArray → Nat → Option (ValBA t)) (k : Nat) :
    GetBA ({ vs : List (ValBA t) // vs.length = k }) :=
  ⟨fun ba ho to E =>
    match decodeStaticElems read ba k ho with
    | some vs => some ⟨vs, ho + 32 * k, to, E⟩
    | none => none⟩

theorem readerGetBA_eq {t : Ty} {read : ByteArray → Nat → Option (ValBA t)}
    (hstep : ∀ (ba : ByteArray) (ho to E : Nat), (decodeElemBAVal t).run ba ho to E =
      match read ba ho with
      | some v => some ⟨v, ho + 32, to, E⟩
      | none => none)
    (k : Nat) : readerGetBA read k = decodeElemsBAVal t k := by
  apply getBA_ext
  funext ba ho to E
  rw [decodeStaticElems_run read hstep ba k ho to E]
  rfl

theorem readerGetBA_uint_wide (m : Width) (hm : 256 ≤ m.bits) (k : Nat) :
    readerGetBA (readUintBAWide m hm) k = decodeElemsBAVal (.uint m) k := by
  apply readerGetBA_eq (t := .uint m) (read := readUintBAWide m hm) ?_ k
  intro ba ho to E
  rw [elemBAVal_uint_wide_run m hm ba ho to E]
  cases h : readUintBAWide m hm ba ho <;> rfl

theorem readerGetBA_uint_narrow (m : Width) (hn : ¬ 256 ≤ m.bits) (k : Nat) :
    readerGetBA (readUintBANarrow m) k = decodeElemsBAVal (.uint m) k := by
  apply readerGetBA_eq (t := .uint m) (read := readUintBANarrow m) ?_ k
  intro ba ho to E
  rw [elemBAVal_uint_narrow_run m hn ba ho to E]
  cases h : readUintBANarrow m ba ho <;> rfl

theorem readerGetBA_int (m : Width) (k : Nat) :
    readerGetBA (readIntBA m) k = decodeElemsBAVal (.int m) k := by
  apply readerGetBA_eq (t := .int m) (read := readIntBA m) ?_ k
  intro ba ho to E
  rw [elemBAVal_int_run m ba ho to E]
  cases h : readIntBA m ba ho <;> rfl

theorem readerGetBA_bool (k : Nat) :
    readerGetBA readBoolBA k = decodeElemsBAVal .bool k := by
  apply readerGetBA_eq (t := .bool) (read := readBoolBA) ?_ k
  intro ba ho to E
  rw [elemBAVal_bool_run ba ho to E]
  cases h : readBoolBA ba ho <;> rfl

theorem readerGetBA_address (k : Nat) :
    readerGetBA readAddressBA k = decodeElemsBAVal .address k := by
  apply readerGetBA_eq (t := .address) (read := readAddressBA) ?_ k
  intro ba ho to E
  rw [elemBAVal_address_run ba ho to E]
  cases h : readAddressBA ba ho <;> rfl

theorem readerGetBA_bytesN (m : Width) (k : Nat) :
    readerGetBA (readBytesNBA m) k = decodeElemsBAVal (.bytesN m) k := by
  apply readerGetBA_eq (t := .bytesN m) (read := readBytesNBA m) ?_ k
  intro ba ho to E
  rw [elemBAVal_bytesN_run m ba ho to E]
  cases h : readBytesNBA m ba ho <;> rfl

/-! ## the compound clauses

The three clauses of `decodeBAVal` that recurse, with the head sizes taken as
parameters: the emitter passes numerals, and each lemma asks for a proof that
the numeral is the head size the type really has. -/

/-- Read a `T[]`: the length word, then that many elements. -/
def readArray {t : Ty} (hsz : Nat)
    (loop : (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k }))
    (ba : ByteArray) (off : Nat) : Option (ValBA (.array t) × Nat) :=
  match natAtBA ba off with
  | none => none
  | some k => if hb : k < 2 ^ 64 then
      match (loop k).run ba (off + 32) (off + 32 + k * hsz) (k * hsz) with
      | some r => some (⟨r.val.val, by rw [r.val.property]; exact hb⟩, 32 + r.frontier)
      | none => none
    else none

theorem reads_array {t : Ty} {hsz : Nat}
    {loop : (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k })}
    (hh : hsz = t.headSize) (he : ∀ k, loop k = decodeElemsBAVal t k) :
    Reads (.array t) (readArray hsz loop) := by
  subst hh
  intro ba off
  rw [decodeBAValFast.eq_8, readArray]
  simp only [he]
  rfl

/-- Read a `T[k]`: `k` elements, no length word. -/
def readFixedArray {t : Ty} {n : Nat} (hn : 0 < n) (hsz : Nat)
    (loop : (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k }))
    (ba : ByteArray) (off : Nat) : Option (ValBA (.fixedArray t n hn) × Nat) :=
  match (loop n).run ba off (off + n * hsz) (n * hsz) with
  | some r => some (r.val, r.frontier)
  | none => none

theorem reads_fixedArray {t : Ty} {n : Nat} (hn : 0 < n) {hsz : Nat}
    {loop : (k : Nat) → GetBA ({ vs : List (ValBA t) // vs.length = k })}
    (hh : hsz = t.headSize) (he : ∀ k, loop k = decodeElemsBAVal t k) :
    Reads (.fixedArray t n hn) (readFixedArray hn hsz loop) := by
  subst hh
  intro ba off
  rw [decodeBAValFast.eq_9, readFixedArray, he]
  rfl

/-- Read a `(T₁, …, Tₙ)`: run the component chain over the two cursors. -/
def readTuple {head : Ty} {tail : List Ty} (hss : Nat) (k : GetBA (TupleValBA (head :: tail)))
    (ba : ByteArray) (off : Nat) : Option (ValBA (.tuple head tail) × Nat) :=
  match k.run ba off (off + hss) hss with
  | some r => some (r.val, r.frontier)
  | none => none

theorem reads_tuple {head : Ty} {tail : List Ty} {hss : Nat}
    {k : GetBA (TupleValBA (head :: tail))}
    (hh : hss = head.headSize + headSizeSum tail) (hk : k = decodeTupleBAVal (head :: tail)) :
    Reads (.tuple head tail) (readTuple hss k) := by
  subst hh; subst hk
  intro ba off
  rw [decodeBAValFast.eq_10, readTuple]
  grind [decodeTupleBAVal, GetBA.bind_run, GetBA.pure_run]

/-! ## from reader to the user's decoder -/

/-- The strict wrapper: decode at offset 0 and insist the whole buffer was
consumed. -/
def runStrict {t : Ty} (g : ByteArray → Nat → Option (ValBA t × Nat))
    (ba : ByteArray) : Option (ValBA t) :=
  match g ba 0 with
  | some (v, n) => if n = ba.size then some v else none
  | none => none

/-- **The compiler's correctness statement, decoder side**: a compiled reader
run strictly *is* `decodeStrict`. -/
theorem runStrict_eq {t : Ty} {g : ByteArray → Nat → Option (ValBA t × Nat)}
    (hg : Reads t g) (ba : ByteArray) : runStrict g ba = decodeStrict t ba := by
  rw [runStrict, decodeStrict, decodeStrictBAVal, hg ba 0, ← decodeBAValFast_eq]
  rfl

/-- A compiled reader answers what the user-facing prefix decoder answers:
`Reads` is stated against the walker, and the walker *is* `decode`'s definition
(`decodeBAVal` is the specification composition the walker is swapped for). -/
theorem reads_decode {t : Ty} {g : ByteArray → Nat → Option (ValBA t × Nat)}
    (hg : Reads t g) (ba : ByteArray) : g ba 0 = decode t ba := by
  rw [decode, hg ba 0, decodeBAValFast_eq]

/-- The compiled decoder inherits the verified roundtrip: it reads back what
`encode` wrote, as the very same value. -/
theorem runStrict_encode {t : Ty} {g : ByteArray → Nat → Option (ValBA t × Nat)}
    (hg : Reads t g) (v : ValBA t) (hb : (encode t v).size < 2 ^ 256) :
    runStrict g (encode t v) = some v := by
  rw [runStrict_eq hg]
  exact decodeStrict_encode t v hb

/-- …and the uniqueness direction: a buffer a compiled decoder accepts *is*
the encoding of what it read. -/
theorem encode_of_runStrict {t : Ty} {g : ByteArray → Nat → Option (ValBA t × Nat)}
    (hg : Reads t g) (ba : ByteArray) (v : ValBA t)
    (h : runStrict g ba = some v) : encode t v = ba := by
  rw [runStrict_eq hg] at h
  exact encode_of_decodeStrict t ba v h

end EvmAbi.Compile.Decode
