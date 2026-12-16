import Binary.ByteArray
import EvmAbi.Word

/-!
# EvmAbi.Builder

The write and read layer.  `Builder` bridges the `List UInt8` the proofs
are stated over and the contiguous `ByteArray` execution wants; `Get2` is
its dual on the reading side, a prefix reader over two cursors.

`List UInt8` is the right *specification* type — `++` is associative on the
nose, `take`/`drop` have a rich algebra — and the wrong *runtime* type: a cons
cell and a boxed byte per byte, and a nest of `++`s that re-copies a value's
bytes once per level of nesting.

The classic fix (Haskell's `Data.Binary.Builder`) is to make concatenation
free by *not* concatenating.  `Chunks` is a tree whose `append` is a
constructor, with leaves for a literal byte list, a `ByteArray` kept as-is (so
`String.toUTF8` payloads are never unpacked), and a run of zero bytes (so
padding is never materialised); `Builder.run` fills a pre-sized `ByteArray`
from it in one pass.

`Builder` pairs that tree with its **cached** byte count.  The cache is not a
detail: the ABI head/tail layout asks for the size of every tail while writing
the offset words, so a `size` that walked the tree would put the `O(n · depth)`
cost straight back.  `size_eq` keeps the cache honest by construction and,
being a `Prop`, is erased at run time.

`Builder.toList` is the **denotation** — the only thing the proofs see, never
called at run time — and

```
data_toList_run : b.run.data.toList = b.toList
```

is what makes the layer useful: any `List UInt8` statement transports to the
`ByteArray` that `run` produces without reproving anything.  `EvmAbi.Spec`
writes its `put` against this one builder, so `encode = (put t v).toList` and
`encodeByteArray = (put t v).run` are the same encoder materialized two ways
— there is no second encoder to keep in step.

One caveat for proofs: `append` is a *constructor*, so it is associative and
`empty`-neutral only up to `toList`.  Never state a `Builder`-valued equation
that needs those laws; state it of the denotation.

ABI-agnostic apart from the two word primitives (`putWord`, `word32Small`):
otherwise just the Lean 4 core library and `Binary.ByteArray`.
-/
namespace EvmAbi

open Binary

/-- A fresh accumulator sized for `n` bytes, **marked linear**.

Everything below threads an accumulator exactly once — it is born here, filled
by `push`/`copySlice`/`append`, and handed back once — but the compiler cannot
prove that across the walkers, so every write re-tests uniqueness (`rc = 1`)
and a borrowed use somewhere would silently copy instead of writing in place.
`markLinear` makes the array unique once at birth and marks it, so the runtime
takes the in-place path unconditionally afterwards; a non-linear use is a bug
that `LEAN_ABORT_ON_NONLINEAR=1` turns into a panic instead of a silent copy.

Logically it is a no-op (`ByteArray.markLinear_eq`), so no statement moves. -/
@[inline] def emptyLinear (n : Nat) : ByteArray :=
  (ByteArray.emptyWithCapacity n).markLinear

@[simp] theorem data_toList_emptyLinear (n : Nat) :
    (emptyLinear n).data.toList = [] := by
  rw [emptyLinear, ByteArray.markLinear_eq]
  exact toList_emptyWithCapacity n

/-- The shape of a builder: a tree whose leaves are byte runs and whose
`append` nodes cost `O(1)`.  Wrapped by `Builder`, which adds the cached
byte count. -/
inductive Chunks where
  /-- The empty byte string. -/
  | empty : Chunks
  /-- A literal byte list. -/
  | bytes (bs : List UInt8) : Chunks
  /-- A contiguous chunk, kept as-is (used for `String.toUTF8` payloads). -/
  | chunk (ba : ByteArray) : Chunks
  /-- A run of `n` zero bytes (used for padding; never materialised). -/
  | zeros (n : Nat) : Chunks
  /-- One 32-byte EVM word, kept as limbs (used by `putWord`; never
  materialised — `emit` writes it straight into the output buffer). -/
  | word (w : UInt256) : Chunks
  /-- Concatenation — a constructor, so it costs `O(1)`. -/
  | append (a b : Chunks) : Chunks

namespace Chunks

/-! ## denotation

`toList` is the specification: it says which byte string a tree stands for.
Every theorem below is stated through it, and nothing at runtime ever calls
it. -/

/-- The byte string a chunk tree denotes. -/
def toList : Chunks → List UInt8
  | .empty => []
  | .bytes bs => bs
  | .chunk ba => ba.data.toList
  | .zeros n => List.replicate n 0
  | .word w => bytesOfWord w
  | .append a b => a.toList ++ b.toList

/-! ## execution

`emit` appends a tree onto an accumulator with `ByteArray.push`; `Builder.run`
pre-sizes the accumulator from the cached size, so the whole traversal is one
linear pass with no reallocation.

`acc ++ ba` per `.chunk` leaf looks quadratic but is not.  Compiled,
`ByteArray.append` is `fastAppend`, `b.copySlice 0 a a.size b.size false`,
which copies `b` *into* `a`, in place while `a` is uniquely referenced; `emit`
threads `acc` linearly, so it is.  Measured on `uint256[]`, encoding is
linear in the element count over a 16× range.  (Words themselves no longer
go through `.chunk` at all — `putWord` stores a `.word` leaf and `emitWord`
pushes the limbs directly.)

**Invariant**: nothing may hold a second reference to `acc` across an `emit`
call.  Reading `acc.size` back for a check would silently make every chunk
append a full copy again.

That invariant is no longer the reader's to keep: every accumulator is born in
`emptyLinear`, which marks it linear (`ByteArray.markLinear`), and the runtime
then takes the in-place path without re-testing uniqueness.  A second
reference would still be *sound* — the runtime copies — but it is exactly the
10× regression of the direct-append experiment, so the bench and `lake test`
run with `LEAN_ABORT_ON_NONLINEAR=1` in CI, where such a use panics instead of
copying.  Measured: no row of the bench reaches the copy path. -/

/-- Push a literal byte list onto the accumulator. -/
def emitBytes (acc : ByteArray) : List UInt8 → ByteArray
  | [] => acc
  | b :: bs => emitBytes (acc.push b) bs

theorem data_toList_emitBytes (acc : ByteArray) (bs : List UInt8) :
    (emitBytes acc bs).data.toList = acc.data.toList ++ bs := by
  induction bs generalizing acc with
  | nil => grind [emitBytes]
  | cons b bs ih => grind [emitBytes, ByteArray.data_push]

/-- Push `n` zero bytes onto the accumulator. -/
def emitZeros (acc : ByteArray) : Nat → ByteArray
  | 0 => acc
  | n + 1 => emitZeros (acc.push 0) n

theorem data_toList_emitZeros (acc : ByteArray) (n : Nat) :
    (emitZeros acc n).data.toList = acc.data.toList ++ List.replicate n 0 := by
  induction n generalizing acc with
  | zero => grind [emitZeros]
  | succ n ih => grind [emitZeros, ByteArray.data_push]

/-! ### zero runs, copied rather than pushed

`emitZeros` is the specification, and `data_toList_emitZeros` above is what
every proof uses.  It is also the wrong thing to *run*: a dynamic ABI payload
is padded up to a word, so the encoder asks for a run of up to 31 zero bytes
per `bytes`/`string` value, and pushing them one at a time costs ~40 ns where
copying them out of a static buffer costs ~5 ns (`Bench`'s word-codec
section).

`emitZerosFast` copies, and `@[csimp]` swaps it in at code generation, so the
definition above and every theorem stated of it are untouched.  It has to
appear before `emit`, which is the caller the swap has to reach. -/

/-- A static run of 32 zero bytes to copy padding out of.  A closed term, so
it is allocated once. -/
def zeroBuf : ByteArray := (List.replicate 32 (0 : UInt8)).toByteArray

theorem data_toList_zeroBuf : zeroBuf.data.toList = List.replicate 32 0 :=
  List.toList_data_toByteArray

theorem size_data_zeroBuf : zeroBuf.data.size = 32 := by
  rw [← Array.length_toList, data_toList_zeroBuf, List.length_replicate]

/-- Append at most 32 zero bytes with a single `copySlice`.

`acc` is passed as `copySlice`'s `dest`, which is an owned argument, so it is
extended in place while uniquely referenced; `acc.size` is read from a borrow
and does not disturb that.  The accumulator is already marked linear by its
creator (`emptyLinear`), so the runtime does not re-test that either. -/
def pushZeros32 (acc : ByteArray) (n : Nat) : ByteArray :=
  zeroBuf.copySlice 0 acc acc.size n false

theorem data_toList_pushZeros32 (acc : ByteArray) {n : Nat} (h : n ≤ 32) :
    (pushZeros32 acc n).data.toList = acc.data.toList ++ List.replicate n 0 := by
  have hsz : acc.size = acc.data.size := rfl
  have hsplit : List.replicate n (0 : UInt8) ++ List.replicate (32 - n) 0 = List.replicate 32 0 := by
    rw [List.replicate_append_replicate]
    congr 1
    omega
  have htake : List.take n zeroBuf.data.toList = List.replicate n 0 := by
    rw [data_toList_zeroBuf, ← hsplit]
    exact take_append_of_length List.length_replicate
  simp only [pushZeros32, ByteArray.copySlice, hsz, Nat.zero_add, Nat.sub_zero,
    size_data_zeroBuf, Nat.min_eq_left h, Array.toList_append, Array.toList_extract,
    List.extract_eq_take_drop, List.drop_zero, htake]
  -- the head slice is all of `acc`, and the tail slice starts past its end
  rw [List.take_of_length_le (Nat.le_of_eq Array.length_toList),
    show acc.data.size - (acc.data.size + n) = 0 from by omega, List.take_zero,
    List.append_nil]

/-! ### writing a word by position

`pushBELimb` appends eight bytes with eight `push`es.  Each `push` is a
runtime call that re-reads the size, re-checks the capacity and writes the
size back, so a 32-byte word costs 32 of them.  The accumulator is already
sized and marked linear, though, and what a word actually needs is *one* way
to advance the size (`growWord`, a single `copySlice` of a zero word) and then
byte stores that touch no size at all (`setBELimb`).  Measured on the
word-writing rows, that is 1.4×: `push` is ~1.2 ns a byte, `set` ~0.3 ns.

The stores are `ByteArray.set` — no bounds check, but a `Nat` index, which is
a scalar below `2 ^ 63` and needs no `USize` round-trip proof (`USize` needs
`n < USize.size`, which is unprovable for a buffer size). -/

/-- `ByteArray.set` keeps the size. -/
theorem size_set (ba : ByteArray) (i : Nat) (v : UInt8) (h : i < ba.size) :
    (ba.set i v h).size = ba.size := by
  rw [ByteArray.size_eq_toList_length, ByteArray.size_eq_toList_length,
    ByteArray.data_set, Array.toList_set, List.length_set]

/-- One `set`, as a `List.set` on the denotation. -/
theorem data_toList_set (ba : ByteArray) (i : Nat) (v : UInt8) (h : i < ba.size) :
    (ba.set i v h).data.toList = ba.data.toList.set i v := by
  rw [ByteArray.data_set, Array.toList_set]

/-- The list-level writer `setBELimb` denotes: set the given bytes at
consecutive indices starting at `off`. -/
def setAt (l : List UInt8) (off : Nat) : List UInt8 → List UInt8
  | [] => l
  | b :: bs => setAt (l.set off b) (off + 1) bs

/-- Writing consecutive bytes is one splice: keep the first `off` bytes, write
the given ones, leave the rest. -/
theorem setAt_eq : ∀ (bs : List UInt8) (l : List UInt8) (off : Nat),
    off + bs.length ≤ l.length →
    setAt l off bs = l.take off ++ bs ++ l.drop (off + bs.length)
  | [], l, off, _ => by simp [setAt]
  | b :: bs, l, off, h => by
      simp only [List.length_cons] at h
      rw [setAt, setAt_eq bs (l.set off b) (off + 1) (by simp only [List.length_set]; omega),
        List.take_set, List.set_eq_take_append_cons_drop,
        ite_eq_left (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega : off ≤ off + 1),
        List.drop_take, show off + 1 - (off + 1) = 0 from by omega, List.take_zero,
        List.drop_set, ite_eq_left (by omega),
        List.length_cons, show off + (bs.length + 1) = off + 1 + bs.length from by omega]
      simp

/-- The eight bytes of a machine word, most significant first.  The `List`
shape of `setBELimb`; never run. -/
def be8 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
   (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, (x >>> 0).toUInt8]

theorem be8_eq (x : UInt64) : be8 x = encodeBEU 8 x.toNat := by
  have h := pushBELimb_eq x ByteArray.empty
  rw [pushBELimb] at h
  have h0 : (ByteArray.empty).data.toList = ([] : List UInt8) := rfl
  rw [h0, List.nil_append] at h
  simp only [ByteArray.data_push, Array.toList_push] at h
  simpa [be8] using h

/-- Write the eight bytes of `x` big-endian at `off`.  Unrolled, so no byte
list is built; each store is one unchecked `set`. -/
def setBELimb (x : UInt64) (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) : ByteArray :=
  let b1 := ba.set off (x >>> 56).toUInt8 (by omega)
  have h1 : b1.size = ba.size := size_set ba off _ _
  let b2 := b1.set (off + 1) (x >>> 48).toUInt8 (by rw [h1]; omega)
  have h2 : b2.size = ba.size := by rw [size_set b1 (off + 1) _ _, h1]
  let b3 := b2.set (off + 2) (x >>> 40).toUInt8 (by rw [h2]; omega)
  have h3 : b3.size = ba.size := by rw [size_set b2 (off + 2) _ _, h2]
  let b4 := b3.set (off + 3) (x >>> 32).toUInt8 (by rw [h3]; omega)
  have h4 : b4.size = ba.size := by rw [size_set b3 (off + 3) _ _, h3]
  let b5 := b4.set (off + 4) (x >>> 24).toUInt8 (by rw [h4]; omega)
  have h5 : b5.size = ba.size := by rw [size_set b4 (off + 4) _ _, h4]
  let b6 := b5.set (off + 5) (x >>> 16).toUInt8 (by rw [h5]; omega)
  have h6 : b6.size = ba.size := by rw [size_set b5 (off + 5) _ _, h5]
  let b7 := b6.set (off + 6) (x >>> 8).toUInt8 (by rw [h6]; omega)
  have h7 : b7.size = ba.size := by rw [size_set b6 (off + 6) _ _, h6]
  b7.set (off + 7) (x >>> 0).toUInt8 (by rw [h7]; omega)

theorem size_setBELimb (x : UInt64) (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) :
    (setBELimb x ba off h).size = ba.size := by
  unfold setBELimb
  simp only [size_set]

theorem data_toList_setBELimb (x : UInt64) (ba : ByteArray) (off : Nat)
    (h : off + 8 ≤ ba.size) :
    (setBELimb x ba off h).data.toList
      = ba.data.toList.take off ++ encodeBEU 8 x.toNat ++ ba.data.toList.drop (off + 8) := by
  have hlen : off + 8 ≤ ba.data.toList.length := by
    rwa [← ByteArray.size_eq_toList_length]
  have e : (setBELimb x ba off h).data.toList = setAt ba.data.toList off (be8 x) := by
    unfold setBELimb
    simp only [data_toList_set]
    rfl
  rw [e, setAt_eq _ _ _ (by simp only [be8, List.length_cons, List.length_nil]; omega), be8_eq]
  simp

/-- The 32-byte big-endian encoding of `1`: `true`'s word, a constant so a
`bool` costs one `copySlice` instead of a zero run and eight stores. -/
def wordOneBuf : ByteArray := (List.replicate 31 (0 : UInt8) ++ [1]).toByteArray

theorem data_toList_wordOneBuf : wordOneBuf.data.toList = encodeBEU 32 1 := by
  rw [wordOneBuf, List.toList_data_toByteArray]
  decide

/-- Taking the written part of a splice. -/
theorem take_splice (l e : List UInt8) (off : Nat) (h : off + e.length ≤ l.length) :
    (l.take off ++ e ++ l.drop (off + e.length)).take (off + e.length) = l.take off ++ e := by
  have hl : (l.take off ++ e).length = off + e.length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  rw [← hl, List.take_left]

/-- Dropping past the written part of a splice. -/
theorem drop_splice (l e : List UInt8) (off k : Nat) (h : off + e.length ≤ l.length) :
    (l.take off ++ e ++ l.drop (off + e.length)).drop (off + e.length + k)
      = l.drop (off + e.length + k) := by
  have hl : (l.take off ++ e).length = off + e.length := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  rw [← hl, List.drop_length_add_append, List.drop_drop]

/-- A write at `off + e₁.length` extends a splice at `off`: two adjacent
writes compose into one. -/
theorem splice_next (l e₁ e₂ : List UInt8) (off : Nat)
    (h : off + e₁.length + e₂.length ≤ l.length) :
    (l.take off ++ e₁ ++ l.drop (off + e₁.length)).take (off + e₁.length) ++ e₂
        ++ (l.take off ++ e₁ ++ l.drop (off + e₁.length)).drop (off + e₁.length + e₂.length)
      = l.take off ++ (e₁ ++ e₂) ++ l.drop (off + e₁.length + e₂.length) := by
  rw [take_splice l e₁ off (by omega), drop_splice l e₁ off e₂.length (by omega)]
  simp [List.append_assoc]

/-- Append 32 zero bytes: the size advance a limb write needs, in one
`copySlice` (the same call `pushZeros32` makes with `n = 32`). -/
def growWord (acc : ByteArray) : ByteArray := pushZeros32 acc 32

theorem data_toList_growWord (acc : ByteArray) :
    (growWord acc).data.toList = acc.data.toList ++ List.replicate 32 0 :=
  data_toList_pushZeros32 acc (Nat.le_refl 32)

theorem size_growWord (acc : ByteArray) : (growWord acc).size = acc.size + 32 := by
  rw [ByteArray.size_eq_toList_length, data_toList_growWord, List.length_append,
    List.length_replicate, ← ByteArray.size_eq_toList_length]

/-- Write a list of limbs at consecutive eight-byte offsets.  The `List` shape
of `emitQuad`; never run. -/
def setBELimbs (xs : List UInt64) (ba : ByteArray) (off : Nat)
    (h : off + 8 * xs.length ≤ ba.size) : ByteArray :=
  match xs with
  | [] => ba
  | x :: xs =>
      have hx : off + 8 ≤ ba.size := by
        simp only [List.length_cons, Nat.mul_succ] at h; omega
      setBELimbs xs (setBELimb x ba off hx) (off + 8)
        (by rw [size_setBELimb]; simp only [List.length_cons, Nat.mul_succ] at h; omega)

/-- The limbs are all eight bytes long, so `n` of them are `8 * n`. -/
theorem length_flatten_map_encodeBEU (xs : List UInt64) :
    ((xs.map fun x => encodeBEU 8 x.toNat).flatten).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        length_encodeBEU]
      omega

theorem data_toList_setBELimbs (xs : List UInt64) (ba : ByteArray) (off : Nat)
    (h : off + 8 * xs.length ≤ ba.size) :
    (setBELimbs xs ba off h).data.toList
      = ba.data.toList.take off ++ (xs.map fun x => encodeBEU 8 x.toNat).flatten
        ++ ba.data.toList.drop (off + 8 * xs.length) := by
  induction xs generalizing ba off with
  | nil => simp [setBELimbs]
  | cons x xs ih =>
      have hx : off + 8 ≤ ba.size := by
        simp only [List.length_cons, Nat.mul_succ] at h; omega
      have h1 : (setBELimb x ba off hx).size = ba.size := size_setBELimb x ba off hx
      have hx' : off + 8 + 8 * xs.length ≤ (setBELimb x ba off hx).size := by
        rw [h1]; simp only [List.length_cons, Nat.mul_succ] at h; omega
      have hrec : setBELimbs (x :: xs) ba off h
          = setBELimbs xs (setBELimb x ba off hx) (off + 8) hx' := rfl
      rw [hrec, ih (setBELimb x ba off hx) (off + 8) hx', data_toList_setBELimb]
      have hblen : ba.data.toList.length = ba.size := (ByteArray.size_eq_toList_length ba).symm
      have hflen := length_flatten_map_encodeBEU xs
      have hidx : off + 8 * (xs.length + 1) = off + 8 + 8 * xs.length := by omega
      have hl : off + 8 + 8 * xs.length ≤ ba.data.toList.length := by
        rw [hblen]; simp only [List.length_cons, Nat.mul_succ] at h; omega
      have hsp := splice_next (l := ba.data.toList) (e₁ := encodeBEU 8 x.toNat)
        (e₂ := (xs.map fun y => encodeBEU 8 y.toNat).flatten) off
        (by rw [hflen]; exact hl)
      simp only [length_encodeBEU] at hsp
      simp only [List.length_cons]
      rw [hidx, ← hflen, hsp]
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]

/-- Append a full 32-byte word from its four limbs, most significant first:
one growing `copySlice` and 32 `set`s. -/
def emitQuad (acc : ByteArray) (a b c d : UInt64) : ByteArray :=
  let g := growWord acc
  have hg : g.size = acc.size + 32 := size_growWord acc
  let o := g.size - 32
  let g1 := setBELimb a g o (by omega)
  have h1 : g1.size = g.size := size_setBELimb a g o _
  let g2 := setBELimb b g1 (o + 8) (by omega)
  have h2 : g2.size = g.size := by rw [size_setBELimb]; exact h1
  let g3 := setBELimb c g2 (o + 16) (by omega)
  have h3 : g3.size = g.size := by rw [size_setBELimb]; exact h2
  setBELimb d g3 (o + 24) (by omega)

theorem data_toList_emitQuad (acc : ByteArray) (a b c d : UInt64) :
    (emitQuad acc a b c d).data.toList
      = acc.data.toList ++ encodeBEU 8 a.toNat ++ encodeBEU 8 b.toNat
        ++ encodeBEU 8 c.toNat ++ encodeBEU 8 d.toNat := by
  have hg : (growWord acc).size = acc.size + 32 := size_growWord acc
  have hlen : acc.data.toList.length = acc.size :=
    (ByteArray.size_eq_toList_length acc).symm
  have hr : emitQuad acc a b c d
      = setBELimbs [a, b, c, d] (growWord acc) ((growWord acc).size - 32)
          (by simp only [List.length_cons, List.length_nil, Nat.mul_succ, Nat.mul_zero]; omega) := rfl
  rw [hr, data_toList_setBELimbs, data_toList_growWord, hg]
  simp only [List.length_cons, List.length_nil, Nat.mul_succ, Nat.mul_zero]
  rw [show acc.size + 32 - 32 = acc.size from by omega, ← hlen, List.take_append_length,
    List.drop_length_add_append 32]
  simp only [List.drop_replicate, Nat.sub_self, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  simp

/-- Shifting twice is shifting by the sum. -/
theorem shiftRight_shiftRight (n a b : Nat) : (n >>> a) >>> b = n >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, ← Nat.div_div_eq_div_mul, Nat.pow_add]

/-- The width-32 encoding splits into its four eight-byte windows, most
significant first — the `Nat` counterpart of binary's `encodeBEU_byteSize_limbs`,
which is about a `UInt256`'s limbs. -/
theorem encodeBEU_32_split (n : Nat) :
    encodeBEU 32 n
      = encodeBEU 8 (UInt64.ofNat (n >>> 192)).toNat
        ++ encodeBEU 8 (UInt64.ofNat (n >>> 128)).toNat
        ++ encodeBEU 8 (UInt64.ofNat (n >>> 64)).toNat
        ++ encodeBEU 8 (UInt64.ofNat n).toNat := by
  rw [encodeBEU_chunk (by omega : 8 ≤ 32) n,
    encodeBEU_chunk (by omega : 8 ≤ 24) (n >>> 64),
    encodeBEU_chunk (by omega : 8 ≤ 16) ((n >>> 64) >>> 64),
    shiftRight_shiftRight n 64 64, shiftRight_shiftRight n 128 64,
    ← encodeBEU_window (by omega : 8 ≤ 8) (n >>> 192)]

/-- Append a 32-byte word from a `Nat` that does not fit one machine word: its
four eight-byte windows, top limb first, through `emitQuad`. -/
def emitLargeWord (acc : ByteArray) (n : Nat) : ByteArray :=
  emitQuad acc (UInt64.ofNat (n >>> 192)) (UInt64.ofNat (n >>> 128))
    (UInt64.ofNat (n >>> 64)) (UInt64.ofNat n)

theorem data_toList_emitLargeWord (acc : ByteArray) (n : Nat) :
    (emitLargeWord acc n).data.toList = acc.data.toList ++ encodeBEU 32 n := by
  rw [emitLargeWord, data_toList_emitQuad, encodeBEU_32_split]
  simp [List.append_assoc]

/-- Append a word whose value fits in eight bytes: 24 zeros and the `UInt64`,
written as one growing `copySlice` and eight `set`s.

The offset is read off the *grown* buffer, not from `acc`: `acc.size` after
`growWord acc` has consumed `acc` would keep a second reference to it alive,
and the linear check catches exactly that (the `copySlice` would copy). -/
def emitSmallWord (acc : ByteArray) (x : UInt64) : ByteArray :=
  let g := growWord acc
  setBELimb x g (g.size - 8) (by
    have hg : g.size = acc.size + 32 := size_growWord acc
    omega)

theorem data_toList_emitSmallWord (acc : ByteArray) (x : UInt64) :
    (emitSmallWord acc x).data.toList
      = acc.data.toList ++ List.replicate 24 0 ++ encodeBEU 8 x.toNat := by
  have hg : (growWord acc).size = acc.size + 32 := size_growWord acc
  have hlen : acc.data.toList.length = acc.size :=
    (ByteArray.size_eq_toList_length acc).symm
  rw [emitSmallWord, data_toList_setBELimb, data_toList_growWord]
  rw [show (growWord acc).size - 8 = acc.size + 24 by omega,
    show acc.size + 24 + 8 = acc.size + 32 by omega]
  rw [← hlen, List.take_length_add_append 24, List.drop_length_add_append 32]
  simp

/-- A `UInt256`'s width-32 encoding is its four limbs' eight-byte encodings. -/
theorem encodeBEU_32_limbs (w : UInt256) :
    encodeBEU 32 w.toNat
      = encodeBEU 8 w.l0.toNat ++ encodeBEU 8 w.l1.toNat
        ++ encodeBEU 8 w.l2.toNat ++ encodeBEU 8 w.l3.toNat := by
  rw [encodeBEU_32_split,
    show (UInt64.ofNat (w.toNat >>> 192)).toNat = w.l0.toNat from by
      rw [UInt64.toNat_ofNat']; exact UInt256.toNat_window_l0 w,
    show (UInt64.ofNat (w.toNat >>> 128)).toNat = w.l1.toNat from by
      rw [UInt64.toNat_ofNat']; exact UInt256.toNat_window_l1 w,
    show (UInt64.ofNat (w.toNat >>> 64)).toNat = w.l2.toNat from by
      rw [UInt64.toNat_ofNat']; exact UInt256.toNat_window_l2 w,
    show (UInt64.ofNat w.toNat).toNat = w.l3.toNat from by
      rw [UInt64.toNat_ofNat']; exact UInt256.toNat_window_l3 w]

/-- Push one 32-byte word onto the accumulator, most significant limb first.
A word whose top three limbs are zero — most `uint` values in practice — is
`emitSmallWord`: 24 zeros in the grow and eight stores, rather than 32. -/
def emitWord (acc : ByteArray) (w : UInt256) : ByteArray :=
  if w.l0 == 0 && w.l1 == 0 && w.l2 == 0 then emitSmallWord acc w.l3
  else UInt256.pushBE w acc

theorem data_toList_emitWord (acc : ByteArray) (w : UInt256) :
    (emitWord acc w).data.toList = acc.data.toList ++ bytesOfWord w := by
  have hb : bytesOfWord w = encodeBEU 32 w.toNat := rfl
  rw [emitWord]
  split
  · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hz : encodeBEU 8 0 = List.replicate 8 0 := by decide
      rw [data_toList_emitSmallWord, hb, encodeBEU_32_limbs, h0, h1, h2]
      simp only [UInt64.toNat_zero, hz, List.replicate_append_replicate, List.append_assoc]
  · next _ => rw [UInt256.pushBE_eq, hb]

/-- A constant 32 bytes of `0xFF`: the top three limbs of a small negative
word, so the grow fills them in. -/
def ffBuf : ByteArray := (List.replicate 32 (255 : UInt8)).toByteArray

theorem data_toList_ffBuf : ffBuf.data.toList = List.replicate 32 (UInt8.ofNat 255) :=
  List.toList_data_toByteArray

/-- Advance the size by a word of `0xFF` instead of zeros. -/
def growWordFF (acc : ByteArray) : ByteArray :=
  ffBuf.copySlice 0 acc acc.size 32 false

theorem size_data_ffBuf : ffBuf.data.size = 32 := by
  rw [← Array.length_toList, data_toList_ffBuf, List.length_replicate]

theorem data_toList_growWordFF (acc : ByteArray) :
    (growWordFF acc).data.toList = acc.data.toList ++ List.replicate 32 (UInt8.ofNat 255) := by
  have hsz : acc.size = acc.data.size := rfl
  have htake : List.take 32 ffBuf.data.toList = List.replicate 32 (UInt8.ofNat 255) :=
    List.take_of_length_le (by rw [data_toList_ffBuf]; exact Nat.le_refl 32)
  simp only [growWordFF, ByteArray.copySlice, hsz, Nat.zero_add, Nat.sub_zero, htake,
    size_data_ffBuf, Nat.min_eq_left (Nat.le_refl 32),
    Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
  rw [List.take_of_length_le (Nat.le_of_eq Array.length_toList),
    show acc.data.size - (acc.data.size + 32) = 0 from by omega, List.take_zero,
    List.append_nil]

theorem size_growWordFF (acc : ByteArray) : (growWordFF acc).size = acc.size + 32 := by
  rw [ByteArray.size_eq_toList_length, data_toList_growWordFF, List.length_append,
    List.length_replicate, ← ByteArray.size_eq_toList_length]

/-- A small negative word: 24 bytes of `0xFF` and the low limb `2^64 - m`,
negated in `UInt64` — computing `2 ^ 64 - m` as a `Nat` is a bignum
subtraction on a two-limb constant (measured ~280 ns, 5× the whole word). -/
def emitNegSmallWord (acc : ByteArray) (m : Nat) : ByteArray :=
  let g := growWordFF acc
  setBELimb (0 - UInt64.ofNat m) g (g.size - 8) (by
    have hg : g.size = acc.size + 32 := size_growWordFF acc
    omega)

theorem toNat_zero_sub_ofNat {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ 64) :
    (0 - UInt64.ofNat m).toNat = 2 ^ 64 - m := by
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_zero, Nat.add_zero]
  rcases Nat.lt_or_ge m (2 ^ 64) with h | h
  · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hm : m = 2 ^ 64 := by omega
    subst hm
    simp

theorem data_toList_emitNegSmallWord (acc : ByteArray) {m : Nat} (h1 : 1 ≤ m)
    (h2 : m ≤ 2 ^ 64) :
    (emitNegSmallWord acc m).data.toList
      = acc.data.toList ++ List.replicate 24 (UInt8.ofNat 255) ++ encodeBEU 8 (2 ^ 64 - m) := by
  have hg : (growWordFF acc).size = acc.size + 32 := size_growWordFF acc
  have hlen : acc.data.toList.length = acc.size :=
    (ByteArray.size_eq_toList_length acc).symm
  rw [emitNegSmallWord, Chunks.data_toList_setBELimb, data_toList_growWordFF,
    show (growWordFF acc).size - 8 = acc.size + 24 by omega,
    show acc.size + 24 + 8 = acc.size + 32 by omega, toNat_zero_sub_ofNat h1 h2,
    ← hlen, List.take_length_add_append 24, List.drop_length_add_append 32]
  simp

/-- Zero runs by copy: a full buffer at a time, then the remainder. -/
def emitZerosFast (acc : ByteArray) (n : Nat) : ByteArray :=
  if n ≤ 32 then pushZeros32 acc n
  else emitZerosFast (pushZeros32 acc 32) (n - 32)
termination_by n

theorem data_toList_emitZerosFast (acc : ByteArray) (n : Nat) :
    (emitZerosFast acc n).data.toList = acc.data.toList ++ List.replicate n 0 := by
  induction acc, n using emitZerosFast.induct with
  | case1 acc n h => rw [emitZerosFast, ite_eq_left h, data_toList_pushZeros32 acc h]
  | case2 acc n h ih =>
      grind [emitZerosFast, data_toList_pushZeros32, List.append_assoc,
        List.replicate_append_replicate]

/-- The swap.  A `Prop`-level equation between the two implementations, so
the compiled encoder copies its padding while the proofs keep pushing it. -/
@[csimp] theorem emitZeros_eq_fast : @emitZeros = @emitZerosFast := by
  funext acc n
  grind [data_toList_emitZeros, data_toList_emitZerosFast, ByteArray.data_inj,
    Array.toList_inj]

/-- Append a chunk tree onto an accumulator. -/
def emit (acc : ByteArray) : Chunks → ByteArray
  | .empty => acc
  | .bytes bs => emitBytes acc bs
  | .chunk ba => acc ++ ba
  | .zeros n => emitZeros acc n
  | .word w => emitWord acc w
  | .append a b => emit (emit acc a) b

theorem data_toList_emit (acc : ByteArray) (c : Chunks) :
    (emit acc c).data.toList = acc.data.toList ++ c.toList := by
  induction c generalizing acc with
  | empty => simp [emit, toList]
  | bytes bs => simp [emit, toList, data_toList_emitBytes]
  | chunk ba => simp [emit, toList]
  | zeros n => simp [emit, toList, data_toList_emitZeros]
  | word w => simp [emit, toList, data_toList_emitWord]
  | append a b iha ihb => simp [emit, toList, iha, ihb, List.append_assoc]

end Chunks

/-! ## a word written by copy

`pushZeros32` is what makes `word32Small` cheap: a word whose value fits in
eight bytes has 24 leading zero bytes, and copying them out of `zeroBuf`
beats computing them.  The two `encodeBEU` facts below are what make it
sound; they are really `Binary` lemmas, and live here because this is their
only use. -/

/-- Zero encodes as zeros, at any width. -/
theorem encodeBEU_zero (m : Nat) : encodeBEU m 0 = List.replicate m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.add_comm, encodeBEU_add 1 m 0, Nat.zero_div, ih,
        show encodeBEU 1 0 = List.replicate 1 0 from rfl,
        List.replicate_append_replicate, Nat.add_comm]

/-- **The leading zeros are free**: a value that fits in `k` bytes has the
other `m` bytes of its `k + m`-wide encoding zero, so they need not be
computed — only copied. -/
theorem encodeBEU_pad {k n : Nat} (h : n < 256 ^ k) (m : Nat) :
    encodeBEU (k + m) n = List.replicate m 0 ++ encodeBEU k n := by
  rw [encodeBEU_add k m n, Nat.div_eq_of_lt h, encodeBEU_zero]

/-- `k` bytes of `0xFF`: the width-`k` encoding of `256 ^ k - 1`. -/
theorem encodeBEU_all_ones : ∀ k : Nat,
    encodeBEU k (256 ^ k - 1) = List.replicate k (UInt8.ofNat 255)
  | 0 => rfl
  | k + 1 => by
      rw [encodeBEU_succ]
      have hsplit : 256 ^ (k + 1) - 1 = 256 * (256 ^ k - 1) + 255 := by
        have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow _ _ (by decide)
        rw [Nat.pow_succ]
        omega
      rw [hsplit, Nat.mul_add_div (by decide : 0 < 256), Nat.mul_add_mod,
        Nat.div_eq_of_lt (by decide : 255 < 256), Nat.add_zero, encodeBEU_all_ones k,
        List.replicate_succ']

/-- The width-32 encoding of `2^256 - m` for a small `m`: borrowing through
the top three limbs leaves 24 bytes of `0xFF` and the low limb `2^64 - m`. -/
theorem encodeBEU_sub_small {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ 64) :
    encodeBEU 32 (2 ^ 256 - m)
      = List.replicate 24 (UInt8.ofNat 255) ++ encodeBEU 8 (2 ^ 64 - m) := by
  have h256 : (256 : Nat) ^ 8 = 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  have hsplit : 2 ^ 256 - m = 2 ^ 64 * (2 ^ 192 - 1) + (2 ^ 64 - m) := by
    have hpow : (2 : Nat) ^ 256 = 2 ^ 64 * 2 ^ 192 := by rw [← Nat.pow_add]
    have hsub : 2 ^ 64 * (2 ^ 192 - 1) = 2 ^ 64 * 2 ^ 192 - 2 ^ 64 := by
      rw [Nat.mul_sub, Nat.mul_one]
    have hpos : 1 ≤ 2 ^ 192 := Nat.one_le_pow _ _ (by decide)
    omega
  have hdiv : (2 ^ 256 - m) / (256 : Nat) ^ 8 = 2 ^ 192 - 1 := by
    rw [h256, hsplit, Nat.mul_add_div (by decide : 0 < 2 ^ 64),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hlow : (2 ^ 256 - m) % (256 : Nat) ^ 8 = 2 ^ 64 - m := by
    rw [h256, hsplit, Nat.mul_comm (2 ^ 64) (2 ^ 192 - 1),
      Nat.mul_add_mod_of_lt (by omega)]
  rw [show (32 : Nat) = 8 + 24 from rfl, encodeBEU_add 8 24, hdiv, encodeBEU_all_ones 24,
    show (256 : Nat) ^ 8 = 2 ^ 64 from h256,
    ← encodeBEU_mod_of_dvd (len := 8) (m := 2 ^ 64) (n := 2 ^ 256 - m) (Nat.dvd_refl _), hlow]

/-- A 32-byte big-endian word whose value fits in eight bytes: the 24 leading
zeros copied in one `copySlice`, then the single `UInt64` chunk that can be
non-zero.  `encodeBEBytes 32` instead pushes all 32 bytes one at a time,
three quarters of them known to be zero. -/
def word32Small (n : Nat) : ByteArray :=
  Chunks.emitSmallWord (emptyLinear 32) (UInt64.ofNat n)

theorem data_toList_word32Small {n : Nat} (h : n < 2 ^ 64) :
    (word32Small n).data.toList = encodeBEU 32 n := by
  have h8 : n < 256 ^ 8 := by omega
  rw [word32Small, Chunks.data_toList_emitSmallWord, data_toList_emptyLinear 32,
    List.nil_append, show (32 : Nat) = 8 + 24 from rfl, encodeBEU_pad h8 24,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- A byte-string builder: a chunk tree together with its byte count.

The count is cached rather than computed because the ABI head/tail layout
asks for the size of every tail while writing the offset words; recomputing
it by walking the tree would reintroduce the very `O(n · depth)` cost the
builder exists to remove.  `size_eq` is a `Prop`, so it is erased at
runtime — a `Builder` is a chunk tree and a `Nat`. -/
structure Builder where
  /-- The chunk tree. -/
  chunks : Chunks
  /-- Cached byte count. -/
  size : Nat
  /-- The cache is honest — maintained by every constructor below. -/
  size_eq : size = chunks.toList.length

namespace Builder

/-! ## constructors

Each is `O(1)` except `bytes`, which measures the list it is handed once. -/

/-- The empty builder. -/
def empty : Builder := ⟨.empty, 0, rfl⟩

/-- A literal byte list. -/
def ofList (bs : List UInt8) : Builder := ⟨.bytes bs, bs.length, rfl⟩

/-- A literal byte list whose length is already known.  `ofList` measures
the list; this variant takes the measurement, so a caller that needs the
length anyway — a `bytes` value's length word, say — walks the list once
instead of twice.  The size cache is only honest because `h` is there. -/
def ofListLen (bs : List UInt8) (len : Nat) (h : len = bs.length) : Builder :=
  ⟨.bytes bs, len, h⟩

/-- A contiguous chunk, kept as-is. -/
def chunk (ba : ByteArray) : Builder := ⟨.chunk ba, ba.size, ByteArray.size_eq_toList_length ba⟩

/-- A run of `n` zero bytes; nothing is materialised. -/
def zeros (n : Nat) : Builder := ⟨.zeros n, n, by simp [Chunks.toList]⟩

/-- Concatenation: `O(1)`, and the size cache adds up. -/
def append (a b : Builder) : Builder :=
  ⟨.append a.chunks b.chunks, a.size + b.size, by
    simp [Chunks.toList, a.size_eq, b.size_eq]⟩

instance : Append Builder := ⟨Builder.append⟩
instance : EmptyCollection Builder := ⟨Builder.empty⟩

/-- Append a run of `n` zero bytes, adding nothing when `n = 0`.  The empty
run is not a corner case — a `bytesN 32`, and any `bytes` or `string` already
a multiple of 32 long, pads by nothing — and `b ++ zeros 0` still allocates
two nodes for `emit` to walk and write nothing: 46 ns per value against 29
skipped.  Every padding run in the encoders goes through this. -/
def appendZeros (b : Builder) (n : Nat) : Builder :=
  if n = 0 then b else b ++ zeros n

/-! ## denotation -/

/-- The byte string a builder denotes. -/
def toList (b : Builder) : List UInt8 := b.chunks.toList

@[simp] theorem toList_empty : (∅ : Builder).toList = [] := rfl
@[simp] theorem toList_ofList (bs : List UInt8) : (Builder.ofList bs).toList = bs := rfl
@[simp] theorem toList_ofListLen (bs : List UInt8) (len : Nat) (h : len = bs.length) :
    (Builder.ofListLen bs len h).toList = bs := rfl
@[simp] theorem toList_chunk (ba : ByteArray) : (Builder.chunk ba).toList = ba.data.toList := rfl
@[simp] theorem toList_zeros (n : Nat) : (Builder.zeros n).toList = List.replicate n 0 := rfl
@[simp] theorem toList_append (a b : Builder) : (a ++ b).toList = a.toList ++ b.toList := rfl

@[simp] theorem toList_appendZeros (b : Builder) (n : Nat) :
    (appendZeros b n).toList = b.toList ++ List.replicate n 0 := by
  by_cases h : n = 0 <;> simp [appendZeros, h]

/-- The cached size agrees with the denotation — this is why `run` can size
its buffer in advance, and why the offset words the ABI layout computes from
`size` are the offsets the specification demands. -/
@[simp] theorem size_eq_length_toList (b : Builder) : b.size = b.toList.length := b.size_eq

/-! ## word primitive -/

/-- Write one 32-byte EVM word, big-endian.  A `word` leaf, not a `chunk`:
the value rides in the tree as its four limbs, and `Chunks.emitWord` pushes
them straight into the output buffer — so no per-word 32-byte `ByteArray` is
allocated and then re-copied, and ABI encodings are mostly words. -/
def putWord (w : UInt256) : Builder := ⟨.word w, 32, (length_bytesOfWord w).symm⟩

@[simp] theorem toList_putWord (w : UInt256) : (putWord w).toList = bytesOfWord w := rfl

/-! ## execution -/

/-- Run a builder into a contiguous `ByteArray`, sized exactly in advance. -/
def run (b : Builder) : ByteArray := Chunks.emit (emptyLinear b.size) b.chunks

/-- **The bridge**: running a builder produces exactly the bytes it denotes.
Every `List UInt8` statement about `b.toList` transports to `b.run`. -/
@[simp] theorem data_toList_run (b : Builder) : b.run.data.toList = b.toList := by
  have h : (emptyLinear b.size).data.toList = [] := data_toList_emptyLinear b.size
  rw [run, Chunks.data_toList_emit, h, List.nil_append, toList]

@[simp] theorem size_run (b : Builder) : b.run.size = b.size := by
  rw [ByteArray.size_eq_toList_length, data_toList_run, size_eq_length_toList]

/-- The other direction: `run` is `List.toByteArray` of the denotation, so a
builder and the list it denotes are interchangeable at the I/O boundary. -/
theorem run_eq_toByteArray (b : Builder) : b.run = b.toList.toByteArray := by
  grind [ByteArray.data_inj, Array.toList_inj, data_toList_run, List.toList_data_toByteArray]

end Builder

/-! ## Get2: the dual-cursor reader -/

/-- The result of a dual-cursor run: the decoded value, the advanced head and
tail cursors, and the new expected tail frontier.  `C` is how a cursor is
represented — `Get2` carries `List UInt8` suffixes, `GetBA` offsets into a
shared `ByteArray` — so both readers share these four fields. -/
@[ext]
structure Cursor.Result (C : Type) (α : Type) where
  /-- The decoded value. -/
  val : α
  /-- Remaining head cursor. -/
  head : C
  /-- Remaining tail cursor. -/
  tails : C
  /-- New expected tail frontier. -/
  frontier : Nat

/-- The `Get2` result: cursors are `List UInt8` suffixes. -/
abbrev Get2.Result (α : Type) := Cursor.Result (List UInt8) α

/-- A dual-cursor prefix reader: consumes from a *head cursor* (the head
section of a canonical layout) and a *tail cursor* (the tails), threading
the expected tail frontier `E`.  Each component step advances one or both
cursors monotonically — no re-dropping from the front of the buffer — so
canonical layouts decode in a single pass.  The frontier is the absolute
position the next dynamic tail must occupy; a dynamic component's offset
word must equal it exactly. -/
structure Get2 (α : Type) where
  run : List UInt8 → List UInt8 → Nat → Option (Get2.Result α)

namespace Get2

instance : Monad Get2 where
  pure a := ⟨fun head tails E => some ⟨a, head, tails, E⟩⟩
  bind x f := ⟨fun head tails E =>
    match x.run head tails E with
    | none => none
    | some r => (f r.val).run r.head r.tails r.frontier⟩

/-- Failure, cursors untouched. -/
def fail : Get2 α := ⟨fun _ _ _ => none⟩

@[simp] theorem pure_run (a : α) (head tails : List UInt8) (E : Nat) :
    (pure a : Get2 α).run head tails E = some ⟨a, head, tails, E⟩ := rfl

@[simp] theorem bind_run (x : Get2 α) (f : α → Get2 β) (head tails : List UInt8) (E : Nat) :
    (x >>= f).run head tails E = (match x.run head tails E with
      | none => none
      | some r => (f r.val).run r.head r.tails r.frontier) := rfl

@[simp] theorem fail_run (head tails : List UInt8) (E : Nat) :
    (fail : Get2 α).run head tails E = none := rfl

end Get2

/-! ## GetBA: the dual-cursor reader over one `ByteArray` -/

namespace GetBA

/-- The `GetBA` result: cursors are offsets into the shared buffer. -/
abbrev Result (α : Type) := Cursor.Result Nat α

/-- The offsets read as the sub-lists they stand for — the translation the
agreement lemmas are stated over. -/
def Result.toList (ba : ByteArray) (r : Result α) : Get2.Result α :=
  ⟨r.val, ba.data.toList.drop r.head, ba.data.toList.drop r.tails, r.frontier⟩

end GetBA

/-- A dual-cursor prefix reader over one `ByteArray`: the `Get2` analogue
with the two cursors as offsets into a shared buffer. -/
structure GetBA (α : Type) where
  run : ByteArray → Nat → Nat → Nat → Option (GetBA.Result α)

namespace GetBA

instance : Monad GetBA where
  pure a := ⟨fun _ ho to E => some ⟨a, ho, to, E⟩⟩
  bind x f := ⟨fun ba ho to E =>
    match x.run ba ho to E with
    | none => none
    | some r => (f r.val).run ba r.head r.tails r.frontier⟩

@[simp] theorem pure_run (a : α) (ba : ByteArray) (ho to E : Nat) :
    (pure a : GetBA α).run ba ho to E = some ⟨a, ho, to, E⟩ := rfl

@[simp] theorem bind_run (x : GetBA α) (f : α → GetBA β) (ba : ByteArray) (ho to E : Nat) :
    (x >>= f).run ba ho to E = (match x.run ba ho to E with
      | none => none
      | some r => (f r.val).run ba r.head r.tails r.frontier) := rfl

end GetBA

end EvmAbi
