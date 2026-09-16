-- The root module carries the library's import closure; the meta modules
-- are deliberately not re-exported there.
import EvmAbi
import EvmAbi.HumanReadable.Meta
import EvmAbi.Compile.Meta

/-!
# Tests

Computation-checked instances for the `EvmAbi.*` infrastructure modules:
`#eval` sanity checks plus `decide` / `native_decide` regression tests.
-/

namespace EvmAbi

open Binary
open Ty
open EvmAbi.Codec
open EvmAbi.Codec.ByteArray

/-! ## pad32 -/

#eval (pad32 [1, 2, 3]).length                    -- 32
#eval (pad32 ((List.range 40).map UInt8.ofNat)).length  -- 64
#eval (pad32 ([] : List UInt8)).length            -- 0

example : (pad32 [1, 2, 3]).take 3 = [1, 2, 3] := by decide
example : (pad32 ([] : List UInt8)).length = 0 := by decide
example : 32 ∣ (pad32 [7]).length := by decide
example : pad32 (UInt256.toBEBytes 9) = UInt256.toBEBytes 9 := by native_decide

/-! ## wordAt / natAt -/

-- Two words written consecutively; reading index 1 gives the second word.
#eval wordAt (UInt256.toBEBytes 7 ++ UInt256.toBEBytes 8) 1    -- some 8
#eval natAt (UInt256.toBEBytes 7 ++ UInt256.toBEBytes 8) 0     -- some 7
#eval wordAt (UInt256.toBEBytes 7) 1                           -- none (out of range)

example : wordAt (UInt256.toBEBytes 42) 0 = some (42 : UInt256) := by native_decide
example : natAt (UInt256.toBEBytes 42) 0 = some 42 := by native_decide
example : wordAt (UInt256.toBEBytes 1 ++ UInt256.toBEBytes 2 ++ UInt256.toBEBytes 3) 2
    = some (3 : UInt256) := by native_decide

-- The same instance proved via the library theorem (no computation)
example : natAt (UInt256.toBEBytes 7 ++ UInt256.toBEBytes 8) 0 = some 7 := by
  have e := natAt_append ([] : List UInt8) (UInt256.toBEBytes 8) (7 : UInt256) 0 (by simp)
  have h7 : (7 : UInt256).toNat = 7 := by native_decide
  simpa [bytesOfWord, h7] using e

/-! ## Aligned -/

example : Aligned (pad32 [1, 2, 3]).length := dvd_length_pad32 _
example : Aligned ((UInt256.toBEBytes 1) ++ (UInt256.toBEBytes 2)).length :=
  aligned_length_append ⟨1, by native_decide⟩ ⟨1, by native_decide⟩

/-! ## Static primitives (node 4) -/

-- uintM: a word with the value in the last byte(s)
#eval encodeUint 42
example : decodeUint (encodeUint 42) = some 42 := by native_decide
-- the same instance via the library theorem (no computation)
example : decodeUint (encodeUint 42) = some 42 := decodeUint_encodeUint (by native_decide)

-- intM: -1 is the all-ones word (two's complement)
example : encodeInt (-1) = List.replicate 32 255 := by native_decide
example : decodeInt (List.replicate 32 255) = some (-1 : Int) := by native_decide
example : decodeInt (encodeInt (-5)) = some (-5 : Int) := by native_decide
example : decodeInt (encodeInt 100) = some (100 : Int) := by native_decide
example : decodeInt (encodeInt (-5)) = some (-5 : Int) :=
  decodeInt_encodeInt (M := 8) (by decide) (by decide) (by native_decide) (by native_decide)

-- bool: strict decoding
example : decodeBool (encodeBool true) = some true := by native_decide
example : decodeBool (encodeBool false) = some false := by native_decide
example : decodeBool (encodeUint 2) = none := by native_decide

-- address (20 bytes, right-aligned)
example : decodeAddress (encodeAddress (List.replicate 20 0xAA)) =
    some (List.replicate 20 0xAA) := by native_decide

-- bytesN: left-aligned, zero padding checked strictly
example : encodeBytesN [0x12, 0x34] = [0x12, 0x34] ++ List.replicate 30 0 := by native_decide
example : decodeBytesN 2 (encodeBytesN [0x12, 0x34]) = some [0x12, 0x34] := by native_decide
example : decodeBytesN 2 ([0x12, 0x34] ++ List.replicate 29 0 ++ [1]) = none := by native_decide

/-! ## Dynamic bytes / string (node 5) -/

-- ABI-spec instance: enc(0x010203 as bytes) = 0x03 word ++ 0x010203 padded
#eval encodeBytes [1, 2, 3]

/-! ## Ty-indexed codec (S2 wrap-up) -/

-- Ty-level roundtrips by computation

example : Spec.decodeStrict (.uint 1) (Spec.encode (.uint 1) ⟨200, by decide⟩) = some ⟨200, by decide⟩ := by
  native_decide

example : Spec.decodeStrict (.int 2) (Spec.encode (.int 2) ⟨-1000, by decide⟩) = some ⟨-1000, by decide⟩ := by
  native_decide

example : Spec.decodeStrict .bool (Spec.encode .bool true) = some true := by native_decide

example : Spec.decodeStrict (.bytesN 5) (Spec.encode (.bytesN 5) ⟨[1,2,3,4,5], rfl⟩)
    = some ⟨[1,2,3,4,5], rfl⟩ := by native_decide

example : Spec.decodeStrict .bytes (Spec.encode .bytes ⟨[0x61, 0x62, 0x63], by decide⟩)
    = some ⟨[0x61, 0x62, 0x63], by decide⟩ := by native_decide

example : Spec.decodeStrict .string (Spec.encode .string ⟨"Hello, world!", by native_decide⟩)
    = some ⟨"Hello, world!", by native_decide⟩ := by native_decide

-- A length word at or above `2 ^ 64` is rejected up front: `bytes`/`string`
-- in the prefix decoder, `T[]` in the array clause.  No buffer is lost to
-- this — satisfying such a word takes that many payload bytes or elements,
-- so the length check already rejected these.  The bound makes an
-- unreachable case explicit.
example : Spec.decode .bytes (encodeUint (2 ^ 64)) = none := by native_decide
example : Spec.decode .string (encodeUint (2 ^ 64)) = none := by native_decide
example : Spec.decode (.array (.uint 1)) (encodeUint (2 ^ 64)) = none := by native_decide
example : decode .bytes (encodeUint (2 ^ 64)).toByteArray = none := by native_decide
example : decode (.array (.uint 1)) (encodeUint (2 ^ 64)).toByteArray = none := by native_decide

-- The same instances via library theorems (no computation)

example : Spec.decodeStrict (.uint 1) (Spec.encode (.uint 1) ⟨200, by decide⟩) = some ⟨200, by decide⟩ :=
  Spec.decodeStrict_encode (.uint 1) _ (by native_decide)

example : Spec.decodeStrict (.int 1) (Spec.encode (.int 1) ⟨-5, by decide⟩) = some ⟨-5, by decide⟩ :=
  Spec.decodeStrict_encode (.int 1) _ (by native_decide)

example : Spec.decodeStrict .bool (Spec.encode .bool false) = some false :=
  Spec.decodeStrict_encode .bool _ (by native_decide)

example : Spec.decodeStrict .bytes (Spec.encode .bytes ⟨[1, 2, 3], by decide⟩) =
    some ⟨[1, 2, 3], by decide⟩ :=
  Spec.decodeStrict_encode .bytes _ (by native_decide)

example : Spec.decodeStrict .string (Spec.encode .string ⟨"hello", by native_decide⟩) =
    some ⟨"hello", by native_decide⟩ :=
  Spec.decodeStrict_encode .string _ (by native_decide)

-- encodeStatic_length

example : (Spec.encode (.uint 32) ⟨42, by decide⟩).length = 32 := by
  rw [Spec.encode_length_static (.uint 32) rfl ⟨42, by decide⟩]
  simp [headSize]

-- Spec.encode_length_aligned

example : Aligned (Spec.encode .bytes ⟨[1, 2, 3], by decide⟩).length :=
  Spec.encode_length_aligned .bytes _

/-! ## Head/tail combinator (node 7) -/

/-- Demo tuple `(uint 1, bytes 0x010203, uint 2)`: a dynamic part between
two static ones. -/
def demoParts : List Part :=
  [ ⟨Builder.ofList (encodeUint 1), ∅, false⟩,
    ⟨∅, Builder.ofList (encodeBytes [1, 2, 3]), true⟩,
    ⟨Builder.ofList (encodeUint 2), ∅, false⟩ ]

theorem wf_demoParts : WF demoParts :=
  wf_cons (by native_decide) (wf_cons (by native_decide) (wf_cons (by native_decide) wf_nil))

-- the full encoding: heads word(1), word(96), word(2); tails word(3) ++ 0x010203 padded
#eval encodeParts demoParts
example : (encodeParts demoParts).length = 160 := by native_decide
example : 32 ∣ (encodeParts demoParts).length := dvd_length_encodeParts wf_demoParts

-- the offset word of the dynamic part sits at head position 1 and contains 96
example : wordAt (encodeParts demoParts) 1 = some (UInt256.ofNat 96) := by native_decide
example : wordAt (encodeParts demoParts) 1 = some (UInt256.ofNat 96) := by
  have h := wordAt_offset_append (xs := [⟨Builder.ofList (encodeUint 1), ∅, false⟩]) (head := ∅)
    (tail := Builder.ofList (encodeBytes [1, 2, 3]))
    (ys := [⟨Builder.ofList (encodeUint 2), ∅, false⟩]) wf_demoParts
  exact h

-- dropping to the tail offset lands on the bytes encoding
example : (encodeParts demoParts).drop 96 = encodeBytes [1, 2, 3] := by native_decide
example : (encodeParts demoParts).drop (tailOffset demoParts 1) =
    encodeBytes [1, 2, 3] ++ encodeTails [⟨Builder.ofList (encodeUint 2), ∅, false⟩] :=
  drop_tailOffset_append (xs := [⟨Builder.ofList (encodeUint 1), ∅, false⟩]) (head := ∅)
    (tail := Builder.ofList (encodeBytes [1, 2, 3]))
    (ys := [⟨Builder.ofList (encodeUint 2), ∅, false⟩])

-- end-to-end: prefix-Spec.decode the dynamic bytes value at its tail offset
example : decodeBytesPrefix ((encodeParts demoParts).drop 96) = some ([1, 2, 3], 64) := by
  native_decide

/-! ## Canonical validation (node 8 strictness): positive vectors -/

-- types and values shared with the spec-vector section below

def specSamTy : Ty := ty! "(bytes, bool, uint256[])"

def specSamVal : specSamTy.Val :=
  (⟨[0x64, 0x61, 0x76, 0x65], by decide⟩, (true,
    (⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩, ())))

def specSamBytes : List UInt8 :=
  encodeUint 0x60 ++ encodeUint 1 ++ encodeUint 0xa0 ++
  encodeUint 4 ++ [0x64, 0x61, 0x76, 0x65] ++ List.replicate 28 0 ++
  encodeUint 3 ++ encodeUint 1 ++ encodeUint 2 ++ encodeUint 3

def specFTy : Ty := ty! "(uint256, uint32[], bytes10, bytes)"

def specFVal : specFTy.Val :=
  (⟨0x123, by decide⟩, (⟨[⟨0x456, by decide⟩, ⟨0x789, by decide⟩], by decide⟩,
    (⟨[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30], rfl⟩,
    (⟨[0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x2c, 0x20, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21],
      by decide⟩, ()))))

def specFBytes : List UInt8 :=
  encodeUint 0x123 ++ encodeUint 0x80 ++
  [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30] ++ List.replicate 22 0 ++
  encodeUint 0xe0 ++
  encodeUint 2 ++ encodeUint 0x456 ++ encodeUint 0x789 ++
  encodeUint 13 ++
  [0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x2c, 0x20, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21] ++
  List.replicate 19 0

def specGTy : Ty := ty! "(uint256[][], string[])"

def specGVal : specGTy.Val :=
  (⟨[⟨[⟨1, by decide⟩, ⟨2, by decide⟩], by decide⟩, ⟨[⟨3, by decide⟩], by decide⟩], by decide⟩,
    (⟨[⟨"one", by native_decide⟩, ⟨"two", by native_decide⟩, ⟨"three", by native_decide⟩],
      by decide⟩, ()))

def specGBytes : List UInt8 :=
  encodeUint 0x40 ++ encodeUint 0x140 ++
  encodeUint 2 ++ encodeUint 0x40 ++ encodeUint 0xa0 ++
  encodeUint 2 ++ encodeUint 1 ++ encodeUint 2 ++
  encodeUint 1 ++ encodeUint 3 ++
  encodeUint 3 ++ encodeUint 0x60 ++ encodeUint 0xa0 ++ encodeUint 0xe0 ++
  encodeUint 3 ++ [0x6f, 0x6e, 0x65] ++ List.replicate 29 0 ++
  encodeUint 3 ++ [0x74, 0x77, 0x6f] ++ List.replicate 29 0 ++
  encodeUint 5 ++ [0x74, 0x68, 0x72, 0x65, 0x65] ++ List.replicate 27 0

/-! ### Byte-exact spec vectors

The canonical vectors of the Solidity ABI specification, encoded at the `Ty`
level (without the selector): `sam("dave", true, [1,2,3])`,
`f(0x123, [0x456, 0x789], "1234567890", "Hello, world!")` and
`g([[1, 2], [3]], ["one", "two", "three"])`.  Byte-exactness is checked by
computation; `sam` and `f` are additionally re-proved through the library
roundtrip theorem (no computation). -/

example : Spec.encode specSamTy specSamVal = specSamBytes := by native_decide
example : Spec.encode specFTy specFVal = specFBytes := by native_decide
example : Spec.encode specGTy specGVal = specGBytes := by native_decide

example : Spec.decodeStrict specSamTy (Spec.encode specSamTy specSamVal) = some specSamVal :=
  Spec.decodeStrict_encode specSamTy specSamVal (by native_decide)

example : Spec.decodeStrict specFTy (Spec.encode specFTy specFVal) = some specFVal :=
  Spec.decodeStrict_encode specFTy specFVal (by native_decide)

-- the spec encodings are canonical (strictly decodable, no trailing garbage)
example : Spec.IsCanonical specSamTy specSamBytes := by native_decide
example : Spec.IsCanonical specFTy specFBytes := by native_decide
example : Spec.IsCanonical specGTy specGBytes := by native_decide

-- and are strictly decodable (checked via `.isSome` since the dependent
-- return type has no `DecidableEq` instance)
example : (Spec.decodeStrict specSamTy specSamBytes).isSome = true := by native_decide
example : (Spec.decodeStrict specFTy specFBytes).isSome = true := by native_decide
example : (Spec.decodeStrict specGTy specGBytes).isSome = true := by native_decide

-- the same instances via library theorems (no computation)

example : Spec.IsCanonical specSamTy (Spec.encode specSamTy specSamVal) :=
  Spec.isCanonical_encode specSamTy specSamVal (by native_decide)

example : Spec.decodeStrict specSamTy (Spec.encode specSamTy specSamVal) = some specSamVal :=
  Spec.decodeStrict_encode specSamTy specSamVal (by native_decide)

/-! ## C4: bounds are intrinsic, image characterization -/

-- forward: a canonical buffer IS an encoding — no bound on the value side
example : ∃ v, Spec.encode specSamTy v = specSamBytes :=
  (Spec.isCanonical_iff specSamTy specSamBytes (by native_decide)).mp
    (by unfold Spec.IsCanonical; native_decide)

-- backward: canonicity of an encoding through the iff
example : Spec.IsCanonical specSamTy (Spec.encode specSamTy specSamVal) :=
  (Spec.isCanonical_iff specSamTy _ (by native_decide)).mpr
    ⟨specSamVal, rfl⟩

-- the strict roundtrip through the strict-decoder characterization
example : Spec.decodeStrict specSamTy (Spec.encode specSamTy specSamVal) = some specSamVal :=
  (Spec.decodeStrict_eq_some_iff specSamTy _ specSamVal (by native_decide)).mpr rfl

/-! ## Canonical validation: negative vectors -/

/-- Demo type `(bytes, bytes)`: two dynamic components. -/
def ncTy : Ty := .tuple .bytes [.bytes]

/-- Two dynamic components sharing one tail (duplicate offset). -/
def ncSharedTail : List UInt8 :=
  encodeUint 0x40 ++ encodeUint 0x40 ++ encodeBytes [1]

/-- Tails swapped relative to the component order. -/
def ncSwapped : List UInt8 :=
  encodeUint 0x80 ++ encodeUint 0x40 ++ encodeBytes [2] ++ encodeBytes [1]

/-- A 32-byte gap between the head section and the first tail. -/
def ncGap : List UInt8 :=
  encodeUint 0x60 ++ encodeUint 0xA0 ++ encodeUint 0 ++ encodeBytes [1] ++ encodeBytes [2]

/-- An offset pointing back into the head section. -/
def ncIntoHead : List UInt8 :=
  encodeUint 0x20 ++ encodeUint 0x40 ++ encodeBytes [1] ++ encodeBytes [2]

/-- A misaligned offset. -/
def ncMisaligned : List UInt8 :=
  encodeUint 0x41 ++ encodeUint 0x80 ++ encodeBytes [1] ++ encodeBytes [2]

-- the strict decoder rejects all of them (offset words that violate the
-- canonical layout: duplicate, swapped, gapped, head-pointing, misaligned)
example : (Spec.decodeStrict ncTy ncSharedTail).isNone = true := by native_decide
example : (Spec.decodeStrict ncTy ncSwapped).isNone = true := by native_decide
example : (Spec.decodeStrict ncTy ncGap).isNone = true := by native_decide
example : (Spec.decodeStrict ncTy ncIntoHead).isNone = true := by native_decide
example : (Spec.decodeStrict ncTy ncMisaligned).isNone = true := by native_decide

-- trailing garbage: the strict decoder rejects it
example : (Spec.decodeStrict specSamTy (specSamBytes ++ [0])).isNone = true := by native_decide

/-! ## The consumed count is structural

`Spec.decode` reports how many bytes it consumed, so `decodeElem` advances the
tail frontier in `O(1)` instead of measuring the cursors — the count is
the encoding's length, and the remainder is untouched. -/

-- a prefix Spec.decode through trailing data reports the encoding length
example :
    Spec.decode .bytes (encodeBytes [1, 2, 3] ++ [0xFF]) =
      some (⟨[1, 2, 3], by decide⟩, 64, [0xFF]) := by native_decide

example :
    Spec.decode (.uint 1) (Spec.encode (.uint 1) ⟨7, by decide⟩ ++ [0xFF]) =
      some (⟨7, by decide⟩, 32, [0xFF]) := by native_decide

-- a compound value's count is its whole layout, head plus tails
example :
    (Spec.decode specSamTy (specSamBytes ++ [0xFF])).map (fun p => (p.2.1, p.2.2)) =
      some (specSamBytes.length, [0xFF]) := by native_decide

/-! ## Zero-head element types are rejected

The non-empty head guarantees are embedded in `Ty`: tuples always have a
head and fixed arrays always have positive length, so zero-head element
types (`()`, `T[0]`) cannot be represented and their arrays are rejected
by the parser. -/

#guard (Ty.parse "()[]").isNone
#guard (Ty.parse "uint8[0][]").isNone
#guard (Ty.parse "uint8[0]").isNone

/-! ## Primitive reads at a `ByteArray` offset

Each agrees with its list counterpart on the suffix — that is
`decodeUintBA_eq` and friends — and the window is clamped to the buffer, so
a length word off the wire cannot size an allocation. -/

/-- Head section of `(uint256, bytes)`: a word then an offset word. -/
def baBuf : ByteArray :=
  Spec.encodeByteArray (.tuple (.uint 32) [.bytes])
    (⟨7, by decide⟩, (⟨[1, 2, 3], by decide⟩, ()))

example : decodeUintBA baBuf 0 = decodeUint (baBuf.data.toList.drop 0) := by native_decide
example : decodeUintBA baBuf 32 = decodeUint (baBuf.data.toList.drop 32) := by native_decide
example : decodeBoolBA baBuf 0 = decodeBool (baBuf.data.toList.drop 0) := by native_decide
example : decodeBytesPrefixBA baBuf 64 = decodeBytesPrefix (baBuf.data.toList.drop 64) := by
  native_decide

-- reading past the end is `none`, not a crash
example : decodeUintBA baBuf 1000 = none := by native_decide

-- an attacker-chosen length must not size the copy: the window clamps, so
-- this is 32 bytes and not a request for `2 ^ 200`
example : (windowList baBuf 0 (2 ^ 200)).length = baBuf.size := by native_decide

/-! ## The offset-cursor decoder

`decodeStrictBA` walks the buffer by offset instead of converting it to a
list and slicing.  `decodeStrictBA_eq` says the two agree, so these check
the computation matches the theorem — on the spec vectors, and on the same
non-canonical inputs the list decoder rejects. -/

example : decodeStrictBA specSamTy (Spec.encodeByteArray specSamTy specSamVal) = some specSamVal :=
  decodeStrictBA_encodeByteArray specSamTy specSamVal (by native_decide)

example : (decodeStrictBA specFTy (Spec.encodeByteArray specFTy specFVal)).isSome = true := by
  native_decide
example : (decodeStrictBA specGTy (Spec.encodeByteArray specGTy specGVal)).isSome = true := by
  native_decide

-- the offset walk and the list walk decide the same buffers
example : (decodeStrictBA specSamTy specSamBytes.toByteArray).isSome =
    (Spec.decodeStrict specSamTy specSamBytes).isSome := by native_decide

example : IsCanonicalBA specSamTy specSamBytes.toByteArray := by native_decide

-- and the capstones themselves, as theorems (no computation)
example : ∃ v, Spec.encodeByteArray specSamTy v = Spec.encodeByteArray specSamTy specSamVal :=
  (isCanonicalBA_iff specSamTy _ (by native_decide)).mp
    (by unfold IsCanonicalBA
        rw [decodeStrictBA_encodeByteArray specSamTy specSamVal
          (by native_decide)]
        rfl)

example : decodeStrictBA specGTy (Spec.encodeByteArray specGTy specGVal) = some specGVal :=
  (decodeStrictBA_eq_some_iff specGTy _ specGVal (by native_decide)).mpr rfl

-- the non-canonical vectors are rejected by the offset walk too
example : (decodeStrictBA ncTy ncSharedTail.toByteArray).isNone = true := by native_decide
example : (decodeStrictBA ncTy ncSwapped.toByteArray).isNone = true := by native_decide
example : (decodeStrictBA ncTy ncGap.toByteArray).isNone = true := by native_decide
example : (decodeStrictBA ncTy ncIntoHead.toByteArray).isNone = true := by native_decide
example : (decodeStrictBA ncTy ncMisaligned.toByteArray).isNone = true := by native_decide

-- trailing garbage: the exact-consumption check is now `n = ba.size`
example : (decodeStrictBA specSamTy (specSamBytes ++ [0]).toByteArray).isNone = true := by
  native_decide

-- degenerate inputs behave the same on both paths
example : (decodeStrictBA (.uint 32) ByteArray.empty).isNone = true := by native_decide
example : (decodeStrictBA (.array (.uint 32))
    (Spec.encodeByteArray (.array (.uint 32)) ⟨[], by decide⟩)).isSome = true := by native_decide
example : (decodeStrictBA .bytes (Spec.encodeByteArray .bytes ⟨[], by decide⟩)).isSome = true := by
  native_decide

-- the window clamp holds on the offset path too
example : (decodeStrictBA .bytes (encodeUint (2 ^ 200)).toByteArray).isNone = true := by
  native_decide

-- truncating an encoding anywhere is rejected by both, identically
example :
  let t : Ty := .tuple .bytes [.uint 1]
  let v : t.Val := (⟨[1, 2, 3], by decide⟩, (⟨9, by decide⟩, ()))
  let ba := Spec.encodeByteArray t v
  ∀ i ∈ [0, 1, 31, 32, 63, 64, 95, 96, 127],
    (decodeStrictBA t (ba.extract 0 i)).isSome = (Spec.decodeStrict t (ba.extract 0 i).data.toList).isSome
:= by native_decide

/-! ## Packed ABI: primitive encodings -/

-- uint8: 1 byte
#eval encodePacked (.uint 1) ⟨42, by decide⟩            -- [42]
example : encodePacked (.uint 1) ⟨42, by decide⟩ = [42] := by native_decide

-- uint256: 32 bytes, big-endian
example : encodePacked (.uint 32) ⟨1, by decide⟩ =
    List.replicate 31 0 ++ [1] := by native_decide

-- int8: -1 = 0xFF
example : encodePacked (.int 1) ⟨-1, by decide⟩ = [0xFF] := by native_decide

-- bool: 1 byte
example : encodePacked .bool true = [1] := by native_decide
example : encodePacked .bool false = [0] := by native_decide

-- address: 20 bytes
example : (encodePacked .address ⟨List.replicate 19 0 ++ [1], by decide⟩).length = 20 := by native_decide

-- bytes4: 4 bytes, no padding
example : encodePacked (.bytesN 4) ⟨[0xDE, 0xAD, 0xBE, 0xEF], by decide⟩ =
    [0xDE, 0xAD, 0xBE, 0xEF] := by native_decide

/-! ## Packed ABI: compound encodings -/

-- static tuple (uint8, bool): 1 + 1 = 2 bytes
example : encodePacked (.tuple (.uint 1) [.bool]) (⟨42, by decide⟩, (true, ())) =
    [42, 1] := by native_decide

-- static tuple (address, uint8): 20 + 1 = 21 bytes
example : (encodePacked (.tuple .address [.uint 1])
    (⟨List.replicate 19 0 ++ [1], by decide⟩, (⟨255, by decide⟩, ()))).length = 21 := by native_decide

-- static fixed array uint8[3]: elements padded to 32-byte words (Solidity
-- packed rule 3), 96 bytes total
example : encodePacked (.fixedArray (.uint 1) 3 (by decide))
    ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩ =
    encodeUint 1 ++ encodeUint 2 ++ encodeUint 3 := by native_decide

-- nested tuple ((uint8, bool), bytes2) flattens to (1 + 1) + 2 = 4 bytes —
-- a non-Solidity extension (Solidity rejects structs in packed mode);
-- pinned here as the total function's documented behavior
example : encodePacked (.tuple (.tuple (.uint 1) [.bool]) [.bytesN 2])
    ((⟨42, by decide⟩, (true, ())), (⟨[0xAB, 0xCD], by decide⟩, ())) =
    [42, 1, 0xAB, 0xCD] := by native_decide

/-! ## Packed ABI: roundtrips -/

-- primitive roundtrips
example : decodePacked (.uint 1) (encodePacked (.uint 1) ⟨42, by decide⟩) =
    some ⟨42, by decide⟩ := by native_decide

example : decodePacked (.int 1) (encodePacked (.int 1) ⟨-1, by decide⟩) =
    some ⟨-1, by decide⟩ := by native_decide

example : decodePacked .bool (encodePacked .bool true) = some true := by native_decide

example : decodePacked .address (encodePacked .address ⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩) =
    some ⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩ := by native_decide

example : decodePacked (.bytesN 4)
    (encodePacked (.bytesN 4) ⟨[0xDE, 0xAD, 0xBE, 0xEF], by decide⟩) =
    some ⟨[0xDE, 0xAD, 0xBE, 0xEF], by decide⟩ := by native_decide

-- tuple roundtrip
example : decodePacked (.tuple (.uint 1) [.bool])
    (encodePacked (.tuple (.uint 1) [.bool]) (⟨42, by decide⟩, (true, ()))) =
    some (⟨42, by decide⟩, (true, ())) := by native_decide

-- fixed array roundtrip
example : decodePacked (.fixedArray (.uint 1) 3 (by decide))
    (encodePacked (.fixedArray (.uint 1) 3 (by decide))
      ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩) =
    some ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩ := by native_decide

-- nested tuple roundtrip
example : decodePacked (.tuple (.tuple (.uint 1) [.bool]) [.bytesN 2])
    (encodePacked (.tuple (.tuple (.uint 1) [.bool]) [.bytesN 2])
      ((⟨42, by decide⟩, (true, ())), (⟨[0xAB, 0xCD], by decide⟩, ()))) =
    some ((⟨42, by decide⟩, (true, ())), (⟨[0xAB, 0xCD], by decide⟩, ())) := by native_decide

/-! ## Packed ABI: Solidity Non-standard Packed Mode

Spec rules used here:
* array elements are padded, still encoded in-place
* dynamic types (`bytes`, `string`, `T[]`) are encoded in-place without length
* structs / nested arrays are not supported by Solidity (no reference vector)
-/

/-- Solidity packed `uint8[3]([1,2,3])`: three left-padded 32-byte words. -/
def solidityPackedUint8x3 : List UInt8 :=
  encodeUint 1 ++ encodeUint 2 ++ encodeUint 3

/-- Spec example payload: `string("Hello, world!")` without length prefix. -/
def solidityPackedHello : List UInt8 :=
  "Hello, world!".toUTF8.data.toList

-- Control (must stay green): flat multi-arg style product is unpadded.
-- Solidity: abi.encodePacked(uint8(1), uint8(2), uint8(3)) = 0x010203
example : encodePacked (.tuple (.uint 1) [.uint 1, .uint 1])
    (⟨1, by decide⟩, (⟨2, by decide⟩, (⟨3, by decide⟩, ()))) =
    [1, 2, 3] := by native_decide

-- Rule 3 — array elements are padded to 32-byte words: 96 bytes total.
example : encodePacked (.fixedArray (.uint 1) 3 (by decide))
    ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩ =
    solidityPackedUint8x3 := by native_decide

example : (encodePacked (.fixedArray (.uint 1) 3 (by decide))
    ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩).length = 96 := by
  native_decide

example : packedSize (.fixedArray (.uint 1) 3 (by decide)) = 96 := by native_decide

-- Dynamic compounds have no static packed size.
example : packedSize (.fixedArray .bytes 2 (by decide)) = 0 := by native_decide
example : packedSize (.tuple .bytes [.bool]) = 0 := by native_decide
example : packedSize (.tuple .bool [.bytes]) = 0 := by native_decide
example : packedSize (.tuple .bool [.bool]) = 2 := by native_decide

-- Rule 2 — dynamic types are encoded in place, without the length word.
-- Solidity: abi.encodePacked(string("Hello, world!")) = 0x48656c6c6f2c20776f726c6421
example : encodePacked .string ⟨"Hello, world!", by native_decide⟩ = solidityPackedHello := by native_decide

example : encodePacked .string ⟨"Hello, world!", by native_decide⟩ ≠ ([] : List UInt8) := by native_decide

example : encodePacked .bytes ⟨[1, 2, 3], by decide⟩ = [1, 2, 3] := by native_decide
example : encodePacked .bytes ⟨[1, 2, 3], by decide⟩ ≠ ([] : List UInt8) := by native_decide

-- Dynamic array: length omitted; each element padded to 32 bytes.
-- Solidity: abi.encodePacked(uint16[]([3, 4])) = word(3) ++ word(4)
example : encodePacked (.array (.uint 2))
    ⟨[⟨3, by decide⟩, ⟨4, by decide⟩], by decide⟩ =
    encodeUint 3 ++ encodeUint 4 := by native_decide

-- Invalid widths (m % 8 ≠ 0) are rejected at the primitive packed decoder —
-- encodeBEU truncates them, so accepting them would let a lossy encoding
-- "roundtrip".  Such widths are no longer representable in `Ty`, so this is
-- tested at the primitive layer.
example : decodeUintPacked 12 (encodeUintPacked 12 4095) = none := by
  native_decide

-- Zero-width types are invalid at the primitive layer and their packed
-- encoding is empty, so decoding must refuse rather than conjure a value
-- (previously `decodePacked (.int 1)` mapped -1 to `some 0`).
example : decodeUintPacked 0 [] = none := by decide
example : decodeIntPacked 0 (encodeIntPacked 0 (-1)) = none := by decide

-- Rule 4 — the Solidity-conformant fragment: scalars, bytes/string, and
-- arrays of scalars; structs and nested arrays are outside it.
example : PackedSupported (.array (.uint 2)) = true := by native_decide
example : PackedSupported .string = true := by native_decide
example : PackedSupported (.fixedArray (.fixedArray (.uint 1) 2 (by decide)) 2 (by decide)) = false := by native_decide
example : PackedSupported (.tuple (.uint 1) [.bool]) = false := by native_decide

/-! ## Packed ABI: kernel reducibility

The packed codec is structurally recursive, so plain `decide` (kernel
reduction, no compiler in the trusted base) evaluates it.  These fail if
the mutual blocks ever fall back to well-founded recursion (`Acc.rec`
gets stuck under `decide`).  Array clauses defer to the standard `Spec.encode`
and stay `native_decide`-only. -/

example : encodePacked .bool true = [1] := by decide
example : encodePacked (.uint 1) ⟨42, by decide⟩ = [42] := by decide
example : encodePacked (.tuple (.uint 1) [.bool]) (⟨42, by decide⟩, (true, ())) =
    [42, 1] := by decide
example : decodePacked (.uint 1) [42] = some ⟨42, by decide⟩ := by decide

/-! ## Packed ABI: large scalar tuples (linear walk) -/

/-- Build a non-empty `Ty` from a non-empty list of component types. -/
def tupleList : (ts : List Ty) → ts ≠ [] → Ty
  | h :: t, _ => .tuple h t

/-- A replicated `uint8` tuple: `n` copies of `42`. -/
def repU8 : (n : Nat) → TupleVal (List.replicate n (.uint 1))
  | 0 => ()
  | n + 1 => (⟨42, by decide⟩, repU8 n)

-- Roundtrip a 1024-element flat scalar tuple in a single walk.  Every
-- scalar primitive only ever touches its own component width (the
-- take-based sufficiency check), so the walk is linear in the tuple
-- length rather than quadratic in it.
example : decodePacked (tupleList (List.replicate 1024 (.uint 1)) (by decide))
    (encodePacked (tupleList (List.replicate 1024 (.uint 1)) (by decide)) (repU8 1024)) =
    some (repU8 1024) := by
  apply roundtrip_packed_static
  · native_decide

-- Decode larger flat scalar tuples in a single walk.  With the old
-- length-based primitives each step re-measured the whole remaining
-- cursor (`O(k²)` total); the counted take-based check keeps every step
-- bounded by the component's own width, so these finish in a single
-- linear pass.
#eval (decodePacked (tupleList (List.replicate 4096 (.uint 1)) (by decide))
    (encodePacked (tupleList (List.replicate 4096 (.uint 1)) (by decide)) (repU8 4096))).isSome  -- true
#eval (decodePacked (tupleList (List.replicate 8192 (.uint 1)) (by decide))
    (encodePacked (tupleList (List.replicate 8192 (.uint 1)) (by decide)) (repU8 8192))).isSome  -- true

/-! ## Packed ABI: the swapped runtime decoder against the specification

`decodePackedBAVal` is the packed specification at the offset, and
`decodePackedBAVal_eq_fast` is the `@[csimp]` swap that makes compiled code run
the packed `ByteArray` walk in its place — the packed counterpart of the
standard codec's swap rows above.  These rows execute the swap: `decodePackedBA`
(compiled: the offset walker) against `decodePacked` (the specification, still
the list-level walk) on the same bytes, compared under `ValBA.toList` — `t.Val`'s
payloads are lists and strings, so the comparison is decidable where `ValBA`'s
`ByteArray` payloads are not. -/

private def packedDecodesLikeSpec (t : Ty) [DecidableEq t.Val] (ba : ByteArray) : Bool :=
  decide ((decodePackedBA t ba).map (ValBA.toList t) = decodePacked t ba.data.toList)

/-- The scalar clauses: the tight widths, including the `int` two's-complement
path and the two payload widths. -/
example : packedDecodesLikeSpec (.uint 1)
    (encodePacked (.uint 1) ⟨42, by decide⟩).toByteArray := by
  native_decide

example : packedDecodesLikeSpec (.int 1)
    (encodePacked (.int 1) ⟨-1, by decide⟩).toByteArray := by
  native_decide

example : packedDecodesLikeSpec .bool (encodePacked .bool false).toByteArray := by native_decide

example : packedDecodesLikeSpec .address
    (encodePacked .address ⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩).toByteArray := by
  native_decide

example : packedDecodesLikeSpec (.bytesN 4)
    (encodePacked (.bytesN 4) ⟨[0xDE, 0xAD, 0xBE, 0xEF], by decide⟩).toByteArray := by native_decide

/-- The compound walk: a tuple whose components advance the cursor by
different packed widths, a fixed array (whose elements are the standard padded
slots, the delegation to `decodeElemsBAVal`), and a nested tuple. -/
example : packedDecodesLikeSpec (.tuple (.uint 1) [.bool])
    (encodePacked (.tuple (.uint 1) [.bool]) (⟨42, by decide⟩, (true, ()))).toByteArray := by
  native_decide

example : packedDecodesLikeSpec (.fixedArray (.uint 1) 3 (by decide))
    (encodePacked (.fixedArray (.uint 1) 3 (by decide))
      ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩).toByteArray := by native_decide

example : packedDecodesLikeSpec (.tuple (.tuple (.uint 1) [.bool]) [.bytesN 2])
    (encodePacked (.tuple (.tuple (.uint 1) [.bool]) [.bytesN 2])
      ((⟨42, by decide⟩, (true, ())), (⟨[0xAB, 0xCD], by decide⟩, ()))).toByteArray := by native_decide

/-- Prefix tolerance and rejection: trailing junk after the packed value is
invisible to both, a truncated buffer is refused by both (the fixed array's
guard), and a dynamic type is refused by both — packed encoding carries no
length to delimit it. -/
example : packedDecodesLikeSpec (.uint 1) (([42, 99] : List UInt8).toByteArray) := by
  native_decide

example : packedDecodesLikeSpec (.fixedArray (.uint 1) 2 (by decide))
    (([42] : List UInt8).toByteArray) := by native_decide

example : packedDecodesLikeSpec (.array (.uint 1)) (([1, 2, 3] : List UInt8).toByteArray) := by
  native_decide

/-! ## Builder

The builder denotes the byte list it stands for, and `run` produces exactly
those bytes.  `Builder` is structurally recursive, so `decide` evaluates it. -/

example : (Builder.ofList [1, 2, 3]).toList = [1, 2, 3] := by decide
example : (Builder.zeros 4).toList = [0, 0, 0, 0] := by decide
example : (Builder.ofList [1] ++ (∅ : Builder) ++ Builder.zeros 2).toList = [1, 0, 0] := by decide

-- the cached size is the denotation's length, by construction
example : (Builder.ofList [1, 2, 3] ++ Builder.zeros 29).size = 32 := by decide
example : ∀ b : Builder, b.size = b.toList.length := Builder.size_eq_length_toList

-- `run` materialises the denotation
example : (Builder.ofList [1, 2] ++ Builder.zeros 2).run.data.toList = [1, 2, 0, 0] := by
  native_decide
example : (Builder.chunk "hi".toUTF8).run.data.toList = [0x68, 0x69] := by native_decide

/-! ## Executable encoder

`Spec.encodeByteArray` runs the very builder `Spec.encode` materializes, into a
`ByteArray`.  It agrees with the specification encoder on the Solidity spec
vectors — and by `Spec.data_toList_encodeByteArray`, on *every* value, with no
computation. -/

#eval (Spec.encodeByteArray specSamTy specSamVal).size    -- 320

example : (Spec.encodeByteArray specSamTy specSamVal).data.toList = specSamBytes := by native_decide
example : (Spec.encodeByteArray specFTy specFVal).data.toList = specFBytes := by native_decide
example : (Spec.encodeByteArray specGTy specGVal).data.toList = specGBytes := by native_decide

example : Spec.encodeByteArray specSamTy specSamVal = specSamBytes.toByteArray := by native_decide

-- the same instances via the library theorem (no computation)
example : (Spec.encodeByteArray specSamTy specSamVal).data.toList = Spec.encode specSamTy specSamVal :=
  Spec.data_toList_encodeByteArray specSamTy specSamVal

example : Spec.encodeByteArray specGTy specGVal = (Spec.encode specGTy specGVal).toByteArray :=
  Spec.encodeByteArray_eq specGTy specGVal

-- and the roundtrip transported onto it
example : Spec.decode specSamTy (Spec.encodeByteArray specSamTy specSamVal).data.toList =
    some (specSamVal, (Spec.encode specSamTy specSamVal).length, []) :=
  Spec.decode_encodeByteArray specSamTy specSamVal (by native_decide)

example : Spec.decodeStrict specFTy (Spec.encodeByteArray specFTy specFVal).data.toList = some specFVal :=
  Spec.decodeStrict_encodeByteArray specFTy specFVal (by native_decide)

example : (Spec.encodeByteArray specGTy specGVal).size = (Spec.encode specGTy specGVal).length :=
  Spec.size_encodeByteArray specGTy specGVal

/-!
## Human-readable ABI

User-facing APIs: compile-time macros (`ty!`, `item!`, `params!`) for
`Spec.encode`/`Spec.decode`, and the curried runtime parsers (`Ty.parse`,
`AbiItem.parse`).
-/

section HumanReadable

/-! ### `ty!` — compile-time type → Spec.encode/Spec.decode roundtrip

A single composite type exercises every scalar, fixed-array, and dynamic
payload in one roundtrip:

```
(uint256, int16, address, bool, bytes4, bytes, string, uint256[3], uint256[])
```
-/

def composite : Ty :=
  ty! "(uint256, int16, address, bool, bytes4, bytes, string, uint256[3], uint256[])"

/-- One value inhabiting the composite type — exercises every ABI category. -/
def compositeVal : composite.Val :=
  let u : (ty! "uint256").Val := ⟨42, by decide⟩
  let i : (ty! "int16").Val := ⟨-1000, by decide⟩
  let a : (ty! "address").Val := ⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩
  let b : (ty! "bool").Val := true
  let b4 : (ty! "bytes4").Val := ⟨[0xDE, 0xAD, 0xBE, 0xEF], rfl⟩
  let bs : (ty! "bytes").Val := ⟨[0x61, 0x62, 0x63], by decide⟩
  let s : (ty! "string").Val := ⟨"Hello, world!", by native_decide⟩
  let fa : (ty! "uint256[3]").Val := ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], rfl⟩
  let da : (ty! "uint256[]").Val := ⟨[⟨1, by decide⟩, ⟨2, by decide⟩], by decide⟩
  (u, (i, (a, (b, (b4, (bs, (s, (fa, (da, ())))))))))

-- printed as head words plus a length: the whole 576-byte buffer overflows
-- the pretty printer's recursion limit and falls back to the raw printer
#eval (Spec.encode composite compositeVal).take 64

example : (Spec.encode composite compositeVal).length = 576 := by native_decide

example : Spec.decodeStrict composite (Spec.encode composite compositeVal) = some compositeVal :=
  Spec.decodeStrict_encode composite _ (by native_decide)

/-! ### Widths outside the spec are rejected

A successful parse always yields a well-formed `Ty` value.  `Ty` has no
`DecidableEq`, so rejection is checked through `Option.isNone`, and `#guard`
evaluates it without a `native_decide` proof. -/

#guard (Ty.parse "uint7").isNone
#guard (Ty.parse "uint999").isNone
#guard (Ty.parse "int0").isNone
#guard (Ty.parse "bytes0").isNone
#guard (Ty.parse "bytes33").isNone
-- an invalid width anywhere inside a composite type sinks the whole parse
#guard (Ty.parse "(uint8, bytes33)").isNone
#guard (Ty.parse "uint7[]").isNone
#guard (Ty.parse "(uint8, bytes32)[]").isSome
-- non-empty tuples and positive fixed-array lengths are embedded in `Ty`,
-- so zero-head element types are rejected at parse time
#guard (Ty.parse "()").isNone
#guard (Ty.parse "()[]").isNone
#guard (Ty.parse "uint8[0][]").isNone
#guard (Ty.parse "uint8[0]").isNone

/-! ### Tuple arrays: `(T₁, …, Tₙ)[]` and `(T₁, …, Tₙ)[k]` -/

example : ty! "(address, uint256)[]" = .array (.tuple .address [.uint 32]) := rfl
example : ty! "(address, uint256)[2]" = .fixedArray (.tuple .address [.uint 32]) 2 (by decide) := rfl
example : ty! "(bool)[][3]" = .fixedArray (.array (.tuple .bool [])) 3 (by decide) := rfl
-- `()` and `()[2]` are not valid types: the tuple is non-empty.
#guard (Ty.parse "()[2]").isNone

/-- A dynamic array of static structs — the shape of a Solidity `struct[]`. -/
def structArray : Ty := ty! "(address, uint256)[]"

def structArrayVal : structArray.Val :=
  ⟨[(⟨List.replicate 18 0 ++ [0xAA, 0xAA], by decide⟩, (⟨1, by decide⟩, ())),
    (⟨List.replicate 18 0 ++ [0xBB, 0xBB], by decide⟩, (⟨2, by decide⟩, ()))], by decide⟩

example : Spec.decodeStrict structArray (Spec.encode structArray structArrayVal) = some structArrayVal :=
  Spec.decodeStrict_encode structArray _ (by native_decide)

/-! ### `item!` — function/event/error signatures → call-data encoding -/

-- ERC-20 `transfer(address,uint256)` — two-argument function

example :
  let item := item! "function transfer(address to, uint256 amount) returns (bool)"
  let t := item.inputsTy.getD (.uint 1)
  let v : t.Val := (⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩, (⟨1000, by decide⟩, ()))
  Spec.decodeStrict t (Spec.encode t v) = some v
:= by
  intro item t v; apply Spec.decodeStrict_encode t v (by native_decide)

-- ERC-20 `balanceOf(address)` — single-argument function, view modifier

#eval
  let item := item! "function balanceOf(address account) view returns (uint256)"
  let t := item.inputsTy.getD (.uint 1)
  Spec.encode t (⟨List.replicate 17 0 ++ [0xAB, 0xCD, 0xEF], by decide⟩, ())

-- A single argument stays wrapped in a tuple: for a dynamic argument the
-- call-data block leads with the offset word, which the bare `bytes` encoding
-- would omit.

example : (item! "function f(bytes data)").inputsTy = some (.tuple .bytes []) := rfl

example :
  let t := (item! "function f(bytes data)").inputsTy.getD (.uint 1)
  let v : t.Val := (⟨[0x61, 0x62, 0x63], by decide⟩, ())
  (Spec.encode t v).take 32 = encodeUint 0x20 := by native_decide

-- custom error

#eval
  let err := item! "error Unauthorized(address caller)"
  err.inputsTy

/-! ### Solidity source noise: aliases, modifiers, data locations -/

example : ty! "uint" = .uint 32 := rfl
example : ty! "int" = .int 32 := rfl
example : ty! "(uint, int)[]" = .array (.tuple (.uint 32) [.int 32]) := rfl

-- visibility keywords are dropped, the mutability keyword is kept
example : (item! "function f() public payable") = .function "f" [] [] .payable := rfl
example : (item! "function f() external view returns (uint256)").outputsTy
    = some (.tuple (.uint 32) []) := rfl
example : (item! "function f() virtual override returns (bool)").outputsTy
    = some (.tuple .bool []) := rfl

-- data locations and `address payable` are dropped
example : (item! "function f(bytes calldata data) external").inputsTy = some (.tuple .bytes []) := rfl
example : (item! "function f(string memory s) public view returns (string memory)").inputsTy
    = some (.tuple .string []) := rfl
example : (item! "function f(address payable to)").inputsTy = some (.tuple .address []) := rfl
-- consumed at the type layer, so it composes with tuples, arrays and locations
example : ty! "(address payable, uint256)" = .tuple .address [.uint 32] := rfl
example : (item! "function f(address payable[] calldata to)").inputsTy
    = some (.tuple (.array .address) []) := rfl
-- but only after `address`: elsewhere `payable` is not part of the type
#guard (AbiItem.parse "function f(uint256 payable)").isNone

-- `indexed` is the one keyword that survives into the ABI
example : (item! "event Transfer(address indexed from, address indexed to, uint256 value)")
    = .event "Transfer" [⟨.address, some "from", true⟩, ⟨.address, some "to", true⟩,
        ⟨.uint 32, some "value", false⟩] := rfl

example : (item! "fallback() external payable") = .fallback .payable := rfl
example : (item! "receive() external payable") = .receive := rfl
example : (item! "constructor(address owner) public payable")
    = .constructor [⟨.address, some "owner", false⟩] .payable := rfl

-- an unknown modifier is still a parse failure
#guard (AbiItem.parse "function f() bogus returns (bool)").isNone
#guard (AbiItem.parse "function f(uint256 a").isNone

-- a second mutability keyword — conflicting or repeated — is a parse failure
#guard (AbiItem.parse "function f() view payable").isNone
#guard (AbiItem.parse "function f() payable payable").isNone
#guard (AbiItem.parse "constructor() payable view").isNone
-- visibility around a single mutability keyword is still fine
#guard (AbiItem.parse "function f() external view returns (bool)").isSome

/-! ### `params!` — parameter list to `List AbiParam` -/

#guard (params! "address spender, uint256 amount").length = 2

#guard (params! "").isEmpty

-- `parseAbi` takes one item per line and skips blank lines
#guard (parseAbi "function a(uint256)\n\nevent B(bool)\n").isSome
#guard (parseAbi "function a(uint256); event B(bool)").isNone

-- a comma must be followed by a parameter
#guard (AbiParam.parseList "address spender,").isNone
#guard (AbiItem.parse "function f(uint256 a, )").isNone
#guard (AbiItem.parse "function f(, uint256 a)").isNone

/-! ### Spec-vector `sam`: `(bytes, bool, uint256[])` -/

#eval
  let t := ty! "(bytes, bool, uint256[])"
  let v : t.Val :=
    (⟨[0x64, 0x61, 0x76, 0x65], by decide⟩, (true,
      (⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩, ())))
  Spec.encode t v

example :
  let t := ty! "(bytes, bool, uint256[])"
  let v : t.Val :=
    (⟨[0x64, 0x61, 0x76, 0x65], by decide⟩, (true,
      (⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩, ())))
  Spec.decodeStrict t (Spec.encode t v) = some v
:= by
  intro t v; apply Spec.decodeStrict_encode t v (by native_decide)

end HumanReadable

/-! ## Builder form (roadmap node 9) -/

-- Materialization agrees with the legacy encoders.
#eval (putUint 42).toList == encodeUint 42                      -- true
#eval (putBytes [1, 2, 3]).toList == encodeBytes [1, 2, 3]      -- true

example : (putUint 42).toList = encodeUint 42 := by native_decide
example : (putBytes [1, 2, 3]).toList = encodeBytes [1, 2, 3] := by native_decide

-- Builder composition: O(1) sequencing, materialized once.
#eval (putUint 42 ++ putBool true ++ putBytes [1, 2, 3]).toList.length  -- 128

/-! ## Runtime API (primary names)

`encode`, `decode`, `decodeStrict` and `IsCanonical` are the user-facing
runtime codec: `ValBA` values in, `ByteArray` out and back.  The `Spec`
namespace holds the list-based specification they are proved against. -/

example : (decodeStrict (.uint 1) (encode (.uint 1) ⟨200, by decide⟩)) =
    some ⟨200, by decide⟩ := by native_decide

example : (decodeStrict .bytes (encode .bytes ⟨"hi".toUTF8, by native_decide⟩)) =
    some ⟨"hi".toUTF8, by native_decide⟩ := by native_decide

-- `address` moves its 20 bytes rather than its value in both directions
-- (twelve zero bytes, then the address), so the round trip is exercised at
-- full width, where the old path built a bignum.
example : (decodeStrict .address
    (encode .address ⟨((List.range 20).map (fun i => UInt8.ofNat (i + 1))).toByteArray,
      by decide⟩)) =
    some ⟨((List.range 20).map (fun i => UInt8.ofNat (i + 1))).toByteArray, by decide⟩ := by
  native_decide

-- The guard is the twelve leading bytes being zero, which is what
-- `decodeAddress_eq_window` proves the `< 2 ^ 160` bound to be.  A word with
-- the byte immediately above the address set is non-canonical and rejected —
-- the tightest case, since byte 12 onwards is payload and may be anything.
example : decodeStrict .address
    (List.replicate 11 (0 : UInt8) ++ [1] ++ List.replicate 20 7).toByteArray
      = none := by native_decide

example : (decodeStrict .address
    ((List.replicate 12 (0 : UInt8) ++ List.replicate 20 0xff).toByteArray)).isSome := by
  native_decide

example : IsCanonical .bool (encode .bool true) := by native_decide

example : (encode .bool true).data.toList = Spec.encode .bool true := by
  simp [ValBA.toList, EvmAbi.Codec.data_toList_encode]

/-! ### …and the same properties by theorem

The instances above are computed; these are the runtime capstones applied, so
they hold for *every* value. -/

example (v : ValBA (.uint 1)) (hb : (encode (.uint 1) v).size < 2 ^ 256) :
    decodeStrict (.uint 1) (encode (.uint 1) v) = some v :=
  decodeStrict_encode (.uint 1) v hb

example (v : ValBA specSamTy) (hb : (encode specSamTy v).size < 2 ^ 256) :
    decodeStrict specSamTy (encode specSamTy v) = some v :=
  decodeStrict_encode specSamTy v hb

example (ba : ByteArray) (v : ValBA specSamTy) (h : decodeStrict specSamTy ba = some v) :
    encode specSamTy v = ba :=
  encode_of_decodeStrict specSamTy ba v h

example (ba : ByteArray) (hb : ba.size < 2 ^ 256) :
    IsCanonical specSamTy ba ↔ ∃ v, encode specSamTy v = ba :=
  isCanonical_iff specSamTy ba hb

example (v w : ValBA specSamTy) (h : ValBA.toList specSamTy v = ValBA.toList specSamTy w) :
    v = w :=
  ValBA.toList_injective specSamTy h

/-! ## The ABI compiler (`EvmAbi.Compile.Meta`)

`abi_encoder` / `abi_decoder` / `abi_codec` emit a codec specialised to one
type, plus the theorems that it agrees with `encode` / `decodeStrict`.  The
vectors below are the same three the spec-vector section checks — encoded here
by *compiled* code, so the compiler is held to the published bytes, not merely
to the generic encoder. -/

open EvmAbi.Compile.Meta

abi_codec samArgs "sam(bytes, bool, uint256[])"
abi_encoder fArgs "f(uint256, uint32[], bytes10, bytes)"
abi_encoder gArgs "(uint256[][], string[])"

def samArgsVal : ValBA samArgs.ty :=
  (⟨⟨#[0x64, 0x61, 0x76, 0x65]⟩, by decide⟩, true,
    ⟨[⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], by decide⟩, ())

def fArgsVal : ValBA fArgs.ty :=
  (⟨0x123, by decide⟩,
    ⟨[⟨0x456, by decide⟩, ⟨0x789, by decide⟩], by decide⟩,
    ⟨⟨#[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x30]⟩, by decide⟩,
    ⟨⟨#[0x48, 0x65, 0x6c, 0x6c, 0x6f, 0x2c, 0x20, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x21]⟩,
      by decide⟩, ())

def gArgsVal : ValBA gArgs.ty :=
  (⟨[⟨[⟨1, by decide⟩, ⟨2, by decide⟩], by decide⟩, ⟨[⟨3, by decide⟩], by decide⟩], by decide⟩,
    ⟨[⟨"one", by native_decide⟩, ⟨"two", by native_decide⟩, ⟨"three", by native_decide⟩],
      by decide⟩, ())

-- byte-exact against the specification vectors
example : (samArgs.encode samArgsVal).data.toList = specSamBytes := by native_decide
example : (fArgs fArgsVal).data.toList = specFBytes := by native_decide
example : (gArgs gArgsVal).data.toList = specGBytes := by native_decide

-- …and the compiled encoders are the generic one, by theorem: no computation,
-- every value.  This is what the command proves as it emits the code.
example (v : ValBA samArgs.ty) : samArgs.encode v = encode samArgs.ty v := samArgs.encode_eq v
example (v : ValBA gArgs.ty) : gArgs v = encode gArgs.ty v := gArgs_eq v

-- the verified roundtrip transports to compiled output for free
example (v : ValBA fArgs.ty) (hb : (fArgs v).size < 2 ^ 256) :
    decodeStrict fArgs.ty (fArgs v) = some v := fArgs_decodeStrict v hb

example : (decodeStrict gArgs.ty (gArgs gArgsVal)).isSome := by native_decide

-- every clause of the type grammar goes through the compiler
abi_codec allTys "(uint8, int64, bool, address, bytes4, bytes, string, (bool, bytes)[2],
  uint16[][], (address, (uint256, bytes)))"

example (v : ValBA allTys.ty) : allTys.encode v = encode allTys.ty v := allTys.encode_eq v

def allTysVal : ValBA allTys.ty :=
  (⟨7, by decide⟩, ⟨-9, by decide⟩, false,
    ⟨((List.replicate 18 (0 : UInt8) ++ [0xbe, 0xef] : List UInt8)).toByteArray, by decide⟩,
    ⟨⟨#[1, 2, 3, 4]⟩, by decide⟩, ⟨⟨#[9, 9]⟩, by decide⟩, ⟨"hi", by native_decide⟩,
    ⟨[(true, ⟨⟨#[1]⟩, by decide⟩, ()), (false, ⟨⟨#[]⟩, by decide⟩, ())], by decide⟩,
    ⟨[⟨[⟨1, by decide⟩], by decide⟩], by decide⟩,
    (⟨((List.replicate 18 (0 : UInt8) ++ [0xca, 0xfe] : List UInt8)).toByteArray, by decide⟩, (⟨5, by decide⟩, ⟨⟨#[7, 7, 7]⟩, by decide⟩, ()), ()), ())

example : allTys.encode allTysVal == encode allTys.ty allTysVal := by native_decide
example : (decodeStrict allTys.ty (allTys.encode allTysVal)).isSome := by native_decide

-- a leaf type compiles too (the root need not be compound)
abi_encoder justBytes "bytes"

example : (justBytes ⟨⟨#[1, 2]⟩, by decide⟩).data.toList =
    encodeBytes [1, 2] := by native_decide

/-! ### the decoder side

`abi_decoder` compiles the strict decoder, `abi_codec` both directions.  The
compiled decoder *is* `decodeStrict` (that is `_eq`), so it accepts exactly
the canonical buffers — the negative vectors below are the same ones the
strictness section rejects. -/

-- the compiled decoder reads the specification's own vector
example : (samArgs.decodeStrict specSamBytes.toByteArray).isSome := by native_decide

-- and rejects what `decodeStrict` rejects: trailing garbage, …
example : (samArgs.decodeStrict (specSamBytes ++ [0]).toByteArray).isSome = false := by native_decide

-- … a truncated buffer, …
example : (samArgs.decodeStrict (specSamBytes.take 64).toByteArray).isSome = false := by native_decide

-- … and a non-canonical offset word (the `bytes` tail claimed one word early)
example : (samArgs.decodeStrict
    ((encodeUint 0x40 ++ specSamBytes.drop 32).toByteArray)).isSome = false := by native_decide

-- compiled encoder in, compiled decoder out, by computation …
example : (allTys.decodeStrict (allTys.encode allTysVal)).isSome := by native_decide

-- … and by theorem, for every value
example (v : ValBA samArgs.ty) (hb : (samArgs.encode v).size < 2 ^ 256) :
    samArgs.decodeStrict (samArgs.encode v) = some v := samArgs.roundtrip v hb

example (ba : ByteArray) : samArgs.decodeStrict ba = decodeStrict samArgs.ty ba :=
  samArgs.decodeStrict_eq ba

example (ba : ByteArray) (v : ValBA samArgs.ty) (h : samArgs.decodeStrict ba = some v) :
    encode samArgs.ty v = ba := samArgs.decodeStrict_uniq ba v h

-- the prefix decoder and the canonicity predicate are compiled too, and are
-- their `EvmAbi` counterparts by theorem
example (ba : ByteArray) : samArgs.decode ba = decode samArgs.ty ba := samArgs.decode_eq ba

example (ba : ByteArray) : samArgs.isCanonical ba = true ↔ IsCanonical samArgs.ty ba :=
  samArgs.isCanonical_eq ba

example : samArgs.isCanonical specSamBytes.toByteArray := by native_decide
example : samArgs.isCanonical (specSamBytes ++ [0]).toByteArray = false := by native_decide

-- on a canonical buffer the prefix decoder consumes all of it, which is
-- exactly why the strict one accepts it
example : (samArgs.decode specSamBytes.toByteArray).map (·.2) =
    some specSamBytes.length := by native_decide

abi_decoder justBytesDec "bytes"

example : (justBytesDec (encode .bytes ⟨⟨#[1, 2]⟩, by decide⟩)).isSome := by native_decide

/-! ### the command's own failure paths

A string that is not an ABI type is a compile-time error *at the string*, and
nothing is emitted — the mistake cannot reach a generated encoder. -/

/-- error: abi_encoder: not an ABI type or signature: nonsense -/
#guard_msgs in
abi_encoder notAType "nonsense"

/-- error: abi_decoder: not an ABI type or signature: uint7 -/
#guard_msgs in
abi_decoder unalignedWidth "uint7"

/-- error: abi_codec: not an ABI type or signature: (uint256, ) -/
#guard_msgs in
abi_codec trailingComma "(uint256, )"

/-! ### the trace flag

`abi_codec foo "…" trace` prints each specialised definition and its correctness
theorem as the emitter writes it.  The transcript below is the compiler's whole output for a one-field
tuple — pinned here so any change to the generated code (or to the flag)
fails the suite instead of silently drifting.  Read it as the emitter's
product: `Acc.start 32` is the head size folded to a numeral, `static`/`dyn`
are the static/dynamic decision made once per component, and each theorem is
exactly the `EvmAbi.Compile` clause lemmas applied to the sub-nodes' theorems.

The `#guard_msgs` wrapper *consumes* these messages — that is what makes this
a pinned test rather than noise in the build.  To see the same transcript
live, run the flag in a scratch file:

```lean
import EvmAbi.Compile.Meta
open EvmAbi.Compile.Meta

abi_codec tiny "(bool)" trace
```

`lake env lean scratch.lean` prints it to stdout (the flag emits a `logInfo`
message, which also appears in VS Code's Lean Messages panel). -/

/--
info: ┌─ emitted tiny.put
│def tiny.put : EvmAbi.ValBA (EvmAbi.Ty.tuple EvmAbi.Ty.bool (@List.nil EvmAbi.Ty)) → EvmAbi.Builder := fun v =>
  ((EvmAbi.Compile.Acc.start 32).static (EvmAbi.putBool (v).1)).finish
│theorem tiny.put_denotes : EvmAbi.Compile.Denotes (EvmAbi.Ty.tuple EvmAbi.Ty.bool (@List.nil EvmAbi.Ty)) tiny.put :=
  by
  intro v
  refine EvmAbi.Compile.toList_tuple _ ?_
  simp only [EvmAbi.Compile.partsOfTupleBA_cons, EvmAbi.Compile.partsOfTupleBA_nil]
  exact (EvmAbi.Compile.Acc.start_inv 32).static (by decide) (EvmAbi.Compile.denotes_bool (v).1)
---
info: ┌─ emitted tiny.read
│def tiny.read : ByteArray → Nat → Option (EvmAbi.ValBA (EvmAbi.Ty.tuple EvmAbi.Ty.bool (@List.nil EvmAbi.Ty)) × Nat) :=
  EvmAbi.Compile.Decode.readTuple 32
    (EvmAbi.Compile.Decode.cons EvmAbi.Compile.Decode.elemStatic EvmAbi.Compile.Decode.readBool
      EvmAbi.Compile.Decode.consNil)
│theorem tiny.read_reads :
    EvmAbi.Compile.Decode.Reads (EvmAbi.Ty.tuple EvmAbi.Ty.bool (@List.nil EvmAbi.Ty)) tiny.read :=
  EvmAbi.Compile.Decode.reads_tuple rfl
    (EvmAbi.Compile.Decode.cons_eq (EvmAbi.Compile.Decode.elemStatic_eq (by decide) EvmAbi.Compile.Decode.reads_bool)
      EvmAbi.Compile.Decode.consNil_eq)
-/
#guard_msgs in
abi_codec tiny "(bool)" trace

/-! ### compiled codecs reduce in the kernel

`encode` is well-founded-recursive over `Ty`, so the kernel cannot evaluate it:
`decide +kernel` on a concrete encoding gets stuck at the `Decidable` instance.
That is why checking a concrete encoding *downstream* — in an audit that wants
to stay on the base axioms, with no `native_decide` — has needed a fuel-indexed
mirror of the encoder to rewrite through first.

A compiled codec needs none: for a fixed type it is a chain of machine
instructions with no recursion in it, so the kernel walks it, and `_eq` carries
the result back to `encode`.  The vector below is the canonical ERC-20 call. -/

abi_codec erc20Transfer "transfer(address to, uint256 amount)"

/-- `transfer(0x0102…14, 1000)`. -/
def erc20TransferVal : ValBA erc20Transfer.ty :=
  (⟨((List.range 20).map (fun i => UInt8.ofNat (i + 1))).toByteArray, by decide⟩, ⟨1000, by decide⟩, ())

/-- The 64-byte argument region: the address right-aligned in a word, then the
amount — evaluated by the kernel, on base axioms. -/
theorem erc20Transfer_bytes :
    (erc20Transfer.encode erc20TransferVal).data.toList =
      (List.replicate 12 0 ++ (List.range 20).map (fun i => UInt8.ofNat (i + 1))) ++
        (List.replicate 30 0 ++ [0x03, 0xe8]) := by
  decide +kernel

/-- …and the same fact about the *generic* encoder, which the kernel never
unfolds: the compiled encoder is evaluated, `encode_eq` transports. -/
theorem erc20Transfer_bytes_generic :
    (encode erc20Transfer.ty erc20TransferVal).data.toList =
      (List.replicate 12 0 ++ (List.range 20).map (fun i => UInt8.ofNat (i + 1))) ++
        (List.replicate 30 0 ++ [0x03, 0xe8]) := by
  rw [← erc20Transfer.encode_eq erc20TransferVal]
  exact erc20Transfer_bytes

/-- The compiled *decoder* reduces in the kernel too, so a downstream check can
evaluate a decode rather than only rewrite through the roundtrip theorem. -/
theorem erc20Transfer_decodes :
    (erc20Transfer.decodeStrict (erc20Transfer.encode erc20TransferVal)).isSome := by
  decide +kernel

/-! ## the streaming encoder against the builder

`encode_eq_fast` proves the two equal for every value, and a wrong size
formula fails to typecheck — the definitions are covered.  What is not is the
compile step: `@[csimp]` swapping in what was proved.  So run both, on the
shapes whose arms differ. -/

/-- The streamed `encode` and `Spec.encodeByteArray`, which runs the builder,
produce the same bytes. -/
private def streamsLikeBuilder (t : Ty) (v : ValBA t) : Bool :=
  encode t v == Spec.encodeByteArray t (ValBA.toList t v)

/-- `bool[]` and `address[]` no longer build a `UInt256`; a negative `int[]`
has a two's complement just under `2 ^ 256`, so it takes `emitUintWord`'s
fallback. -/
example : streamsLikeBuilder (.array .bool) ⟨[true, false, true, true], by decide⟩ := by
  native_decide

example : streamsLikeBuilder (.array .address)
    ⟨[⟨(List.replicate 18 (0 : UInt8) ++ [0xbe, 0xef]).toByteArray, by decide⟩,
      ⟨((List.range 20).map (fun i => UInt8.ofNat (i + 1))).toByteArray, by decide⟩],
     by decide⟩ := by native_decide

example : streamsLikeBuilder (.array (.int 8))
    ⟨[⟨-1, by decide⟩, ⟨-1000, by decide⟩, ⟨5, by decide⟩], by decide⟩ := by native_decide

/-- A static array nested in a dynamic value is sized through the size tree,
by `vs.length * staticSize t` — which a one-element array cannot tell from a
constant, so this one has three. -/
example : streamsLikeBuilder (.tuple .bytes [.array (.uint 32)])
    (⟨⟨#[1, 2, 3]⟩, by decide⟩,
     ⟨[⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩], by decide⟩, ()) := by native_decide

/-- `string[]` measures by `utf8ByteSize` and materialises `toUTF8` only in
the tail. -/
example : streamsLikeBuilder (.array .string)
    ⟨[⟨"", by native_decide⟩, ⟨"hi", by native_decide⟩,
      ⟨"héllo wörld", by native_decide⟩], by decide⟩ := by native_decide

/-- A payload that fills its word skips the padding run; one that does not
takes it; and the empty containers are every walker's base case. -/
example : streamsLikeBuilder (.array .bytes)
    ⟨[⟨⟨Array.replicate 32 7⟩, by decide⟩, ⟨⟨#[1, 2, 3]⟩, by decide⟩,
      ⟨⟨#[]⟩, by decide⟩], by decide⟩ := by native_decide

example : streamsLikeBuilder (.array .bytes) ⟨[], by decide⟩ := by native_decide

example : streamsLikeBuilder (.array (.uint 32)) ⟨[], by decide⟩ := by native_decide

/-! ## the swapped decoder against the specification

`decodeBAValFast_eq_spec` proves the offset walker and the specification
composition equal for every type, and `decodeBAValFast_eq` folds that into
"the walker *is* the definition"; the compile step — the `@[csimp]` swap
`decodeBAVal_eq_fused`, which is what compiled code acts on — is what these
rows run.  `decode` counts the bytes the
runtime decoder consumed and `Spec.decode` the bytes the specification consumed
on the same buffer, so a fused `uint` arm that stops at the wrong place, or a
payload read that skips its padding, shows up here. -/

/-- The runtime decoder's consumed-byte count against the specification's, on
the same buffer. -/
private def decodesLikeSpec (t : Ty) (ba : ByteArray) : Bool :=
  (decode t ba).map (fun p => p.2) == (Spec.decode t ba.data.toList).map (fun p => p.2.1)

/-- The fused `uint` array arm at a width where every word is in range, and the
generic arm below it. -/
example : decodesLikeSpec (.array (.uint 32))
    (encode (.array (.uint 32)) ⟨[⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩], by decide⟩) := by
  native_decide

example : decodesLikeSpec (.array (.uint 8))
    (encode (.array (.uint 8)) ⟨[⟨1, by decide⟩, ⟨255, by decide⟩], by decide⟩) := by
  native_decide

/-- A payload that fills its word skips the padding run; one that does not
takes it; and the empty containers are every walker's base case. -/
example : decodesLikeSpec (.array .bytes)
    (encode (.array .bytes)
      ⟨[⟨⟨Array.replicate 32 7⟩, by decide⟩, ⟨⟨#[1, 2, 3]⟩, by decide⟩,
        ⟨⟨#[]⟩, by decide⟩], by decide⟩) := by native_decide

example : decodesLikeSpec (.array (.uint 32)) (encode (.array (.uint 32)) ⟨[], by decide⟩) := by
  native_decide

/-- `string` decodes through the UTF-8 check, and a nested dynamic value
through the head/tail cursors. -/
example : decodesLikeSpec (.tuple .bytes [.array (.uint 32)])
    (encode (.tuple .bytes [.array (.uint 32)])
      (⟨⟨#[1, 2, 3]⟩, by decide⟩,
       ⟨[⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩], by decide⟩, ())) := by native_decide

example : decodesLikeSpec (.array .string)
    (encode (.array .string)
      ⟨[⟨"", by native_decide⟩, ⟨"hi", by native_decide⟩,
        ⟨"héllo wörld", by native_decide⟩], by decide⟩) := by native_decide

/-! ### the strict swap

`decodeStrictBA_eq_fast` is the other `@[csimp]` swap.  Its exact-consumption
check (`n = ba.size`) is a branch `decodesLikeSpec` never reaches, so it gets
its own rows: the runtime strict decoder against the specification on a
canonical encoding, and trailing garbage, which only that branch rejects. -/

/-- The strict runtime decoder against the specification on the same encoding:
the same value, not merely the same success bit.  Compared under
`ValBA.toList` — `t.Val`'s payloads are lists and strings, so it is decidable
where `ValBA`'s `ByteArray` payloads are not. -/
private def strictLikeSpec (t : Ty) [DecidableEq t.Val] (v : ValBA t) : Bool :=
  decide ((decodeStrict t (encode t v)).map (ValBA.toList t)
    = Spec.decodeStrict t (encode t v).data.toList)

/-- The fused `uint` array arm, behind the strict wrapper. -/
example : strictLikeSpec (.array (.uint 32))
    ⟨[⟨7, by decide⟩, ⟨8, by decide⟩], by decide⟩ := by native_decide

/-- A payload that fills its word and one that does not, so both padding arms
are read and then checked against the byte count. -/
example : strictLikeSpec (.array .bytes)
    ⟨[⟨⟨#[1, 2, 3]⟩, by decide⟩, ⟨⟨Array.replicate 32 7⟩, by decide⟩], by decide⟩ := by
  native_decide

/-- Trailing garbage: rejected by the exact-consumption check. -/
example : (decodeStrict (.uint 32) ((encode (.uint 32) ⟨7, by decide⟩).push 0)).isNone := by
  native_decide

example :
    (decodeStrict (.array (.uint 32))
      (((encode (.array (.uint 32)) ⟨[⟨7, by decide⟩], by decide⟩).push 0).push 0)).isNone := by
  native_decide

/-! ## the swapped encoder against the specification

`encode` is the specification composition and `encode_eq_fast` swaps the
streaming `encodeFast` in for compiled code; the rows below run the compiled
encoder — under `#eval` / `native_decide`, so the swap fires — against
`Spec.encode`, which the kernel evaluates from the definition.  A fused arm
that writes the length word, an offset or a padding run differently shows up
here and nowhere in the proofs, which are stated over the definition. -/

/-- The compiled encoder against the specification encoder of the same value,
compared as bytes (`ValBA`'s payloads are `ByteArray`s and have no
`DecidableEq`, so the comparison goes through the denotation). -/
private def encodesLikeSpec (t : Ty) (v : ValBA t) : Bool :=
  decide ((encode t v).data.toList = Spec.encode t (ValBA.toList t v))

/-- A static type: no head/tail layout, one word out of the buffer. -/
example : encodesLikeSpec (t := .uint 32) ⟨7, by decide⟩ := by native_decide

example : encodesLikeSpec (t := .uint 32) ⟨UInt256.ofNat (2 ^ 200 + 12345), by decide⟩ := by
  native_decide

/-- A static tuple: the straight-line several-word arm. -/
example : encodesLikeSpec (t := .tuple .bool [.address, .bytesN 4])
    (true, ⟨((List.range 20).map (fun i => UInt8.ofNat (i + 1))).toByteArray, by decide⟩,
     ⟨[1, 2, 3, 4].toByteArray, by decide⟩, ()) := by native_decide

/-- A dynamic component: the length word, the payload and the padding run.
One payload fills its word and one does not, so both padding arms are hit. -/
example : encodesLikeSpec (t := .bytes) ⟨[].toByteArray, by decide⟩ := by native_decide

example : encodesLikeSpec (t := .bytes) ⟨(List.replicate 32 7).toByteArray, by decide⟩ := by
  native_decide

-- `[1, 2, 3]` pads by 29, `[0, 2, 3]` writes a leading zero byte that a
-- shift would lose, and 31 bytes pads by one.
example : encodesLikeSpec (t := .bytes) ⟨[1, 2, 3].toByteArray, by decide⟩ := by native_decide

example : encodesLikeSpec (t := .bytes) ⟨[0, 2, 3].toByteArray, by decide⟩ := by native_decide

example : encodesLikeSpec (t := .bytes) ⟨(List.replicate 31 7).toByteArray, by decide⟩ := by
  native_decide

example : encodesLikeSpec (t := .string) ⟨"héllo wörld", by native_decide⟩ := by native_decide

/-- A dynamic array: the element loop, the offset words and the tail section. -/
example : encodesLikeSpec (t := .array .bool)
    ⟨[true, false, true, true], by decide⟩ := by native_decide

example : encodesLikeSpec (t := .array .bytes)
    ⟨[⟨(List.replicate 32 7).toByteArray, by decide⟩, ⟨[1, 2, 3].toByteArray, by decide⟩,
      ⟨[].toByteArray, by decide⟩], by decide⟩ := by native_decide

example : encodesLikeSpec (t := .array .string)
    ⟨[⟨"", by native_decide⟩, ⟨"hi", by native_decide⟩,
      ⟨"héllo wörld", by native_decide⟩], by decide⟩ := by native_decide

example : encodesLikeSpec (t := .array (.uint 32))
    ⟨[⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩], by decide⟩ := by native_decide

example : encodesLikeSpec (t := .array (.uint 32)) ⟨[], by decide⟩ := by native_decide

/-- A tuple mixing static and dynamic components: both cursors in one value. -/
example : encodesLikeSpec (t := .tuple .bytes [.array (.uint 32)])
    (⟨[1, 2, 3].toByteArray, by decide⟩,
     ⟨[⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩], by decide⟩, ()) := by native_decide

example : encodesLikeSpec (t := .tuple (.uint 8) [.string, .bool, .bytes])
    (⟨200, by decide⟩, ⟨"héllo", by native_decide⟩, true,
     ⟨(List.replicate 32 9).toByteArray, by decide⟩, ()) := by native_decide

/-- …and the definition's own equality, which is what the swap is stated
against: `encode` reduces to `Spec.encode` packed, so this is the kernel's
`rfl` and not the swap. -/
example (v : ValBA (.array .bytes)) :
    encode (.array .bytes) v = (Spec.encode (.array .bytes) (ValBA.toList (.array .bytes) v)).toByteArray :=
  encode_eq (.array .bytes) v

end EvmAbi
