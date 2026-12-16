import Binary.UInt256
import EvmAbi.Word
import EvmAbi.Builder
import EvmAbi.Prefix

/-!
# EvmAbi.Static

Static primitive ABI types (roadmap node 4): `uintM`, `intM`, `bool`,
`address`, `bytesN`.

Every static value occupies exactly one 32-byte word, so encodings land on
the word layer (`EvmAbi.Word`) and the roundtrips follow from `natAt_append`.
Decoders are total `Option`-valued functions; the `bool` and `bytesN`
decoders are *strict* — non-canonical words are rejected with `none`.
-/

namespace EvmAbi

open Binary

/-! ## uintM -/

/-- Encode an unsigned integer as a 32-byte big-endian word
(`uintM` for every `M ≤ 256`; out-of-range values wrap mod `2^256`). -/
def encodeUint (n : Nat) : List UInt8 := bytesOfWord (UInt256.ofNat n)

@[simp] theorem length_encodeUint (n : Nat) : (encodeUint n).length = 32 :=
  length_bytesOfWord _

/-- Decode the word at offset 0 as a natural number. -/
def decodeUint (buf : List UInt8) : Option Nat := natAt buf 0

/-- **Roundtrip**: decode after encode is the identity below `2^256`. -/
theorem decodeUint_encodeUint (h : n < 2 ^ 256) :
    decodeUint (encodeUint n) = some n := by
  have e := natAt_append ([] : List UInt8) [] (UInt256.ofNat n) 0 (by simp)
  simp only [List.nil_append, List.append_nil] at e
  have hn : (UInt256.ofNat n).toNat = n := by
    rw [UInt256.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  unfold decodeUint encodeUint
  rw [e, hn]

/-! ## intM -/

/-- Encode a signed integer as two's complement in a 32-byte word. -/
def encodeInt (i : Int) : List UInt8 :=
  encodeUint (if 0 ≤ i then i.toNat else 2 ^ 256 - (-i).toNat)

/-- Decode a word as a signed integer (two's complement). -/
def decodeInt (buf : List UInt8) : Option Int :=
  (decodeUint buf).map fun (n : Nat) =>
    if n < 2 ^ 255 then (n : Int) else (n : Int) - 2 ^ 256

/-- The `M`-bit two's-complement value bounds fit inside the full
256-bit range, so the `M`-bit encoding decodes back through the 256-bit
word decoder.  Shared by `decodeInt_encodeInt` and the `intPrefix` codec. -/
theorem intM_bounds_lt_255 {M : Nat} (hM0 : 0 < M) (hM : M ≤ 256)
    (hl : -(2 ^ (M - 1)) ≤ i) (hu : i < 2 ^ (M - 1)) :
    -(2 : Int) ^ 255 ≤ i ∧ i < (2 : Int) ^ 255 := by
  have hb : (2 : Int) ^ (M - 1) ≤ 2 ^ 255 := by
    have e : (2 : Int) ^ (M - 1) = ((2 ^ (M - 1) : Nat) : Int) :=
      (Int.natCast_pow 2 (M - 1)).symm
    have hle : (2 : Nat) ^ (M - 1) ≤ 2 ^ 255 :=
      Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    rw [e]; exact Int.ofNat_le.mpr hle
  constructor <;> omega

/-- **Roundtrip for `intM`**: decode after encode is the identity in range. -/
theorem decodeInt_encodeInt {M : Nat} (hM0 : 0 < M) (hM : M ≤ 256)
    (hl : -(2 ^ (M - 1)) ≤ i) (hu : i < 2 ^ (M - 1)) :
    decodeInt (encodeInt i) = some i := by
  obtain ⟨hlb, hub⟩ := intM_bounds_lt_255 (M := M) hM0 hM hl hu
  by_cases hi : 0 ≤ i
  · grind [encodeInt, decodeInt, decodeUint_encodeUint, Int.toNat_of_nonneg]
  · grind [encodeInt, decodeInt, decodeUint_encodeUint]

/-! ## bool -/

/-- Encode a boolean as `0` / `1` in a 32-byte word. -/
def encodeBool (b : Bool) : List UInt8 := encodeUint (if b then 1 else 0)

/-- Strict boolean decoder: any word other than `0` and `1` is rejected. -/
def decodeBool (buf : List UInt8) : Option Bool :=
  match decodeUint buf with
  | some 0 => some false
  | some 1 => some true
  | _      => none

/-! ## address -/

/-- EVM `address`: 20 raw bytes, ABI-encoded exactly like `uint160`
(right-aligned in the word). -/
def encodeAddress (a : List UInt8) : List UInt8 := encodeUint (decodeBEU a)

/-- Decode an address word: read the 160-bit value and re-expand it to its
canonical 20-byte big-endian representation. -/
def decodeAddress (buf : List UInt8) : Option (List UInt8) :=
  match decodeUint buf with
  | some n => if _ : n < 2 ^ 160 then some (encodeBEU 20 n) else none
  | none => none

/-! ## bytesN -/

/-- Encode fixed-size bytes (`bytesN`): left-aligned, right zero-padded
to 32 bytes. -/
def encodeBytesN (bs : List UInt8) : List UInt8 := bs ++ List.replicate (32 - bs.length) 0

theorem length_encodeBytesN (h : bs.length ≤ 32) : (encodeBytesN bs).length = 32 := by
  grind [encodeBytesN]

/-- Prefix-tolerant `bytesN` decoder: reads the 32-byte word at the front of
the buffer; the payload is its first `n` bytes and the rest of the *word*
must be zero padding.  Anything beyond the word is ignored, so the decoder
composes inside a head section (strictness is a separate concern). -/
def decodeBytesN (n : Nat) (buf : List UInt8) : Option (List UInt8) :=
  if ((buf.take 32).take n).length = n ∧ (buf.take 32).drop n = List.replicate (32 - n) 0 then
    some ((buf.take 32).take n)
  else none

/-- A successful `decodeBytesN` yields exactly `n` bytes. -/
theorem decodeBytesN_length {n : Nat} {buf bs : List UInt8}
    (h : decodeBytesN n buf = some bs) : bs.length = n := by
  unfold decodeBytesN at h
  grind

/-! ## Prefix codecs

Each standard atom is a `PrefixCodec` (`EvmAbi.Prefix`): its decoder reads
the 32-byte word at the front and ignores the rest, so the suffix-tolerant
read-backs (`decodeUint_append` and friends) are all the generic
`PrefixCodec.roundtrip_append` rather than a hand-written argument over the
word layer.  What stays per atom is only the three obligations of the
structure: `dec_take` (locality), `enc_length` (the encoder's width) and
`dec_enc` (the plain roundtrip).

The two locality facts worth stating on their own are `decodeUint_take` —
the word decoder is where `uint`, `int`, `bool` and `address` get their
locality from — and `decodeBytesN_take`, whose locality does not depend on
the width `n`.  The remaining atoms' locality is a one-line `grind` and
is written inline at the codec that uses it. -/

/-- **Prefix locality of the word decoder**: `decodeUint` reads at most the
first 32 bytes, so anything appended past the word is invisible to it.
Every suffix-tolerant read-back built on `decodeUint` (`uint`, `int`,
`bool`, `address`) reduces to this via `PrefixCodec.roundtrip_append`. -/
theorem decodeUint_take (buf : List UInt8) :
    decodeUint buf = decodeUint (buf.take 32) := by
  simp only [decodeUint]
  grind [natAt, wordAt]

/-- **`decodeBytesN` is width-independent**: it reads at most the first word
whatever `n` is. -/
theorem decodeBytesN_take (n : Nat) (buf : List UInt8) :
    decodeBytesN n buf = decodeBytesN n (buf.take 32) := by
  grind [decodeBytesN]

/-- The `uintM` codec, at the full 256-bit bound `decodeUint` promises —
the per-width bound is applied by the `Ty`-level decoder on top. -/
def uintPrefix : PrefixCodec Nat where
  size := 32
  P n := n < 2 ^ 256
  enc := encodeUint
  dec := decodeUint
  dec_take := decodeUint_take
  enc_length := fun n _ => length_encodeUint n
  dec_enc := fun _ h => decodeUint_encodeUint h

/-- The `intM` codec, likewise at the full 256-bit (signed) range.  The
width hypotheses are the ones the range in `P` is expressed over. -/
def intPrefix (M : Nat) (hM0 : 0 < M) (hM : M ≤ 256) : PrefixCodec Int where
  size := 32
  P i := -((2 ^ (M - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (M - 1) : Nat) : Int)
  enc := encodeInt
  dec := decodeInt
  dec_take := fun buf => by simp only [decodeInt]; rw [decodeUint_take]
  enc_length := fun _ _ => by simp [encodeInt]
  dec_enc := fun i h => decodeInt_encodeInt hM0 hM h.1 h.2

/-- The `bool` codec. -/
def boolPrefix : PrefixCodec Bool where
  size := 32
  P _ := True
  enc := encodeBool
  dec := decodeBool
  dec_take := fun buf => by grind [decodeBool, decodeUint_take]
  enc_length := fun _ _ => by simp [encodeBool]
  dec_enc := fun b _ => by cases b <;> simp [encodeBool, decodeBool, decodeUint_encodeUint]

/-- The `address` codec: 20 raw bytes, encoded in a word. -/
def addressPrefix : PrefixCodec (List UInt8) where
  size := 32
  P a := a.length = 20
  enc := encodeAddress
  dec := decodeAddress
  dec_take := fun buf => by grind [decodeAddress, decodeUint_take]
  enc_length := fun _ _ => by simp [encodeAddress]
  dec_enc := fun a h => by
    unfold decodeAddress encodeAddress
    have hn : Binary.decodeBEU a < 2 ^ 160 := by
      simpa [h, show 256 ^ 20 = 2 ^ 160 by decide] using Binary.decodeBEU_lt a
    have hlt256 : Binary.decodeBEU a < 2 ^ 256 :=
      Nat.lt_of_lt_of_le hn (by decide)
    rw [decodeUint_encodeUint hlt256]
    simp [hn, show Binary.encodeBEU 20 (Binary.decodeBEU a) = a by
      simpa [h] using (Binary.encodeBEU_decodeBEU a)]

/-- The `bytesN n` codec: `n` raw bytes, left-aligned in a word.  The width
must be legal (`n ≤ 32`), which the caller carries as a hypothesis — `Ty`
keeps `bytesN` widths in `Width` for the same reason. -/
def bytesNPrefix (n : Nat) (h32 : n ≤ 32) : PrefixCodec (List UInt8) where
  size := 32
  P bs := bs.length = n
  enc := encodeBytesN
  dec := decodeBytesN n
  dec_take := decodeBytesN_take n
  enc_length := fun bs h => by
    simp [encodeBytesN, List.length_append, List.length_replicate]
    omega
  dec_enc := fun bs h => by
    unfold decodeBytesN encodeBytesN
    have hlen : (bs ++ List.replicate (32 - bs.length) 0).length = 32 := by
      rw [List.length_append, List.length_replicate]; omega
    have htk := take_append_of_length
      (xs := bs ++ List.replicate (32 - bs.length) 0) (ys := []) hlen
    rw [List.append_nil] at htk
    rw [htk, take_append_of_length h, drop_append_of_length h, ite_eq_left ⟨h, by rw [h]⟩]

/-! ## Builder form (roadmap node 9)

The same primitives in builder form (`EvmAbi.Builder`): puts compose
with `Builder.append` in `O(1)` and materialize via `toList`, matching
the list-based API above through the `toList_*` lemmas.
-/

/-- The word encoding as a plain big-endian byte string.  `256 ^ 32 = 2 ^ 256`,
so a width-32 encoding truncates exactly where `UInt256` does;
`encodeBEU_mod_of_dvd` wants that as a divisibility. -/
theorem encodeUint_eq (n : Nat) : encodeUint n = encodeBEU 32 n := by
  have h : 256 ^ 32 ∣ 2 ^ 256 := by omega
  simp [encodeUint, bytesOfWord, UInt256.toBEBytes, UInt256.toNat_ofNat,
    UInt256.byteSize, UInt256.size, encodeBEU_mod_of_dvd h]

/-- A word's own two's-complement interpretation encodes back to its bytes:
`encodeInt` is just the `UInt256` word seen as a signed number. -/
theorem encodeInt_toInt (w : UInt256) : encodeInt w.toInt = bytesOfWord w := by
  have hwlt : w.toNat < 2 ^ 256 := by simpa [UInt256.size] using w.toNat_lt
  unfold encodeInt bytesOfWord UInt256.toBEBytes
  rw [encodeUint_eq]
  change encodeBEU 32 (if 0 ≤ w.toInt then w.toInt.toNat else 2 ^ 256 - (-w.toInt).toNat)
      = encodeBEU 32 w.toNat
  by_cases h : w.toNat < 2 ^ 255
  · have hpos : 0 ≤ w.toInt := by
      unfold UInt256.toInt
      rw [ite_eq_left h]
      exact Int.natCast_nonneg _
    have htoNat : w.toInt.toNat = w.toNat := by
      unfold UInt256.toInt
      rw [ite_eq_left h]
      simp
    rw [ite_eq_left hpos, htoNat]
  · have hneg : ¬ 0 ≤ w.toInt := by
      unfold UInt256.toInt
      rw [ite_eq_right h]
      omega
    have hmag : (-w.toInt).toNat = 2 ^ 256 - w.toNat := by
      unfold UInt256.toInt
      rw [ite_eq_right h]
      omega
    rw [ite_eq_right hneg, hmag]
    have hsub : 2 ^ 256 - (2 ^ 256 - w.toNat) = w.toNat := by omega
    rw [hsub]

/-- **An `address` word is twelve zeros and the address itself.**

`encodeAddress` is stated through the value (`encodeUint (decodeBEU a)`),
which reads the 20 bytes into a number so the encoder can write them back
out.  They come back unchanged: the value fits in 20 bytes, so the width-32
encoding is the width-20 encoding under twelve zero bytes, and the width-20
encoding of `decodeBEU a` is `a`.

The runtime encoder uses this to skip the round trip entirely -- see
`emitPrim`'s `.address` arm, which copies the bytes rather than rebuilding
them, and never touches a bignum even for a full 160-bit address. -/
theorem encodeAddress_eq (a : List UInt8) (h : a.length = 20) :
    encodeAddress a = List.replicate 12 0 ++ a := by
  have hlt : decodeBEU a < 256 ^ 20 := h ▸ decodeBEU_lt a
  have hback : encodeBEU 20 (decodeBEU a) = a := by
    rw [← h]; exact encodeBEU_decodeBEU a
  rw [encodeAddress, encodeUint_eq, show (32 : Nat) = 20 + 12 from rfl,
    encodeBEU_pad hlt 12, hback]

/-- Only the all-zero byte string decodes to zero. -/
theorem decodeBEU_replicate_zero (k : Nat) : decodeBEU (List.replicate k 0) = 0 := by
  rw [← encodeBEU_zero k]
  exact decodeBEU_encodeBEU (Nat.pow_pos (by decide))

/-- An address word splits at its twelfth byte: twelve bytes of leading
padding weighted by `256 ^ 20`, and the twenty the address occupies. -/
private theorem address_split {w : List UInt8} (h : w.length = 32) :
    decodeBEU w = decodeBEU (w.take 12) * 256 ^ 20 + decodeBEU (w.drop 12) := by
  have hd : (w.drop 12).length = 20 := by simp [h]
  rw [← hd, ← decodeBEU_append, List.take_append_drop]

/-- **A word holds an address exactly when its first twelve bytes are zero.**
The `< 2 ^ 160` bound the decoder checks is a statement about the value; this
says it is equally one about the bytes, which is what lets the runtime decoder
check it without building the value. -/
theorem address_zero_prefix_iff {w : List UInt8} (h : w.length = 32) :
    decodeBEU w < 2 ^ 160 ↔ w.take 12 = List.replicate 12 0 := by
  have hsplit := address_split h
  have hlt : decodeBEU (w.drop 12) < 256 ^ 20 := by
    have hd : (w.drop 12).length = 20 := by simp [h]
    have := decodeBEU_lt (w.drop 12); rwa [hd] at this
  have hpow : (256 : Nat) ^ 20 = 2 ^ 160 := by decide
  constructor
  · intro hb
    have hz : decodeBEU (w.take 12) = 0 := by rw [hpow] at hsplit hlt; omega
    have hrep := encodeBEU_decodeBEU (w.take 12)
    rw [hz, encodeBEU_zero] at hrep
    rw [← hrep]; simp [h]
  · intro hz
    rw [hz, decodeBEU_replicate_zero] at hsplit
    omega

/-- `decodeUint` reads the first word and nothing else. -/
theorem decodeUint_eq_window (buf : List UInt8) :
    decodeUint buf = if 32 ≤ buf.length then some (decodeBEU (buf.take 32)) else none := by
  rw [decodeUint, natAt, wordAt]
  by_cases hb : 32 ≤ buf.length
  · have hl : ((buf.drop (32 * 0)).take 32).length = 32 := by simp; omega
    rw [ite_eq_left hl, ite_eq_left hb]
    simp only [Option.map_some, Nat.mul_zero, List.drop_zero]
    rw [UInt256.toNat_ofBEBytes_of_length (by simpa using hl)]
  · have hl : ¬ ((buf.drop (32 * 0)).take 32).length = 32 := by simp; omega
    rw [ite_eq_right hl, ite_eq_right hb]; rfl

/-- **`decodeAddress` is a byte test and a slice.**  Both of the decoder's
steps -- the `< 2 ^ 160` guard and the `encodeBEU 20` re-expansion -- are
statements about the word's bytes, so a decoder that already holds the bytes
need not build the value at all.  `decodeAddressBAVal` is this equation. -/
theorem decodeAddress_eq_window (buf : List UInt8) :
    decodeAddress buf =
      if 32 ≤ buf.length ∧ (buf.take 32).take 12 = List.replicate 12 0 then
        some ((buf.take 32).drop 12)
      else none := by
  rw [decodeAddress, decodeUint_eq_window]
  by_cases hb : 32 ≤ buf.length
  · have h32 : (buf.take 32).length = 32 := by simp; omega
    have hd : ((buf.take 32).drop 12).length = 20 := by simp [h32]
    rw [ite_eq_left hb]
    dsimp only
    by_cases hz : (buf.take 32).take 12 = List.replicate 12 0
    · -- the guard holds, and the re-expansion returns the bytes it read
      have hsplit := address_split h32
      rw [hz, decodeBEU_replicate_zero, Nat.zero_mul, Nat.zero_add] at hsplit
      rw [dite_eq_left ((address_zero_prefix_iff h32).mpr hz), hsplit, ← hd,
        encodeBEU_decodeBEU, ite_eq_left ⟨hb, hz⟩]
    · rw [dite_eq_right (fun hc => hz ((address_zero_prefix_iff h32).mp hc)),
        ite_eq_right (fun h => hz h.2)]
  · rw [ite_eq_right hb]
    dsimp only
    rw [ite_eq_right (fun h => hb h.1)]

theorem toList_chunk_encodeBEBytes (k n : Nat) :
    (Builder.chunk (encodeBEBytes k n)).toList = encodeBEU k n := by
  rw [Builder.toList_chunk, encodeBEBytes, List.toList_data_toByteArray]

/-- Write a `uintM` word, big-endian.  A width-32 encoding truncates to
`2 ^ 256` by itself, so the value is encoded directly — no `UInt256.ofNat`
round trip (a bignum mod) per word.

Words below `2 ^ 64` take `word32Small`, which computes only the bytes that
can be non-zero.  That is not a special case for small values: the ABI writes
a word for every array length, every dynamic offset, every `bytes` length and
every `bool`, and all of those are far below `2 ^ 64`.

The two branches produce the *same* builder shape — one `chunk` leaf — on
purpose.  Writing the zeros as a `zeros` run instead (`Builder.zeros 24 ++
Builder.chunk …`) also encodes correctly and is faster on `bytes[]`, but it
adds an `append` node and a second `emit` step per word, which measured 1.37×
*slower* on `bool[]`, where the word is already the cheap part. -/
def putUint (n : Nat) : Builder :=
  if n < 2 ^ 64 then Builder.chunk (word32Small n) else Builder.chunk (encodeBEBytes 32 n)

@[simp] theorem toList_putUint (n : Nat) : (putUint n).toList = encodeUint n := by
  grind [encodeUint_eq, putUint, Builder.toList_chunk, data_toList_word32Small,
    toList_chunk_encodeBEBytes]


/-- Write an `intM` word (two's complement). -/
def putInt (i : Int) : Builder :=
  putUint (if 0 ≤ i then i.toNat else 2 ^ 256 - (-i).toNat)

@[simp] theorem toList_putInt (i : Int) : (putInt i).toList = encodeInt i := by
  simp [putInt, encodeInt]


/-- Write a `bool` word. -/
def putBool (b : Bool) : Builder :=
  Builder.chunk (if b then Chunks.wordOneBuf else Chunks.zeroBuf)

@[simp] theorem toList_putBool (b : Bool) : (putBool b).toList = encodeBool b := by
  cases b
  · simp [putBool, encodeBool, Builder.toList_chunk, Chunks.data_toList_zeroBuf,
      encodeUint_eq, encodeBEU_zero]
  · simp [putBool, encodeBool, Builder.toList_chunk, Chunks.data_toList_wordOneBuf,
      encodeUint_eq]

theorem size_putBool (b : Bool) : (putBool b).size = 32 := by
  rw [Builder.size_eq_length_toList, toList_putBool]
  simp [encodeBool]


/-- Write an `address` word. -/
def putAddress (a : List UInt8) : Builder := putUint (decodeBEU a)

@[simp] theorem toList_putAddress (a : List UInt8) : (putAddress a).toList = encodeAddress a := by
  simp [putAddress, encodeAddress]


/-- Write fixed-size bytes (`bytesN`): left-aligned, right zero-padded
to 32 bytes.  The padding is a `zeros` run, so it is never materialised. -/
def putBytesN (bs : List UInt8) : Builder :=
  let len := bs.length
  Builder.appendZeros (Builder.ofListLen bs len (by rfl)) (32 - len)

@[simp] theorem toList_putBytesN (bs : List UInt8) : (putBytesN bs).toList = encodeBytesN bs := by
  simp [putBytesN, encodeBytesN]


end EvmAbi
