import Binary.UInt256
import EvmAbi.Bytes
import EvmAbi.Ty

/-!
# EvmAbi.Word

The 32-byte word layer (roadmap node 2): reading and writing EVM words
(`UInt256`) at aligned positions of a byte buffer.

The central fact is `wordAt_append`: a word written at an aligned position
of a buffer is read back unchanged — the minimal prototype of the offset
reasoning that the ABI head/tail scheme needs later.
-/

namespace EvmAbi

open Binary

/-- The 32 bytes of an EVM word, big-endian. -/
def bytesOfWord (w : UInt256) : List UInt8 := w.toBEBytes

theorem length_bytesOfWord (w : UInt256) : (bytesOfWord w).length = 32 :=
  UInt256.length_toBEBytes w

/-- Read the `i`-th 32-byte word (0-indexed) from a buffer;
    `none` when fewer than 32 bytes remain. -/
def wordAt (buf : List UInt8) (i : Nat) : Option UInt256 :=
  if ((buf.drop (32 * i)).take 32).length = 32 then
    some (UInt256.ofBEBytes ((buf.drop (32 * i)).take 32))
  else
    none

/-- Read the `i`-th word as a natural number. -/
def natAt (buf : List UInt8) (i : Nat) : Option Nat := (wordAt buf i).map UInt256.toNat

/-- **Read-back**: a word written at its aligned position is recovered
    unchanged, regardless of what surrounds it. -/
theorem wordAt_append (buf rest : List UInt8) (w : UInt256) (i : Nat)
    (h : buf.length = 32 * i) :
    wordAt (buf ++ (bytesOfWord w ++ rest)) i = some w := by
  grind [wordAt, bytesOfWord, drop_append_of_length, take_append_of_length, length_bytesOfWord,
    UInt256.ofBEBytes_toBEBytes]

/-- `natAt` variant of the read-back theorem. -/
theorem natAt_append (buf rest : List UInt8) (w : UInt256) (i : Nat)
    (h : buf.length = 32 * i) :
    natAt (buf ++ (bytesOfWord w ++ rest)) i = some w.toNat := by
  grind [natAt, wordAt_append]

/-- Anything `natAt` reads back is below `2 ^ 256`: it came out of a
32-byte word. -/
theorem natAt_lt {buf : List UInt8} {i n : Nat} (h : natAt buf i = some n) :
    n < 2 ^ 256 := by
  simp only [natAt] at h
  cases hw : wordAt buf i with
  | none => grind
  | some w =>
      rw [hw, Option.map_some, Option.some.injEq] at h
      exact h ▸ UInt256.toNat_lt w

/-- `Ty.Val` bounds its payload lengths at `2 ^ 64`; the word layer works at
`2 ^ 256` (`natAt_lt`).  This is the step from the value bound to the word
bound, which is all the length arithmetic ever needs of the difference. -/
theorem lt_two_pow_256_of_lt_two_pow_64 {n : Nat} (h : n < 2 ^ 64) : n < 2 ^ 256 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))

/-! ## Reading a word straight out of a `ByteArray`

`natAt` slices: `drop` walks the buffer to the offset and `take` allocates a
fresh 32-cell list.  A reader that walks `k` words of one buffer therefore
costs `O(k · n)`.  `natAtBA` reads the same word by index —
`Binary.decodeBEBytesFrom`, which `Binary.Fast` implements without ever
touching `ba.data.toList` — so it is `O(1)` in the buffer.

`natAtBA_eq` is the bridge: the two agree, with the offset in bytes rather
than in words, so anything proved about `natAt` transports. -/

/-- Read the 32-byte word at *byte* offset `off` of a `ByteArray`, without
slicing it; `none` when fewer than 32 bytes remain. -/
def natAtBA (ba : ByteArray) (off : Nat) : Option Nat :=
  if off + 32 ≤ ba.size then some (decodeBEBytesFrom ba off 32) else none

/-- `natAtBA` with the word read as four `UInt64` limbs instead of accumulated
into a `Nat`.  Every word the decoders read is small — `Ty.Val` bounds each
length at `2 ^ 64`, and an offset is bounded by a buffer no machine holds — so
the top three limbs are zero and the answer is the low limb, a machine word.
The general branch rebuilds the `Nat` from the limbs in Horner form — three
multiplies by `2 ^ 64`, where `decodeBEBytesFrom`'s byte loop is 32 multiplies
by `256` and 32 adds on a growing bignum (`decode int256[]` is bound by this)
— and keeps the value equal to `natAtBA` on any word at all.

The limbs have to stay bare `UInt64` locals: assembling a `UInt256` and
projecting `l3` out of it costs the allocation the bignum accumulation cost,
and measures as no change. -/
@[inline] def natAtBAFast (ba : ByteArray) (off : Nat) : Option Nat :=
  if h : off + 32 ≤ ba.size then
    let a := beWord8At ba off (by omega)
    let b := beWord8At ba (off + 8) (by omega)
    let c := beWord8At ba (off + 16) (by omega)
    let d := beWord8At ba (off + 24) (by omega)
    some (if a == 0 && b == 0 && c == 0 then d.toNat
      else ((a.toNat * 2 ^ 64 + b.toNat) * 2 ^ 64 + c.toNat) * 2 ^ 64 + d.toNat)
  else none

/-- The fast read is the specified one, so it can replace it in compiled code
(`@[csimp]`) while every theorem stays stated about `natAtBA`. -/
@[csimp] theorem natAtBA_eq_natAtBAFast : @natAtBA = @natAtBAFast := by
  funext ba off
  rw [natAtBA, natAtBAFast]
  -- the two shapes agree when the `Nat` is rebuilt from the limbs in Horner form
  have key : ∀ (w : UInt256),
      (if w.l0 == 0 && w.l1 == 0 && w.l2 == 0 then w.l3.toNat
        else ((w.l0.toNat * (2 : Nat) ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) * 2 ^ 64
          + w.l3.toNat) = w.toNat := by
    intro w
    by_cases hz : w.l0 == 0 && w.l1 == 0 && w.l2 == 0
    · rw [ite_eq_left hz]
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      rw [UInt256.toNat_eq_limbs, hz.1.1, hz.1.2, hz.2]
      simp
    · rw [ite_eq_right hz, UInt256.toNat_eq_limbs]
  by_cases h : off + 32 ≤ ba.size
  · rw [ite_eq_left h, dite_eq_left h]
    refine congrArg Option.some ?_
    -- the four reads are the limbs of `ofBEByteArrayAt`, by definition
    rw [← UInt256.toNat_ofBEByteArrayAt ba off h]
    exact (key (UInt256.ofBEByteArrayAt ba off h)).symm
  · rw [ite_eq_right h, dite_eq_right h]

/-- **Bridge**: the indexed read is the list read at the same position. -/
theorem natAtBA_eq (ba : ByteArray) (off : Nat) :
    natAtBA ba off = natAt (ba.data.toList.drop off) 0 := by
  grind [natAtBA, natAt, wordAt, decodeBEBytesFrom, UInt256.toNat_ofBEBytes_of_length,
    ByteArray.size_eq_toList_length]

/-- The word at `off`, kept as limbs.  Same guard as `natAtBA`; what differs
is that no `Nat` is built — that is the whole point of the `UInt256`-valued
decoder, and asking this for its `toNat` gives the cost straight back. -/
def wordAtBA (ba : ByteArray) (off : Nat) : Option UInt256 :=
  if h : off + 32 ≤ ba.size then some (UInt256.ofBEByteArrayAt ba off h) else none

/-- **Bridge**: the limb read denotes the `Nat` read, so everything stated of
`natAtBA` transports. -/
theorem map_toNat_wordAtBA (ba : ByteArray) (off : Nat) :
    (wordAtBA ba off).map UInt256.toNat = natAtBA ba off := by
  grind [wordAtBA, natAtBA, UInt256.toNat_ofBEByteArrayAt]

/-- At width 256 and above the bound on a `uintM` is vacuous — every word
satisfies it.  Worth having as a lemma rather than a proof term at each
decoder: `w.toNat` is what rebuilds the bignum the limbs exist to avoid, so
the decoders test `256 ≤ m` first and never evaluate it. -/
theorem toNat_lt_two_pow_of_le {m : Nat} (w : UInt256) (hm : 256 ≤ m) :
    w.toNat < 2 ^ m :=
  Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by omega) hm)

/-- A word read out of a `ByteArray` is below `2 ^ 256`, like any word. -/
theorem natAtBA_lt {ba : ByteArray} {off n : Nat} (h : natAtBA ba off = some n) :
    n < 2 ^ 256 := natAt_lt (by rwa [← natAtBA_eq])

@[inline] def limbFitsZero (x : UInt64) (n : Nat) : Bool :=
  if n ≥ 64 then true else (x >>> UInt64.ofNat n) == 0

theorem limbFitsZero_true (x : UInt64) (n : Nat) (hn : n ≤ 64) :
    limbFitsZero x n = true ↔ x.toNat < 2 ^ n := by
  unfold limbFitsZero
  by_cases h : n ≥ 64
  · have h64 : n = 64 := by omega
    subst h64
    simpa using UInt64.toNat_lt x
  · have hnlt : n < 64 := by omega
    have hnot : ¬ n ≥ 64 := h
    simp only [hnot, ite_false]
    rw [beq_iff_eq]
    have hz : ((x >>> UInt64.ofNat n) = 0) ↔ (x >>> UInt64.ofNat n).toNat = 0 := by
      constructor
      · intro hh; rw [hh]; rfl
      · intro hh; exact (UInt64.toNat_inj).mp (by simpa using hh)
    have hmod : (UInt64.ofNat n).toNat % 64 = n := by
      rw [UInt64.toNat_ofNat']; omega
    rw [hz, UInt64.toNat_shiftRight, hmod, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)]

@[inline] def uintFitsLimbs (k : Nat) (l0 l1 l2 l3 : UInt64) : Bool :=
  limbFitsZero l0 (min (k - 192) 64) &&
  limbFitsZero l1 (min (k - 128) 64) &&
  limbFitsZero l2 (min (k - 64) 64) &&
  limbFitsZero l3 (min k 64)

@[inline] def uintFitsBits (k : Nat) (w : UInt256) : Bool :=
  uintFitsLimbs k w.l0 w.l1 w.l2 w.l3

theorem mul_pow_add_lt {a b s k : Nat} (hb : b < 2 ^ s) (hk : s ≤ k) :
    a * 2 ^ s + b < 2 ^ k ↔ a < 2 ^ (k - s) := by
  have hpow : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  constructor
  · intro h
    by_cases ha : a < 2 ^ (k - s)
    · exact ha
    · have hge : 2 ^ (k - s) * 2 ^ s ≤ a * 2 ^ s :=
        Nat.mul_le_mul_right _ (Nat.le_of_not_lt ha)
      rw [hpow] at h
      omega
  · intro ha
    have hsucc : a + 1 ≤ 2 ^ (k - s) := Nat.succ_le_of_lt ha
    have hmul : (a + 1) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s :=
      Nat.mul_le_mul_right _ hsucc
    rw [Nat.succ_mul] at hmul
    rw [hpow]
    omega

theorem mul64_add_lt_high {a b k : Nat} (hb : b < 2 ^ 64) (hk : k ≤ 64) :
    a * 2 ^ 64 + b < 2 ^ k ↔ a = 0 ∧ b < 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  constructor
  · intro h
    have ha : a = 0 := by
      by_cases hz : a = 0
      · exact hz
      · have hpos : 1 ≤ a := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)
        have : 2 ^ 64 ≤ a * 2 ^ 64 := by
          simpa using Nat.mul_le_mul_right (2 ^ 64) hpos
        omega
    exact ⟨ha, by rw [ha] at h; omega⟩
  · rintro ⟨rfl, hb'⟩
    simpa using hb'

theorem limb_zero_eq {x : UInt64} (h : x.toNat < 2 ^ 0) : x.toNat = 0 := by omega

theorem uintFitsBits_true {k : Nat} (hk : k ≤ 256) (w : UInt256) :
    uintFitsBits k w = true ↔ w.toNat < 2 ^ k := by
  have h3 := UInt64.toNat_lt w.l3
  have h2 := UInt64.toNat_lt w.l2
  have h1 := UInt64.toNat_lt w.l1
  have h0 := UInt64.toNat_lt w.l0
  have hnat := UInt256.toNat_eq_limbs w
  unfold uintFitsBits uintFitsLimbs
  simp only [Bool.and_eq_true]
  by_cases hk64 : k ≤ 64
  · have m0 : min (k - 192) 64 = 0 := by omega
    have m1 : min (k - 128) 64 = 0 := by omega
    have m2 : min (k - 64) 64 = 0 := by omega
    have m3 : min k 64 = k := by omega
    rw [m0, m1, m2, m3]
    have hsplit1 : ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) * 2 ^ 64
        + w.l3.toNat < 2 ^ k ↔
        ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) = 0 ∧ w.l3.toNat < 2 ^ k :=
      mul64_add_lt_high h3 hk64
    have hsplit2 : (w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat = 0 ↔
        w.l0.toNat * 2 ^ 64 + w.l1.toNat = 0 ∧ w.l2.toNat = 0 := by
      constructor <;> intro h <;> omega
    have hsplit3 : w.l0.toNat * 2 ^ 64 + w.l1.toNat = 0 ↔ w.l0.toNat = 0 ∧ w.l1.toNat = 0 := by
      constructor <;> intro h <;> omega
    constructor
    · rintro ⟨⟨⟨h0z, h1z⟩, h2z⟩, h3f⟩
      have h0n := (limbFitsZero_true w.l0 0 (by omega)).mp h0z
      have h1n := (limbFitsZero_true w.l1 0 (by omega)).mp h1z
      have h2n := (limbFitsZero_true w.l2 0 (by omega)).mp h2z
      have h3n := (limbFitsZero_true w.l3 k (by omega)).mp h3f
      have e0 := limb_zero_eq h0n; have e1 := limb_zero_eq h1n; have e2 := limb_zero_eq h2n
      rw [hnat, hsplit1]
      refine ⟨?_, h3n⟩
      exact (hsplit2).mpr ⟨(hsplit3).mpr ⟨e0, e1⟩, e2⟩
    · intro hw
      rw [hnat, hsplit1] at hw
      have h3n := hw.2
      have h2z : w.l2.toNat = 0 := (hsplit2.mp hw.1).2
      have h01 := hsplit3.mp (hsplit2.mp hw.1).1
      refine ⟨⟨⟨(limbFitsZero_true w.l0 0 (by omega)).mpr (by omega),
        (limbFitsZero_true w.l1 0 (by omega)).mpr (by omega)⟩,
        (limbFitsZero_true w.l2 0 (by omega)).mpr (by omega)⟩,
        (limbFitsZero_true w.l3 k (by omega)).mpr h3n⟩
  · by_cases hk128 : k ≤ 128
    · have m0 : min (k - 192) 64 = 0 := by omega
      have m1 : min (k - 128) 64 = 0 := by omega
      have m2 : min (k - 64) 64 = k - 64 := by omega
      have m3 : min k 64 = 64 := by omega
      rw [m0, m1, m2, m3]
      have h3t : limbFitsZero w.l3 64 = true := (limbFitsZero_true w.l3 64 (by omega)).mpr h3
      have hs1 : ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) * 2 ^ 64
          + w.l3.toNat < 2 ^ k ↔
          ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) < 2 ^ (k - 64) :=
        mul_pow_add_lt h3 (by omega)
      have hk64' : k - 64 ≤ 64 := by omega
      have hs2 : (w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat < 2 ^ (k - 64) ↔
          w.l0.toNat * 2 ^ 64 + w.l1.toNat = 0 ∧ w.l2.toNat < 2 ^ (k - 64) :=
        mul64_add_lt_high h2 hk64'
      have hs3 : w.l0.toNat * 2 ^ 64 + w.l1.toNat = 0 ↔ w.l0.toNat = 0 ∧ w.l1.toNat = 0 := by
        constructor <;> intro h <;> omega
      constructor
      · rintro ⟨⟨⟨h0z, h1z⟩, h2f⟩, _⟩
        have h0n := (limbFitsZero_true w.l0 0 (by omega)).mp h0z
        have h1n := (limbFitsZero_true w.l1 0 (by omega)).mp h1z
        have h2n := (limbFitsZero_true w.l2 (k - 64) (by omega)).mp h2f
        have e0 := limb_zero_eq h0n; have e1 := limb_zero_eq h1n
        rw [hnat, hs1, hs2]
        exact ⟨hs3.mpr ⟨e0, e1⟩, h2n⟩
      · intro hw
        rw [hnat, hs1, hs2] at hw
        have h01 := hs3.mp hw.1
        have h2n := hw.2
        refine ⟨⟨⟨(limbFitsZero_true w.l0 0 (by omega)).mpr (by omega),
          (limbFitsZero_true w.l1 0 (by omega)).mpr (by omega)⟩,
          (limbFitsZero_true w.l2 (k - 64) (by omega)).mpr h2n⟩, h3t⟩
    · by_cases hk192 : k ≤ 192
      · have m0 : min (k - 192) 64 = 0 := by omega
        have m1 : min (k - 128) 64 = k - 128 := by omega
        have m2 : min (k - 64) 64 = 64 := by omega
        have m3 : min k 64 = 64 := by omega
        rw [m0, m1, m2, m3]
        have h2t : limbFitsZero w.l2 64 = true := (limbFitsZero_true w.l2 64 (by omega)).mpr h2
        have h3t : limbFitsZero w.l3 64 = true := (limbFitsZero_true w.l3 64 (by omega)).mpr h3
        have hs1 : ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) * 2 ^ 64
            + w.l3.toNat < 2 ^ k ↔
            ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) < 2 ^ (k - 64) :=
          mul_pow_add_lt h3 (by omega)
        have hs2 : (w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat < 2 ^ (k - 64) ↔
            w.l0.toNat * 2 ^ 64 + w.l1.toNat < 2 ^ (k - 128) :=
          mul_pow_add_lt h2 (by omega)
        have hs3 : w.l0.toNat * 2 ^ 64 + w.l1.toNat < 2 ^ (k - 128) ↔
            w.l0.toNat = 0 ∧ w.l1.toNat < 2 ^ (k - 128) :=
          mul64_add_lt_high h1 (by omega)
        constructor
        · rintro ⟨⟨⟨h0z, h1f⟩, _⟩, _⟩
          have h0n := (limbFitsZero_true w.l0 0 (by omega)).mp h0z
          have h1n := (limbFitsZero_true w.l1 (k - 128) (by omega)).mp h1f
          have e0 := limb_zero_eq h0n
          rw [hnat, hs1, hs2, hs3]
          exact ⟨e0, h1n⟩
        · intro hw
          rw [hnat, hs1, hs2, hs3] at hw
          refine ⟨⟨⟨(limbFitsZero_true w.l0 0 (by omega)).mpr (by omega),
            (limbFitsZero_true w.l1 (k - 128) (by omega)).mpr hw.2⟩, h2t⟩, h3t⟩
      · have m0 : min (k - 192) 64 = k - 192 := by omega
        have m1 : min (k - 128) 64 = 64 := by omega
        have m2 : min (k - 64) 64 = 64 := by omega
        have m3 : min k 64 = 64 := by omega
        rw [m0, m1, m2, m3]
        have h1t : limbFitsZero w.l1 64 = true := (limbFitsZero_true w.l1 64 (by omega)).mpr h1
        have h2t : limbFitsZero w.l2 64 = true := (limbFitsZero_true w.l2 64 (by omega)).mpr h2
        have h3t : limbFitsZero w.l3 64 = true := (limbFitsZero_true w.l3 64 (by omega)).mpr h3
        have hs1 : ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) * 2 ^ 64
            + w.l3.toNat < 2 ^ k ↔
            ((w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat) < 2 ^ (k - 64) :=
          mul_pow_add_lt h3 (by omega)
        have hs2 : (w.l0.toNat * 2 ^ 64 + w.l1.toNat) * 2 ^ 64 + w.l2.toNat < 2 ^ (k - 64) ↔
            w.l0.toNat * 2 ^ 64 + w.l1.toNat < 2 ^ (k - 128) :=
          mul_pow_add_lt h2 (by omega)
        have hs3' : w.l0.toNat * 2 ^ 64 + w.l1.toNat < 2 ^ (k - 128) ↔
            w.l0.toNat < 2 ^ ((k - 128) - 64) :=
          mul_pow_add_lt (a := w.l0.toNat) (b := w.l1.toNat) (s := 64) (k := k - 128) h1 (by omega)
        have hexp : (k - 128) - 64 = k - 192 := by omega
        have hs3 : w.l0.toNat * 2 ^ 64 + w.l1.toNat < 2 ^ (k - 128) ↔
            w.l0.toNat < 2 ^ (k - 192) := by rwa [hexp] at hs3'
        constructor
        · rintro ⟨⟨⟨h0f, _⟩, _⟩, _⟩
          have h0n := (limbFitsZero_true w.l0 (k - 192) (by omega)).mp h0f
          rw [hnat, hs1, hs2, hs3]
          exact h0n
        · intro hw
          rw [hnat, hs1, hs2, hs3] at hw
          exact ⟨⟨⟨(limbFitsZero_true w.l0 (k - 192) (by omega)).mpr hw,
            h1t⟩, h2t⟩, h3t⟩

private def notWord (w : UInt256) : UInt256 :=
  ⟨~~~w.l0, ~~~w.l1, ~~~w.l2, ~~~w.l3⟩

private theorem toNat_notWord (w : UInt256) :
    (notWord w).toNat = 2 ^ 256 - 1 - w.toNat := by
  have h : notWord w = UInt256.notFast w := rfl
  rw [h, ← UInt256.not_eq_notFast, UInt256.not, UInt256.toNat, UInt256.toBitVec_ofBitVec]
  exact BitVec.toNat_not

@[inline] def signedFitsBits (k : Nat) (w : UInt256) : Bool :=
  uintFitsLimbs k w.l0 w.l1 w.l2 w.l3 ||
  uintFitsLimbs k (~~~w.l0) (~~~w.l1) (~~~w.l2) (~~~w.l3)

theorem signedFitsBits_true {k : Nat} (hk : k ≤ 255) (w : UInt256) :
    signedFitsBits k w = true ↔
      -((2 ^ k : Nat) : Int) ≤ w.toInt ∧ w.toInt < ((2 ^ k : Nat) : Int) := by
  unfold signedFitsBits
  have hu : uintFitsLimbs k w.l0 w.l1 w.l2 w.l3 = uintFitsBits k w := rfl
  have hn : uintFitsLimbs k (~~~w.l0) (~~~w.l1) (~~~w.l2) (~~~w.l3)
      = uintFitsBits k (notWord w) := rfl
  rw [hu, hn, Bool.or_eq_true]
  have hwlt : w.toNat < 2 ^ 256 := by simpa [UInt256.size] using w.toNat_lt
  have hnot := toNat_notWord w
  have hu' := uintFitsBits_true (by omega : k ≤ 256) w
  have hn' := uintFitsBits_true (by omega : k ≤ 256) (notWord w)
  rw [hu', hn', hnot]
  unfold UInt256.toInt
  have hpow : 2 ^ k ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) hk
  have hpowpos : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hpos : w.toNat < 2 ^ 255
  · rw [ite_eq_left hpos]
    constructor
    · intro h
      rcases h with h | h
      · constructor <;> omega
      · omega
    · intro h
      left
      omega
  · rw [ite_eq_right hpos]
    have hge : 2 ^ 255 ≤ w.toNat := Nat.le_of_not_lt hpos
    constructor
    · intro h
      rcases h with h | h
      · omega
      · constructor <;> omega
    · intro h
      right
      omega


/-- Does an unsigned ABI word fit the width of `m`?  Pure limb checks: the
`UInt64` shift reads only the limbs above the width, never the bignum behind
`toNat`. -/
@[inline] def uintFits (m : Width) (w : UInt256) : Bool := uintFitsBits m.bits w

theorem uintFits_true (m : Width) (w : UInt256) :
    uintFits m w = true ↔ w.toNat < 2 ^ m.bits := by
  unfold uintFits
  apply uintFitsBits_true
  unfold Width.bits
  have h := m.idx.isLt
  omega

/-- Does the signed interpretation of `w` fit the signed width of `m`? -/
@[inline] def signedFits (m : Width) (w : UInt256) : Bool :=
  signedFitsBits (m.bits - 1) w

theorem signedFits_true (m : Width) (w : UInt256) :
    signedFits m w = true ↔
      -((2 ^ (m.bits - 1) : Nat) : Int) ≤ w.toInt ∧
        w.toInt < ((2 ^ (m.bits - 1) : Nat) : Int) := by
  unfold signedFits
  apply signedFitsBits_true
  unfold Width.bits
  have h := m.idx.isLt
  omega

end EvmAbi
