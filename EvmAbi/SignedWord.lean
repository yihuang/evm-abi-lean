import Binary.UInt256

/-!
# EvmAbi.SignedWord

The two's-complement view of a `UInt256`, which `ValBA (.int m)` is stored as.
It belongs in lean-binary, whose pinned revision does not have it yet; delete
this module when it does.
-/

namespace Binary.UInt256

/-- The word read as a two's-complement 256-bit integer. -/
def toInt (x : UInt256) : Int :=
  if x.toNat < 2 ^ 255 then (x.toNat : Int) else (x.toNat : Int) - ((2 ^ 256 : Nat) : Int)

/-- The two's-complement word of an integer in the 256-bit range. -/
def ofInt (i : Int) : UInt256 :=
  ofNat (if 0 ≤ i then i.toNat else 2 ^ 256 - (-i).toNat)

theorem toInt_ofInt_of_bounds {k : Nat} {i : Int} (h0 : 0 < k) (hk : k ≤ 256)
    (h : -((2 ^ (k - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (k - 1) : Nat) : Int)) :
    (ofInt i).toInt = i := by
  have hp : ((2 ^ (k - 1) : Nat) : Int) ≤ ((2 ^ 255 : Nat) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  unfold ofInt toInt
  rw [toNat_ofNat]
  unfold size
  by_cases hi : 0 ≤ i
  · have hlt : i.toNat < 2 ^ 255 := by omega
    simp only [hi, ite_true, Nat.mod_eq_of_lt (by omega : i.toNat < 2 ^ 256), hlt]
    omega
  · have hge : ¬ 2 ^ 256 - (-i).toNat < 2 ^ 255 := by omega
    simp only [hi, ite_false, Nat.mod_eq_of_lt (by omega : 2 ^ 256 - (-i).toNat < 2 ^ 256), hge]
    omega

theorem toInt_inj {x y : UInt256} (h : x.toInt = y.toInt) : x = y := by
  apply toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  unfold size at hx hy
  unfold toInt at h
  split at h <;> split at h <;> omega

end Binary.UInt256
