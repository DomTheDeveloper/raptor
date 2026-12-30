import Std

/-! Exact narrowing for the direct ceiling-division branch of arithfold.js.
The argument check and the pattern's scale bound occur before this branch.
Its subtraction-based implementation needs only positivity and word fit.
All the executable arithmetic below uses UInt32, including the division. -/
namespace Raptor.CeilWord

theorem adjust (x d : Nat) (pos : 0 < x) (hd : 0 < d) :
    1 + (x - 1) / d = (x + d - 1) / d ∧ 1 + (x - 1) / d ≤ x := by
  rw [show x + d - 1 = x - 1 + d by omega, Nat.add_div_right _ hd]
  have := Nat.div_le_self (x - 1) d
  omega

/-- Even if x = 2^32 - 1 and d = 1, adding one to the quotient fits.
The mathematical specification may have a 33-bit numerator. -/
theorem quotient (x d : UInt32) (hx : 0 < x.toNat) (hd : 0 < d.toNat) :
    let q := (x - 1) / d
    (x - 1).toNat = x.toNat - 1 ∧ q.toNat + 1 < 2^32 ∧
      (1 + q).toNat = (x.toNat + d.toNat - 1) / d.toNat ∧
      (1 + q).toNat ≤ x.toNat := by
  dsimp only
  have hsub : (1 : UInt32) ≤ x := by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_one]
    exact hx
  obtain ⟨eq, le⟩ := adjust x.toNat d.toNat hx hd
  have hword := x.toNat_lt
  rw [UInt32.toNat_add, UInt32.toNat_one, UInt32.toNat_div,
    UInt32.toNat_sub_of_le _ _ hsub, UInt32.toNat_one,
    Nat.mod_eq_of_lt (b := 2^32) (by omega)]
  exact ⟨rfl, by omega, eq, le⟩

/-- A word-sized modulus between 2 and 256 yields a positive divisor.
The remainder increment is exact even for the largest guard-admitted p. -/
theorem divisor (p m : UInt32) (hm : 2 ≤ m.toNat) (cap : m.toNat ≤ 256) :
    (p % m + 1).toNat = p.toNat % m.toNat + 1 ∧
    0 < (p % m + 1).toNat ∧ (p % m + 1).toNat ≤ 256 := by
  have hindex := Nat.mod_lt p.toNat (by omega : 0 < m.toNat)
  rw [UInt32.toNat_add, UInt32.toNat_mod, UInt32.toNat_one,
    Nat.mod_eq_of_lt (b := 2^32) (by omega)]
  exact ⟨rfl, by omega, by omega⟩

/-- Input contract in the parent word width. The generated code narrows both
arguments before the remainder, subtraction, division and increment. -/
theorem direct (x p : UInt64) (m : UInt32)
    (hx : 0 < x.toNat) (xfit : x.toNat < 2^32) (pfit : p.toNat < 2^32)
    (hm : 2 ≤ m.toNat) (cap : m.toNat ≤ 256) :
    let d := p.toNat % m.toNat + 1
    let divisor32 := p.toUInt32 % m + 1
    let q := (x.toUInt32 - 1) / divisor32
    divisor32.toNat = d ∧ 0 < divisor32.toNat ∧
    (x.toUInt32 - 1).toNat = x.toNat - 1 ∧ q.toNat + 1 < 2^32 ∧
    (1 + q).toNat = (x.toNat + d - 1) / d ∧ (1 + q).toNat ≤ x.toNat := by
  have hx32 : x.toUInt32.toNat = x.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt xfit]
  have hp32 : p.toUInt32.toNat = p.toNat := by
    rw [UInt64.toNat_toUInt32, Nat.mod_eq_of_lt pfit]
  obtain ⟨deq, dpos, _⟩ := divisor p.toUInt32 m hm cap
  rw [hp32] at deq
  have result := quotient x.toUInt32 (p.toUInt32 % m + 1) (by omega) dpos
  dsimp only at result ⊢
  rw [hx32, deq] at result
  exact ⟨deq, dpos, result⟩

#print axioms adjust
#print axioms quotient
#print axioms divisor
#print axioms direct

end Raptor.CeilWord
