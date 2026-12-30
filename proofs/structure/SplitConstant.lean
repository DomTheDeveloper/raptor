import Std

/-! The signed-digit FPGA lowering can split multiplication by 2^h-1 into
a parallel high-word decrement and low-word negation, given an independently
checked narrow operand. Negative and zero operands do not borrow. -/
namespace Raptor.SplitConstant

def upper (x : Int) : Int := x - if 0 < x then 1 else 0

-- The low limb is nonnegative by Euclidean remainder. For positive x it
-- borrows one unit of the upper limb; for x≤0 the negation already fits.
theorem low_positive (x m : Int) (hx : 0 < x) (hm : x < m) :
    (-x) % m = m-x := by
  have e : -x = (m-x)+m*(-1) := by grind
  rw [e, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem split_exact (x m : Int) (_hm : 0 < m) (hx : -m < x ∧ x < m) :
    (upper x)*m + ((-x)%m) = x*(m-1) := by
  unfold upper
  by_cases hp : 0 < x
  · rw [if_pos hp, low_positive x m hp hx.2]
    grind
  · rw [if_neg hp, Int.emod_eq_of_lt (by omega) (by omega)]
    grind

-- Both limb ranges hold, including x=0, without any condition on the
-- signedness of the source. q can itself be a negative signed integer.
theorem limb_ranges (q r highMod lowMod : Int) (hh : 0 < highMod) (hl : 0 < lowMod)
    (hr : 0 ≤ r ∧ r < lowMod) :
    0 ≤ (q % highMod)*lowMod+r ∧ (q % highMod)*lowMod+r < highMod*lowMod := by
  have h₀ := Int.emod_nonneg q (by omega : highMod ≠ 0)
  have h₁ := Int.emod_lt_of_pos q hh
  have hm := Int.mul_nonneg h₀ (show 0 ≤ lowMod by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right (show q%highMod+1 ≤ highMod by omega) (show 0 ≤ lowMod by omega)
  rw [Int.add_mul, Int.one_mul] at h₂
  omega

-- Concatenating the two truncated limbs is precisely the residue in the
-- combined output modulus. No restriction on q's sign is necessary.
theorem modular_join (q r highMod lowMod : Int) (hh : 0 < highMod) (hl : 0 < lowMod)
    (hr : 0 ≤ r ∧ r < lowMod) :
    (q % highMod)*lowMod+r = (q*lowMod+r) % (highMod*lowMod) := by
  have hq := Int.ediv_mul_add_emod q highMod
  have e : q*lowMod+r = (q % highMod)*lowMod+r+(highMod*lowMod)*(q/highMod) := by
    have hx := congrArg (fun a : Int => a*lowMod) hq
    grind
  rw [e, Int.add_mul_emod_self_left]
  have h := limb_ranges q r highMod lowMod hh hl hr
  exact (Int.emod_eq_of_lt h.1 h.2).symm

-- The exact two-limb result (interpreted unsigned) equals the low
-- w=h+high bits of multiplication, regardless of whether x is signed.
theorem split_modular (x : Int) (h high : Nat)
    (hx : -(2:Int)^h < x ∧ x < (2:Int)^h) :
    ((upper x) % (2:Int)^high)*(2:Int)^h + ((-x)%(2:Int)^h) =
      (x*((2:Int)^h-1)) % (2:Int)^(high+h) := by
  have hm : 0 < (2:Int)^h := Int.pow_pos (by decide)
  rw [modular_join _ _ _ _ (Int.pow_pos (by decide)) hm
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩,
    split_exact x _ hm hx, Int.pow_add]

-- BitVec concatenation has the integer interpretation above.
theorem append_nat (a : BitVec h) (b : BitVec l) :
    ((a ++ b).toNat : Int) = (a.toNat : Int)*(2:Int)^l+(b.toNat : Int) := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt a.toNat,
      Nat.shiftLeft_eq, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  rfl

theorem ofInt_residue (x : Int) (w : Nat) :
    ((BitVec.ofInt w x).toNat : Int) = x % (2:Int)^w := by
  rw [BitVec.toNat_ofInt, Int.natCast_pow]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.pow_ne_zero (by decide : (2:Int) ≠ 0)))

theorem split_bitvector (x : Int) (h high : Nat)
    (hx : -(2:Int)^h < x ∧ x < (2:Int)^h) :
    (BitVec.ofInt high (upper x) ++ BitVec.ofInt h (-x)) =
      BitVec.ofInt (high+h) (x*((2:Int)^h-1)) := by
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat.inj
  change ((BitVec.ofInt high (upper x) ++ BitVec.ofInt h (-x)).toNat : Int) = ((BitVec.ofInt (high+h) (x*((2:Int)^h-1))).toNat : Int)
  rw [append_nat, ofInt_residue, ofInt_residue, ofInt_residue, split_modular x h high hx]

-- The optimizer's narrow negation is exact when its width certificate
-- fits the value before sign-extension to the entire low limb.
theorem narrow_negation (x : Int) (negWidth : Nat) (hw : 0 < negWidth)
    (lo : -2^(negWidth-1) ≤ -x) (hi : -x < 2^(negWidth-1)) :
    (BitVec.ofInt negWidth (-x)).toInt = -x :=
  BitVec.toInt_ofInt_eq_self hw lo hi

theorem zero_case (h high : Nat) :
    (BitVec.ofInt high (upper 0) ++ BitVec.ofInt h (-0)) =
      BitVec.ofInt (high+h) 0 := by
  have hp : 0 < (2:Int)^h := Int.pow_pos (by decide)
  have eq := split_bitvector 0 h high (by omega)
  simpa only [Int.zero_mul] using eq

end Raptor.SplitConstant
#print axioms Raptor.SplitConstant.split_exact
#print axioms Raptor.SplitConstant.split_modular
#print axioms Raptor.SplitConstant.split_bitvector
#print axioms Raptor.SplitConstant.narrow_negation
#print axioms Raptor.SplitConstant.zero_case
