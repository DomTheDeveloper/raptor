import Std

/-! Quotient/remainder coordinate distances share a quotient-difference
calculation. These lemmas justify removing two independent remainder
operations, as long as the admission bounds guarantee signed machine fit. -/
namespace Raptor.DistanceCoordinates

def quotientDelta (a b m : Int) : Int := a/m - b/m
def remainderDelta (a b m : Int) : Int := (a-b) - m*quotientDelta a b m

theorem remainder_eq (a b m : Int) :
    remainderDelta a b m = a%m - b%m := by
  have ha := Int.ediv_mul_add_emod a m
  have hb := Int.ediv_mul_add_emod b m
  unfold remainderDelta quotientDelta
  grind

-- Raptor and C++ truncating division/remainder agree with the Euclidean
-- operators used above when both source coordinates are nonnegative.
theorem truncating_eq (a b m : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a-b)-m*(a.tdiv m-b.tdiv m) = a.tmod m-b.tmod m := by
  rw [Int.tdiv_eq_ediv_of_nonneg ha, Int.tdiv_eq_ediv_of_nonneg hb,
      Int.tmod_eq_emod_of_nonneg ha, Int.tmod_eq_emod_of_nonneg hb]
  exact remainder_eq a b m

def exactAbs (x : Int) : Int := if x < 0 then -x else x

theorem conditional_abs (x y : Int) :
    (if x > y then x-y else y-x) = exactAbs (x-y) := by
  unfold exactAbs
  split <;> split <;> omega

-- Matches the source branch-by-branch Manhattan distance expression.
theorem manhattan (a b m : Int) :
    (if a%m > b%m then a%m-b%m else b%m-a%m) +
      (if a/m > b/m then a/m-b/m else b/m-a/m) =
      exactAbs (remainderDelta a b m) + exactAbs (quotientDelta a b m) := by
  rw [conditional_abs, conditional_abs, remainder_eq]
  rfl

theorem squared (a b m : Int) :
    let q := quotientDelta a b m
    let r := remainderDelta a b m
    a%m*(a%m) + b%m*(b%m) + a/m*(a/m) + b/m*(b/m) -
      2*(a%m*(b%m)+a/m*(b/m)) = r*r+q*q := by
  dsimp
  rw [remainder_eq]
  unfold quotientDelta
  grind

-- Quotients and their products remain between zero and their original
-- nonnegative input. The product of the *signed quotient difference*
-- with m therefore also fits the original symmetric magnitude bound.
theorem quotient_bounds (a m top : Int) (ha : 0 ≤ a ∧ a ≤ top) (hm : 0 < m) :
    0 ≤ a/m ∧ a/m ≤ top ∧ 0 ≤ a/m*m ∧ a/m*m ≤ top := by
  have hq := Int.ediv_nonneg ha.1 (show 0 ≤ m by omega)
  have hle := Int.ediv_le_self m ha.1
  have hp := Int.mul_nonneg hq (show 0 ≤ m by omega)
  have hd := Int.ediv_mul_add_emod a m
  have hr := Int.emod_nonneg a (show m ≠ 0 by omega)
  omega

theorem intermediate_bounds (a b m top : Int)
    (ha : 0 ≤ a ∧ a ≤ top) (hb : 0 ≤ b ∧ b ≤ top) (hm : 0 < m) :
    -top ≤ a-b ∧ a-b ≤ top ∧
    -top ≤ quotientDelta a b m ∧ quotientDelta a b m ≤ top ∧
    -top ≤ m*quotientDelta a b m ∧ m*quotientDelta a b m ≤ top ∧
    -(m-1) ≤ remainderDelta a b m ∧ remainderDelta a b m ≤ m-1 := by
  obtain ⟨haq₀, haq₁, hap₀, hap₁⟩ := quotient_bounds a m top ha hm
  obtain ⟨hbq₀, hbq₁, hbp₀, hbp₁⟩ := quotient_bounds b m top hb hm
  have hmul : m*quotientDelta a b m = a/m*m-b/m*m := by
    unfold quotientDelta
    grind
  have hra := Int.emod_nonneg a (show m ≠ 0 by omega)
  have hrb := Int.emod_nonneg b (show m ≠ 0 by omega)
  have hral := Int.emod_lt_of_pos a hm
  have hrbl := Int.emod_lt_of_pos b hm
  rw [hmul, remainder_eq]
  unfold quotientDelta
  omega

theorem abs_bounds (x bound : Int) (h : -bound ≤ x ∧ x ≤ bound) :
    0 ≤ exactAbs x ∧ exactAbs x ≤ bound := by
  unfold exactAbs
  split <;> omega

-- The independent quotient cap is available at compile time from the
-- declared input intervals. A guard on high + m - 1 establishes that the
-- absolute values and their final addition all fit signed 32 bits.
theorem distance_bound (a b m high : Int)
    (ha : 0 ≤ a/m ∧ a/m ≤ high) (hb : 0 ≤ b/m ∧ b/m ≤ high)
    (hm : 0 < m) :
    0 ≤ exactAbs (quotientDelta a b m) + exactAbs (remainderDelta a b m) ∧
      exactAbs (quotientDelta a b m) + exactAbs (remainderDelta a b m) ≤ high+m-1 := by
  have hq := abs_bounds (quotientDelta a b m) high (by unfold quotientDelta; omega)
  have h₁ := Int.emod_nonneg a (show m ≠ 0 by omega)
  have h₂ := Int.emod_nonneg b (show m ≠ 0 by omega)
  have h₃ := Int.emod_lt_of_pos a hm
  have h₄ := Int.emod_lt_of_pos b hm
  have hr := abs_bounds (remainderDelta a b m) (m-1) (by rw [remainder_eq]; omega)
  omega

def fitsI32 (x : Int) : Prop := -2^31 ≤ x ∧ x < 2^31

theorem signed_intermediate_fit (a b m : Int)
    (ha : 0 ≤ a ∧ a ≤ 2^31-1) (hb : 0 ≤ b ∧ b ≤ 2^31-1)
    (hm : 0 < m ∧ m < 2^31) :
    fitsI32 (a-b) ∧ fitsI32 (quotientDelta a b m) ∧
      fitsI32 (m*quotientDelta a b m) ∧ fitsI32 (remainderDelta a b m) := by
  have h := intermediate_bounds a b m (2^31-1) ha hb hm.1
  unfold fitsI32
  omega

theorem signed_distance_fit (a b m high : Int)
    (ha : 0 ≤ a/m ∧ a/m ≤ high) (hb : 0 ≤ b/m ∧ b/m ≤ high)
    (hm : 0 < m) (cap : high+m-1 < 2^31) :
    fitsI32 (exactAbs (quotientDelta a b m) + exactAbs (remainderDelta a b m)) := by
  have h := distance_bound a b m high ha hb hm
  unfold fitsI32
  omega

theorem machineExact (x : Int) (h : fitsI32 x) :
    (BitVec.ofInt 32 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

end Raptor.DistanceCoordinates
#print axioms Raptor.DistanceCoordinates.remainder_eq
#print axioms Raptor.DistanceCoordinates.truncating_eq
#print axioms Raptor.DistanceCoordinates.manhattan
#print axioms Raptor.DistanceCoordinates.squared
#print axioms Raptor.DistanceCoordinates.signed_intermediate_fit
#print axioms Raptor.DistanceCoordinates.signed_distance_fit
