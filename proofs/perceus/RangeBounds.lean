import Init

namespace Raptor.RangeBounds

/-- Enclose a signed product with all four corners. -/
theorem corners {x y a b c d l u : Int}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (ac : l ≤ a*c ∧ a*c ≤ u) (ad : l ≤ a*d ∧ a*d ≤ u)
    (bc : l ≤ b*c ∧ b*c ≤ u) (bd : l ≤ b*d ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have edge (z : Int) (zc : l ≤ z*c ∧ z*c ≤ u) (zd : l ≤ z*d ∧ z*d ≤ u) :
      l ≤ z*y ∧ z*y ≤ u := by
    by_cases h : 0 ≤ z
    · exact ⟨Int.le_trans zc.1 (Int.mul_le_mul_of_nonneg_left hy.1 h),
             Int.le_trans (Int.mul_le_mul_of_nonneg_left hy.2 h) zd.2⟩
    · have h' : z ≤ 0 := by omega
      exact ⟨Int.le_trans zd.1 (Int.mul_le_mul_of_nonpos_left h' hy.2),
             Int.le_trans (Int.mul_le_mul_of_nonpos_left h' hy.1) zc.2⟩
  have A := edge a ac ad
  have B := edge b bc bd
  by_cases h : 0 ≤ y
  · exact ⟨Int.le_trans A.1 (Int.mul_le_mul_of_nonneg_right hx.1 h),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 h) B.2⟩
  · have h' : y ≤ 0 := by omega
    exact ⟨Int.le_trans B.1 (Int.mul_le_mul_of_nonpos_right hx.2 h'),
           Int.le_trans (Int.mul_le_mul_of_nonpos_right hx.1 h') A.2⟩

/-- A range visits a prefix of the arithmetic progression. It may exit early. -/
def Visits (start stop step : Int) (k : Nat) : Prop :=
  ∀ i : Nat, i < k →
    if step > 0 then start + i*step < stop else start + i*step > stop

theorem count {start stop step : Int} {n k : Nat}
    (visits : Visits start stop step k)
    (limit : ∀ i : Nat, (if step > 0 then start + i*step < stop
                         else start + i*step > stop) → i < n) : k ≤ n := by
  by_cases h : n < k
  · exact False.elim ((Nat.lt_irrefl n) (limit n (visits n h)))
  · omega

end Raptor.RangeBounds
