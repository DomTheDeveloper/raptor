import Std

/-! Exact reciprocal division and rounding for the scalar instruction folds. -/
namespace Raptor.Instructions

-- A fixed-point approximation strictly inside one source unit gives
-- exactly the same quotient by an integer divisor.
private theorem scaled {p s x m : Nat} (hm : 0 < m)
    (lo : x*s ≤ p*m) (hi : p*m < (x+1)*s) :
    p/s = x/m := by
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hm
    calc
      x/m*s*m = x/m*m*s := by ac_rfl
      _ ≤ x*s := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ p*m := lo
  · apply (Nat.mul_lt_mul_right hm).mp
    calc
      p*m < (x+1)*s := hi
      _ ≤ m*(x/m+1)*s := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ x hm)
      _ = (x/m+1)*s*m := by ac_rfl

private theorem roundFromBias {x h m : Nat} (hm : m = h+h) (hp : 0 < m) :
    (x+(h-1)+x/m%2)/m =
      if x%m > h ∨ x%m = h ∧ x/m%2 = 1 then x/m+1 else x/m := by
  have hr := Nat.mod_lt x hp
  have hb := Nat.mod_lt (x/m) (by decide : 0 < 2)
  conv =>
    lhs
    arg 1
    lhs
    lhs
    rw [← Nat.div_add_mod x m]
  rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_add_div hp]
  split
  · have a : (x%m + (h-1 + x/m%2))/m = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    omega
  · have a : (x%m + (h-1 + x/m%2))/m = 0 := Nat.div_eq_of_lt (by omega)
    omega

-- The compile-time upper bound controls the reciprocal error at every
-- admitted input. D is a power of two no larger than S/m.
theorem nearestEven {x top m h s half c d : Nat}
    (hTop : x ≤ top) (hm : m = h+h) (hp : 0 < m)
    (hs : s = half+half) (hd : d*m ≤ s) (hc : s ≤ c*m)
    (err : top*(c*m-s) < d*m) :
    (x*c + (half-d) + (x*c/s%2)*d)/s =
      if x%m > h ∨ x%m = h ∧ x/m%2 = 1 then x/m+1 else x/m := by
  have hlo := Nat.mul_le_mul_left x hc
  have hhi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (c*m-s) hTop) err
  rw [Nat.mul_sub] at hhi
  rw [← Nat.mul_assoc] at hlo hhi
  have hq : x*c/s = x/m := scaled hp hlo (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hA : half*m = h*s := by
    rw [hm, hs, Nat.mul_add, Nat.mul_add, Nat.mul_comm half h]
  have hD : d ≤ half := by
    have := Nat.mul_le_mul_left d (show 2 ≤ m by omega)
    omega
  have hs1 : s ≤ h*s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ h by omega)
  rw [hq, ← roundFromBias hm hp]
  apply scaled hp
  all_goals
    have ht : x/m%2 = 0 ∨ x/m%2 = 1 := by omega
    rcases ht with t|t <;>
      simp only [t, Nat.add_mul, Nat.zero_mul, Nat.one_mul, Nat.sub_mul,
        Nat.add_zero, hA] <;> omega

-- The blend N = x*w+y*(M-w) lies in [0,M²]. With C*M+1=S and M odd,
-- the reciprocal loses at most M², less than the half-unit rounding gap.
theorem blend {x y w m h s half c : Nat}
    (hx : x ≤ m) (hy : y ≤ m) (hw : w ≤ m)
    (hm : m = h+h+1) (hs : s = half+half)
    (hc : c*m+1 = s) (gap : m*m < half)
    (fit : m*m*c+m+half < 2^32) :
    let n := x*w + y*(m-w)
    let result := ((x:Int)-y)*w*c + y*s + half
    0 ≤ result ∧ result < 2^32 ∧ result.toNat/s = (n+h)/m := by
  intro n result
  have hn : n ≤ m*m := by
    have := Nat.add_le_add (Nat.mul_le_mul_right w hx) (Nat.mul_le_mul_right (m-w) hy)
    rw [← Nat.mul_add, Nat.add_sub_of_le hw] at this
    exact this
  have hn' : n*c*m+n = n*s := by
    rw [Nat.mul_assoc, ← Nat.mul_succ, ← hc]
  have ha : half*m = h*s+half := by
    rw [hm, hs, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_add, Nat.mul_comm half h]
  have hy' := Nat.mul_le_mul_right m hy
  have form : result = ↑(n*c+y+half) := by
    unfold result n
    rw [← hc]
    simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hw, Int.ofNat_one]
    grind
  rw [form, Int.toNat_natCast]
  have := Nat.mul_le_mul_right c hn
  refine ⟨by omega, by omega, ?_⟩
  · apply scaled (by omega)
    all_goals simp only [Nat.add_mul, Nat.one_mul, ha]; omega

-- Bounds for the widened multiply and the signed difference before the
-- final uint32_t conversion. S ≤ 2^31 and m ≥ 2 imply C ≤ 2^30.
theorem nearestFits {x c s d : Nat} (hx : x < 2^32) (hc : c ≤ 2^30)
    (hs : s ≤ 2^31) (hd : d ≤ s/2) :
    x*c + (s/2-d) + (x*c/s%2)*d < 2^63 := by
  have h := Nat.mul_le_mul (show x ≤ 2^32 by omega) hc
  have hz := Nat.mul_le_mul_right d (show x*c/s%2 ≤ 1 by omega)
  omega

theorem deltaFits {x y w c : Nat} (hc : c ≤ 65793) (hx : x ≤ 255) (hy : y ≤ 255) (hw : w ≤ 255) :
    let z := ((x:Int)-y)*w
    (-(2^31)) ≤ z ∧ z < 2^31 ∧ -(2^63) ≤ z*c ∧ z*c < 2^63 := by
  intro z
  have h₁ := Nat.mul_le_mul hx hw
  have h₂ := Nat.mul_le_mul hy hw
  have h₃ := Nat.mul_le_mul h₁ hc
  have h₄ := Nat.mul_le_mul h₂ hc
  unfold z
  simp only [Int.sub_mul, ← Int.natCast_mul]
  omega

-- Ceiling reciprocals used for small runtime denominators. One table row
-- per possible positive denominator, independent of the input distribution.
theorem tableDivision (x n s : Nat) (hn : 0 < n) (safe : x*n < s) :
    x * ((s + (n-1))/n) / s = x/n := by
  let c := (s + (n-1))/n
  have upper : c*n ≤ s+(n-1) := Nat.div_mul_le_self _ _
  have extra : s+(n-1) < n*(c+1) := Nat.lt_mul_div_succ _ hn
  have lower : s ≤ c*n := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n c] at extra
    omega
  apply scaled hn
  · rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ lower
  · calc
      x*c*n = x*(c*n) := Nat.mul_assoc _ _ _
      _ ≤ x*(s+n) := Nat.mul_le_mul_left _ (by omega)
      _ = x*s+x*n := Nat.mul_add _ _ _
      _ < (x+1)*s := by rw [Nat.add_mul, Nat.one_mul]; omega

theorem splitCost (n q r x : Nat) (decomp : x = n*q+r) (hr : r < n) :
    (n-r)*q*q + r*(q+1)*(q+1) = q*(x+r)+r := by
  have h : n-r+r = n := by omega
  generalize n-r = t at h ⊢
  grind

theorem splitBounds (n q r x : Nat) (decomp : x = n*q+r) (hr : r < n)
    (safe : x < 2^30) :
    x+r < 2^32 ∧ q*(x+r)+r < 2^63 := by
  have h := Nat.mul_le_mul_right q (show 1 ≤ n by omega)
  rw [Nat.one_mul] at h
  have b := Nat.mul_le_mul (show q ≤ 2^30 by omega) (show x+r ≤ 2^31 by omega)
  omega

end Raptor.Instructions

#print axioms Raptor.Instructions.nearestEven
#print axioms Raptor.Instructions.blend
#print axioms Raptor.Instructions.nearestFits
#print axioms Raptor.Instructions.deltaFits
