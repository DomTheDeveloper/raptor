import Init

/- The magnitude-rounding step in finite.js. A sign can be applied after
   rounding. The scale has already selected one integer grid unit. -/
namespace Rounding

def distance (x y : Nat) : Nat := (x - y) + (y - x)

def pick (q r d : Nat) : Nat :=
  if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then q + 1 else q

def nearest (n d : Nat) : Nat := pick (n / d) (n % d) d

theorem midpoint_even (n d : Nat) (tie : 2 * (n % d) = d) :
    nearest n d % 2 = 0 := by
  unfold nearest pick
  split <;> omega

theorem minimum_error (n d k : Nat) (pos : d > 0) :
    distance n (nearest n d * d) ≤ distance n (k * d) := by
  have h : n / d * d + n % d = n := by
    rw [Nat.mul_comm (n / d)]
    exact Nat.div_add_mod n d
  have bound := Nat.mod_lt n pos
  unfold distance nearest pick
  by_cases hk : k ≤ n / d
  · have lower := Nat.mul_le_mul_right d hk
    split
    · simp only [Nat.add_mul, Nat.one_mul]
      omega
    · omega
  · have upper := Nat.mul_le_mul_right d (show n / d + 1 ≤ k by omega)
    simp only [Nat.add_mul, Nat.one_mul] at upper
    split
    · simp only [Nat.add_mul, Nat.one_mul]
      omega
    · omega

theorem carry_exact (p : Nat) : 2 * 2^p = 2^(p+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]

-- A square-root midpoint is never attained on this scaled integer grid.
theorem no_sqrt_tie (n m : Nat) : 4*n ≠ (2*m+1)*(2*m+1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  have h : 2*m*(2*m) = 4*(m*m) := by
    calc
      2*m*(2*m) = 2*(m*(2*m)) := by rw [Nat.mul_assoc 2 m]
      _ = 2*(2*(m*m)) := by rw [Nat.mul_left_comm m 2 m]
      _ = 4*(m*m) := by rw [← Nat.mul_assoc]
  omega

#print axioms midpoint_even
#print axioms minimum_error
#print axioms carry_exact
#print axioms no_sqrt_tie

end Rounding
