import Std

/- Arithmetic of the bounded table in certified/src/reductions.js.
   Every split consumes a whole power of the radix. The final quotient
   can index the same table without another reduction modulo that power. -/
namespace Raptor.DigitSum

def total (b : Nat) (hb : 1 < b) (n : Nat) : Nat :=
  if n = 0 then 0 else n % b + total b hb (n / b)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hb

theorem step (b : Nat) (hb : 1 < b) (n : Nat) :
    total b hb n = n % b + total b hb (n / b) := by
  by_cases h : n = 0
  · simp [h]
  · rw [total, if_neg h]

theorem split_exact (b : Nat) (hb : 1 < b) (width n : Nat) :
    total b hb n = total b hb (n % b^width) + total b hb (n / b^width) := by
  induction width generalizing n with
  | zero =>
    have z : total b hb 0 = 0 := by rw [total]; simp
    simp [Nat.mod_one, z]
  | succ w ih =>
    rw [step b hb n, ih (n / b), Nat.pow_succ', step b hb (n % (b * b^w)),
        Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul,
        Nat.add_assoc]

theorem indices (b : Nat) (hb : 1 < b) (w n bound : Nat)
    (valid : n ≤ bound) (chunk : b^w ≤ 1024) (fits : bound / b^w < 1024) :
    let entries := max (b^w) (bound / b^w + 1)
    n % b^w < entries ∧ n / b^w < entries ∧ entries ≤ 1024 := by
  have := Nat.mod_lt n (Nat.pow_pos (by omega : 0 < b) (n := w))
  have hi : n / b^w ≤ bound / b^w := Nat.div_le_div_right valid
  dsimp
  omega

theorem byte (b : Nat) (hb : 1 < b) (small : b ≤ 16) (n : Nat) (index : n < 1024) :
    total b hb n < 256 := by
  have aux (k x : Nat) (h : x < 2^k) : total b hb x ≤ 15*k := by
    induction k generalizing x with
    | zero =>
      have z : x = 0 := by simpa using h
      rw [z, total]; simp
    | succ k ih =>
      rw [Nat.pow_succ] at h
      have hx := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
        (Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left (2^k) (by omega : 2 ≤ b)))
      have := ih (x / b) hx
      have rem := Nat.mod_lt x (by omega : 0 < b)
      rw [step]
      omega
  have := aux 10 n index
  omega

end Raptor.DigitSum
