import Init

namespace Raptor.ScalarFolds

def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => triangle n + (n + 1)

def squares : Nat → Nat
  | 0 => 0
  | n + 1 => squares n + (n + 1) * (n + 1)

theorem triangle_formula (n : Nat) : triangle n = n * (n + 1) / 2 := by
  have twice : ∀ k, triangle k * 2 = k * (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [triangle, Nat.add_mul, ih]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
  have := twice n
  omega

theorem squares_formula (n : Nat) : squares n = n * (n + 1) * (2*n + 1) / 6 := by
  have six : ∀ k, squares k * 6 = k * (k + 1) * (2*k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [squares, Nat.add_mul, ih]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm 2 k, ← Nat.mul_assoc]
      omega
  have := six n
  omega

end Raptor.ScalarFolds
