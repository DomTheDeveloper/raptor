import Std

/-! A power-of-two division loop ends at the first zero. The emitter
uses a bit scan of the nonzero odd number 2*x+1, including when x=0. -/
namespace Raptor.RadixWidth

def after (x k : Nat) : Nat → Nat
  | 0 => x
  | i+1 => after x k i / (2^k)

def digits (x k : Nat) := ((2*x+1).log2 + k - 1) / k

theorem after_eq (x k i : Nat) : after x k i = x / 2^(i*k) := by
  induction i with
  | zero => simp [after]
  | succ i ih => rw [after, ih, Nat.div_div_eq_div_mul, Nat.succ_mul, Nat.pow_add]

theorem scan (x t : Nat) : (2*x+1).log2 ≤ t ↔ x < 2^t := by
  have h : t+1 ≤ (2*x+1).log2 ↔ 2^(t+1) ≤ 2*x+1 := Nat.le_log2 (by omega)
  rw [Nat.pow_succ] at h
  omega

theorem stop (x k i : Nat) (hk : 0 < k) :
    after x k i = 0 ↔ digits x k ≤ i := by
  rw [after_eq, Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide)), ← scan, digits,
      ← Nat.lt_succ_iff, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul i k]
  omega

theorem exact_iterations (x k : Nat) (hk : 0 < k) :
    after x k (digits x k) = 0 ∧ ∀ i < digits x k, 0 < after x k i := by
  refine ⟨(stop x k _ hk).mpr (Nat.le_refl _), ?_⟩
  intro i hi
  have := stop x k i hk
  omega

theorem scan32 (x : Nat) (h : x < 2^31) : 0 < 2*x+1 ∧ 2*x+1 < 2^32 := by omega
theorem scan64 (x : Nat) (h : x < 2^63) : 0 < 2*x+1 ∧ 2*x+1 < 2^64 := by omega

#print axioms exact_iterations
end Raptor.RadixWidth
