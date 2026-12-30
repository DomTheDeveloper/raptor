import Std

/-! The decimal reduction on one contiguous run in little-endian order.
The digit just before a delimiter is the head. Only its three immediate
predecessors can contribute to a remainder modulo ten thousand. -/
namespace Raptor.Decimal

abbrev Digit := Fin 10

def value : List Digit → Nat
  | [] => 0
  | d :: ds => d.val + 10 * value ds

theorem truncate (k : Nat) (ds : List Digit) :
    value (ds.take k) < 10^k ∧
    ∃ q, value ds = value (ds.take k) + 10^k*q := by
  induction k generalizing ds with
  | zero => simp [value]
  | succ k ih =>
    cases ds with
    | nil => simp [value, Nat.pow_pos]; exact ⟨0, by simp⟩
    | cons d ds =>
      obtain ⟨lt, q, eq⟩ := ih ds
      have := d.isLt
      simp only [List.take_succ_cons, value, Nat.pow_succ]
      exact ⟨by omega, q, by grind⟩

theorem lastFour (ds : List Digit) :
    value ds % 10000 = value (ds.take 4) := by
  obtain ⟨lt,q,eq⟩ := truncate 4 ds
  rw [show (10000 : Nat) = 10^4 by decide, eq, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt lt]

theorem weights (a b c d : Digit) (rest : List Digit) :
    value (a::b::c::d::rest) % 10000 =
      a.val + 10*b.val + 100*c.val + 1000*d.val := by
  rw [lastFour]
  simp [value]
  omega

-- The vectorized prefix classifies positions with four bytes of lookahead.
-- Its scalar suffix ignores the overlap before the same boundary.
theorem partition (n cursor i : Nat) (look : cursor+4 ≤ n) (pos : i < n) :
    (i < cursor ∧ i+4 < n) ∨ (cursor ≤ i ∧ i < n) := by omega

theorem dropSaturated (drop : Nat) (bounded : drop ≤ 255) : max 255 drop = 255 := by
  omega

end Raptor.Decimal
