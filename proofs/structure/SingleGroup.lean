import Std

/-! Specialization of the existing radix tables when the input fits in
one group. Assumes the table values specified by the compiler, including
the unpadded zero entry. No claim about code generation or timing. -/
namespace Raptor.SingleGroup

/- The two-group forms below also apply to the experimental packed
   count and reversal shortcuts, which are disabled after measurement. -/
/-- The unpadded half has size m+1 including the terminal high group. -/
theorem index (h : n < m) : m ≤ n+m ∧ n+m < m+(m+1) := by omega

theorem reverse (n m : Nat) (value scale : Nat → Nat)
    (empty : value m = 0) (unit : scale m = 1) (small : n < m) :
    value (n % m + (if n / m = 0 then m else 0)) * scale (n / m + m)
      + value (n / m + m) = value (n+m) := by
  simp [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, empty, unit]

theorem counts (n m : Nat) (packed : Nat → Nat) (shift mask : Nat)
    (empty : packed m = 0) (small : n < m) :
    (((packed (n % m + (if n / m = 0 then m else 0)) + packed (n / m + m)) >>> shift) &&& mask)
      = (packed (n+m) >>> shift) &&& mask := by
  simp [Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, empty]

def groups (combine : Nat → Nat → Nat) (lookup : Nat → Nat) (m : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | k+1, n, acc => groups combine lookup m k (n/m) (combine acc (lookup (n%m)))

/-- Each separate division emitted in the original unrolled expression. -/
theorem direct_index (h : n < m) (k : Nat) :
    n / (m^k) % m = if k = 0 then n else 0 := by
  cases k with
  | zero => simp [Nat.mod_eq_of_lt h]
  | succ k =>
    have pos : 0 < m^k := Nat.pow_pos (by omega)
    have bound : m ≤ m^k * m := Nat.le_mul_of_pos_left m pos
    simp [Nat.pow_succ, Nat.div_eq_of_lt (show n < m^k * m by omega)]

theorem unrolled (combine : Nat → Nat → Nat) (lookup : Nat → Nat) (n m k e : Nat)
    (start : ∀ x, combine e x = x) (empty : ∀ x, combine x (lookup 0) = x)
    (small : n < m) :
    (List.range (k+1)).foldl (fun acc j => combine acc (lookup (n / (m^j) % m))) e =
      lookup n := by
  induction k with
  | zero => simp [List.range_succ, Nat.mod_eq_of_lt small, start]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, direct_index small]
    simp [empty]

theorem tail (combine : Nat → Nat → Nat) (lookup : Nat → Nat) (m k acc : Nat)
    (empty : ∀ x, combine x (lookup 0) = x) :
    groups combine lookup m k 0 acc = acc := by
  induction k with
  | zero => rfl
  | succ k ih => simp [groups, empty, ih]

theorem reduce (combine : Nat → Nat → Nat) (lookup : Nat → Nat) (m k n e : Nat)
    (start : ∀ x, combine e x = x) (empty : ∀ x, combine x (lookup 0) = x)
    (small : n < m) : groups combine lookup m (k+1) n e = lookup n := by
  rw [groups,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,start,tail _ _ _ _ _ empty]

#print axioms index
#print axioms reverse
#print axioms counts
#print axioms direct_index
#print axioms unrolled
#print axioms tail
#print axioms reduce
end Raptor.SingleGroup
