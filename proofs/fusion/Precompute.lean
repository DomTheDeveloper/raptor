import Std

/-! Closed evaluation examples, residue selection and overlapping vector tails.
    The source sums use ℕ because all inputs and intermediate values here are
    nonnegative. These are semantic identities, independent of the matcher. -/
namespace Raptor.Precompute

def squares (n : Nat) := (List.range n).foldl (fun s i => s + i*i) 0

theorem squareFormula (n : Nat) :
    6 * squares n + 3*n*n = 2*n*n*n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : squares (n+1) = squares n + n*n := by
      simp [squares, List.range_succ]
    rw [step]
    grind

theorem closedOutput : squares 50000 = 41665416675000 := by
  have aux : ∀ t : Nat, 6*t + 3*50000*50000 = 2*50000*50000*50000 + 50000 →
      t = 41665416675000 := by intro t h; omega
  exact aux _ (squareFormula 50000)

def score (x n : Nat) := (List.range n).foldl (fun s i => s + (x*x + i)) 0

theorem scoreFormula (x n : Nat) : 2 * score x n + n = 2*n*x*x + n*n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have step : score x (n+1) = score x n + (x*x + n) := by
      simp [score, List.range_succ]
    rw [step]
    grind

theorem rtlSpec (x : Nat) :
    score x 10000 % 65536 = (10000*x*x + 49995000) % 65536 := by
  have h := scoreFormula x 10000
  have e : score x 10000 = 10000*x*x + 49995000 := by grind
  rw [e]

-- A table indexed by x % m can start at an arbitrary nonnegative lower
-- bound. All reads of the varying argument factor through that remainder.
def representative (lo m i : Nat) := lo + (m+i-lo%m)%m

theorem inRange (lo hi m i : Nat) (pos : 0 < m) (cover : lo+m ≤ hi+1) :
    lo ≤ representative lo m i ∧ representative lo m i ≤ hi := by
  have := Nat.mod_lt (m+i-lo%m) pos
  unfold representative
  omega

theorem correctKey (lo m i : Nat) (pos : 0 < m) (lt : i < m) :
    representative lo m i % m = i := by
  unfold representative
  have h := Nat.mod_lt lo pos
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod lo, Nat.add_sub_of_le (by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt lt]

theorem lookup {α : Type} (f : Nat → α) (lo m x : Nat) (pos : 0 < m)
    (depends : ∀ a b, a % m = b % m → f a = f b) :
    f (representative lo m (x%m)) = f x :=
  depends _ _ (correctKey _ _ _ pos (Nat.mod_lt _ pos))

-- A final full vector starting at n-16 includes each residual byte
-- exactly once, discarding all previously processed positions.
theorem maskedTail (n j k : Nat) (start : 16 ≤ n) (residual : j < n)
    (close : n < j+16) :
    (j ≤ k ∧ k < n) ↔
      ∃ i : Nat, (i < 16 ∧ n-16+i = k ∧ n-16+i+1 > j) ∧
        (∀ t : Nat, n-16+t = k → t = i) := by
  constructor
  · intro h
    exact ⟨k-(n-16), by omega, by intro i h'; omega⟩
  · rintro ⟨i,h,_⟩
    omega

theorem dotLimit : 255 * (4096 * 4097 / 2) < 2^31 ∧ 4096 * 255 * 255 < 2^31 := by
  decide

theorem absBranch (a b : Int) :
    (if a > b then a - b else b - a) = (a - b).natAbs := by
  split <;> omega

end Raptor.Precompute
