import Std

/-!
Exact skipping for deterministic loops. The state must contain everything read by
the transition, the per-step contribution and any control decisions. The additive
accumulator is separate and cannot influence them. Use zero weight for a loop
without a reduction. The count is a number of enabled steps, not a loop index.
-/
namespace CycleJump

variable {S : Type} (step : S → S) (weight : S → Int)

/-- Execute exactly n scalar iterations, charging each weight before stepping. -/
def run : Nat → S → Int → S × Int
  | 0, x, a => (x, a)
  | n + 1, x, a => run n (step x) (a + weight x)

theorem run_add (m n : Nat) (x : S) (a : Int) :
    run step weight (m + n) x a =
      run step weight n (run step weight m x a).1 (run step weight m x a).2 := by
  induction m generalizing x a with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add, run, run, ih]

/-- An observed change in total can be replayed from any other total. -/
theorem translate (n : Nat) (x : S) (a b : Int) :
    run step weight n x b =
      ((run step weight n x a).1, b + ((run step weight n x a).2 - a)) := by
  induction n generalizing x a b with
  | zero => simp [run]
  | succ n ih =>
    rw [run, run, ih (step x) (a + weight x) (b + weight x)]
    exact Prod.ext rfl (by dsimp; omega)

variable {x : S} {d : Nat} {saved now : Int}

/-- The first projection of the observation is exactly the state repetition.
The second records the accumulator at the end of that already executed period. -/
theorem periods (obs : run step weight d x saved = (x, now)) (q : Nat) (a : Int) :
    run step weight (q * d) x a = (x, a + (q : Int) * (now - saved)) := by
  induction q with
  | zero => simp [run]
  | succ q ih =>
    rw [Nat.succ_mul, run_add, ih]
    dsimp
    rw [translate step weight d x saved, obs,
      Int.add_mul, Int.one_mul, Int.add_assoc]

theorem skip (obs : run step weight d x saved = (x, now)) (remaining : Nat) (a : Int) :
    run step weight remaining x a =
      run step weight (remaining % d) x (a + (remaining / d : Nat) * (now - saved)) := by
  conv => lhs; arg 3; rw [← Nat.div_add_mod' remaining d]
  rw [run_add, periods step weight obs]

/-- The checkpoint may be arbitrarily far from entry. Skip only complete
additional periods after the matching observation, then execute the tail. -/
theorem from_checkpoint {entry : S} {initial : Int} {pre : Nat}
    (checkpoint : run step weight pre entry initial = (x, saved))
    (obs : run step weight d x saved = (x, now)) (remaining : Nat) :
    run step weight (pre + d + remaining) entry initial =
      run step weight (remaining % d) x (now + (remaining / d : Nat) * (now - saved)) := by
  rw [run_add, run_add step weight pre, checkpoint]
  dsimp
  rw [obs]
  exact skip step weight obs remaining now

/-- When no period fits, take one ordinary iteration. Both alternatives
decrease the natural-number variant of a loop with work left to do. -/
theorem progress (remaining : Nat) (work : 0 < remaining) :
    (if 0 < d ∧ d ≤ remaining then remaining % d else remaining - 1) < remaining := by
  split
  · rename_i h
    exact Nat.lt_of_lt_of_le (Nat.mod_lt remaining h.1) h.2
  · omega

/-- Symmetric per-step bounds cover both positive and negative reductions. -/
theorem bounded {B : Int} (bound : ∀ y, -B ≤ weight y ∧ weight y ≤ B)
    (n : Nat) (x : S) (a : Int) :
    a - (n : Int) * B ≤ (run step weight n x a).2 ∧
      (run step weight n x a).2 ≤ a + (n : Int) * B := by
  induction n generalizing x a with
  | zero => simp [run]
  | succ n ih =>
    have h := ih (step x) (a + weight x)
    have hw := bound x
    rw [run, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Every scalar prefix of the budget, including the post-jump total,
can be represented exactly as a signed 64-bit integer. -/
theorem prefix_exact {B : Int} (bound : ∀ y, -B ≤ weight y ∧ weight y ≤ B)
    {n budget : Nat} (le : n ≤ budget) (x : S) (a : Int)
    (lo : -2 ^ 63 ≤ a - (budget : Int) * B) (hi : a + (budget : Int) * B < 2 ^ 63) :
    (Int64.ofInt (run step weight n x a).2).toInt = (run step weight n x a).2 := by
  have h := bounded step weight bound n x a
  have hw := bound x
  have hmul := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) (show 0 ≤ B by omega)
  apply Int64.toInt_ofInt_of_le <;> omega

/-- With a budget for the signed delta itself as well as the running total,
neither subtraction of the saved value nor multiplication by q nor the
addition to the current total can overflow. -/
theorem jump_exact {B : Int} (bound : ∀ y, -B ≤ weight y ∧ weight y ≤ B)
    (obs : run step weight d x saved = (x, now)) {q budget : Nat}
    (cycleFits : d ≤ budget) (skipFits : q * d ≤ budget)
    (deltaFits : (budget : Int) * B < 2 ^ 63)
    (lo : -2 ^ 63 ≤ now - (budget : Int) * B) (hi : now + (budget : Int) * B < 2 ^ 63) :
    (Int64.ofInt (now - saved)).toInt = now - saved ∧
    (Int64.ofInt ((q : Int) * (now - saved))).toInt = (q : Int) * (now - saved) ∧
    (Int64.ofInt (now + (q : Int) * (now - saved))).toInt = now + (q : Int) * (now - saved) := by
  have low : -2 ^ 63 ≤ 0 - (budget : Int) * B := by omega
  have high : 0 + (budget : Int) * B < 2 ^ 63 := by omega
  have h1 := prefix_exact step weight bound cycleFits x 0 low high
  have h2 := prefix_exact step weight bound skipFits x 0 low high
  have h3 := prefix_exact step weight bound skipFits x now lo hi
  rw [translate step weight d x saved 0, obs] at h1
  rw [periods step weight obs] at h2 h3
  simp only [Int.zero_add] at h1 h2
  exact ⟨h1, h2, h3⟩

/-- State-only iteration of the transition, independent of the reduction. -/
def advance : Nat → S → S
  | 0, y => y
  | n + 1, y => advance n (step y)

theorem state_eq (n : Nat) (y : S) (a : Int) :
    (run step weight n y a).1 = advance step n y := by
  induction n generalizing y a with
  | zero => rfl
  | succ n ih => exact ih (step y) (a + weight y)

theorem observe (cycle : advance step d x = x) (a : Int) :
    run step weight d x a = (x, (run step weight d x a).2) := by
  exact Prod.ext ((state_eq step weight d x a).trans cycle) rfl

/-- A detector returns (period length, saved total). A zero or too-long
period requests a scalar step. Only a used observation must be correct. -/
def Sound (detect : Nat → S → Int → Nat × Int) : Prop :=
  ∀ n y a, let p := detect n y a
           0 < p.1 ∧ p.1 ≤ n → run step weight p.1 y p.2 = (y, a)

/-- Repeated skipping. Lean checks termination for *any* detector. -/
def execute (detect : Nat → S → Int → Nat × Int) (n : Nat) (y : S) (a : Int) :
    S × Int :=
  if _h : 0 < n then
    let p := detect n y a
    if _ok : 0 < p.1 ∧ p.1 ≤ n then
      execute detect (n % p.1) y (a + (n / p.1 : Nat) * (a - p.2))
    else
      execute detect (n - 1) (step y) (a + weight y)
  else (y, a)
termination_by n
decreasing_by
  · exact Nat.lt_of_lt_of_le (Nat.mod_lt n _ok.1) _ok.2
  · omega

theorem execute_eq_run {detect : Nat → S → Int → Nat × Int}
    (valid : Sound step weight detect) (n : Nat) (y : S) (a : Int) :
    execute step weight detect n y a = run step weight n y a := by
  induction n using Nat.strongRecOn generalizing y a with
  | ind n ih =>
    rw [execute]
    split
    · dsimp only
      split
      · rename_i ok
        rw [ih _ (Nat.lt_of_lt_of_le (Nat.mod_lt n ok.1) ok.2)]
        exact (skip step weight (valid n y a ok) n a).symm
      · cases n with
        | zero => omega
        | succ k => exact ih k (Nat.lt_succ_self k) (step y) (a + weight y)
    · have h : n = 0 := by omega
      rw [h, run]

end CycleJump

namespace CycleJump

variable {S : Type} (step : S → S) (weight : S → Int)
  {incLo incHi seedLo seedHi initial : Int} {budget : Nat}

/-- The two endpoints used by the emitter cover every prefix, including
the empty one, even when the entire increment interval has one sign. -/
theorem prefix_interval (inc : ∀ y, incLo ≤ weight y ∧ weight y ≤ incHi)
    (seed : seedLo ≤ initial ∧ initial ≤ seedHi) (entry : S)
    {n : Nat} (fits : n ≤ budget) :
    seedLo + min 0 incLo * (budget : Int) ≤ (run step weight n entry initial).2 ∧
    (run step weight n entry initial).2 ≤ seedHi + max 0 incHi * (budget : Int) := by
  have exactBounds (k : Nat) (x : S) (a : Int) :
      a + incLo * (k : Int) ≤ (run step weight k x a).2 ∧
      (run step weight k x a).2 ≤ a + incHi * (k : Int) := by
    induction k generalizing x a with
    | zero => simp [run]
    | succ k ih =>
      have h := ih (step x) (a + weight x)
      have hw := inc x
      rw [run, Int.natCast_succ, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
      omega
  have lo := Int.mul_le_mul_of_nonpos_left (Int.min_le_left 0 incLo) (Int.ofNat_le.mpr fits)
  have hi := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr fits) (Int.le_max_left 0 incHi)
  have lo' := Int.mul_le_mul_of_nonneg_right (Int.min_le_right 0 incLo) (Int.natCast_nonneg n)
  have hi' := Int.mul_le_mul_of_nonneg_right (Int.le_max_right 0 incHi) (Int.natCast_nonneg n)
  have h := exactBounds n entry initial
  omega

def fits64 (v : Int) : Prop := -2 ^ 63 ≤ v ∧ v < 2 ^ 63

def fits128 (v : Int) : Prop := -2 ^ 127 ≤ v ∧ v < 2 ^ 127

/-- Widening before subtraction allows deltas outside the signed 64-bit
range. The entire expression fits signed 128 bits even at the maximum count. -/
theorem wide_arithmetic {now saved : Int} {q : Nat}
    (cur : fits64 now) (base : fits64 saved) (count : q ≤ 2 ^ 63 - 1) :
    fits128 (now - saved) ∧ fits128 ((now - saved) * (q : Int)) ∧
      fits128 (now + (now - saved) * (q : Int)) := by
  unfold fits64 at cur base
  have lo := Int.mul_le_mul_of_nonneg_right
    (show -(2 ^ 64 - 1) ≤ now - saved by omega) (Int.natCast_nonneg q)
  have hi := Int.mul_le_mul_of_nonneg_right
    (show now - saved ≤ 2 ^ 64 - 1 by omega) (Int.natCast_nonneg q)
  unfold fits128
  omega

/-- At an observed repetition, both saved totals are ordinary prefixes.
The widened update narrows exactly, and running the residual iterations
from that narrowed total gives the original state and reduction. -/
theorem checked_skip {entry x : S} {saved now : Int} {pre d remaining : Nat}
    (inc : ∀ y, incLo ≤ weight y ∧ weight y ≤ incHi)
    (seed : seedLo ≤ initial ∧ initial ≤ seedHi)
    (lo : -2 ^ 63 ≤ seedLo + min 0 incLo * (budget : Int))
    (hi : seedHi + max 0 incHi * (budget : Int) < 2 ^ 63)
    (count : budget ≤ 2 ^ 63 - 1) (fits : pre + d + remaining ≤ budget)
    (checkpoint : run step weight pre entry initial = (x, saved))
    (obs : run step weight d x saved = (x, now)) :
    let q := remaining / d
    let post := now + (now - saved) * (q : Int)
    (∀ n ≤ budget, fits64 (run step weight n entry initial).2) ∧
    fits128 (now - saved) ∧ fits128 ((now - saved) * (q : Int)) ∧
    fits128 post ∧ fits64 post ∧ (Int64.ofInt post).toInt = post ∧
    run step weight (pre + d + remaining) entry initial =
      run step weight (remaining % d) x (Int64.ofInt post).toInt := by
  have safe (n : Nat) (le : n ≤ budget) : fits64 (run step weight n entry initial).2 := by
    have h := prefix_interval step weight inc seed entry le
    unfold fits64
    omega
  have observed : run step weight (pre + d) entry initial = (x, now) := by
    rw [run_add, checkpoint]
    exact obs
  have base := safe pre (by omega)
  have cur := safe (pre + d) (by omega)
  rw [checkpoint] at base
  rw [observed] at cur
  have quot := Nat.div_le_self remaining d
  obtain ⟨sub, mul, add⟩ := wide_arithmetic (now := now) (saved := saved)
    (q := remaining / d) cur base (by omega)
  have skipped := Nat.div_mul_le_self remaining d
  have post := safe (pre + d + remaining / d * d) (by omega)
  rw [run_add, observed] at post
  dsimp only at post
  rw [periods step weight obs, Int.mul_comm] at post
  have narrow := Int64.toInt_ofInt_of_le post.1 post.2
  refine ⟨safe, sub, mul, add, post, narrow, ?_⟩
  rw [from_checkpoint step weight checkpoint obs, Int.mul_comm]
  exact congrArg (run step weight (remaining % d) x) narrow.symm

end CycleJump

namespace CycleJump
variable {S : Type} [DecidableEq S] (step : S → S) (weight : S → Int)

/-- Checkpoint scheme used by cyclejump.js. Work in natural numbers for
counts. When a checkpoint matches, only the remainder needs evaluation. -/
def scan (n : Nat) (y : S) (total : Int) (anchor : S) (base : Int)
    (age window : Nat) : S × Int :=
  match n with
  | 0 => (y, total)
  | left + 1 =>
    let z := step y
    let a := total + weight y
    let length := age + 1
    if length ≤ left ∧ z = anchor then
      scan (left % length) z (a + (left / length : Nat) * (a - base))
        anchor base length window
    else if length = window then
      scan left z a z a 0 (window * 2)
    else
      scan left z a anchor base length window
termination_by n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.mod_le _ _)
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_self _

/-- After a skip, the saved sum may be stale. It is then ineligible for
another skip until a new checkpoint is saved, since fewer steps remain
than the distance to the old checkpoint. -/
theorem scan_exact (n : Nat) (y : S) (a : Int) (anchor : S) (base : Int)
    (age window : Nat) (ok : run step weight age anchor base = (y,a) ∨ n < age) :
    scan step weight n y a anchor base age window = run step weight n y a := by
  induction n using Nat.strongRecOn generalizing y a anchor base age window with
  | ind n ih =>
    cases n with
    | zero => rw [scan,run]
    | succ n =>
      rw [scan,run]
      have valid : run step weight (age+1) anchor base =
          (step y,a + weight y) ∨ n < age+1 := by
        rcases ok with h | h
        · left
          rw [run_add, h]
          rfl
        · right; omega
      split
      · rename_i take
        have obs : run step weight (age+1) (step y) base = (step y,a + weight y) := by
          rw [take.2]
          rw [take.2] at valid
          exact valid.resolve_right (Nat.not_lt.mpr take.1)
        rw [ih _ (Nat.lt_succ_of_le (Nat.mod_le _ _)) _ _ _ _ _ _
          (Or.inr (Nat.mod_lt n (Nat.succ_pos age)))]
        exact (skip step weight obs n (a + weight y)).symm
      · split
        · exact ih _ (Nat.lt_succ_self n) _ _ _ _ _ _ (Or.inl rfl)
        · exact ih _ (Nat.lt_succ_self n) _ _ _ _ _ _ valid

theorem compiled_scan (n : Nat) (x : S) (a : Int) :
    scan step weight n x a x a 0 1 = run step weight n x a :=
  scan_exact step weight n x a x a 0 1 (Or.inl rfl)

#print axioms compiled_scan
#print axioms checked_skip
end CycleJump
