/- The rules behind limits with log log n, squares against a number, runs that are the same
   for all large inputs, divisors that seldom divide, and traps. See certified/src/least.js,
   relations.js, theory.js, fate.js and predict.js. -/
import Theory
namespace Decided
open Theory

/-- 2^k ≤ m has k+1 digits or more. -/
theorem digits_ge : ∀ (k m : Nat), 2^k ≤ m → k+1 ≤ digits m := by
  intro k; induction k with
  | zero => intro m h; rw [digits]; simp at h; split <;> omega
  | succ k ih =>
    intro m h; have p : 2^(k+1) = 2^k*2 := Nat.pow_succ 2 k
    have := ih (m/2) (by omega); have : 0 < 2^k := Nat.pow_pos (by omega)
    rw [digits]; split <;> omega
/-- A number that is squared in every trip, from 2 up. -/
theorem squared (x : Nat → Nat) (n : Nat) (two : 2 ≤ x 0) (up : ∀ k, k < n → x k * x k ≤ x (k+1)) : ∀ k, k ≤ n → 2^(2^k) ≤ x k := by
  intro k; induction k with
  | zero => intro _; simpa using two
  | succ k ih =>
    intro le; have a := ih (by omega); have b := up k (by omega)
    have : 2^(2^(k+1)) = 2^(2^k) * 2^(2^k) := by rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega
    rw [this]; exact Nat.le_trans (Nat.mul_le_mul a a) b
/-- `square` in relations.js: x grows by 1 or more and to its square or more, from 0 up. While it
    is at most M there are at most digits(digits(M)) + 2 trips. -/
theorem squares_up (x : Nat → Nat) (n M : Nat) (more : ∀ k, k < n → x k + 1 ≤ x (k+1)) (up : ∀ k, k < n → x k * x k ≤ x (k+1))
    (test : ∀ k, k < n → x k ≤ M) : n ≤ digits (digits M) + 2 := by
  rcases Nat.lt_or_ge n 3 with small | big
  · omega
  · have one := more 0 (by omega); have two := more 1 (by omega)
    have s := squared (fun k => x (k+2)) (n-3) (by have a : x 0 + 1 ≤ x 1 := one; have b : x 1 + 1 ≤ x 2 := two; show 2 ≤ x 2; omega) (fun k h => up (k+2) (by omega)) (n-3) (Nat.le_refl _)
    have t := test (n-3+2) (by omega)
    have a := digits_ge _ _ (Nat.le_trans s t); have b := digits_ge (n-3) (digits M) (by omega); omega

/-- `squaring` in least.js: a trip makes x at most S * x^2, or S from 0, with S ≤ 2^s. If x starts
    below 2^D, then after k trips x * 2^s is below 2^(2^k * (D + s)). -/
theorem squares_down (x : Nat → Nat) (S s D n : Nat) (hS : S ≤ 2^s) (one : 1 ≤ D) (start : x 0 < 2^D)
    (up : ∀ k, k < n → x (k+1) ≤ S * (max (x k) 1 * max (x k) 1)) : ∀ k, k ≤ n → max (x k) 1 * 2^s < 2^(2^k * (D+s)) := by
  intro k; induction k with
  | zero =>
    intro _; have p : 0 < 2^s := Nat.pow_pos (by omega)
    have : max (x 0) 1 < 2^D := by have : 2^1 ≤ 2^D := Nat.pow_le_pow_right (by omega) one; omega
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right this p
  | succ k ih =>
    intro le; have a := ih (by omega); have b := up k (by omega); have p : 0 < 2^s := Nat.pow_pos (by omega)
    have e : 2^(2^(k+1) * (D+s)) = 2^(2^k * (D+s)) * 2^(2^k * (D+s)) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.two_mul]
    generalize hm : max (x k) 1 = m at a b
    have m1 : 1 ≤ m := by omega
    have c : max (x (k+1)) 1 ≤ 2^s * (m*m) := by
      have h1 : S*(m*m) ≤ 2^s*(m*m) := Nat.mul_le_mul_right _ hS
      have h2 : 1*1 ≤ 2^s*(m*m) := Nat.mul_le_mul p (Nat.mul_le_mul m1 m1)
      omega
    calc max (x (k+1)) 1 * 2^s ≤ 2^s*(m*m) * 2^s := Nat.mul_le_mul_right _ c
      _ = (m*2^s)*(m*2^s) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ < _ := by rw [e]; exact Nat.mul_lt_mul_of_lt_of_lt a a
/-- So a test c * x^d < B goes on while 2^k * (D+s) * d + w is at most L, where c ≤ 2^w and 2^L ≤ B. -/
theorem squares_go_on (x : Nat → Nat) (S s D n c w d L B : Nat) (hS : S ≤ 2^s) (one : 1 ≤ D) (start : x 0 < 2^D) (dpos : 0 < d)
    (up : ∀ k, k < n → x (k+1) ≤ S * (max (x k) 1 * max (x k) 1)) (hc : c ≤ 2^w) (hB : 2^L ≤ B)
    (k : Nat) (le : k ≤ n) (room : 2^k * (D+s) * d + w ≤ L) : c * x k ^ d < B := by
  have a := squares_down x S s D n hS one start up k le
  have b : x k < 2^(2^k*(D+s)) := by
    have : max (x k) 1 * 1 ≤ max (x k) 1 * 2^s := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega)); omega
  have e : x k ^ d < 2^(2^k*(D+s)*d) := by rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left b (by omega)
  calc c * x k ^ d ≤ 2^w * x k ^ d := Nat.mul_le_mul_right _ hc
    _ < 2^w * 2^(2^k*(D+s)*d) := Nat.mul_lt_mul_of_pos_left e (Nat.pow_pos (by omega))
    _ = 2^(2^k*(D+s)*d + w) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ 2^L := Nat.pow_le_pow_right (by omega) room
    _ ≤ B := hB

/-- `alike` in theory.js: what a * n + b says at n = K, moving away from 0, it says from K on. -/
theorem alike_up (a b K n : Int) (pos : 0 ≤ a) (h : 0 < a*K + b) (le : K ≤ n) : 0 < a*n + b := by
  have := Int.mul_le_mul_of_nonneg_left le pos; omega
theorem alike_down (a b K n : Int) (neg : a ≤ 0) (h : a*K + b < 0) (le : K ≤ n) : a*n + b < 0 := by
  have := Int.mul_le_mul_of_nonpos_left neg le; omega

/-- `flat` in theory.js: x * x ≤ c says that x is from -r to r, where r is the root of c, rounded down. -/
theorem flat (x c r : Int) (r0 : 0 ≤ r) (low : r*r ≤ c) (high : c < (r+1)*(r+1)) : x*x ≤ c ↔ x ≤ r ∧ -r ≤ x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rcases Int.lt_or_le r x with l | l
      · have := Int.mul_le_mul (show r+1 ≤ x by omega) (show r+1 ≤ x by omega) (by omega) (by omega); omega
      · exact l
    · rcases Int.lt_or_le x (-r) with l | l
      · have := Int.mul_le_mul (show r+1 ≤ -x by omega) (show r+1 ≤ -x by omega) (by omega) (by omega)
        rw [Int.neg_mul_neg] at this; omega
      · exact l
  · intro ⟨a, b⟩
    rcases Int.lt_or_le x 0 with l | l
    · have := Int.mul_le_mul (show -x ≤ r by omega) (show -x ≤ r by omega) (by omega) r0; rw [Int.neg_mul_neg] at this; omega
    · have := Int.mul_le_mul a a l r0; omega

/-- Among 1, 2, ..., T there are T / d multiples of d. -/
theorem multiples (d : Nat) (T : Nat) : upto (fun i => if d ∣ i then 1 else 0) T = T/d := by
  induction T with
  | zero => simp [upto]
  | succ T ih => rw [upto, ih, Nat.succ_div]
/-- Numbers from 1 to T that one of j 0, ..., j L divides. -/
def hit (j : Nat → Nat) : Nat → Nat → Bool
  | 0, i => decide (j 0 ∣ i)
  | l+1, i => hit j l i || decide (j (l+1) ∣ i)
def shares (j : Nat → Nat) (T : Nat) : Nat → Nat
  | 0 => T / j 0
  | l+1 => shares j T l + T / j (l+1)
theorem hits (j : Nat → Nat) (T : Nat) (L : Nat) : upto (fun i => if hit j L i then 1 else 0) T ≤ shares j T L := by
  induction L with
  | zero => have := multiples (j 0) T; simp only [hit, shares, decide_eq_true_eq]; omega
  | succ L ih =>
    have a : upto (fun i => if hit j (L+1) i then 1 else 0) T ≤ upto (fun i => (if hit j L i then 1 else 0) + (if j (L+1) ∣ i then 1 else 0)) T := by
      refine upto_le T (fun i _ _ => ?_)
      simp only [hit, Bool.or_eq_true, decide_eq_true_eq]
      by_cases p : hit j L i = true <;> by_cases q : j (L+1) ∣ i <;> simp [p, q]
    rw [upto_add, multiples _ _] at a; simp only [shares]; omega
/-- `missing` in least.js: with j l ≥ J / (2 k^l) and T ≤ J, at most 4 * k^L of the numbers are met by trip L. -/
theorem seldom (j : Nat → Nat) (T J k : Nat) (two : 2 ≤ k) (L : Nat) (low : ∀ l, l ≤ L → J ≤ 2 * k^l * j l) (le : T ≤ J) :
    shares j T L ≤ 4 * k^L := by
  have each : ∀ l, l ≤ L → T / j l ≤ 2 * k^l := fun l h =>
    Nat.div_le_of_le_mul (by have := low l h; rw [Nat.mul_comm (j l)]; omega)
  suffices ∀ l, l ≤ L → shares j T l ≤ 4 * k^l from this L (Nat.le_refl _)
  intro l; induction l with
  | zero => intro h; have := each 0 h; simp only [shares]; omega
  | succ l ih =>
    intro h; have a := ih (by omega); have b := each (l+1) h; simp only [shares]
    have : k^l * 2 ≤ k^(l+1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ two
    omega

/-- `fate.js`: nothing in the trap ends, and nothing leads out of it. After at most L trips a run has
    ended or is in the trap. Then a run that ends at all ends within L trips... -/
theorem trap_ends {S : Type} (run : Nat → S) (done trap : S → Prop) (L : Nat) (lost : ∀ k, trap (run k) → ¬ done (run k))
    (stay : ∀ k, trap (run k) → trap (run (k+1))) (within : ∃ k, k ≤ L ∧ (done (run k) ∨ trap (run k))) (n : Nat) (ends : done (run n)) :
    ∃ k, k ≤ L ∧ k ≤ n ∧ done (run k) := by
  obtain ⟨k, le, h⟩ := within
  have after : trap (run k) → ∀ j, trap (run (k+j)) := by
    intro t j; induction j with
    | zero => exact t
    | succ j ih => exact stay _ ih
  by_cases near : n ≤ L
  · exact ⟨n, near, Nat.le_refl n, ends⟩
  · rcases h with d | t
    · exact ⟨k, le, by omega, d⟩
    · have := after t (n-k); rw [show k + (n-k) = n by omega] at this; exact absurd ends (lost n this)
/-- ...and a run that enters the trap never ends, if it had not ended before. -/
theorem trap_never {S : Type} (run : Nat → S) (done trap : S → Prop) (k : Nat) (lost : ∀ k, trap (run k) → ¬ done (run k))
    (stay : ∀ k, trap (run k) → trap (run (k+1))) (t : trap (run k)) (before : ∀ j, j < k → ¬ done (run j)) : ∀ n, ¬ done (run n) := by
  have after : ∀ j, trap (run (k+j)) := by
    intro j; induction j with
    | zero => exact t
    | succ j ih => exact stay _ ih
  intro n; by_cases h : n < k
  · exact before n h
  · have := after (n-k); rw [show k + (n-k) = n by omega] at this; exact lost n this
/-- `steep` in predict.js: a round leads to 3/4 of the number or less, plus C. After k rounds the
    number is at most (3/4)^k of what it was, plus 4*C. -/
theorem together (u : Nat → Nat) (C n : Nat) (fall : ∀ k, k < n → 4 * u (k+1) ≤ 3 * u k + 4 * C) : ∀ k, k ≤ n → 4^k * u k ≤ 3^k * u 0 + 4 * C * 4^k := by
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro le; have a := ih (by omega); have b := fall k (by omega)
    have e4 : 4^(k+1) = 4^k*4 := Nat.pow_succ 4 k
    have e3 : 3^(k+1) = 3^k*3 := Nat.pow_succ 3 k
    have c := Nat.mul_le_mul_left (4^k) b
    have d := Nat.mul_le_mul_left 3 a
    rw [e4, e3]
    generalize 4^k = p at *; generalize 3^k = q at *
    have s1 : p*4*u (k+1) = p*(4*u (k+1)) := by rw [Nat.mul_assoc]
    have s2 : p*(3*u k + 4*C) = 3*(p*u k) + p*(4*C) := by rw [Nat.mul_add, Nat.mul_left_comm]
    have s3 : 3*(q*u 0 + 4*C*p) = q*3*u 0 + 3*(4*C*p) := by rw [Nat.mul_add, ← Nat.mul_assoc 3 q, Nat.mul_comm 3 q]
    have s4 : 4*C*(p*4) = 4*(4*C*p) := by rw [← Nat.mul_assoc, Nat.mul_comm]
    have s5 : p*(4*C) = 4*C*p := Nat.mul_comm _ _
    omega

#print axioms trap_ends
#print axioms trap_never
#print axioms together
#print axioms squares_up
#print axioms squares_down
#print axioms squares_go_on
#print axioms alike_up
#print axioms alike_down
#print axioms flat
#print axioms hits
#print axioms seldom
end Decided
