/-
The rules behind src/theory.js: loops that are decided by remainders, Newton's root, remainder
chains, calls without a formula, and the search for a prime.
A trip of a loop is a function `f` that gives the next x, or none where the loop is left.
-/
namespace Theory

/-- x after j trips. -/
def run (f : Int → Option Int) : Nat → Int → Option Int
  | 0, x => some x
  | j+1, x => (f x).bind (run f j)

def Within (f : Int → Option Int) (t : Nat) (x : Int) : Prop := ∃ j ≤ t, run f j x = none
def Ends (f : Int → Option Int) (x : Int) : Prop := ∃ j, run f j x = none

theorem run_add (f : Int → Option Int) (i j : Nat) (x : Int) : run f (i+j) x = (run f i x).bind (run f j) := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih =>
    rw [show i + 1 + j = (i + j) + 1 by omega]; simp only [run]
    cases f x with
    | none => rfl
    | some y => simpa using ih y

theorem run_none (f : Int → Option Int) {i t : Nat} {x : Int} (h : run f i x = none) (le : i ≤ t) : run f t x = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le; rw [run_add, h]; rfl

/-- What still has to run after i trips. -/
theorem within_after {f : Int → Option Int} {i t : Nat} {x y : Int} (h : run f i x = some y) (w : Within f t y) : Within f (i+t) x := by
  obtain ⟨j, le, e⟩ := w; exact ⟨i+j, by omega, by rw [run_add, h]; exact e⟩

/-- `descent`: every x ends or gets closer to 0 than it began, within J trips. Then every x ends,
    after at most J * (|x| + 1) trips. -/
theorem descent (f : Int → Option Int) (J : Nat)
    (falls : ∀ x, ∃ j ≤ J, run f j x = none ∨ ∃ y, run f j x = some y ∧ y.natAbs < x.natAbs) :
    ∀ x, Within f (J * (x.natAbs + 1)) x := by
  have all : ∀ n : Nat, ∀ x : Int, x.natAbs = n → Within f (J * (n + 1)) x := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx; obtain ⟨j, le, h | ⟨y, h, lt⟩⟩ := falls x
      · exact ⟨j, Nat.le_trans le (Nat.le_mul_of_pos_right J (by omega)), h⟩
      · obtain ⟨t, a, b⟩ := within_after h (ih y.natAbs (by omega) y rfl)
        refine ⟨t, Nat.le_trans a ?_, b⟩
        have c : J * (y.natAbs + 1) ≤ J * n := Nat.mul_le_mul_left J (by omega)
        have d : J * (n + 1) = J * n + J := Nat.mul_succ J n; omega
  intro x; exact all _ x rfl

/-- The same for the numbers from 1 up alone, if none of them comes to a number below 1 before it falls. -/
theorem descent_up (f : Int → Option Int) (J : Nat)
    (falls : ∀ x, 1 ≤ x → ∃ j ≤ J, run f j x = none ∨ ∃ y, run f j x = some y ∧ 1 ≤ y ∧ y < x) :
    ∀ x, 1 ≤ x → Within f (J * (x.natAbs + 1)) x := by
  have all : ∀ n : Nat, ∀ x : Int, 1 ≤ x → x.natAbs = n → Within f (J * (n + 1)) x := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x one hx; obtain ⟨j, le, h | ⟨y, h, low, lt⟩⟩ := falls x one
      · exact ⟨j, Nat.le_trans le (Nat.le_mul_of_pos_right J (by omega)), h⟩
      · obtain ⟨t, a, b⟩ := within_after h (ih y.natAbs (by omega) y low rfl)
        refine ⟨t, Nat.le_trans a ?_, b⟩
        have c : J * (y.natAbs + 1) ≤ J * n := Nat.mul_le_mul_left J (by omega)
        have d : J * (n + 1) = J * n + J := Nat.mul_succ J n; omega
  intro x one; exact all _ x one rfl

/-- `rounds`: above N each round of J trips leaves at most q/k of x, and from N down at most C trips are
    left. i rounds above N are only possible while k^i * N < q^i * |x|, which is about log |x| of them. -/
theorem rounds (f : Int → Option Int) (J N C q k : Nat)
    (small : ∀ x : Int, x.natAbs ≤ N → Within f C x)
    (falls : ∀ x : Int, N < x.natAbs → ∃ j ≤ J, run f j x = none ∨ ∃ y, run f j x = some y ∧ k * y.natAbs ≤ q * x.natAbs) :
    ∀ i x, q^i * x.natAbs ≤ k^i * N → 0 < k → Within f (J * i + C) x := by
  intro i; induction i with
  | zero => intro x h _; simp at h; simpa using small x h
  | succ i ih =>
    intro x h pos
    by_cases le : x.natAbs ≤ N
    · obtain ⟨j, a, b⟩ := small x le; exact ⟨j, by omega, b⟩
    · obtain ⟨j, le, h' | ⟨y, h', small'⟩⟩ := falls x (by omega)
      · exact ⟨j, by rw [Nat.mul_succ]; omega, h'⟩
      · have a : k * (q^i * y.natAbs) ≤ k * (k^i * N) := by
          calc k * (q^i * y.natAbs) = q^i * (k * y.natAbs) := by rw [Nat.mul_left_comm]
            _ ≤ q^i * (q * x.natAbs) := Nat.mul_le_mul_left _ small'
            _ = q^(i+1) * x.natAbs := by rw [Nat.pow_succ, Nat.mul_assoc]
            _ ≤ k^(i+1) * N := h
            _ = k * (k^i * N) := by rw [Nat.pow_succ, Nat.mul_comm (k^i) k, Nat.mul_assoc]
        obtain ⟨t, b, c⟩ := within_after h' (ih y (Nat.le_of_mul_le_mul_left a pos) pos)
        exact ⟨t, by rw [Nat.mul_succ]; omega, c⟩

/-- `stays`: from every number of a class the loop comes back to the class after one trip or more. Then no
    number of the class ends. -/
theorem stays (f : Int → Option Int) (P : Int → Prop)
    (back : ∀ x, P x → ∃ j y, 1 ≤ j ∧ run f j x = some y ∧ P y) : ∀ x, P x → ¬ Ends f x := by
  have all : ∀ t x, P x → run f t x ≠ none := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih =>
      intro x hx no; obtain ⟨j, y, one, h, hy⟩ := back x hx
      by_cases le : t ≤ j
      · have := run_none f no le; rw [h] at this; cases this
      · refine ih (t-j) (by omega) y hy ?_
        have e : run f (j + (t-j)) x = none := by rw [show j + (t-j) = t by omega]; exact no
        rw [run_add, h] at e; exact e
  intro x hx ⟨t, no⟩; exact all t x hx no

/-- And whoever comes to such a number does not end either. -/
theorem leads (f : Int → Option Int) {i : Nat} {x y : Int} (h : run f i x = some y) (no : ¬ Ends f y) : ¬ Ends f x := by
  intro ⟨t, e⟩; by_cases le : t ≤ i
  · have := run_none f e le; rw [h] at this; cases this
  · exact no ⟨t-i, by have e' : run f (i + (t-i)) x = none := by { rw [show i + (t-i) = t by omega]; exact e }
                      rw [run_add, h] at e'; exact e'⟩

/-- A class x = a*q + b stays a formula when it is divided by a number that divides a. -/
theorem share (a q b d : Int) (pos : 0 < d) (h : d ∣ a) : (a*q + b) / d = (a/d)*q + b/d := by
  obtain ⟨c, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left _ (by omega), Int.mul_assoc, Int.add_comm, Int.add_mul_ediv_left _ _ (by omega), Int.add_comm]
theorem rest (a q b d : Int) (h : d ∣ a) : (a*q + b) % d = b % d := by
  obtain ⟨c, rfl⟩ := h; rw [Int.mul_assoc, Int.add_comm, Int.add_mul_emod_self_left]
/-- Division rounds towards 0, so for numbers below 0 the quotient and the remainder only change their sign. -/
theorem mirror (x d : Int) : (-x).tdiv d = -(x.tdiv d) ∧ (-x).tmod d = -(x.tmod d) :=
  ⟨Int.neg_tdiv .., Int.neg_tmod ..⟩

/-- The odd half of 3n + 1 for 4q + 1: three trips later it is 3q + 1, which is smaller. -/
theorem quarter (q : Int) (h : 1 ≤ q) : (3*(4*q+1)+1)/2/2 = 3*q+1 ∧ 3*q+1 < 4*q+1 := by omega

/-- x at least doubles, and is at most a number r that never rises: 2^n ≤ 2 * r 0. -/
theorem under_falling (x r : Nat → Nat) (n : Nat) (one : 1 ≤ x 0) (test : ∀ k < n, x k ≤ r k)
    (grow : ∀ k < n, 2 * x k ≤ x (k+1)) (fall : ∀ k < n, r (k+1) ≤ r k) : 2^n ≤ 2 * r 0 ∨ n = 0 := by
  have a : ∀ k ≤ n, 2^k ≤ x k ∧ r k ≤ r 0 := by
    intro k hk; induction k with
    | zero => simpa using one
    | succ k ih =>
      have ⟨u, v⟩ := ih (by omega); have w := grow k (by omega); have z := fall k (by omega)
      rw [Nat.pow_succ]; omega
  cases n with
  | zero => exact Or.inr rfl
  | succ n => have ⟨u, v⟩ := a n (by omega); have t := test n (by omega); left; rw [Nat.pow_succ]; omega

/-- m falls by i in every trip and is at most a*i + c at the start: at most a + c trips. -/
theorem own_size (m : Nat → Int) (i a c : Int) (n : Nat) (pos : 1 ≤ i) (c0 : 0 ≤ c) (start : m 0 ≤ a*i + c)
    (test : ∀ k < n, 1 ≤ m k) (fall : ∀ k < n, m (k+1) ≤ m k - i) : n ≤ max 0 (a + c + 1) := by
  have b : ∀ k ≤ n, m k ≤ m 0 - k * i := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have u := ih (by omega); have v := fall k (by omega)
      have w : ((k+1 : Nat) : Int) * i = k * i + i := by rw [Int.natCast_add, Int.add_mul]; simp
      rw [w]; omega
  cases n with
  | zero => simp; omega
  | succ n =>
    have u := b n (by omega); have t := test n (by omega)
    have v : (n - a) * i ≤ c := by rw [Int.sub_mul]; omega
    have w : (n : Int) - a ≤ c := by
      by_cases s : (n : Int) - a ≤ 0
      · omega
      · have : ((n : Int) - a) * 1 ≤ (n - a) * i := Int.mul_le_mul_of_nonneg_left pos (by omega)
        omega
    have : ((n+1 : Nat) : Int) = n + 1 := by simp
    omega

/-- Newton's step from above the root: it falls, and it does not pass the root. -/
theorem newton (x n : Nat) (pos : 0 < x) (above : n < x*x) :
    (x + n/x)/2 < x ∧ n < ((x + n/x)/2 + 1) * ((x + n/x)/2 + 1) := by
  have a : n/x < x := Nat.div_lt_of_lt_mul above
  refine ⟨by omega, ?_⟩
  have b : n < x * (n/x + 1) := by have := Nat.lt_mul_div_succ n pos; simpa using this
  have key : ∀ u v m : Nat, u + v ≤ 2*m → u*v ≤ m*m := by
    intro u v m h
    rcases Nat.le_total u m with l | l
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      calc u*v ≤ u*(u + 2*d) := Nat.mul_le_mul_left u (by omega)
        _ ≤ (u+d)*(u+d) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d u, Nat.mul_left_comm u 2 d]; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      by_cases w : d ≤ m
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le w
        calc (d+e+d)*v ≤ (d+e+d)*e := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (d+e)*(d+e) := by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm e d]; omega
      · have : v = 0 := by omega
        subst this; simp
  exact Nat.lt_of_lt_of_le b (key _ _ _ (by omega))

/-- Euclid: a remainder is less than half of the number that is divided. Two trips halve x. -/
theorem euclid (x y : Nat) (pos : 0 < y) (le : y ≤ x) : 2 * (x % y) < x := by
  have a := Nat.mod_lt x pos; have b := Nat.div_add_mod x y; have c : 1 ≤ x / y := (Nat.one_le_div_iff pos).2 le
  have d : y * 1 ≤ y * (x/y) := Nat.mul_le_mul_left y c; omega
/-- For signed numbers the size of a remainder is the remainder of the sizes. -/
theorem euclid_signed (x y : Int) : (x.tmod y).natAbs = x.natAbs % y.natAbs := Int.natAbs_tmod x y

/-- How many ways there are to choose k of n. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)
theorem choose_over (n : Nat) : ∀ k, n < k → choose n k = 0 := by
  induction n with
  | zero => intro k h; cases k with | zero => omega | succ k => rfl
  | succ n ih => intro k h; cases k with | zero => omega | succ k => simp [choose, ih k (by omega), ih (k+1) (by omega)]
theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with | zero => rfl | succ n ih => simp [choose, ih, choose_over n (n+1) (by omega)]

/-- Runs of f(n, k) = f(n-1, k-1) + f(n-1, k), which stops at k = 0 and k = n. -/
def pascal : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | n+1, k+1 => if k = n then 1 else 1 + pascal n k + pascal n (k+1)
theorem pascal_runs (n : Nat) : ∀ k ≤ n, pascal n k + 1 = 2 * choose n k := by
  induction n with
  | zero => intro k h; have : k = 0 := by omega
            subst this; rfl
  | succ n ih =>
    intro k h; cases k with
    | zero => rfl
    | succ k =>
      by_cases e : k = n
      · subst e; simp [pascal, choose, choose_self, choose_over k (k+1) (by omega)]
      · have a := ih k (by omega); have b := ih (k+1) (by omega)
        simp only [pascal, choose, e, if_false]; omega

/-- Runs of f(a, b) = f(a-1, b) + f(a, b-1), which stops at a = 0 and at b = 0. -/
def paths : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | a+1, b+1 => 1 + paths a (b+1) + paths (a+1) b
theorem choose_next (n k : Nat) : choose (n+1) (k+1) = choose n k + choose n (k+1) := by simp only [choose]
theorem paths_runs (a b : Nat) : paths a b + 1 = 2 * choose (a+b) a := by
  induction a generalizing b with
  | zero => cases b <;> simp [paths, choose]
  | succ a iha =>
    induction b with
    | zero => simp [paths, choose_self]
    | succ b ihb =>
      have u := iha (b+1); have v := ihb
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, choose_next, paths]
      rw [show a + 1 + b = a + (b + 1) by omega] at v
      omega

/-- Runs of f(n) = f(n/2) + f(n-1): more than any power of n, and less than any 2^(e*n). -/
def halves (n : Nat) : Nat := if n < 2 then 1 else 1 + halves (n/2) + halves (n-1)
termination_by n
decreasing_by all_goals omega
theorem halves_pos (n : Nat) : 1 ≤ halves n := by rw [halves]; split <;> omega
theorem halves_step (n : Nat) : halves n ≤ halves (n+1) := by
  rw [halves.eq_def (n+1)]; split
  · have : n = 0 := by omega
    subst this; rw [halves]; simp
  · simp
theorem halves_mono {m n : Nat} (h : m ≤ n) : halves m ≤ halves n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with | zero => simp | succ d ih => exact Nat.le_trans (ih (by omega)) (halves_step (m+d))
/-- n more numbers, each of which runs its own half. -/
theorem halves_low (m d : Nat) : d * halves (m/2) ≤ halves (m+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases s : m + (d+1) < 2
    · have a : m/2 = 0 := by omega
      have b : d = 0 := by omega
      subst b; rw [a]; have := halves_mono (Nat.zero_le (m+(0+1))); omega
    · rw [halves.eq_def (m+(d+1))]; simp only [s, if_false]
      have a : halves (m/2) ≤ halves ((m+(d+1))/2) := halves_mono (by omega)
      rw [show m + (d+1) - 1 = m + d by omega, Nat.succ_mul]; omega
theorem halves_high (n : Nat) : halves n ≤ (n+1) * (halves (n/2) + 1) := by
  have all : ∀ m, ∀ k ≤ m, halves k ≤ (k+1) * (halves (m/2) + 1) := by
    intro m k; induction k with
    | zero => intro _; rw [halves]; simp
    | succ k ih =>
      intro h; rw [halves]; split
      · exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      · have a := ih (by omega); have b : halves ((k+1)/2) ≤ halves (m/2) := halves_mono (by omega)
        rw [show k + 1 - 1 = k by omega, Nat.succ_mul (k+1)]; omega
  exact all n n (Nat.le_refl n)

/-- The first divisor that a search from 2 finds is at most the root, unless there is none. -/
theorem least_divisor (m p : Nat) (divides : p ∣ m) (proper : p < m)
    (least : ∀ q, 2 ≤ q → q ∣ m → p ≤ q) : p * p ≤ m := by
  obtain ⟨c, rfl⟩ := divides
  have two : 2 ≤ c := by
    rcases c with _ | _ | c
    · simp at proper
    · simp at proper
    · omega
  exact Nat.mul_le_mul_left p (least c two (Nat.dvd_mul_left c p))

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, 2 ≤ d → d ∣ p → d = p
theorem has_prime (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ d, 2 ≤ d ∧ d ∣ n ∧ d ≠ n
    · obtain ⟨d, two, div, ne⟩ := c
      have le := Nat.le_of_dvd (by omega) div
      obtain ⟨p, a, b⟩ := ih d (by omega) two; exact ⟨p, a, Nat.dvd_trans b div⟩
    · refine ⟨n, ⟨h, fun d two div => ?_⟩, Nat.dvd_refl n⟩
      exact Classical.byContradiction fun ne => c ⟨d, two, div, ne⟩
def fact : Nat → Nat | 0 => 1 | n+1 => (n+1) * fact n
theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with | zero => simp [fact] | succ n ih => exact Nat.mul_pos (by omega) ih
theorem fact_dvd (n : Nat) : ∀ d, 1 ≤ d → d ≤ n → d ∣ fact n := by
  induction n with
  | zero => intro d a b; omega
  | succ n ih =>
    intro d a b; by_cases e : d = n+1
    · subst e; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih d a (by omega)) (Nat.dvd_mul_left _ _)
/-- Euclid: there is a prime above every number. So a search that goes up by 1 gets to one. -/
theorem prime_above (n : Nat) : ∃ p, n < p ∧ Prime p := by
  obtain ⟨p, prime, div⟩ := has_prime (fact n + 1) (by have := fact_pos n; omega)
  refine ⟨p, Classical.byContradiction fun le => ?_, prime⟩
  have a := fact_dvd n p (by have := prime.1; omega) (by omega)
  have b : p ∣ 1 := (Nat.dvd_add_right a).1 div
  have c := Nat.le_of_dvd (by omega) b; have := prime.1; omega
theorem search_ends (stop : Nat → Prop) (k : Nat) (low : Nat) (h : ∀ p, low ≤ p → Prime p → stop p) : ∃ j, stop (k+j) := by
  obtain ⟨p, a, b⟩ := prime_above (k + low); exact ⟨p-k, by rw [show k + (p-k) = p by omega]; exact h p (by omega) b⟩

/-- Up and then down: x gains at most v in a trip, and v falls by d or more in every trip. After t trips
    x has gained at most t * v 0 and lost d times the sum 0 + 1 + ... + (t-1). -/
theorem thrown (x v : Nat → Int) (d : Int) (n : Nat) (gain : ∀ k < n, x (k+1) ≤ x k + v k) (slower : ∀ k < n, v (k+1) ≤ v k - d) :
    ∀ t : Nat, t ≤ n → v t ≤ v 0 - d * t ∧ 2 * x t + d * (t * (t - 1)) ≤ 2 * x 0 + 2 * (t * v 0) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h; have ⟨a, b⟩ := ih (by omega); have g := gain t (by omega); have s := slower t (by omega)
    have c : d * ((t+1 : Nat) : Int) = d * t + d := by rw [Int.natCast_add, Int.mul_add]; omega
    refine ⟨by omega, ?_⟩
    have e : d * (((t+1 : Nat) : Int) * (((t+1 : Nat) : Int) - 1)) = d * (t * (t - 1)) + 2 * (d * t) := by
      have o : ((t+1 : Nat) : Int) - 1 = t := by omega
      have p : ((t+1 : Nat) : Int) * t = t * (t - 1) + 2 * t := by rw [Int.mul_sub, Int.natCast_add, Int.add_mul]; omega
      rw [o, p, Int.mul_add, Int.mul_left_comm d 2]
    have f : ((t+1 : Nat) : Int) * v 0 = t * v 0 + v 0 := by rw [Int.natCast_add, Int.add_mul]; omega
    rw [e, f]; omega
/-- So while x is not below 0, t is at most 2A + r + 1, where v 0 is at most d * A and 2 * x 0 at most d * r^2. -/
theorem thrown_trips (x v : Nat → Int) (n : Nat) (A r d : Nat) (pos : 1 ≤ d) (gain : ∀ k < n, x (k+1) ≤ x k + v k)
    (slower : ∀ k < n, v (k+1) ≤ v k - d) (last : 0 ≤ x n) (start : v 0 ≤ (d * A : Nat)) (root : 2 * x 0 ≤ (d * (r * r) : Nat)) : n ≤ 2 * A + r + 1 := by
  have ⟨_, b⟩ := thrown x v d n gain slower n (Nat.le_refl n)
  apply Classical.byContradiction; intro big
  have m : (n:Int) * v 0 ≤ n * (d * A : Nat) := Int.mul_le_mul_of_nonneg_left start (by omega)
  have less : 2 * (n*A) + r*r < n*(n-1) := by
    have p : n*(2*A + (r+1)) ≤ n*(n-1) := Nat.mul_le_mul_left n (by omega)
    have q : (r+1)*(r+1) ≤ n*(r+1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_add] at p; have : n*(2*A) = 2*(n*A) := by ac_rfl
    have : (r+1)*(r+1) = r*r + 2*r + 1 := by rw [Nat.mul_add, Nat.add_mul]; omega
    omega
  have key := Nat.mul_lt_mul_of_pos_left less pos; rw [Nat.mul_add] at key
  have c0 : d * (2 * (n*A)) = 2 * (n * (d*A)) := by ac_rfl
  have c1 : ((n * (d*A) : Nat) : Int) = n * (d * A : Nat) := Int.natCast_mul _ _
  have c2 : ((d * (n * (n-1)) : Nat) : Int) = d * (n * (n - 1)) := by rw [Int.natCast_mul, Int.natCast_mul]; congr 2; omega
  rw [← c1] at m; rw [← c2] at b; omega
/-- `phases`: v falls in every trip, and from v ≤ 0 on m falls too, which is never below 0. Then the trips run out. -/
theorem phases (v m : Nat → Int) (slower : ∀ k, v (k+1) ≤ v k - 1) (down : ∀ k, v k ≤ 0 → 0 ≤ m k ∧ m (k+1) ≤ m k - 1) : False := by
  have low : ∀ k : Nat, v k ≤ v 0 - k := by
    intro k; induction k with | zero => simp | succ k ih => have := slower k; omega
  have from_ : ∀ k : Nat, v ((v 0).toNat + k) ≤ 0 := fun k => by have := low ((v 0).toNat + k); omega
  have fall : ∀ k : Nat, m ((v 0).toNat + k) ≤ m ((v 0).toNat) - k := by
    intro k; induction k with | zero => simp | succ k ih => have := (down _ (from_ k)).2; rw [show (v 0).toNat + (k+1) = (v 0).toNat + k + 1 from rfl]; omega
  have := fall ((m ((v 0).toNat)).toNat + 1); have := (down _ (from_ ((m ((v 0).toNat)).toNat + 1))).1; omega
/-- Binary digits of n, and none for 0. -/
def digits (n : Nat) : Nat := if n = 0 then 0 else 1 + digits (n/2)
decreasing_by omega
/-- f(1) + ... + f(k) -/
def upto (f : Nat → Nat) : Nat → Nat | 0 => 0 | k+1 => upto f k + f (k+1)
theorem upto_le {f g : Nat → Nat} (k : Nat) (h : ∀ i, 1 ≤ i → i ≤ k → f i ≤ g i) : upto f k ≤ upto g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => have := ih (fun i a b => h i a (by omega)); have := h (k+1) (by omega) (by omega); simp only [upto]; omega
theorem upto_add (f g : Nat → Nat) (k : Nat) : upto (fun i => f i + g i) k = upto f k + upto g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [upto, ih]; omega
theorem upto_zero (k : Nat) : upto (fun _ => 0) k = 0 := by induction k with | zero => rfl | succ k ih => simp only [upto, ih]
theorem upto_few (n k : Nat) : upto (fun i => if n/i = 0 then 0 else 1) k ≤ min n k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [upto]
    by_cases h : n/(k+1) = 0
    · simp only [h, if_true]; omega
    · have : k+1 ≤ n := by
        rcases Nat.lt_or_ge n (k+1) with l | g
        · exact absurd (Nat.div_eq_of_lt l) h
        · exact g
      simp only [h, if_false]; omega
/-- The digits of n/1, n/2, ..., n/k together are at most 2n, for every k. -/
theorem digits_sum (n k : Nat) : upto (fun i => digits (n/i)) k ≤ 2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with z | pos
    · subst z
      have : upto (fun i => digits (0/i)) k = upto (fun _ => 0) k := by congr 1; funext i; rw [Nat.zero_div, digits]; rfl
      rw [this, upto_zero]; omega
    · have e : (fun i => digits (n/i)) = fun i => (if n/i = 0 then 0 else 1) + digits (n/2/i) := by
        funext i; rw [digits, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm 2 i]
        split
        · next h => rw [← Nat.div_div_eq_div_mul, h, digits]; rfl
        · rfl
      rw [e, upto_add]; have := ih (n/2) (by omega); have := upto_few n k; omega
/-- n/1 + n/4 + n/9 + ... + n/k^2 is at most 2n - n/k. -/
theorem squares_sum (n k : Nat) : upto (fun i => n/(i*i)) (k+1) + n/(k+1) ≤ 2*n := by
  induction k with
  | zero => simp [upto]; omega
  | succ k ih =>
    have key : n/((k+1+1)*(k+1+1)) + n/(k+1+1) ≤ n/(k+1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have a := Nat.div_mul_le_self n ((k+1+1)*(k+1+1)); have b := Nat.div_mul_le_self n (k+1+1)
      have c := Nat.div_add_mod n (k+1+1); have d := Nat.mod_lt n (show 0 < k+1+1 by omega)
      rw [← Nat.div_div_eq_div_mul] at *
      generalize n/(k+1+1) = q at *; have f := Nat.div_mul_le_self q (k+1+1)
      generalize q/(k+1+1) = p at *; rw [Nat.add_mul]
      have : p*(k+1) ≤ q := by rw [Nat.mul_add] at f; omega
      have : q*(k+1+1) = q*(k+1)+q := by rw [Nat.mul_succ]
      omega
    rw [upto]; omega

#print axioms descent
#print axioms descent_up
#print axioms rounds
#print axioms stays
#print axioms leads
#print axioms share
#print axioms rest
#print axioms mirror
#print axioms quarter
#print axioms under_falling
#print axioms own_size
#print axioms newton
#print axioms euclid
#print axioms euclid_signed
#print axioms pascal_runs
#print axioms paths_runs
#print axioms halves_low
#print axioms halves_high
#print axioms least_divisor
#print axioms prime_above
#print axioms search_ends
#print axioms thrown_trips
#print axioms phases
#print axioms digits_sum
#print axioms squares_sum
end Theory
