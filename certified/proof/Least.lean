/-
The rules behind limits from below (src/least.js). A loop is a list of states: x k is a
number when trip k starts, and the loop has n trips because its test fails after them.
Every rule says that a loop, or a tree of calls, cannot be done sooner.
-/
namespace Least

/-! ### Trips, at least -/

/-- A trip lowers m by d or less, and the loop goes on while m ≥ 1. So m / d trips are not enough. -/
theorem step (m : Nat → Int) (d : Int) (n : Nat) (fall : ∀ k < n, m k - d ≤ m (k+1)) (stop : m n ≤ 0) :
    m 0 ≤ n * d := by
  have a : ∀ k ≤ n, m 0 - k * d ≤ m k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega); have b := fall k (by omega)
      have c : ((k+1 : Nat) : Int) * d = k * d + d := by rw [Int.natCast_add, Int.add_mul]; simp
      rw [c]; omega
  have b := a n (Nat.le_refl n); omega

/-- A trip that leaves half of m, rounded down, or more: one trip for each binary digit. -/
theorem halving (m : Nat → Nat) (n : Nat) (fall : ∀ k < n, m k ≤ 2 * m (k+1) + 1) (stop : m n = 0) : m 0 < 2^n := by
  have a : ∀ k ≤ n, m 0 + 1 ≤ 2^k * (m k + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega); have b := fall k (by omega)
      calc m 0 + 1 ≤ 2^k * (m k + 1) := a
        _ ≤ 2^k * (2 * (m (k+1) + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^(k+1) * (m (k+1) + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have b := a n (Nat.le_refl n); rw [stop] at b; simp at b; omega

/-- A number that at most doubles passes r only after about log r trips. -/
theorem doubling (x : Nat → Nat) (n r : Nat) (rise : ∀ k < n, x (k+1) ≤ 2 * x k) (stop : r < x n) : r < 2^n * x 0 := by
  have a : ∀ k ≤ n, x k ≤ 2^k * x 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      calc x (k+1) ≤ 2 * x k := rise k (by omega)
        _ ≤ 2 * (2^k * x 0) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 2^(k+1) * x 0 := by rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le stop (a n (Nat.le_refl n))

/-- A number that rises by d or less reaches a power r only after a root of r trips. -/
theorem root (x : Nat → Nat) (d p n r : Nat) (rise : ∀ k < n, x (k+1) ≤ x k + d) (stop : r < (x n)^p) :
    r < (x 0 + n * d)^p := by
  have a : ∀ k ≤ n, x k ≤ x 0 + k * d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => have a := ih (by omega); have b := rise k (by omega); rw [Nat.succ_mul]; omega
  exact Nat.lt_of_lt_of_le stop (Nat.pow_le_pow_left (a n (Nat.le_refl n)) p)

/-- Steps that grow with the number of the trip: still a square root of the way. -/
theorem growing (x : Nat → Nat) (c n r : Nat) (rise : ∀ k < n, x (k+1) ≤ x k + c * (k+1)) (stop : r < x n) :
    r < x 0 + c * (n * n) := by
  have a : ∀ k ≤ n, x k ≤ x 0 + c * (k * k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega); have b := rise k (by omega)
      have e : c * ((k+1) * (k+1)) = c * (k*k) + c * (k+1) + c * k := by grind
      omega
  have b := a n (Nat.le_refl n); omega

/-! ### Sums over all trips, at least -/

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_le (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k ≤ g k) : total f n ≤ total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total]; have a := ih (fun k hk => h k (by omega)); have b := h n (by omega); omega

theorem next_power (y a : Nat) : (y+1)^(a+1) ≤ y^(a+1) + (a+1) * (y+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have b : y^(a+1) ≤ (y+1)^(a+1) := Nat.pow_le_pow_left (by omega) _
    calc (y+1)^(a+2) = (y+1) * (y+1)^(a+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (y+1) * (y^(a+1) + (a+1) * (y+1)^a) := Nat.mul_le_mul_left _ ih
      _ = y^(a+2) + y^(a+1) + (a+1) * (y+1)^(a+1) := by grind
      _ ≤ y^(a+2) + (a+1+1) * (y+1)^(a+1) := by rw [Nat.succ_mul (a+1)]; omega

/-- 0^a + 1^a + ... + n^a is at least n^(a+1) / (a+1). -/
theorem powers (a n : Nat) : n^(a+1) ≤ (a+1) * total (fun k => k^a) (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := next_power n a
    have c : total (fun k => k^a) (n+1+1) = total (fun k => k^a) (n+1) + (n+1)^a := rfl
    rw [c, Nat.mul_add]; omega

/-- The same for the first `n` trips alone. This holds without any trip too. -/
theorem powers_short (a n : Nat) : n^(a+1) ≤ (a+1) * total (fun k => k^a) n + (a+1) * n^a := by
  have h := powers a n
  simp only [total] at h
  rw [Nat.mul_add] at h
  exact h

/-- If f does not fall, half of the trips cost as much as the one in the middle. -/
theorem half (f : Nat → Nat) (n : Nat) (rise : ∀ i j, i ≤ j → f i ≤ f j) : n * f n ≤ total f (n+n) := by
  have a : ∀ k, k * f n ≤ total f (n+k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have c : total f (n+(k+1)) = total f (n+k) + f (n+k) := rfl
      have b := rise n (n+k) (by omega); rw [c, Nat.succ_mul]; omega
  exact a n

/-- m/1 + m/2 + m/3 + ... for m = 2^j has j blocks that are each worth m/2. -/
theorem harmonic (j : Nat) : ∀ k ≤ j, k * 2^j ≤ 2 * total (fun i => 2^j / (i+1)) (2^k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have a := ih (by omega)
    have block : ∀ n, n ≤ 2^k → n * 2^(j-(k+1)) ≤ total (fun i => 2^j / (i+1)) (2^k+n) - total (fun i => 2^j / (i+1)) (2^k)
        ∧ total (fun i => 2^j / (i+1)) (2^k) ≤ total (fun i => 2^j / (i+1)) (2^k+n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        obtain ⟨b, c⟩ := ih (by omega)
        have e : 2^j = 2^(j-(k+1)) * 2^(k+1) := by rw [← Nat.pow_add]; congr 1; omega
        have d : 2^(j-(k+1)) ≤ 2^j / (2^k+n+1) := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc 2^(j-(k+1)) * (2^k+n+1) ≤ 2^(j-(k+1)) * 2^(k+1) := Nat.mul_le_mul_left _ (by rw [Nat.pow_succ]; omega)
            _ = 2^j := e.symm
        have f : total (fun i => 2^j / (i+1)) (2^k+(n+1)) = total (fun i => 2^j / (i+1)) (2^k+n) + 2^j / (2^k+n+1) := rfl
        rw [f, Nat.succ_mul]; generalize 2^j / (2^k+n+1) = v at d ⊢; constructor <;> omega
    obtain ⟨b, c⟩ := block (2^k) (Nat.le_refl _)
    have e : 2 * (2^k * 2^(j-(k+1))) = 2^j := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 (2^k), ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have f : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ]; omega
    rw [f, Nat.succ_mul]; omega

/-! ### Trees of calls, at least

A call either ends, or works for as long as its size and splits it in two, in any way. -/

inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

def Tree.size : Tree → Nat
  | leaf => 1
  | node a b => a.size + b.size
def Tree.work : Tree → Nat
  | leaf => 0
  | node a b => a.size + b.size + a.work + b.work
def Tree.depth : Tree → Nat
  | leaf => 0
  | node a b => 1 + max a.depth b.depth

theorem Tree.some (t : Tree) : 1 ≤ t.size := by
  induction t with
  | leaf => simp [size]
  | node a b ha hb => simp only [size]; omega

/-- Two calls in each run: a size of n needs log n levels. -/
theorem levels (t : Tree) : t.size ≤ 2^t.depth := by
  induction t with
  | leaf => simp [Tree.size, Tree.depth]
  | node a b ha hb =>
    simp only [Tree.size, Tree.depth]
    have p : 2^a.depth ≤ 2^(max a.depth b.depth) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have q : 2^b.depth ≤ 2^(max a.depth b.depth) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [Nat.pow_add]; omega

/-- Bernoulli: a power lies above its tangent. -/
theorem tangent (u h : Int) (m : Nat) (hu : 0 ≤ u) (hs : 0 ≤ u + h) :
    u^(m+1) + (m+1) * u^m * h ≤ (u+h)^(m+1) := by
  induction m with
  | zero => simp [Int.pow_succ]
  | succ m ih =>
    have a := Int.mul_le_mul_of_nonneg_left ih hs
    have b : 0 ≤ (m+1) * u^m * (h*h) := by
      apply Int.mul_nonneg
      · exact Int.mul_nonneg (by omega) (Int.pow_nonneg hu)
      · rcases Int.le_total 0 h with c | c
        · exact Int.mul_nonneg c c
        · exact Int.mul_nonneg_of_nonpos_of_nonpos c c
    have c : (u+h) * (u^(m+1) + (m+1) * u^m * h) = u^(m+1+1) + (((m+1 : Nat) : Int)+1) * u^(m+1) * h + (m+1) * u^m * (h*h) := by
      push_cast; grind
    have d : (u+h) * (u+h)^(m+1) = (u+h)^(m+1+1) := by rw [Int.pow_succ (u+h) (m+1), Int.mul_comm]
    omega

/-- One more number x next to n numbers with the sum s: the two sides of the means. -/
theorem one_more (n s x : Nat) (hn : 1 ≤ n) : (n+1)^(n+1) * (x * s^n) ≤ n^n * (s+x)^(n+1) := by
  have a := tangent ((s:Int) * (n+1)) (n * x - s) n (by apply Int.mul_nonneg <;> omega) (by
    have e : (s:Int) * (n+1) + (n * x - s) = n * (s + x) := by grind
    rw [e]; apply Int.mul_nonneg <;> omega)
  have e : (s:Int) * (n+1) + (n * x - s) = n * (s + x) := by grind
  rw [e] at a
  have l : ((s:Int) * (n+1))^(n+1) + (n+1) * ((s:Int) * (n+1))^n * (n * x - s) = n * (((n:Int)+1)^(n+1) * (x * (s:Int)^n)) := by
    rw [Int.pow_succ, Int.mul_pow, Int.pow_succ]; grind
  have r : ((n:Int) * (s + x))^(n+1) = n * ((n:Int)^n * ((s:Int)+x)^(n+1)) := by
    rw [Int.mul_pow, Int.pow_succ]; grind
  rw [l, r] at a
  have b := Int.le_of_mul_le_mul_left a (by omega : (0:Int) < n)
  exact_mod_cast b

/-- The mean of a numbers x and b numbers y is not below their geometric mean. -/
theorem means (a b x y : Nat) (hb : 1 ≤ b) : (a+b)^(a+b) * (x^a * y^b) ≤ (a*x + b*y)^(a+b) := by
  induction a with
  | zero => simp [Nat.mul_pow]
  | succ a ih =>
    have m := one_more (a+b) (a*x+b*y) x (by omega)
    have e1 : a + 1 + b = a + b + 1 := by omega
    have e2 : (a+1)*x + b*y = a*x + b*y + x := by grind
    rw [e1, e2]
    have p : 0 < (a+b)^(a+b) := Nat.pow_pos (by omega)
    apply Nat.le_of_mul_le_mul_left _ p
    calc (a+b)^(a+b) * ((a+b+1)^(a+b+1) * (x^(a+1) * y^b))
        = (a+b+1)^(a+b+1) * (x * ((a+b)^(a+b) * (x^a * y^b))) := by rw [Nat.pow_succ x a]; grind
      _ ≤ (a+b+1)^(a+b+1) * (x * (a*x+b*y)^(a+b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ ≤ _ := m

/-- However a size is split in two, the logs lose at most one for each part of it. -/
theorem shared (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : (a+b)^(a+b) ≤ 2^(a+b) * (a^a * b^b) := by
  have m := means a b b a hb
  have p : 0 < b^a * a^b := Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos ha)
  apply Nat.le_of_mul_le_mul_right _ p
  calc (a+b)^(a+b) * (b^a * a^b) ≤ (a*b + b*a)^(a+b) := m
    _ = (2 * (a*b))^(a+b) := by congr 1; grind
    _ = 2^(a+b) * (a^(a+b) * b^(a+b)) := by rw [Nat.mul_pow, Nat.mul_pow]
    _ = 2^(a+b) * (a^a * b^b) * (b^a * a^b) := by rw [Nat.pow_add a, Nat.pow_add b]; grind

/-- Any split at all: a size of n takes at least n * log2 n steps, written without a log. -/
theorem split (t : Tree) : t.size^t.size ≤ 2^t.work := by
  induction t with
  | leaf => simp [Tree.size, Tree.work]
  | node a b ha hb =>
    simp only [Tree.size, Tree.work]
    calc (a.size+b.size)^(a.size+b.size) ≤ 2^(a.size+b.size) * (a.size^a.size * b.size^b.size) := shared _ _ a.some b.some
      _ ≤ 2^(a.size+b.size) * (2^a.work * 2^b.work) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
      _ = 2^(a.size+b.size+a.work+b.work) := by rw [Nat.pow_add _ _ b.work, Nat.pow_add _ _ a.work, Nat.mul_assoc]

/-- b calls on sizes that are a k-th or more: a tree of b^j calls for a size of k^j. -/
theorem master (T : Nat → Nat) (b k : Nat) (one : 1 ≤ T 1) (more : ∀ j, b * T (k^j) ≤ T (k^(j+1))) (j : Nat) : b^j ≤ T (k^j) := by
  induction j with
  | zero => simpa using one
  | succ j ih =>
    calc b^(j+1) = b * b^j := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ b * T (k^j) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := more j

/-- Two calls on n - 1 and n - 2: at least as many runs as the Fibonacci number. -/
def fib : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => fib (n+1) + fib n
theorem fibonacci (T : Nat → Nat) (zero : 1 ≤ T 0) (one : 1 ≤ T 1) (more : ∀ n, T (n+1) + T n ≤ T (n+2)) (n : Nat) :
    fib n ≤ T n ∧ fib (n+1) ≤ T (n+1) := by
  induction n with
  | zero => simpa [fib] using ⟨zero, one⟩
  | succ n ih => obtain ⟨a, b⟩ := ih; refine ⟨b, ?_⟩; have c : T (n+1) + T n ≤ T (n+1+1) := more n; simp only [fib]; omega

/-! ### Families never run out

A limit from below is about a family of inputs. It only says something if the family has
members of any size. -/

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem has_prime (n : Nat) (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, h⟩, Nat.dvd_refl n⟩
    · simp only [Classical.not_forall, not_or] at h
      obtain ⟨d, hd, h1, h2⟩ := h
      have a : d ≤ n := Nat.le_of_dvd (by omega) hd
      have b : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      obtain ⟨p, hp, hq⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hq hd⟩

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n
theorem fact_dvd (n d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n+1
    · rw [h]; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

/-- There is always a larger prime. -/
theorem primes (n : Nat) : ∃ p, n < p ∧ Prime p := by
  obtain ⟨p, hp, hd⟩ := has_prime (fact n + 1) (by have := fact_pos n; omega)
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction; intro h
  have a := fact_dvd n p (by have := hp.1; omega) (by omega)
  have b : p ∣ 1 := (Nat.dvd_add_right a).1 hd
  have c := Nat.le_of_dvd (by omega) b; have := hp.1; omega

/-- Trial division of a prime finds nothing. It goes on until the square passes p. -/
theorem trial (p : Nat) (hp : Prime p) (n : Nat) (stop : p < (n+2)*(n+2) ∨ (n+2) ∣ p) : p < (n+2)*(n+2) := by
  rcases stop with h | h
  · exact h
  · rcases hp.2 _ h with a | a
    · omega
    · have b : 2 * (n+2) ≤ (n+2) * (n+2) := Nat.mul_le_mul_right _ (by omega)
      omega

/-- One trip of Euclid's loop, undone: from (a, b) with b < a to (a + b, a), which needs one trip more. -/
def trips : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, x, y => if y = 0 then 0 else 1 + trips fuel y (x % y)
theorem undone (fuel a b : Nat) (h : b < a) : trips (fuel+1) (a+b) a = 1 + trips fuel a b := by
  have c : (a+b) % a = b := by rw [Nat.add_mod_left]; exact Nat.mod_eq_of_lt h
  simp only [trips, c]; rw [if_neg (by omega)]

/-- So neighbours in 1, 2, 3, 5, 8, ... need a trip for each step, and they at most double each time. -/
theorem fib_pos (n : Nat) : 1 ≤ fib n := by
  induction n using fib.induct with
  | case1 => simp [fib]
  | case2 => simp [fib]
  | case3 n a b => simp only [fib]; omega
theorem chain (n : Nat) : trips (n+1) (fib (n+2)) (fib (n+1)) ≥ n ∧ fib n ≤ 2^n := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      have a : fib (n+1) < fib (n+2) := by simp only [fib]; have := fib_pos n; omega
      have b := undone (n+1) (fib (n+2)) (fib (n+1)) a
      have c : fib (n+1+2) = fib (n+2) + fib (n+1) := rfl
      rw [c]; show trips (n+1+1) _ (fib (n+2)) ≥ _; rw [b]; omega
  · have h : fib n ≤ 2^n ∧ fib (n+1) ≤ 2^(n+1) := by
      induction n with
      | zero => simp [fib]
      | succ n ih => obtain ⟨a, b⟩ := ih; refine ⟨b, ?_⟩; simp only [fib, Nat.pow_succ] at *; omega
    exact h.1

/-! ### The length of the input -/

/-- A number with d binary digits lies between 2^(d-1) and 2^d. So growth by its size is growth by its length. -/
theorem length (n : Nat) (hn : 1 ≤ n) : 2^(Nat.log2 n) ≤ n ∧ n < 2^(Nat.log2 n + 1) :=
  ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

/-! ### Where the two sides used to stay apart -/

/-- What a trip costs pays for how far it gets: if m falls by at most K times the cost of the
trip, and the loop goes on while m ≥ 1, then all trips cost at least m / K. -/
theorem pays (m : Nat → Int) (c : Nat → Nat) (K n : Nat) (fall : ∀ k < n, m k ≤ m (k+1) + K * c k) (stop : m n ≤ 0) :
    m 0 ≤ (K * total c n : Nat) := by
  have a : ∀ k ≤ n, m 0 ≤ m k + (K * total c k : Nat) := by
    intro k hk
    induction k with
    | zero => simp [total]
    | succ k ih =>
      have a := ih (by omega); have b := fall k (by omega)
      have e : ((K * total c (k+1) : Nat) : Int) = (K * total c k : Nat) + K * c k := by simp only [total, Nat.mul_add]; simp
      rw [e]; omega
  have b := a n (Nat.le_refl n); omega

/-- Halving stops at x, not at zero: then the trips are the digits of m less the digits of x. -/
theorem halving_to (m : Nat → Nat) (x n : Nat) (fall : ∀ k < n, m k ≤ 2 * m (k+1) + 1) (stop : m n ≤ x) :
    m 0 + 1 ≤ 2^n * (x + 1) := by
  have a : ∀ k ≤ n, m 0 + 1 ≤ 2^k * (m k + 1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega); have b := fall k (by omega)
      calc m 0 + 1 ≤ 2^k * (m k + 1) := a
        _ ≤ 2^k * (2 * (m (k+1) + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^(k+1) * (m (k+1) + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  exact Nat.le_trans (a n (Nat.le_refl n)) (Nat.mul_le_mul_left _ (by omega))

/-- A share of a, one more and times m again, is more than a. So its digits are those of a less those of m. -/
theorem share (a m : Nat) (hm : 1 ≤ m) : a < m * (a / m + 1) := Nat.lt_mul_div_succ a hm

/-- For every size g there is a number that all sizes up to g divide, as large as you like.
So `lo + k % (hi - lo)` is `lo` at every level: the least even split there is. -/
theorem uneven (g b : Nat) : ∃ h, b ≤ h ∧ ∀ k, 1 ≤ k → k ≤ g → h % k = 0 := by
  refine ⟨b * fact g, Nat.le_mul_of_pos_right _ (fact_pos g), fun k h1 h2 => ?_⟩
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (fact_dvd g k h1 h2) (Nat.dvd_mul_left _ _))

/-- Calls that hand over one less each time, and work as much as their size, add up to a square. -/
theorem triangle (g : Nat) : g * g ≤ 2 * total (fun k => k + 1) g := by
  induction g with
  | zero => simp
  | succ g ih => have a : (g+1)*(g+1) = g*g + 2*g + 1 := by grind
                 simp only [total] at ih ⊢; rw [a]; omega

/-- A test that every call keeps is true in every call. -/
theorem kept {A : Type} (P : A → Prop) (next : A → A) (keep : ∀ a, P a → P (next a)) (a : A) (h : P a) (n : Nat) :
    P (Nat.repeat next n a) := by
  induction n with
  | zero => exact h
  | succ n ih => exact keep _ ih

/-- A pattern of zeros with a one at its end, in a text of zeros: each comparison before the
last one says yes, and the last one says no. So a search never ends early. -/
def pattern (p j : Nat) : Nat := if j + 1 = p then 1 else 0
theorem late (p j : Nat) (h : j < p) : (0 = pattern p j ↔ j + 1 < p) := by
  unfold pattern; split <;> omega
/-- With a text at least twice as long, that is half of all pairs of places. -/
theorem search (p s : Nat) (h : 2 * p ≤ s) : p * s ≤ 2 * (p * (s - p)) := by
  have a : s ≤ 2 * (s - p) := by omega
  calc p * s ≤ p * (2 * (s-p)) := Nat.mul_le_mul_left _ a
    _ = 2 * (p * (s-p)) := by grind

end Least
#print axioms Least.step
#print axioms Least.halving
#print axioms Least.doubling
#print axioms Least.root
#print axioms Least.growing
#print axioms Least.powers
#print axioms Least.powers_short
#print axioms Least.half
#print axioms Least.harmonic
#print axioms Least.levels
#print axioms Least.tangent
#print axioms Least.means
#print axioms Least.shared
#print axioms Least.split
#print axioms Least.master
#print axioms Least.fibonacci
#print axioms Least.primes
#print axioms Least.trial
#print axioms Least.undone
#print axioms Least.chain
#print axioms Least.length
#print axioms Least.pays
#print axioms Least.halving_to
#print axioms Least.share
#print axioms Least.uneven
#print axioms Least.triangle
#print axioms Least.kept
#print axioms Least.late
#print axioms Least.search
