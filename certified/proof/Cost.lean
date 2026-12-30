/-
The rules behind time and space claims (src/cost.js and the pace of loops in src/relations.js).
A loop with n trips is a list of states: k < n means that trip k starts. m k is the quantity
that the loop uses up, as it is when trip k starts.
-/
namespace Cost
variable {R : Type}

/-- Trips that each lower m by at least d, and start with m ≥ 1: at most m / d of them, rounded up. -/
theorem step (m : Nat → Int) (d : Int) (n : Nat) (test : ∀ k < n, 1 ≤ m k)
    (fall : ∀ k < n, m (k+1) ≤ m k - d) : n * d ≤ max 0 (m 0 + d - 1) := by
  have a : ∀ k ≤ n, m k ≤ m 0 - k * d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have a := ih (by omega); have b := fall k (by omega)
      have c : ((k+1 : Nat) : Int) * d = k * d + d := by rw [Int.natCast_add, Int.add_mul]; simp
      rw [c]; omega
  cases n with
  | zero => simp; omega
  | succ n =>
    have b := a n (by omega); have t := test n (by omega)
    have c : ((n+1 : Nat) : Int) * d = n * d + d := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [c]; omega

/-- A trip that leaves at most (k-1)/k of m, written with k = q+1. -/
theorem shrinks (m : Nat → Nat) (q n : Nat) (fall : ∀ j < n, (q+1) * m (j+1) ≤ q * m j) :
    ∀ j ≤ n, (q+1)^j * m j ≤ q^j * m 0 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have a := ih (by omega); have b := fall j (by omega)
    calc (q+1)^(j+1) * m (j+1) = (q+1)^j * ((q+1) * m (j+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (q+1)^j * (q * m j) := Nat.mul_le_mul_left _ b
      _ = q * ((q+1)^j * m j) := by rw [Nat.mul_left_comm]
      _ ≤ q * (q^j * m 0) := Nat.mul_le_mul_left _ a
      _ = q^(j+1) * m 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm q]

/-- Halving: at most as many trips as m has binary digits. The last trip still needs m ≥ 1. -/
theorem halving (m : Nat → Nat) (n : Nat) (start : 1 ≤ m 0) (test : 1 ≤ m n)
    (fall : ∀ j < n, 2 * m (j+1) ≤ m j) : n + 1 ≤ Nat.log2 (m 0) + 1 := by
  have a := shrinks m 1 n (by intro j hj; have := fall j hj; omega) n (Nat.le_refl n)
  have b : 2^n ≤ m 0 := by
    have c : 2^n * 1 ≤ 2^n * m n := Nat.mul_le_mul_left _ test
    simp at a; omega
  have c := (Nat.le_log2 (by omega)).2 b
  omega

/-- If the q-th power of (k/(k-1)) reaches 2, then j steps down by (k-1)/k need 2^(j/q) ≤ m. -/
theorem slower (k p q j m : Nat) (hp : 0 < p) (twice : 2 * p^q ≤ k^q) (h : (k^q)^j ≤ (p^q)^j * m) : 2^j ≤ m := by
  have a : (2 * p^q)^j ≤ (k^q)^j := Nat.pow_le_pow_left twice j
  rw [Nat.mul_pow] at a
  have b : (p^q)^j * 2^j ≤ (p^q)^j * m := by rw [Nat.mul_comm]; exact Nat.le_trans a h
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (Nat.pow_pos hp))

/-- The two slower rates that are used: two trips lose a third twice, three trips lose a quarter three times. -/
theorem rates : 2 * 1^1 ≤ 2^1 ∧ 2 * 2^2 ≤ 3^2 ∧ 2 * 3^3 ≤ 4^3 := by decide

/-- A number that at least doubles and never passes r. -/
theorem doubling (x : Nat → Nat) (n r : Nat) (start : 1 ≤ x 0) (test : x n ≤ r)
    (rise : ∀ j < n, 2 * x j ≤ x (j+1)) : n + 1 ≤ Nat.log2 r + 1 := by
  have a : ∀ j ≤ n, 2^j ≤ x j := by
    intro j hj
    induction j with
    | zero => simpa using start
    | succ j ih => have := ih (by omega); have := rise j (by omega); rw [Nat.pow_succ]; omega
  have b := a n (Nat.le_refl n); have p : 0 < 2^n := Nat.pow_pos (by omega)
  have c := (Nat.le_log2 (n := r) (k := n) (by omega)).2 (by omega)
  omega

/-- A number that rises and whose square never passes r: the trips after the first, squared, stay below r. -/
theorem root (x : Nat → Nat) (n r : Nat) (test : x n * x n ≤ r) (rise : ∀ j < n, x j + 1 ≤ x (j+1)) : n * n ≤ r := by
  have a : ∀ j ≤ n, j ≤ x j := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih => have := ih (by omega); have := rise j (by omega); omega
  exact Nat.le_trans (Nat.mul_le_mul (a n (Nat.le_refl n)) (a n (Nat.le_refl n))) test

/-- A loop inside another. c counts all its trips so far, and p is what pays for them. If one trip
of the outer loop puts at most d into p, then all trips inside, together, are at most p 0 + n * d. -/
theorem paid (c p : Nat → Nat) (d n : Nat) (trip : ∀ k < n, c (k+1) + p (k+1) ≤ c k + p k + d) :
    c n + p n ≤ c 0 + p 0 + n * d := by
  have a : ∀ k ≤ n, c k + p k ≤ c 0 + p 0 + k * d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => have := ih (by omega); have := trip k (by omega); rw [Nat.succ_mul]; omega
  exact a n (Nat.le_refl n)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_le (f g : Nat → Nat) (n : Nat) (h : ∀ k < n, f k ≤ g k) : total f n ≤ total g n := by
  induction n with
  | zero => simp [total]
  | succ n ih => have := ih (fun k hk => h k (by omega)); have := h n (by omega); simp [total]; omega

theorem total_more (f : Nat → Nat) (n k : Nat) : total f n ≤ total f (n+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc]; simp only [total]; omega

theorem block (m n k : Nat) (hk : k ≤ n+1) : total (fun i => m / (i+1)) (n+k) ≤ total (fun i => m / (i+1)) n + k * (m / (n+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega)
    have b : m / (n+k+1) ≤ m / (n+1) := Nat.div_le_div_left (by omega) (by omega)
    rw [← Nat.add_assoc, Nat.succ_mul]; simp only [total]; omega

/-- m/1 + m/2 + ... + m/n is at most m for each binary digit of n. -/
theorem harmonic (m : Nat) : ∀ n, 1 ≤ n → total (fun i => m / (i+1)) n ≤ m * (Nat.log2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n = 1
    · subst h; have one : Nat.log2 1 = 0 := by decide
      simp [total, one]
    · have small := ih (n/2) (by omega) (by omega)
      have a := block m (n/2) (n/2+1) (Nat.le_refl _)
      have b : (n/2+1) * (m / (n/2+1)) ≤ m := Nat.mul_div_le m (n/2+1)
      have c : total (fun i => m / (i+1)) n ≤ total (fun i => m / (i+1)) (n/2 + (n/2+1)) := by
        have e : n/2 + (n/2+1) = n + (n/2 + (n/2+1) - n) := by omega
        rw [e]; exact total_more _ _ _
      have d : Nat.log2 n = Nat.log2 (n/2) + 1 := by rw [Nat.log2_def]; simp [show 2 ≤ n by omega]
      rw [d, Nat.mul_add, Nat.mul_add] at *; omega

/-- A loop inside that steps by x k in trip k, where x is new and larger every time. -/
theorem steps (x : Nat → Nat) (m n : Nat) (hn : 1 ≤ n) (first : 1 ≤ x 0) (rise : ∀ k < n, x k + 1 ≤ x (k+1)) :
    total (fun k => m / x k) n ≤ m * (Nat.log2 n + 1) := by
  have a : ∀ k ≤ n, k + 1 ≤ x k := by
    intro k hk
    induction k with
    | zero => exact first
    | succ k ih => have := ih (by omega); have := rise k (by omega); omega
  exact Nat.le_trans (total_le _ _ n (fun k hk => Nat.div_le_div_left (a k (by omega)) (by omega))) (harmonic m n hn)

/-- Calls inside calls: at most a from each run, at most d levels below the first. -/
theorem calls (a : Nat) (runs : Nat → Nat) (ha : 2 ≤ a) (last : runs 0 ≤ 1) (more : ∀ d, runs (d+1) ≤ 1 + a * runs d) :
    ∀ d, runs d + 1 ≤ 2 * a^d := by
  intro d
  induction d with
  | zero => simpa using last
  | succ d ih =>
    have b := more d
    have c : a * (runs d + 1) ≤ a * (2 * a^d) := Nat.mul_le_mul_left a ih
    have e : 2 * a^(d+1) = a * (2 * a^d) := by rw [Nat.pow_succ, Nat.mul_comm (a^d) a, Nat.mul_left_comm]
    rw [e]; rw [Nat.mul_add] at c; omega

/-! Divide and conquer. A run r holds a share g r of the work, and kids r are the calls that it makes. -/

def sum (g : R → Nat) : List R → Nat
  | [] => 0
  | r :: rs => g r + sum g rs

theorem sum_append (g : R → Nat) (xs ys : List R) : sum g (xs ++ ys) = sum g xs + sum g ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]

/-- All runs that are n calls below the first. -/
def level (kids : R → List R) (r : R) : Nat → List R
  | 0 => [r]
  | n+1 => (level kids r n).flatMap kids

/-- If a call and its calls satisfy a * (sum of the calls) ≤ b * g, then so do two whole levels. -/
theorem below (g : R → Nat) (kids : R → List R) (a b : Nat) (fair : ∀ r, a * sum g (kids r) ≤ b * g r) (rs : List R) :
    a * sum g (rs.flatMap kids) ≤ b * sum g rs := by
  induction rs with
  | nil => simp [sum]
  | cons r rs ih =>
    have h := fair r
    simp only [List.flatMap_cons, sum_append, sum, Nat.mul_add]; omega

/-- The calls of a run divide its share: every level adds up to at most the first share. -/
theorem shares (g : R → Nat) (kids : R → List R) (r : R) (fair : ∀ r, sum g (kids r) ≤ g r) :
    ∀ n, sum g (level kids r n) ≤ g r := by
  intro n
  induction n with
  | zero => simp [level, sum]
  | succ n ih =>
    have h := below g kids 1 1 (by intro r; have := fair r; omega) (level kids r n)
    simp only [level]; omega

/-- So d levels hold at most d * g: the n log n of merge sort. -/
theorem levels (g : R → Nat) (kids : R → List R) (r : R) (fair : ∀ r, sum g (kids r) ≤ g r) :
    ∀ d, total (fun n => sum g (level kids r n)) d ≤ d * g r := by
  intro d
  induction d with
  | zero => simp [total]
  | succ d ih => have h := shares g kids r fair d; simp only [total]; rw [Nat.succ_mul]; omega

/-- If the shares halve from level to level, all levels together hold at most twice the first. -/
theorem halves (g : R → Nat) (kids : R → List R) (r : R) (fair : ∀ r, 2 * sum g (kids r) ≤ g r) :
    ∀ d, total (fun n => sum g (level kids r n)) d + 2 * sum g (level kids r d) ≤ 2 * g r := by
  intro d
  induction d with
  | zero => simp [total, level, sum]
  | succ d ih =>
    have h := below g kids 2 1 (by intro r; have := fair r; omega) (level kids r d)
    simp only [total, level] at *; omega

/-- In general, a level holds at most (b/a)^n times the first share. With B calls on parts of (k-1)/k,
a is k and b is B * (k-1): the levels shrink, stay equal or grow, which are the three cases of the Master Theorem. -/
theorem geometric (g : R → Nat) (kids : R → List R) (r : R) (a b : Nat) (fair : ∀ r, a * sum g (kids r) ≤ b * g r) :
    ∀ n, a^n * sum g (level kids r n) ≤ b^n * g r := by
  intro n
  induction n with
  | zero => simp [level, sum]
  | succ n ih =>
    have h := below g kids a b fair (level kids r n)
    calc a^(n+1) * sum g (level kids r (n+1)) = a^n * (a * sum g ((level kids r n).flatMap kids)) := by
          rw [Nat.pow_succ, Nat.mul_assoc]; rfl
      _ ≤ a^n * (b * sum g (level kids r n)) := Nat.mul_le_mul_left _ h
      _ = b * (a^n * sum g (level kids r n)) := by rw [Nat.mul_left_comm]
      _ ≤ b * (b^n * g r) := Nat.mul_le_mul_left _ ih
      _ = b^(n+1) * g r := by rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm b]

/-- At most B calls, each with at most a share of p/k. -/
theorem parts (g : R → Nat) (rs : List R) (k p s B : Nat) (few : rs.length ≤ B) (small : ∀ r ∈ rs, k * g r ≤ p * s) :
    k * sum g rs ≤ B * p * s := by
  have a : k * sum g rs ≤ rs.length * (p * s) := by
    clear few
    induction rs with
    | nil => simp [sum]
    | cons r rs ih =>
      have h := small r (by simp); have i := ih (fun r hr => small r (by simp [hr]))
      simp only [sum, List.length_cons, Nat.mul_add, Nat.succ_mul]; omega
  rw [Nat.mul_assoc]; exact Nat.le_trans a (Nat.mul_le_mul_right _ few)

/-- Shares that add up to s: their powers add up to at most the power of s. -/
theorem powers (g : R → Nat) (e : Nat) (rs : List R) : sum (fun r => g r ^ (e+1)) rs ≤ sum g rs ^ (e+1) := by
  induction rs with
  | nil => simp [sum]
  | cons r rs ih =>
    simp only [sum]
    have a : g r ^ e ≤ (g r + sum g rs) ^ e := Nat.pow_le_pow_left (by omega) e
    have b : sum g rs ^ e ≤ (g r + sum g rs) ^ e := Nat.pow_le_pow_left (by omega) e
    have c := Nat.mul_le_mul_right (g r) a; have d := Nat.mul_le_mul_right (sum g rs) b
    rw [Nat.pow_succ, Nat.pow_succ] at *; rw [Nat.mul_add]; omega

/-- If a run with calls keeps at least 1 for itself, no more runs than g r make calls. busy r is 1 for those. -/
theorem busy (g busy : R → Nat) (kids : R → List R) (r : R) (keep : ∀ r, busy r + sum g (kids r) ≤ g r) :
    ∀ d, total (fun n => sum busy (level kids r n)) d + sum g (level kids r d) ≤ g r := by
  have one : ∀ rs : List R, sum busy rs + sum g (rs.flatMap kids) ≤ sum g rs := by
    intro rs
    induction rs with
    | nil => simp [sum]
    | cons r rs ih => have h := keep r; simp only [List.flatMap_cons, sum_append, sum]; omega
  intro d
  induction d with
  | zero => simp [total, level, sum]
  | succ d ih => have h := one (level kids r d); simp only [total, level] at *; omega

/-- What a run can still spend on runs that make calls: 2 * g - 1. Natural numbers stop at 0. -/
theorem spend (g : R → Nat) (rs : List R) :
    sum (fun r => 2 * g r - 1) rs = 0 ∨ (∃ r ∈ rs, sum (fun r => 2 * g r - 1) rs = 2 * g r - 1) ∨
    sum (fun r => 2 * g r - 1) rs + 2 ≤ 2 * sum g rs := by
  induction rs with
  | nil => simp [sum]
  | cons r rs ih =>
    simp only [sum]
    rcases ih with h | ⟨s, hs, h⟩ | h
    · exact Or.inr (Or.inl ⟨r, by simp, by omega⟩)
    · have more : 2 * g s - 1 ≤ sum (fun r => 2 * g r - 1) rs := by omega
      have le : sum (fun r => 2 * g r - 1) rs ≤ 2 * sum g rs := by
        clear h hs more
        induction rs with
        | nil => simp [sum]
        | cons x xs ih => simp only [sum]; omega
      by_cases hr : g r = 0
      · exact Or.inr (Or.inl ⟨s, by simp [hs], by omega⟩)
      · by_cases z : g s = 0
        · exact Or.inr (Or.inl ⟨r, by simp, by omega⟩)
        · have one : g s ≤ sum g rs := by
            clear h le more
            induction rs with
            | nil => simp at hs
            | cons x xs ih =>
              simp only [sum]; rcases List.mem_cons.1 hs with e | e
              · subst e; omega
              · have := ih e; omega
          exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr (by omega))

/-- A run with calls has a share. Its calls divide that share, and each has less than the run:
then at most 2 * g - 1 runs make calls, however uneven the parts are. -/
theorem splits (g : R → Nat) (kids : R → List R) (r : R) (some : ∀ r, kids r ≠ [] → 1 ≤ g r)
    (fair : ∀ r, sum g (kids r) ≤ g r) (less : ∀ r, ∀ s ∈ kids r, g s < g r) (d : Nat) :
    total (fun n => sum (fun r => if kids r = [] then 0 else 1) (level kids r n)) d ≤ 2 * g r - 1 := by
  have h := busy (fun r => 2 * g r - 1) (fun r => if kids r = [] then 0 else 1) kids r ?_ d
  · omega
  · intro r
    by_cases e : kids r = []
    · simp [e, sum]
    · have a := some r e; have b := fair r
      simp only [e, if_false]
      rcases spend g (kids r) with h | ⟨s, hs, h⟩ | h
      · omega
      · have c := less r s hs; omega
      · omega

/-- Sizes are at least 1, so smaller terms never spoil a claim, also when one of the inputs is 0. -/
theorem sizes (n m : Nat) : n * m + n + 1 ≤ 3 * (max 1 n * max 1 m) := by
  have a : n * m ≤ max 1 n * max 1 m := Nat.mul_le_mul (by omega) (by omega)
  have b : n * 1 ≤ max 1 n * max 1 m := Nat.mul_le_mul (by omega) (by omega)
  have c : 1 * 1 ≤ max 1 n * max 1 m := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Every power grows more slowly than doubling. -/
theorem slow (b k : Nat) (hb : 1 ≤ b) : (k+1)^b ≤ b^b * 2^k := by
  have a : k + 1 ≤ b * (k/b + 1) := by
    have := Nat.div_add_mod k b; have := Nat.mod_lt k (show b > 0 by omega); rw [Nat.mul_add]; omega
  have p : k/b + 1 ≤ 2^(k/b) := Nat.lt_two_pow_self
  calc (k+1)^b ≤ (b * 2^(k/b))^b := Nat.pow_le_pow_left (Nat.le_trans a (Nat.mul_le_mul_left b p)) b
    _ = b^b * 2^(k/b*b) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    _ ≤ b^b * 2^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self k b))

/-- So a fixed multiple of n covers every power of log n. -/
theorem logs (b n : Nat) (hb : 1 ≤ b) (hn : 1 ≤ n) : (Nat.log2 n + 1)^b ≤ b^b * n :=
  Nat.le_trans (slow b (Nat.log2 n) hb) (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))

/-- The middle of two terms is covered by their sum. -/
theorem middle (p q r : Nat) (h : r * r ≤ p * q) : r ≤ p + q := by
  apply Decidable.byContradiction; intro c
  have a : (p+q) * (p+q) < r * r := Nat.mul_self_lt_mul_self (by omega)
  have b : p * q ≤ (p+q) * (p+q) := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- A product has at most as many binary digits as its two numbers together. -/
theorem digits_mul (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : Nat.log2 (a*b) + 1 ≤ (Nat.log2 a + 1) + (Nat.log2 b + 1) := by
  have p : a < 2^(Nat.log2 a + 1) := Nat.lt_log2_self
  have q : b < 2^(Nat.log2 b + 1) := Nat.lt_log2_self
  have r : a * b < 2^((Nat.log2 a + 1) + (Nat.log2 b + 1)) := by rw [Nat.pow_add]; exact Nat.mul_lt_mul'' p q
  have s : 1 ≤ a * b := Nat.mul_pos ha hb
  have := (Nat.log2_lt (by omega)).2 r
  omega

/-- A sum has at most one digit more than the longer number. -/
theorem digits_add (a b d : Nat) (ha : a < 2^d) (hb : b < 2^d) : a + b < 2^(d+1) := by
  rw [Nat.pow_succ]; omega

/-! ### Trips of several kinds -/

/-- If m halves at least once in every k trips, there are at most k * (log m + 1) trips. -/
theorem beats (m : Nat → Nat) (k n : Nat) (fall : ∀ j, j + k ≤ n → 2 * m (j+k) ≤ m j) (test : ∀ j < n, 1 ≤ m j) :
    n ≤ k * (Nat.log2 (m 0) + 1) := by
  have a : ∀ j, j * k ≤ n → 2^j * m (j*k) ≤ m 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h; rw [Nat.succ_mul] at h ⊢
      have a := ih (by omega); have b := fall (j*k) h
      calc 2^(j+1) * m (j*k+k) = 2^j * (2 * m (j*k+k)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ 2^j * m (j*k) := Nat.mul_le_mul_left _ b
        _ ≤ m 0 := a
  apply Classical.byContradiction; intro h
  have h' : (Nat.log2 (m 0) + 1) * k < n := by rw [Nat.mul_comm]; omega
  have b := a _ (Nat.le_of_lt h'); have c := test _ h'
  have d : 2^(Nat.log2 (m 0) + 1) ≤ m 0 := Nat.le_trans (Nat.le_mul_of_pos_right _ c) b
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le Nat.lt_log2_self d)

/-- i goes up by 1 in every trip. In T trips, i % m = c holds at most T / m + 1 times. -/
def often (s m c : Nat) : Nat → Nat := total (fun i => if (s+i) % m = c then 1 else 0)
theorem often_le (s m c T : Nat) (hm : 1 ≤ m) : often s m c T ≤ T / m + 1 := by
  by_cases hc : c < m
  · have a : ∀ T, often s m c T + (s + (m-1-c)) / m ≤ (s + (m-1-c) + T) / m := by
      intro T
      induction T with
      | zero => simp [often, total]
      | succ T ih =>
        simp only [often, total] at ih ⊢
        by_cases h : (s+T) % m = c
        · have e := Nat.div_add_mod (s+T) m
          have p : s + (m-1-c) + T = (m-1) + m * ((s+T)/m) := by omega
          have q : s + (m-1-c) + (T+1) = 0 + m * ((s+T)/m + 1) := by rw [Nat.mul_add]; omega
          have z : (m-1) / m = 0 := Nat.div_eq_of_lt (by omega)
          rw [p, Nat.add_mul_div_left _ _ (show 0 < m by omega), z] at ih
          rw [q, Nat.add_mul_div_left _ _ (show 0 < m by omega), Nat.zero_div]; simp only [h, if_true]; omega
        · have g : (s + (m-1-c) + T) / m ≤ (s + (m-1-c) + (T+1)) / m := Nat.div_le_div_right (by omega)
          simp [h]; omega
    have b := a T
    have d := Nat.div_add_mod (s + (m-1-c)) m; have e := Nat.div_add_mod T m
    have u := Nat.mod_lt (s + (m-1-c)) (show m > 0 by omega); have v := Nat.mod_lt T (show m > 0 by omega)
    have w : (s + (m-1-c) + T) / m < (s + (m-1-c)) / m + T / m + 2 := by
      apply Nat.div_lt_of_lt_mul; simp only [Nat.mul_add]; omega
    omega
  · have a : ∀ T, often s m c T = 0 := by
      intro T
      induction T with
      | zero => rfl
      | succ T ih =>
        have h : (s+T) % m ≠ c := by have := Nat.mod_lt (s+T) (show m > 0 by omega); omega
        simp only [often, total] at ih ⊢; simp [ih, h]
    rw [a]; exact Nat.zero_le _

/-- Different places for all numbers below k means that each place is taken. -/
theorem onto (k : Nat) : ∀ f : Nat → Nat, (∀ i < k, f i < k) → (∀ i < k, ∀ j < k, f i = f j → i = j) → ∀ c < k, ∃ i, i < k ∧ f i = c := by
  induction k with
  | zero => intro f _ _ c hc; omega
  | succ k ih =>
    intro f small inj c hc
    have go := ih (fun i => if f i = k then f k else f i) (by
      intro i hi; have a := small i (by omega); have b := small k (by omega)
      show (if f i = k then f k else f i) < k
      split
      · rename_i h
        have : f k ≠ k := fun h' => by have := inj i (by omega) k (by omega) (h.trans h'.symm); omega
        omega
      · omega) (by
      intro i hi j hj h; have p := inj i (by omega) j (by omega); have q := inj i (by omega) k (by omega); have r := inj j (by omega) k (by omega)
      split at h <;> split at h
      · exact p (by omega)
      · have := r h.symm; omega
      · have := q h; omega
      · exact p h)
    by_cases h : f k = c
    · exact ⟨k, by omega, h⟩
    · by_cases e : c = k
      · obtain ⟨i, hi, g⟩ := go (f k) (by have := small k (by omega); omega)
        split at g
        · rename_i a; exact ⟨i, by omega, by omega⟩
        · have := inj i (by omega) k (by omega) g; omega
      · obtain ⟨i, hi, g⟩ := go c (by omega)
        split at g
        · exact absurd g h
        · exact ⟨i, by omega, g⟩

/-- Steps of a fixed length d that shares no divisor with k: in k trips every remainder comes up. -/
theorem meets (x d k c : Nat) (hc : c < k) (h : Nat.Coprime k d) : ∃ i, i < k ∧ (x + i * d) % k = c := by
  have less : ∀ i j, i < j → j < k → (x + i * d) % k ≠ (x + j * d) % k := by
    intro i j a b e
    have s : k ∣ (x + j * d) - (x + i * d) := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
    have t : (x + j * d) - (x + i * d) = (j - i) * d := by rw [Nat.sub_mul]; omega
    rw [t] at s
    have := Nat.le_of_dvd (by omega) (h.dvd_of_dvd_mul_right s); omega
  refine onto k (fun i => (x + i * d) % k) (fun i _ => Nat.mod_lt _ (by omega)) ?_ c hc
  intro i hi j hj e
  rcases Nat.lt_trichotomy i j with a | a | a
  · exact absurd e (less i j a hj)
  · exact a
  · exact absurd e.symm (less j i a hi)

/-- i trips inside while i is at most r, where i at least doubles: together at most 2r. -/
theorem doubles (x : Nat → Nat) (r n : Nat) (test : ∀ k < n, x k ≤ r) (rise : ∀ k < n, 2 * x k ≤ x (k+1)) :
    total x n ≤ 2 * r := by
  have a : ∀ k ≤ n, total x k ≤ x k := by
    intro k hk
    induction k with
    | zero => simp [total]
    | succ k ih => simp only [total]; have := ih (by omega); have := rise k (by omega); omega
  cases n with
  | zero => simp [total]
  | succ n => simp only [total]; have := a n (by omega); have := test n (by omega); omega

/-- Trips of two kinds. Those of the first halve x, which no trip raises, and those of the second
raise d, which no trip lowers, while d * d stays at most r. -/
def times (kind : Nat → Bool) (b : Bool) : Nat → Nat := total (fun i => if kind i = b then 1 else 0)
theorem kinds (kind : Nat → Bool) (x d : Nat → Nat) (r n : Nat)
    (one : ∀ k < n, kind k = true → 2 * x (k+1) ≤ x k) (flat : ∀ k < n, x (k+1) ≤ x k) (test : 1 ≤ x n)
    (two : ∀ k < n, kind k = false → d k + 1 ≤ d (k+1)) (up : ∀ k < n, d k ≤ d (k+1)) (stop : d n * d n ≤ r) :
    2 ^ times kind true n ≤ x 0 ∧ times kind false n * times kind false n ≤ r ∧ n = times kind true n + times kind false n := by
  have a : ∀ k ≤ n, 2 ^ times kind true k * x k ≤ x 0 ∧ times kind false k ≤ d k ∧ k = times kind true k + times kind false k := by
    intro k hk
    induction k with
    | zero => simp [times, total]
    | succ k ih =>
      obtain ⟨a, b, c⟩ := ih (by omega)
      have f := flat k (by omega); have u := up k (by omega)
      cases h : kind k with
      | true =>
        have o := one k (by omega) h
        simp only [times, total, h] at *
        refine ⟨?_, by simp; omega, by simp; omega⟩
        simp only [if_true, Nat.pow_succ]
        exact Nat.le_trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ o) a
      | false =>
        have o := two k (by omega) h
        simp only [times, total, h] at *
        refine ⟨?_, by simp; omega, by simp; omega⟩
        simp
        exact Nat.le_trans (Nat.mul_le_mul_left _ f) a
  obtain ⟨p, q, s⟩ := a n (Nat.le_refl n)
  exact ⟨Nat.le_trans (Nat.le_mul_of_pos_right _ test) p, Nat.le_trans (Nat.mul_le_mul q q) stop, s⟩

end Cost
#print axioms Cost.step
#print axioms Cost.shrinks
#print axioms Cost.halving
#print axioms Cost.slower
#print axioms Cost.rates
#print axioms Cost.doubling
#print axioms Cost.root
#print axioms Cost.paid
#print axioms Cost.harmonic
#print axioms Cost.steps
#print axioms Cost.calls
#print axioms Cost.shares
#print axioms Cost.levels
#print axioms Cost.halves
#print axioms Cost.geometric
#print axioms Cost.parts
#print axioms Cost.powers
#print axioms Cost.busy
#print axioms Cost.spend
#print axioms Cost.splits
#print axioms Cost.sizes
#print axioms Cost.slow
#print axioms Cost.logs
#print axioms Cost.middle
#print axioms Cost.digits_mul
#print axioms Cost.digits_add
#print axioms Cost.beats
#print axioms Cost.often_le
#print axioms Cost.onto
#print axioms Cost.meets
#print axioms Cost.doubles
#print axioms Cost.kinds
