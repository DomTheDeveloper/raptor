import Init
/- Lists that grow with a power, with the digits of a number or with a distance, searches that go
   round a table, and searches with a stack of their own. relations.js uses these facts. -/
namespace Growth

/- A power of k = c + 1 lies above the line 1 + c n. -/
theorem power_line (c n : Nat) : c * n + 1 ≤ (c + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have one : 1 ≤ (c + 1) ^ n := Nat.one_le_iff_ne_zero.mpr (by simp [Nat.pow_eq_zero])
    have more : c * 1 ≤ c * (c + 1) ^ n := Nat.mul_le_mul_left c one
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((c + 1) ^ n) (c + 1), Nat.add_mul, Nat.one_mul]
    omega

/- With d more steps to go there is room for k^d times as much. -/
theorem power_shift {k m d n : Nat} (pos : 0 < k) (le : m + d ≤ n) : k ^ d * k ^ m ≤ k ^ n := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

theorem power_small (c : Nat) {n h : Nat} (le : n ≤ h) : (c + 1) ^ n ≤ 1 + c * (c + 1) ^ h * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (by omega)
    have small : (c + 1) ^ n ≤ (c + 1) ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have times : c * (c + 1) ^ n ≤ c * (c + 1) ^ h := Nat.mul_le_mul_left c small
    rw [Nat.pow_succ, Nat.mul_comm ((c + 1) ^ n) (c + 1), Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

/- Between 0 and h it lies below the straight line through its two ends:
   h k^n <= h + (k^h - 1) n, written without a difference. -/
theorem power_chord (c : Nat) {n h : Nat} (le : n ≤ h) : h * (c + 1) ^ n + n ≤ h + (c + 1) ^ h * n := by
  induction h with
  | zero => have : n = 0 := by omega
            subst this; simp
  | succ h ih =>
    by_cases last : n = h + 1
    · subst last
      have := Nat.mul_comm (h + 1) ((c + 1) ^ (h + 1))
      omega
    · have before := ih (by omega)
      have small := power_small c (show n ≤ h by omega)
      have next : (c + 1) ^ (h + 1) * n = c * (c + 1) ^ h * n + (c + 1) ^ h * n := by
        rw [Nat.pow_succ, Nat.mul_comm ((c + 1) ^ h) (c + 1), Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [next, Nat.add_mul, Nat.one_mul]
      omega

/- The number of digits of n in base k. 0 has none. -/
def digits (k n : Nat) : Nat :=
  if h : 2 ≤ k ∧ 0 < n then digits k (n / k) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2 h.1

theorem digits_zero (k : Nat) : digits k 0 = 0 := by unfold digits; simp

theorem digits_next {k n : Nat} (base : 2 ≤ k) (pos : 0 < n) : digits k n = digits k (n / k) + 1 := by
  rw [digits]; simp [base, pos]

theorem digits_mono {k : Nat} (base : 2 ≤ k) : ∀ (n m : Nat), m ≤ n → digits k m ≤ digits k n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m le
    by_cases zero : m = 0
    · subst zero; rw [digits_zero]; omega
    · rw [digits_next base (show 0 < m by omega), digits_next base (show 0 < n by omega)]
      have := ih (n / k) (Nat.div_lt_self (by omega) base) (m / k) (Nat.div_le_div_right le)
      omega

/- A call with m, where k m <= n, needs one digit less. -/
theorem digits_step {k m n : Nat} (base : 2 ≤ k) (pos : 0 < n) (le : k * m ≤ n) : digits k m + 1 ≤ digits k n := by
  rw [digits_next base pos]
  have part : m ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact le)
  have := digits_mono base _ _ part
  omega

theorem digits_line {k n h : Nat} (base : 2 ≤ k) (le : n ≤ h) : n ≤ h * digits k n := by
  by_cases zero : n = 0
  · omega
  · have one : 1 ≤ digits k n := by rw [digits_next base (by omega)]; omega
    calc n ≤ h * 1 := by omega
      _ ≤ h * digits k n := Nat.mul_le_mul_left h one

/- A function appends at most e elements at the end, and else at most m and what its c + 1 calls append.
   Then c T(n) + m <= (c e + m) (c + 1)^n: that many places are enough, and T itself reaches it. -/
theorem calls_room {T : Nat → Nat} {c m e : Nat} (last : T 0 ≤ e) (step : ∀ n, T (n + 1) ≤ (c + 1) * T n + m) :
    ∀ n, c * T n + m ≤ (c * e + m) * (c + 1) ^ n := by
  intro n
  induction n with
  | zero => have := Nat.mul_le_mul_left c last; simp; omega
  | succ n ih =>
    have one := Nat.mul_le_mul_left c (step n)
    have two := Nat.mul_le_mul_left (c + 1) ih
    have left : c * ((c + 1) * T n + m) + m = (c + 1) * (c * T n + m) := by
      simp [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    have right : (c + 1) * ((c * e + m) * (c + 1) ^ n) = (c * e + m) * (c + 1) ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (c + 1)]
    omega

theorem calls_exact {T : Nat → Nat} {c m e : Nat} (last : T 0 = e) (step : ∀ n, T (n + 1) = (c + 1) * T n + m) :
    ∀ n, c * T n + m = (c * e + m) * (c + 1) ^ n := by
  intro n
  induction n with
  | zero => simp [last]
  | succ n ih =>
    have left : c * ((c + 1) * T n + m) + m = (c + 1) * (c * T n + m) := by
      simp [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    rw [step n, left, ih, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (c + 1)]

/- One call, with n / k. -/
theorem parts_room {T : Nat → Nat} {k m e : Nat} (base : 2 ≤ k) (last : T 0 ≤ e) (step : ∀ n, 0 < n → T n ≤ T (n / k) + m) :
    ∀ n, T n ≤ m * digits k n + e := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : n = 0
    · subst zero; rw [digits_zero]; omega
    · have := step n (by omega)
      have := ih (n / k) (Nat.div_lt_self (by omega) base)
      rw [digits_next base (by omega), Nat.mul_add]
      omega

/- Two halves and the place between them. -/
theorem halves_room {lo mid hi : Nat} (a : lo ≤ mid) (b : mid < hi) : (mid - lo) + 1 + (hi - (mid + 1)) = hi - lo := by omega

/- Numbers x and y with x a + y b = gcd a b. -/
theorem combine (a b : Nat) : ∃ x y : Int, x * a + y * b = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n pos ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - x * ((n / m : Nat) : Int), x, ?_⟩
    rw [Nat.gcd_rec m n, ← h]
    have parts : (n : Int) = ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int) := by
      have := Nat.mod_add_div n m
      exact_mod_cast this.symm
    calc (y - x * ((n / m : Nat) : Int)) * (m : Int) + x * (n : Int)
        = (y - x * ((n / m : Nat) : Int)) * (m : Int) + x * (((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int)) := by rw [← parts]
      _ = x * ((n % m : Nat) : Int) + y * (m : Int) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm ((n / m : Nat) : Int) (m : Int)]; omega

/- Going round n places in steps of s reaches every place in fewer than n steps, if s and n share no factor. -/
theorem reaches {s n p : Nat} (i : Nat) (alone : Nat.gcd s n = 1) (inside : p < n) : ∃ t, t < n ∧ (i + t * s) % n = p := by
  obtain ⟨x, y, h⟩ := combine s n
  rw [alone] at h
  have pos : (0 : Int) < n := by omega
  let t : Int := ((p : Int) - i) * x % n
  have low : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have high : t < n := Int.emod_lt_of_pos _ pos
  refine ⟨t.toNat, by omega, ?_⟩
  have cast : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg low
  have goal : (((i + t.toNat * s) % n : Nat) : Int) = (p : Int) := by
    push_cast
    rw [cast]
    have whole : t = ((p : Int) - i) * x - n * (((p : Int) - i) * x / n) := by
      have := Int.emod_add_mul_ediv (((p : Int) - i) * x) n
      show ((p : Int) - i) * x % n = _
      omega
    have sum : (i : Int) + t * s = p + n * (-(((p : Int) - i) * y) - ((p : Int) - i) * x / n * s) := by
      have xs : x * (s : Int) = 1 - y * n := by simp at h; omega
      rw [whole, Int.sub_mul, Int.mul_assoc ((p : Int) - i) x s, xs]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.mul_one, Int.mul_assoc]
      have e1 : (n : Int) * ((p : Int) * y) = (p : Int) * (y * n) := by rw [Int.mul_left_comm, Int.mul_comm (n : Int) y]
      have e2 : (n : Int) * ((i : Int) * y) = (i : Int) * (y * n) := by rw [Int.mul_left_comm, Int.mul_comm (n : Int) y]
      omega
    rw [sum, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast goal

/- What the loop does: i = (i + s) % n, trip after trip. -/
def walk (s n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | t + 1, i => walk s n t ((i + s) % n)

theorem walk_is (s n t : Nat) : ∀ i, i < n → walk s n t i = (i + t * s) % n := by
  induction t with
  | zero => intro i h; simp [walk, Nat.mod_eq_of_lt h]
  | succ t ih =>
    intro i h
    rw [walk, ih _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
    congr 1; omega

/- So a search that goes round and stops at any place of a kind ends in fewer than n trips, if one such place is left. -/
theorem search_ends {s n : Nat} (stop : Nat → Prop) (alone : Nat.gcd s n = 1) {p : Nat} (inside : p < n) (free : stop p)
    {i : Nat} (start : i < n) : ∃ t, t < n ∧ stop (walk s n t i) := by
  obtain ⟨t, lt, at_⟩ := reaches i alone inside
  exact ⟨t, lt, by rw [walk_is s n t i start, at_]; exact free⟩

/- With a step that shares a factor with n, some place is never met: 2 of 4. -/
example : ∀ t, t < 100 → walk 2 4 t 0 ≠ 1 := by decide

/- A trip that takes one from the stack, and puts on it at most as many as it marks, uses up one unit. -/
theorem stack_falls {len free put mark : Nat} (some_ : 0 < len) (paid : put ≤ mark) (had : mark ≤ free) :
    (len - 1 + put) + (free - mark) < len + free := by omega

/- So as many trips as there are elements on the stack and free marks together are the most. -/
theorem stack_trips {m : Nat → Nat} (falls : ∀ t, m t = 0 ∨ m (t + 1) < m t) : ∃ t, t ≤ m 0 ∧ m t = 0 := by
  have go : ∀ k (m : Nat → Nat), m 0 ≤ k → (∀ t, m t = 0 ∨ m (t + 1) < m t) → ∃ t, t ≤ m 0 ∧ m t = 0 := by
    intro k
    induction k with
    | zero => intro m h _; exact ⟨0, by omega, by omega⟩
    | succ k ih =>
      intro m h f
      rcases f 0 with z | l
      · exact ⟨0, by omega, z⟩
      · obtain ⟨t, le, z⟩ := ih (fun t => m (t + 1)) (show m (0 + 1) ≤ k by omega) (fun t => f (t + 1))
        exact ⟨t + 1, by have : t ≤ m (0 + 1) := le; omega, z⟩
  exact go (m 0) m (Nat.le_refl _) falls

#print axioms power_chord
#print axioms digits_step
#print axioms calls_room
#print axioms parts_room
#print axioms search_ends
#print axioms stack_trips
end Growth
