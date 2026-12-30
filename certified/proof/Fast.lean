/- The rules behind the fast versions of a program (fast.js, leap.js). Lean 4, no libraries.

   1. A division by a number that a loop does not change is a product with 2^64 / m.
   2. Below 2^32 the rounded quotient of two doubles has the right whole part.
   3. The trips of a linear loop are matrices. Taking them together changes nothing.
   4. The number of trips that leap.js computes never goes past the end of the loop. -/
namespace Fast

/-! ## 1. Division by a product -/

theorem estimate {a m W : Nat} (ha : a < W) (hm : 0 < m) :
    let v := (W - 1) / m; let q := a * v / W
    q * m ≤ a ∧ a < (q + 2) * m := by
  intro v q
  have h1 : v * m ≤ W - 1 := Nat.div_mul_le_self _ _
  have h2 : W ≤ (v + 1) * m := by
    have := Nat.lt_div_mul_add (a := W - 1) hm
    rw [Nat.add_mul, Nat.one_mul]; show W ≤ (W - 1) / m * m + m; omega
  have h3 : q * W ≤ a * v := Nat.div_mul_le_self _ _
  have h4 : a * v < (q + 1) * W := by
    have := Nat.lt_div_mul_add (a := a * v) (b := W) (by omega)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  constructor
  · have a1 : q * m * W ≤ a * W := calc
      q * m * W = (q * W) * m := by rw [Nat.mul_right_comm]
      _ ≤ (a * v) * m := Nat.mul_le_mul_right _ h3
      _ = a * (v * m) := Nat.mul_assoc ..
      _ ≤ a * W := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right a1 (by omega)
  · have b1 : a * W ≤ a * v * m + a * m := calc
      a * W ≤ a * ((v + 1) * m) := Nat.mul_le_mul_left _ h2
      _ = a * v * m + a * m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
    have b2 : a * v * m < (q + 1) * W * m := Nat.mul_lt_mul_of_pos_right h4 hm
    have b3 : a * m ≤ W * m := Nat.mul_le_mul_right _ (Nat.le_of_lt ha)
    have b4 : a * W < (q + 2) * m * W := calc
      a * W < (q + 1) * W * m + W * m := by omega
      _ = (q + 2) * m * W := by
        rw [← Nat.add_mul, Nat.mul_right_comm]
        congr 1
        rw [Nat.add_mul, Nat.add_mul]; omega
    exact Nat.lt_of_mul_lt_mul_right b4

/-- What the C++ computes: q, then t = a - q * m, and one more if t reaches m. -/
theorem reciprocal {a m : Nat} (ha : a < 2^64) (hm : 0 < m) :
    let q := a * ((2^64 - 1) / m) / 2^64; let t := a - q * m
    a / m = (if m ≤ t then q + 1 else q) ∧ a % m = (if m ≤ t then t - m else t) := by
  intro q t
  obtain ⟨h1, h2⟩ := estimate (W := 2^64) ha hm
  have h1' : q * m ≤ a := h1
  have h2' : a < q * m + 2 * m := by have := h2; rw [Nat.add_mul] at this; exact this
  have ht : t = a - q * m := rfl
  split
  · have e : a = (t - m) + m * (q + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm m q]; omega
    constructor
    · rw [e, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · conv => lhs; rw [e]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have e : a = t + m * q := by rw [Nat.mul_comm m q]; omega
    constructor
    · rw [e, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · conv => lhs; rw [e]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- t stays inside an unsigned word if a is one that has no sign bit set. -/
theorem remainder_fits {a m : Nat} : a - a * ((2^64 - 1) / m) / 2^64 * m ≤ a := Nat.sub_le _ _

/-! ## 2. Quotients of doubles

N / D is the rounded value of p / d. Rounding keeps order and keeps whole numbers below 2^53, so
it does not fall below a whole number that p / d reaches. Its error is at most one part in 2^52. -/

theorem rounded {p d N D : Nat} (hp : p < 2^32) (hd : 0 < d) (hD : 0 < D)
    (low : p / d * D ≤ N) (high : N * d * 2^52 ≤ p * D * (2^52 + 1)) : N / D = p / d := by
  have h : p < p / d * d + d := Nat.lt_div_mul_add hd
  have key : N < (p / d + 1) * D := by
    have k1 : p * (2^52 + 1) < (p / d + 1) * d * 2^52 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have k2 : N * (d * 2^52) < (p / d + 1) * D * (d * 2^52) := calc
      N * (d * 2^52) = N * d * 2^52 := (Nat.mul_assoc ..).symm
      _ ≤ p * D * (2^52 + 1) := high
      _ = p * (2^52 + 1) * D := Nat.mul_right_comm ..
      _ < (p / d + 1) * d * 2^52 * D := Nat.mul_lt_mul_of_pos_right k1 hD
      _ = (p / d + 1) * D * (d * 2^52) := by rw [Nat.mul_assoc (p / d + 1), Nat.mul_right_comm]
    exact Nat.lt_of_mul_lt_mul_right k2
  have a1 := (Nat.div_lt_iff_lt_mul hD).2 key
  have a2 := (Nat.le_div_iff_mul_le hD).2 low
  omega

/-- The remainder that goes with it. -/
theorem rest (p d : Nat) : p - p / d * d = p % d := by
  have := Nat.div_add_mod p d; rw [Nat.mul_comm] at this; omega

/-! ## 3. Trips taken together -/

/-- n trips, where trip t may differ from the others. -/
def run {α : Type _} (f : Nat → α → α) (s : Nat) : Nat → α → α
  | 0, x => x
  | n+1, x => f (s + n) (run f s n x)

theorem run_split {α : Type _} (f : Nat → α → α) (s m n : Nat) (x : α) :
    run f s (m + n) x = run f (s + m) n (run f s m x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f (s + (m + n)) (run f s (m + n) x) = f (s + m + n) _
    rw [ih, Nat.add_assoc]

/-- A product tree over the trips, in any shape. -/
inductive Tree (M : Type _) | leaf (m : M) | node (l r : Tree M)
namespace Tree
def size {M} : Tree M → Nat | leaf _ => 1 | node l r => l.size + r.size
/-- The later trips stand on the left, as for functions. -/
def product {M} (mul : M → M → M) : Tree M → M
  | leaf m => m | node l r => mul (r.product mul) (l.product mul)
/-- The leaves are the trips from s on, in order. -/
def of {M} (trip : Nat → M) : Nat → Tree M → Prop
  | s, leaf m => m = trip s
  | s, node l r => of trip s l ∧ of trip (s + l.size) r
end Tree

theorem tree {M α : Type _} (act : M → α → α) (mul : M → M → M)
    (assoc : ∀ a b x, act (mul a b) x = act a (act b x)) (trip : Nat → M) (t : Tree M) :
    ∀ s x, t.of trip s → act (t.product mul) x = run (fun i => act (trip i)) s t.size x := by
  induction t with
  | leaf m => intro s x h; cases h; rfl
  | node l r hl hr =>
    intro s x h
    show act (mul _ _) x = run _ s (l.size + r.size) x
    rw [assoc, run_split, hl s x h.1, hr _ _ h.2]

/-- Repeated squaring, as leapSame does it. -/
def squares {M α : Type _} (act : M → α → α) (mul : M → M → M) : Nat → Nat → M → α → α
  | 0, _, _, x => x
  | fuel+1, n, a, x =>
    let y := if n % 2 = 1 then act a x else x
    if n / 2 = 0 then y else squares act mul fuel (n / 2) (mul a a) y

theorem run_double {α : Type _} (f g : α → α) (h : ∀ x, g x = f (f x)) (n : Nat) (x : α) :
    run (fun _ => g) 0 n x = run (fun _ => f) 0 (2 * n) x := by
  induction n with
  | zero => rfl
  | succ n ih => show g _ = f (f _); rw [ih, h]; rfl

theorem run_first {α : Type _} (f : α → α) (n : Nat) (x : α) :
    run (fun _ => f) 0 (n + 1) x = run (fun _ => f) 0 n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => show f _ = f _; rw [ih]

theorem squaring {M α : Type _} (act : M → α → α) (mul : M → M → M)
    (assoc : ∀ a b x, act (mul a b) x = act a (act b x)) :
    ∀ fuel n a x, n < 2^fuel → squares act mul fuel n a x = run (fun _ => act a) 0 n x := by
  intro fuel
  induction fuel with
  | zero => intro n a x h; have : n = 0 := by omega
            subst this; rfl
  | succ fuel ih =>
    intro n a x h
    have h' : n / 2 < 2^fuel := by rw [Nat.pow_succ] at h; omega
    have step : ∀ y, squares act mul fuel (n / 2) (mul a a) y = run (fun _ => act a) 0 (2 * (n / 2)) y := by
      intro y; rw [ih _ _ _ h', run_double (act a) (act (mul a a)) (assoc a a)]
    unfold squares
    by_cases odd : n % 2 = 1
    · have e : n = 2 * (n / 2) + 1 := by omega
      simp only [if_pos odd]
      split
      · next z => have : n = 1 := by omega
                  subst this; rfl
      · rw [step, ← run_first, ← e]
    · have e : n = 2 * (n / 2) := by omega
      simp only [if_neg odd]
      split
      · next z => have : n = 0 := by omega
                  subst this; rfl
      · rw [step, ← e]

/-! Matrices with whole numbers are such an action, whatever their size. -/
def sum (f : Nat → Int) : Nat → Int | 0 => 0 | k+1 => sum f k + f k

theorem sum_add (f g : Nat → Int) (k) : sum (fun i => f i + g i) k = sum f k + sum g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sum, ih]; omega
theorem sum_mul (f : Nat → Int) (c : Int) (k) : sum (fun i => c * f i) k = c * sum f k := by
  induction k with
  | zero => simp [sum]
  | succ k ih => simp only [sum, ih, Int.mul_add]
theorem mul_sum (f : Nat → Int) (c : Int) (k) : sum (fun i => f i * c) k = sum f k * c := by
  induction k with
  | zero => simp [sum]
  | succ k ih => simp only [sum, ih, Int.add_mul]
theorem sum_swap (f : Nat → Nat → Int) (k n) :
    sum (fun i => sum (fun j => f i j) n) k = sum (fun j => sum (fun i => f i j) k) n := by
  induction k with
  | zero => induction n with
    | zero => rfl
    | succ n ih => simp only [sum] at ih ⊢; omega
  | succ k ih => simp only [sum]; rw [ih, ← sum_add]

def apply (k : Nat) (a : Nat → Nat → Int) (x : Nat → Int) : Nat → Int := fun i => sum (fun j => a i j * x j) k
def times (k : Nat) (a b : Nat → Nat → Int) : Nat → Nat → Int := fun i j => sum (fun l => a i l * b l j) k

theorem matrices (k) (a b : Nat → Nat → Int) (x) : apply k (times k a b) x = apply k a (apply k b x) := by
  funext i
  show sum (fun j => sum (fun l => a i l * b l j) k * x j) k = sum (fun l => a i l * sum (fun j => b l j * x j) k) k
  have h1 : (fun j => sum (fun l => a i l * b l j) k * x j) = fun j => sum (fun l => a i l * b l j * x j) k := by
    funext j; rw [mul_sum]
  have h2 : (fun l => a i l * sum (fun j => b l j * x j) k) = fun l => sum (fun j => a i l * b l j * x j) k := by
    funext l; rw [← sum_mul]; congr 1; funext j; rw [Int.mul_assoc]
  rw [h1, h2, sum_swap]

/-- Both ways of taking trips together, for matrices of any size. -/
theorem leap_same (k fuel n) (a : Nat → Nat → Int) (x) (h : n < 2^fuel) :
    squares (apply k) (times k) fuel n a x = run (fun _ => apply k a) 0 n x :=
  squaring _ _ (matrices k) fuel n a x h
theorem leap_tree (k) (trip : Nat → Nat → Nat → Int) (t : Tree (Nat → Nat → Int)) (s x) (h : t.of trip s) :
    apply k (t.product (times k)) x = run (fun i => apply k (trip i)) s t.size x :=
  tree _ _ (matrices k) trip t s x h

/-! ## 4. How many trips are left

tripsLeft rounds (n - i) / c up. The test holds before each of these trips and not after them.
A counter that falls is the same with both signs changed, and <= is < with n + 1. -/
theorem trips {i n c : Int} (hc : 0 < c) :
    let t := (n - i + c - 1) / c
    (∀ j, 0 ≤ j → j < t → i + j * c < n) ∧ n ≤ i + t * c := by
  intro t
  have d := Int.mul_ediv_add_emod (n - i + c - 1) c
  have r0 := Int.emod_nonneg (n - i + c - 1) (Int.ne_of_gt hc)
  have r1 := Int.emod_lt_of_pos (n - i + c - 1) hc
  have dt : c * t + (n - i + c - 1) % c = n - i + c - 1 := d
  constructor
  · intro j _ hj
    have h : (j + 1) * c ≤ t * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm t c] at h
    omega
  · rw [Int.mul_comm t c]; omega
end Fast

#print axioms Fast.reciprocal
#print axioms Fast.rounded
#print axioms Fast.rest
#print axioms Fast.leap_same
#print axioms Fast.leap_tree
#print axioms Fast.trips
