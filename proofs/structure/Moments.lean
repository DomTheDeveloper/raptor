import Std
/-! Exact power-sum recurrence for any polynomial degree. -/
namespace Raptor.Moments

def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

@[simp] theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih k (by omega), ih (k+1) (by omega)]
      rfl

@[simp] theorem choose_diag (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_above n (n+1) (by omega)]

theorem choose_penultimate (n : Nat) : choose (n+1) n = (n : Int)+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose (n+1) n + choose (n+1) (n+1) = ((n+1 : Nat):Int)+1
    rw [ih, choose_diag]
    omega

def sumUp (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumUp f n + f n

theorem sumUp_congr (f g : Nat → Int) (n : Nat) (h : ∀ i < n, f i = g i) :
    sumUp f n = sumUp g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUp]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumUp_shift (f : Nat → Int) (n : Nat) :
    sumUp f (n+1) = f 0 + sumUp (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    change sumUp f (n+1) + f (n+1) = f 0 + (sumUp (fun k => f (k+1)) n + f (n+1))
    omega

theorem sumUp_add (f g : Nat → Int) (n : Nat) :
    sumUp (fun k => f k + g k) n = sumUp f n + sumUp g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_sub (f g : Nat → Int) (n : Nat) :
    sumUp (fun k => f k - g k) n = sumUp f n - sumUp g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_mul (a : Int) (f : Nat → Int) (n : Nat) :
    sumUp (fun k => a * f k) n = a * sumUp f n := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp only [sumUp, ih, Int.mul_add]

theorem sumUp_flip (f : Nat → Nat → Int) (m n : Nat) :
    sumUp (fun i => sumUp (fun j => f i j) n) m =
    sumUp (fun j => sumUp (fun i => f i j) m) n := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0 = sumUp (fun _ => 0) n + 0
      change 0 = sumUp (fun _ => 0) n at ih
      simpa only [Int.add_zero] using ih
  | succ m ih =>
    change sumUp (fun i => sumUp (fun j => f i j) n) m + sumUp (fun j => f m j) n =
      sumUp (fun j => sumUp (fun i => f i j) m + f m j) n
    rw [sumUp_add, ← ih]

theorem binomial (n : Nat) (x : Int) :
    sumUp (fun k => choose n k * x^k) (n+1) = (x+1)^n := by
  induction n with
  | zero => simp [sumUp, choose]
  | succ n ih =>
    rw [sumUp_shift]
    simp only [choose_zero, Int.pow_zero, Int.mul_one]
    have step : sumUp (fun k => choose n.succ (k+1) * x^(k+1)) (n+1) =
        sumUp (fun k => x * (choose n k * x^k)) (n+1) +
          sumUp (fun k => choose n (k+1) * x^(k+1)) (n+1) := by
      rw [← sumUp_add]
      apply sumUp_congr
      intro i _
      simp only [choose, Int.pow_succ]
      grind
    rw [step, sumUp_mul, ih]
    have rest : sumUp (fun k => choose n (k+1) * x^(k+1)) (n+1) = (x+1)^n - 1 := by
      rw [sumUp, choose_above n (n+1) (by omega), Int.zero_mul, Int.add_zero]
      rw [sumUp_shift] at ih
      simp only [choose_zero, Int.pow_zero, Int.mul_one] at ih
      omega
    rw [rest, Int.pow_succ]
    grind

def moments (d n : Nat) : Int := sumUp (fun k => (k : Int)^d) n

theorem differenceExpansion (d : Nat) (x : Int) :
    (x+1)^(d+1) - x^(d+1) =
      sumUp (fun k => choose (d+1) k * x^k) (d+1) := by
  have h := binomial (d+1) x
  rw [sumUp, choose_diag, Int.one_mul] at h
  omega

theorem telescoping (d n : Nat) :
    sumUp (fun k => ((k:Int)+1)^d - (k:Int)^d) n = (n:Int)^d - 0^d := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    simp only [sumUp, ih, Int.natCast_succ]
    omega

-- Exact recurrence used by the code generator, no degree limit.
theorem momentNumerator (d n : Nat) :
    (n:Int)^(d+1) - sumUp (fun k => choose (d+1) k * moments k n) d =
      ((d:Int)+1) * moments d n := by
  have h := telescoping (d+1) n
  have hex := sumUp_congr
    (fun k => ((k:Int)+1)^(d+1) - (k:Int)^(d+1))
    (fun k => sumUp (fun j => choose (d+1) j * (k:Int)^j) (d+1))
    n (fun k _ => differenceExpansion d k)
  rw [hex, sumUp_flip] at h
  have hx := sumUp_congr
    (fun j => sumUp (fun i => choose (d+1) j * (i:Int)^j) n)
    (fun j => choose (d+1) j * moments j n)
    (d+1) (fun j _ => sumUp_mul _ _ _)
  rw [hx, sumUp, choose_penultimate] at h
  simp only [Int.zero_pow (by omega : d+1 ≠ 0), Int.sub_zero] at h
  omega

theorem momentRecurrence (d n : Nat) :
    ((n:Int)^(d+1) - sumUp (fun k => choose (d+1) k * moments k n) d) /
      ((d:Int)+1) = moments d n := by
  rw [momentNumerator]
  exact Int.mul_ediv_cancel_left _ (by omega)

-- Homogeneous binomial expansion, supporting signed start offsets.
theorem binomialOffset (n : Nat) (s x : Int) :
    sumUp (fun k => choose n k * s^(n-k) * x^k) (n+1) = (s+x)^n := by
  induction n with
  | zero => simp [sumUp, choose]
  | succ n ih =>
    rw [sumUp_shift]
    simp only [choose_zero, Nat.sub_zero, Int.pow_zero, Int.one_mul, Int.mul_one]
    have step : sumUp (fun k => choose n.succ (k+1) * s^(n.succ-(k+1)) * x^(k+1)) (n+1) =
        sumUp (fun k => x * (choose n k * s^(n-k) * x^k)) (n+1) +
          sumUp (fun k => s * (choose n (k+1) * s^(n-(k+1)) * x^(k+1))) (n+1) := by
      rw [← sumUp_add]
      apply sumUp_congr
      intro i hi
      rw [Nat.succ_sub_succ_eq_sub]
      by_cases he : i=n
      · subst i
        simp [choose, choose_above n (n+1) (by omega), choose_diag, Int.pow_succ]
        grind
      · have hn : n-i = n-(i+1)+1 := by omega
        simp only [choose, Int.pow_succ x]
        rw [hn, Int.pow_succ]
        grind
    rw [step, sumUp_mul, sumUp_mul, ih]
    have rest : sumUp (fun k => choose n (k+1) * s^(n-(k+1)) * x^(k+1)) (n+1) =
        (s+x)^n - s^n := by
      rw [sumUp, choose_above n (n+1) (by omega), Int.zero_mul, Int.zero_mul, Int.add_zero]
      rw [sumUp_shift] at ih
      simp only [choose_zero, Nat.sub_zero, Int.pow_zero, Int.one_mul, Int.mul_one] at ih
      omega
    rw [rest, Int.pow_succ s, Int.pow_succ]
    grind

theorem shifted_moment (d n : Nat) (start : Int) :
    sumUp (fun i => (start+(i:Int))^d) n =
      sumUp (fun k => choose d k * start^(d-k) * moments k n) (d+1) := by
  have h : sumUp (fun k => choose d k * start^(d-k) * moments k n) (d+1) =
      sumUp (fun k => sumUp (fun i => choose d k * start^(d-k) * (i:Int)^k) n) (d+1) := by
    apply sumUp_congr
    intro i _
    exact (sumUp_mul _ _ _).symm
  rw [h, sumUp_flip]
  apply sumUp_congr
  intro i _
  exact (binomialOffset d start i).symm

-- Any finite polynomial's range sum is the dot product of its
-- coefficients and these shifted moments, including empty ranges.
theorem polynomial_sum (coeff : Nat → Int) (d n : Nat) (start : Int) :
    sumUp (fun i => sumUp (fun k => coeff k * (start+(i:Int))^k) (d+1)) n =
      sumUp (fun k => coeff k * sumUp (fun i => (start+(i:Int))^k) n) (d+1) := by
  rw [sumUp_flip]
  apply sumUp_congr
  intro i _
  exact sumUp_mul _ _ _

end Raptor.Moments
#print axioms Raptor.Moments.binomial
#print axioms Raptor.Moments.momentRecurrence

#print axioms Raptor.Moments.shifted_moment
#print axioms Raptor.Moments.polynomial_sum
