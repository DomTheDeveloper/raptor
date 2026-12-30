import Std

/-! Arithmetic lowering into arbitrary finite coefficient lists, low degree
first. These identities justify convolution, degree trimming, local
factoring and linear accumulator extraction; they do not prove the parser. -/
namespace Raptor.Coefficients

def eval (x : Int) : List Int → Int
  | [] => 0
  | c::cs => c + x*eval x cs

def add : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | a::as, b::bs => (a+b)::add as bs

def neg (xs : List Int) : List Int := xs.map Int.neg

def scale (a : Int) (xs : List Int) : List Int := xs.map (a*·)

def convolve : List Int → List Int → List Int
  | [], _ => []
  | a::as, bs => add (scale a bs) (0::convolve as bs)

theorem eval_add (x : Int) (as bs : List Int) :
    eval x (add as bs) = eval x as + eval x bs := by
  induction as generalizing bs with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, eval]
    | cons b bs =>
      simp only [add, eval, ih]
      grind

theorem eval_neg (x : Int) (as : List Int) :
    eval x (neg as) = -eval x as := by
  induction as with
  | nil => simp [neg, eval]
  | cons a as ih =>
    change -a + x*eval x (neg as) = -(a+x*eval x as)
    rw [ih]
    grind

theorem eval_sub (x : Int) (as bs : List Int) :
    eval x (add as (neg bs)) = eval x as - eval x bs := by
  rw [eval_add, eval_neg]
  omega

theorem eval_scale (a x : Int) (bs : List Int) :
    eval x (scale a bs) = a*eval x bs := by
  induction bs with
  | nil => simp [scale, eval]
  | cons b bs ih =>
    change a*b + x*eval x (scale a bs) = a*(b+x*eval x bs)
    rw [ih]
    grind

theorem eval_convolve (x : Int) (as bs : List Int) :
    eval x (convolve as bs) = eval x as * eval x bs := by
  induction as with
  | nil => simp [convolve, eval]
  | cons a as ih =>
    rw [convolve, eval_add, eval_scale]
    simp only [eval, ih]
    grind

theorem eval_zero_tail (x : Int) (as : List Int) :
    eval x (as++[0]) = eval x as := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp [eval, ih]

-- An accumulator term is represented with two coefficient polynomials.
-- Product is legal only if at least one of its two accumulator slopes
-- is identically zero (the check is syntactic in the implementation).
theorem affine_mul (a b c d z : Int) (h : a=0 ∨ c=0) :
    (a*z+b)*(c*z+d) = (a*d+b*c)*z+b*d := by
  rcases h with h|h <;> simp [h] <;> grind

theorem affine_add (a b c d z : Int) :
    (a*z+b)+(c*z+d) = (a+c)*z+(b+d) := by grind

theorem affine_sub (a b c d z : Int) :
    (a*z+b)-(c*z+d) = (a-c)*z+(b-d) := by grind

end Raptor.Coefficients
#print axioms Raptor.Coefficients.eval_convolve
#print axioms Raptor.Coefficients.eval_zero_tail
#print axioms Raptor.Coefficients.affine_mul
