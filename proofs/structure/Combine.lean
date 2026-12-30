import Std

/-!
Algebra for the checked helper graph and address combiner. Variables are
mathematical integers after the operation's admission checks. These laws
do not move operations across an explicit wrap, clamp or failed contract.
-/
namespace Raptor.Combine

theorem inverseAdd (x y : Int) :
    (x + y) - x = y ∧ (x + y) - y = x ∧ x - (x - y) = y ∧
    (x - y) + y = x ∧ y + (x - y) = x := by omega

theorem neutral (x : Int) :
    x - x = 0 ∧ x - 0 = x ∧ x + 0 = x ∧ 0 + x = x ∧
    x * 0 = 0 ∧ 0 * x = 0 ∧ x * 1 = x ∧ 1 * x = x ∧
    min x x = x ∧ max x x = x ∧ x.tdiv 1 = x ∧ x.tmod 1 = 0 := by
  simp [Int.tdiv_one, Int.tmod_one]

theorem selfDivision (x : Int) (hx : x ≠ 0) :
    x.tdiv x = 1 ∧ x.tmod x = 0 := ⟨Int.tdiv_self hx, Int.tmod_self⟩

theorem undoProduct (x y : Int) (hy : y ≠ 0) :
    (x*y).tdiv y = x ∧ (x*y).tmod y = 0 ∧
    (y*x).tdiv y = x ∧ (y*x).tmod y = 0 := by
  rw [Int.mul_comm y x]
  exact ⟨Int.mul_tdiv_cancel x hy, Int.mul_tmod_left x y,
    Int.mul_tdiv_cancel x hy, Int.mul_tmod_left x y⟩

/-- All four operand orders recognized for a quotient/remainder pair.
The arithmetic identity is total in Lean. The compiler checks the divisor
before using it, even if the quotient and remainder then go dead. -/
theorem reconstruct (x y : Int) :
    x.tdiv y * y + x.tmod y = x ∧ y * x.tdiv y + x.tmod y = x ∧
    x.tmod y + x.tdiv y * y = x ∧ x.tmod y + y * x.tdiv y = x := by
  rw [Int.mul_comm y (x.tdiv y)]
  have := Int.tdiv_mul_add_tmod x y
  omega

/-- A monomial key is a sequence of indices into the input environment. -/
def mono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: is => env i * mono env is

theorem permuteKey (env : Nat → Int) {a b : List Nat} (p : a.Perm b) :
    mono env a = mono env b := by
  induction p with
  | nil => rfl
  | cons i _ ih => simp only [mono, ih]
  | swap i j l => simp only [mono]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem appendKey (env : Nat → Int) (a b : List Nat) :
    mono env (a ++ b) = mono env a * mono env b := by
  induction a with
  | nil => simp [mono]
  | cons i is ih => simp [mono, ih, Int.mul_assoc]

theorem multiplyTerms (env : Nat → Int) (x y : Int) (a b key : List Nat)
    (sorted : (a ++ b).Perm key) :
    (x * mono env a) * (y * mono env b) = (x * y) * mono env key := by
  rw [← permuteKey env sorted, appendKey]
  grind

theorem collectTerms (x y m : Int) :
    x*m + y*m = (x+y)*m ∧ x*m - y*m = (x-y)*m ∧ 0*m = 0 := by
  simp [Int.add_mul, Int.sub_mul]

abbrev Term := Int × List Nat

def value (env : Nat → Int) : List Term → Int
  | [] => 0
  | (c,k) :: ts => c * mono env k + value env ts

def divideCoeffs (d : Int) (ts : List Term) : List Term :=
  ts.map (fun t => (t.1.tdiv d, t.2))

theorem factorCoeffs (env : Nat → Int) (d : Int) (ts : List Term)
    (exactCoeffs : ∀ t ∈ ts, t.1.tmod d = 0) :
    value env ts = value env (divideCoeffs d ts) * d := by
  induction ts with
  | nil => simp [value, divideCoeffs]
  | cons t ts ih =>
    obtain ⟨c,k⟩ := t
    have hc := Int.tdiv_mul_add_tmod c d
    have hz : c.tmod d = 0 := exactCoeffs (c,k) (by simp)
    rw [hz, Int.add_zero] at hc
    have ht := ih (fun t h => exactCoeffs t (List.mem_cons_of_mem _ h))
    change c * mono env k + value env ts =
      (c.tdiv d * mono env k + value env (divideCoeffs d ts)) * d
    rw [ht, Int.add_mul, Int.mul_assoc (c.tdiv d), Int.mul_comm (mono env k),
      ← Int.mul_assoc, hc]

theorem exactDivision (env : Nat → Int) (d : Int) (hd : d ≠ 0) (ts : List Term)
    (h : ∀ t ∈ ts, t.1.tmod d = 0) :
    (value env ts).tdiv d = value env (divideCoeffs d ts) :=
  Int.tdiv_eq_of_eq_mul_left hd (factorCoeffs env d ts h)

/-- Scale splitting when one physical input supplies both address operands. -/
theorem splitScale (x s d : Int) :
    d + (s+1)*x = d + x*s + x := by grind

theorem address (base index scale disp : Int) :
    disp + index*scale + base*1 = base + scale*index + disp ∧
    disp + base*1 + index*scale = base + scale*index + disp := by grind

theorem exampleAddress (a b : Int) :
    (a*a + b*b + 2*a*b) - (a+b)*(a+b) + a + 4*b + 17 =
      17 + a*1 + b*4 := by grind

def input64 (x : Int) : Prop := -(2^63) ≤ x ∧ x < 2^64
def signed128 (x : Int) : Prop := -(2^127) ≤ x ∧ x < 2^127

theorem scaledBound (x s : Int) (hx : input64 x) (hs : 1 ≤ s ∧ s ≤ 8) :
    -(2^66) ≤ x*s ∧ x*s < 2^67 := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hx.1 (show 0 ≤ s by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right (show x ≤ 2^64 - 1 by
    unfold input64 at hx; omega) (show 0 ≤ s by omega)
  omega

/-- The evaluator adds the displacement first. Both source orders and every
intermediate are covered, including unsigned 64-bit inputs. -/
theorem intermediateBounds (x y s t d : Int) (hx : input64 x) (hy : input64 y)
    (hs : 1 ≤ s ∧ s ≤ 8) (ht : 1 ≤ t ∧ t ≤ 8)
    (hd : -(2^31) ≤ d ∧ d < 2^31) :
    signed128 (x*s) ∧ signed128 (y*t) ∧ signed128 (d + x*s) ∧
    signed128 (d + y*t) ∧ signed128 (d + x*s + y*t) ∧ signed128 (d + y*t + x*s) := by
  have := scaledBound x s hx hs
  have := scaledBound y t hy ht
  unfold signed128
  omega

/-- The checks on the two endpoints license narrowing the final result. -/
theorem exactNarrow (x y s t d xmin xmax ymin ymax : Int)
    (hx : xmin ≤ x ∧ x ≤ xmax) (hy : ymin ≤ y ∧ y ≤ ymax)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (lo : -(2^63) ≤ d + xmin*s + ymin*t) (hi : d + xmax*s + ymax*t < 2^63) :
    (BitVec.ofInt 64 (d + x*s + y*t)).toInt = d + x*s + y*t := by
  have := Int.mul_le_mul_of_nonneg_right hx.1 hs
  have := Int.mul_le_mul_of_nonneg_right hx.2 hs
  have := Int.mul_le_mul_of_nonneg_right hy.1 ht
  have := Int.mul_le_mul_of_nonneg_right hy.2 ht
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- Both anchors agree before unsigned division, including modular wrap of
the intermediate subtraction and multiplication. -/
theorem flipAnchor {w : Nat} (left right weight c scale bias : BitVec w) :
    (left-right)*(weight*c-scale) + left*scale + bias =
    (left-right)*weight*c + right*scale + bias := by grind

theorem flipQuotient (left right weight c scale : BitVec 32) :
    ((left-right)*(weight*c-scale) + left*scale + scale/2) / scale =
    ((left-right)*weight*c + right*scale + scale/2) / scale := by
  rw [flipAnchor]

/-- Bridge the exact signed numerator of the former schedule to the 32-bit
unsigned arithmetic of the flipped schedule. The final division sees identical
unsigned words regardless of the sign of the endpoint difference. -/
theorem castAnchor (l r a c s h : Int) :
    let word := BitVec.ofInt 32
    ((word l - word r) * (word a * word c - word s) + word l * word s + word h) /
      word s =
    word ((l-r)*a*c + r*s + h) / word s := by
  dsimp only
  rw [flipAnchor]
  simp only [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
             BitVec.sub_eq_add_neg]

#print axioms castAnchor
#print axioms reconstruct
#print axioms exactDivision
#print axioms intermediateBounds
#print axioms exactNarrow
#print axioms flipQuotient
end Raptor.Combine
