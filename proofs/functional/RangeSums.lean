import Std

/-!
# Exact sums of polynomial ranges

The source model is a left fold over the emitted indices of a range.
The reference evaluator uses a binomial series from a short table of
differences. For squares and even squares we also prove the emitted
Horner expressions, including truncating integer division and remainder,
and the signed 64-bit guards for those two expressions. The arithmetic
model uses mathematical integers. Source matching is outside the model.
-/
namespace Raptor.RangeSums

abbrev SeqZ := Nat → Int

def delta (f : SeqZ) (i : Nat) : Int := f (i+1) - f i

def diff : Nat → SeqZ → SeqZ
  | 0, f => f
  | d+1, f => diff d (delta f)

def Vanishes (d : Nat) (f : SeqZ) : Prop := ∀ i, diff d f i = 0

/-- Pascal's recurrence specifies the binomial coefficient. -/
def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- The first row of differences determines the Newton coefficients.
    Starting the binomial index at one instead of zero sums the terms. -/
def series : Nat → SeqZ → Nat → Nat → Int
  | 0, _, _, _ => 0
  | d+1, f, k, n => f 0 * choose n k + series d (delta f) (k+1) n

theorem series_zero (d : Nat) (f : SeqZ) (k : Nat) :
    series d f (k+1) 0 = 0 := by
  induction d generalizing f k with
  | zero => rfl
  | succ d ih => simp [series, choose, ih]

theorem series_step (d : Nat) (f : SeqZ) (k n : Nat) :
    series d f (k+1) (n+1) = series d f (k+1) n + series d f k n := by
  induction d generalizing f k with
  | zero => rfl
  | succ d ih =>
    simp only [series, choose, Int.mul_add, ih]
    omega

/-- Newton interpolation for any sequence with a zero difference row. -/
theorem newton (d : Nat) (f : SeqZ) (h : Vanishes d f) (n : Nat) :
    series d f 0 n = f n := by
  induction d generalizing f n with
  | zero => exact (h n).symm
  | succ d ih =>
    have dh : Vanishes d (delta f) := h
    induction n with
    | zero => simp [series, choose, series_zero]
    | succ n rec =>
      simp only [series, choose, Int.mul_one] at rec ⊢
      rw [series_step, ih _ dh]
      rw [show delta f n = f (n+1) - f n from rfl]
      omega

def loop (f : SeqZ) (n : Nat) : Int :=
  (List.range n).foldl (fun acc i => acc + f i) 0

theorem loop_step (f : SeqZ) (n : Nat) :
    loop f (n+1) = loop f n + f n := by
  simp only [loop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sum_series (d : Nat) (f : SeqZ) (h : Vanishes d f) (n : Nat) :
    loop f n = series d f 1 n := by
  induction n with
  | zero => exact (series_zero d f 0).symm
  | succ n ih =>
    rw [loop_step, ih, series_step d f 0, newton d f h]

/-- Evaluating a d-term series uses only the first d samples, even if
    n is larger than the largest machine integer. -/
theorem samples (d : Nat) (f g : SeqZ) (k n : Nat)
    (h : ∀ i, i < d → f i = g i) : series d f k n = series d g k n := by
  induction d generalizing k f g with
  | zero => rfl
  | succ d ih =>
    rw [series, series, h 0 (by omega), ih (delta f) (delta g)]
    intro i hi
    unfold delta
    rw [h i (by omega), h (i+1) (by omega)]

/-- Multiplication before division is essential. This identity includes
    positions past the end of a short range, where both sides are zero. -/
theorem choose_exact (n k : Nat) :
    choose n k * ((n : Int) - k) = choose n (k+1) * ((k : Int) + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [choose] at h ⊢
      omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      simp only [choose, Int.ofNat_succ, Int.add_mul, Int.mul_add, Int.mul_sub,
        Int.mul_one] at a b ⊢
      omega

def advance (n k : Nat) (b : Int) :=
  (b * ((n : Int) - k)).tdiv ((k : Int)+1)

theorem advance_choose (n k : Nat) : advance n k (choose n k) = choose n (k+1) := by
  unfold advance
  rw [choose_exact, Int.mul_tdiv_cancel _ (by omega)]

/-- Iterate over the coefficients rather than the range. -/
def evaluate : Nat → SeqZ → Nat → Nat → Int → Int
  | 0, _, _, _, _ => 0
  | d+1, f, k, n, b =>
      f 0 * b + evaluate d (delta f) (k+1) n (advance n k b)

theorem evaluate_eq (d : Nat) (f : SeqZ) (k n : Nat) :
    evaluate d f k n (choose n k) = series d f k n := by
  induction d generalizing f k with
  | zero => rfl
  | succ d ih => rw [evaluate, series, advance_choose, ih]

theorem choose_one (n : Nat) : choose n 1 = n := by
  have h := choose_exact n 0
  simpa [choose] using h.symm

theorem sum_fast (d : Nat) (f : SeqZ) (h : Vanishes d f) (n : Nat) :
    loop f n = evaluate d f 1 n n := by
  rw [sum_series d f h, ← evaluate_eq, choose_one]

/-! A structural degree check justifies the zero-difference hypothesis. -/

theorem vanish_zero (d : Nat) : Vanishes d (fun _ => 0) := by
  induction d with
  | zero => intro i; rfl
  | succ d ih =>
    change Vanishes d (delta (fun _ => 0))
    simpa [delta] using ih

theorem vanish_of_eq {d : Nat} {f : SeqZ} (h : ∀ i, f i = 0) :
    Vanishes d f := by
  rw [show f = (fun _ => 0) from funext h]
  exact vanish_zero d

theorem vanish_step {d : Nat} {f : SeqZ} (h : Vanishes d f) : Vanishes (d+1) f := by
  induction d generalizing f with
  | zero => exact vanish_of_eq h
  | succ d ih => exact ih (f := delta f) h

theorem vanish_mono {d e : Nat} {f : SeqZ} (h : Vanishes d f) (le : d ≤ e) :
    Vanishes e f := by
  induction le with
  | refl => exact h
  | step _ ih => exact vanish_step ih

theorem vanish_add {d : Nat} {f g : SeqZ} (hf : Vanishes d f) (hg : Vanishes d g) :
    Vanishes d (fun i => f i + g i) := by
  induction d generalizing f g with
  | zero =>
    intro i
    change f i + g i = 0
    rw [show f i = 0 from hf i, show g i = 0 from hg i, Int.zero_add]
  | succ d ih =>
    change Vanishes d (delta _)
    rw [show delta (fun i => f i + g i) = (fun i => delta f i + delta g i) by
          funext i; simp only [delta]; omega]
    exact ih hf hg

theorem vanish_shift {d : Nat} {f : SeqZ} (hf : Vanishes d f) :
    Vanishes d (fun i => f (i+1)) := by
  induction d generalizing f with
  | zero => exact fun i => hf (i+1)
  | succ d ih => exact ih (f := delta f) hf

theorem vanish_mul {a b : Nat} {f g : SeqZ} (hf : Vanishes a f) (hg : Vanishes b g) :
    Vanishes (a+b-1) (fun i => f i * g i) := by
  induction a generalizing b f g with
  | zero =>
    apply vanish_of_eq
    intro i
    rw [show f i = 0 from hf i, Int.zero_mul]
  | succ a left =>
    induction b generalizing f g with
    | zero =>
      apply vanish_of_eq
      intro i
      rw [show g i = 0 from hg i, Int.mul_zero]
    | succ b right =>
      rw [show a+1+(b+1)-1 = (a+b)+1 by omega]
      change Vanishes (a+b) (delta _)
      rw [show delta (fun i => f i * g i) =
            (fun i => delta f i * g i + f (i+1) * delta g i) by
           funext i
           simp only [delta, Int.sub_mul, Int.mul_sub]
           omega]
      apply vanish_add
      · exact vanish_mono (left (f := delta f) hf hg) (by omega)
      · exact vanish_mono (right (g := delta g) (vanish_shift hf) hg) (by omega)

theorem vanish_constant (v : Int) : Vanishes 1 (fun _ => v) := by
  intro i
  change v - v = 0
  omega

theorem vanish_affine (start step : Int) :
    Vanishes 2 (fun i => start + (i : Int) * step) := by
  change Vanishes 1 (delta _)
  rw [show delta (fun i => start + (i : Int) * step) = (fun _ => step) by
        funext i
        simp only [delta, Int.ofNat_succ, Int.add_mul, Int.one_mul]
        omega]
  exact vanish_constant step

/-- Constants may depend on fixed parameters of the enclosing function.
    Subtraction is addition of a product by -1. -/
inductive Poly where
  | const (v : Int)
  | index
  | add (p q : Poly)
  | mul (p q : Poly)

def Poly.degree : Poly → Nat
  | .const _ => 0
  | .index => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree + q.degree

def Poly.atIndex (start step : Int) : Poly → SeqZ
  | .const v => fun _ => v
  | .index => fun i => start + (i : Int) * step
  | .add p q => fun i => p.atIndex start step i + q.atIndex start step i
  | .mul p q => fun i => p.atIndex start step i * q.atIndex start step i

theorem Poly.degree_bound (p : Poly) (start step : Int) :
    Vanishes (p.degree + 1) (p.atIndex start step) := by
  induction p with
  | const v => exact vanish_constant v
  | index => exact vanish_affine start step
  | add p q hp hq =>
    simp only [Poly.atIndex, Poly.degree]
    exact vanish_add (vanish_mono hp (by omega)) (vanish_mono hq (by omega))
  | mul p q hp hq =>
    simp only [Poly.atIndex, Poly.degree]
    exact vanish_mono (vanish_mul hp hq) (by omega)

/-- With nonzero step, count the indices of the half-open interval. -/
def count (start stop step : Int) : Nat :=
  if 0 < step then ((stop - start + step - 1) / step).toNat
  else if step < 0 then ((start - stop - step - 1) / (-step)).toNat
  else 0

theorem count_pos {start stop step : Int} (h : 0 < step) (i : Nat) :
    i < count start stop step ↔ start + (i : Int) * step < stop := by
  rw [count, if_pos h,
      show i < ((stop - start + step - 1) / step).toNat ↔
        (i : Int) + 1 ≤ (stop - start + step - 1) / step by omega,
      Int.le_ediv_iff_mul_le h, Int.add_mul, Int.one_mul]
  omega

theorem count_neg {start stop step : Int} (h : step < 0) (i : Nat) :
    i < count start stop step ↔ stop < start + (i : Int) * step := by
  rw [count, if_neg (by omega), if_pos h,
      show i < ((start - stop - step - 1) / (-step)).toNat ↔
        (i : Int) + 1 ≤ (start - stop - step - 1) / (-step) by omega,
      Int.le_ediv_iff_mul_le (show 0 < -step by omega),
      Int.add_mul, Int.one_mul, Int.mul_neg]
  omega

/-- Replace a range loop by the binomial recurrence. Any table agreeing
    with the summand through its degree suffices, even for empty ranges. -/
theorem poly_range (p : Poly) (start stop step : Int) (table : SeqZ)
    (samples_ok : ∀ i, i ≤ p.degree → p.atIndex start step i = table i) :
    let n := count start stop step
    loop (p.atIndex start step) n = evaluate (p.degree+1) table 1 n n := by
  dsimp only
  rw [sum_series _ _ (p.degree_bound start step), ← choose_one (count start stop step)]
  rw [evaluate_eq]
  exact samples _ _ _ _ _ (fun i hi => samples_ok i (by omega))


/-- Concrete finite rows. One row update zips consecutive values. -/
def tabulate : Nat → SeqZ → List Int
  | 0, _ => []
  | d+1, f => f 0 :: tabulate d (fun i => f (i+1))

def differences (row : List Int) : List Int :=
  List.zipWith (fun y x => y - x) row.tail row

theorem differences_tabulate (d : Nat) (f : SeqZ) :
    differences (tabulate (d+1) f) = tabulate d (delta f) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    change (f 1 - f 0) :: differences (tabulate (d+1) (fun i => f (i+1))) =
      (f 1 - f 0) :: tabulate d (delta (fun i => f (i+1)))
    rw [ih]

/-- A first difference row has one fewer element. -/
theorem differences_length (x : Int) (xs : List Int) :
    (differences (x :: xs)).length = xs.length := by
  simp [differences]

/-- No source callback remains in this evaluator. The row length bounds
    its recursion, and the input range count n is only an operand. -/
def fast (n k : Nat) (b : Int) (row : List Int) : Int :=
  match row with
  | [] => 0
  | x :: xs => x * b + fast n (k+1) (advance n k b) (differences (x :: xs))
termination_by row.length
decreasing_by simp [differences_length]

theorem fast_tabulate (d n k : Nat) (b : Int) (f : SeqZ) :
    fast n k b (tabulate d f) = evaluate d f k n b := by
  induction d generalizing k b f with
  | zero => rw [tabulate, fast, evaluate]
  | succ d ih =>
    conv => lhs; arg 4; rw [tabulate]
    rw [fast]
    change f 0 * b + fast n (k+1) (advance n k b) (differences (tabulate (d+1) f)) = _
    rw [differences_tabulate, ih, evaluate]

/-- Evaluate the polynomial at as many consecutive indices as there are
    coefficients. The result is the sum over the entire counted range. -/
theorem fast_range (p : Poly) (start stop step : Int) :
    let n := count start stop step
    let f := p.atIndex start step
    loop f n = fast n 1 n (tabulate (p.degree+1) f) := by
  dsimp only
  rw [fast_tabulate, sum_fast _ _ (p.degree_bound start step)]

def square (i : Nat) : Int := (i : Int) * i

/-- Direct cubic form for the common range of squares. -/
theorem square_scaled (n : Nat) :
    loop square n * 6 = (n : Int) * (n-1 : Int) * (2*(n : Int)-1) := by
  have twice (x : Int) : 2*x = x+x := by omega
  have six (x : Int) : x*6 = x+x+x+x+x+x := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_step, Int.add_mul, ih, Int.ofNat_succ]
    simp only [square, twice, six, Int.sub_mul, Int.mul_sub, Int.add_mul,
      Int.mul_add, Int.mul_one, Int.one_mul]
    omega

theorem square_sum (n : Nat) :
    loop square n = ((n : Int) * (n-1 : Int) * (2*(n : Int)-1)).tdiv 6 := by
  rw [← square_scaled, Int.mul_tdiv_cancel _ (by decide)]

theorem square_empty {stop : Int} (h : stop ≤ 0) :
    loop square (count 0 stop 1) = 0 := by
  have he : count 0 stop 1 = 0 := by simp [count]; omega
  rw [he]
  rfl

theorem million : loop square 1000000 = 333332833333500000 := by
  rw [square_sum]
  decide

/-- The reduced cubic emitted for degree two. All intermediate values
    are signed, including the negative first factor for a short range. -/
def squareHorner (n : Int) : Int := (((2*n-3)*n+1)*n).tdiv 6

theorem square_horner (n : Nat) : loop square n = squareHorner n := by
  have twice (x : Int) : 2*x = x+x := by omega
  have three (x : Int) : 3*x = x+x+x := by omega
  rw [square_sum]
  unfold squareHorner
  congr 1
  simp only [twice, three, Int.sub_mul, Int.mul_sub, Int.add_mul,
    Int.mul_add, Int.mul_one, Int.one_mul]
  omega

theorem range_length (stop : Int) : (count 0 stop 1 : Int) = max 0 stop := by
  simp [count]
  omega

theorem emitted_squares (stop : Int) :
    loop square (count 0 stop 1) = squareHorner (max 0 stop) := by
  rw [square_horner, range_length]

/-- The source test is the signed remainder operation used by the VM. -/
def evenLoop (f : SeqZ) (n : Nat) : Int :=
  ((List.range n).filter (fun i : Nat => (i : Int).tmod 2 == 0)).foldl
    (fun acc i => acc + f i) 0

theorem even_step (f : SeqZ) (n : Nat) :
    evenLoop f (n+1) = if (n : Int) % 2 = 0 then evenLoop f n + f n else evenLoop f n := by
  unfold evenLoop
  rw [List.range_succ, List.filter_append, List.foldl_append]
  by_cases h : (n : Int) % 2 = 0 <;>
    simp [Int.tmod_eq_emod_of_nonneg (Int.ofNat_nonneg n), h]

/-- Filtering by divisibility by two picks exactly the doubled indices
    below the exclusive bound. This works for every pure summand. -/
theorem even_reindex (f : SeqZ) (n : Nat) :
    evenLoop f n = loop (fun i => f (2*i)) ((n+1)/2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [even_step, ih]
    split
    · rw [show (n+1+1)/2 = (n+1)/2+1 by omega, loop_step,
          show 2*((n+1)/2) = n by omega]
    · rw [show (n+1+1)/2 = (n+1)/2 by omega]

theorem double_square_sum (n : Nat) :
    loop (fun i => square (2*i)) n = 4 * loop square n := by
  have twice (x : Int) : 2*x = x+x := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_step, ih, loop_step, Int.mul_add]
    simp only [square, Int.ofNat_mul, show ((2 : Nat) : Int) = 2 from rfl,
      twice, Int.add_mul, Int.mul_add]
    omega

/-- The emitted computation of ceil(max(0, stop)/2) uses truncation.
    The factor four is outside the cubic's exact division by six. -/
theorem emitted_even_squares (stop : Int) :
    evenLoop square (count 0 stop 1) = 4 * squareHorner ((max 0 stop + 1).tdiv 2) := by
  rw [even_reindex, double_square_sum, square_horner, Int.ofNat_tdiv,
      Int.ofNat_succ, range_length]
  rfl

/-! ### Signed word guards

The word path replaces each coefficient by its magnitude, and each
subtraction by addition, to bound the absolute value at each operation.
The largest bound in the cubic is the numerator before division by six.
These are conservative cutoffs, not claims of overflow at the next input.
-/

def numeratorBound (n : Nat) : Nat := ((2*n+3)*n+1)*n

theorem guard_cutoffs :
    numeratorBound 1664510 < 2^63 ∧ 2^63 ≤ numeratorBound (1664510+1) ∧
    numeratorBound ((3329020+1)/2) < 2^63 ∧
    2^63 ≤ numeratorBound ((3329020+1+1)/2) := by
  decide

def FitsI64 (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

theorem FitsI64.roundtrip {x : Int} (h : FitsI64 x) :
    (Int64.ofInt x).toInt = x :=
  Int64.toInt_ofInt_of_le h.1 h.2

private theorem fits_of_bound {x : Int} {b : Nat} (bound : x.natAbs ≤ b)
    (size : b < 2^63) : FitsI64 x := by
  unfold FitsI64
  omega

/-- One field per intermediate value, in evaluation order. -/
structure SquareFitsI64 (n : Int) : Prop where
  input : FitsI64 n
  twice : FitsI64 (2*n)
  shifted : FitsI64 (2*n-3)
  product : FitsI64 ((2*n-3)*n)
  increment : FitsI64 ((2*n-3)*n+1)
  numerator : FitsI64 (((2*n-3)*n+1)*n)
  quotient : FitsI64 (squareHorner n)

/-- Both paths use this same guarded cubic. Division reduces the magnitude
    enough that the even-index path's final multiplication is safe too. -/
theorem horner_fits {n : Int} (h : n.natAbs ≤ 1664510) :
    SquareFitsI64 n ∧ FitsI64 (4 * squareHorner n) := by
  have h₁ : (2*n).natAbs ≤ 2*1664510 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.le_refl 2) h
  have h₂ : (2*n-3).natAbs ≤ 2*1664510+3 :=
    Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add h₁ (Nat.le_refl 3))
  have h₃ : ((2*n-3)*n).natAbs ≤ (2*1664510+3)*1664510 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h₂ h
  have h₄ : ((2*n-3)*n+1).natAbs ≤ (2*1664510+3)*1664510+1 :=
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h₃ (Nat.le_refl 1))
  have h₅ : (((2*n-3)*n+1)*n).natAbs ≤ numeratorBound 1664510 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h₄ h
  have h₆ : (squareHorner n).natAbs ≤ numeratorBound 1664510 / 6 := by
    rw [squareHorner, Int.natAbs_tdiv]
    change (((2*n-3)*n+1)*n).natAbs / 6 ≤ _
    clear h h₁ h₂ h₃ h₄
    omega
  have h₇ : (4 * squareHorner n).natAbs ≤ 4 * (numeratorBound 1664510 / 6) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.le_refl 4) h₆
  exact ⟨⟨fits_of_bound h (by decide), fits_of_bound h₁ (by decide),
    fits_of_bound h₂ (by decide), fits_of_bound h₃ (by decide),
    fits_of_bound h₄ (by decide), fits_of_bound h₅ guard_cutoffs.1,
    fits_of_bound h₆ (by decide)⟩, fits_of_bound h₇ (by decide)⟩

/-- The input guard is one-sided because max is applied before arithmetic.
    No negation of the most negative signed integer is needed. -/
theorem guarded_squares (stop : Int) (guard : stop ≤ 1664510) :
    SquareFitsI64 (max 0 stop) ∧ FitsI64 (loop square (count 0 stop 1)) := by
  have h := (horner_fits (n := max 0 stop) (by omega)).1
  rw [emitted_squares]
  exact ⟨h, h.quotient⟩

/-- The larger cap also guards the increment for ceiling division. The
    quotient is the input field of SquareFitsI64. -/
theorem guarded_even_squares (stop : Int) (guard : stop ≤ 3329020) :
    FitsI64 (max 0 stop) ∧ FitsI64 (max 0 stop + 1) ∧
    SquareFitsI64 ((max 0 stop + 1).tdiv 2) ∧
    FitsI64 (4 * squareHorner ((max 0 stop + 1).tdiv 2)) ∧
    FitsI64 (evenLoop square (count 0 stop 1)) := by
  have h : ((max 0 stop + 1).tdiv 2).natAbs ≤ 1664510 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega
  obtain ⟨safe, scaled⟩ := horner_fits h
  rw [emitted_even_squares]
  exact ⟨by unfold FitsI64; omega, by unfold FitsI64; omega, safe, scaled, scaled⟩

end Raptor.RangeSums
