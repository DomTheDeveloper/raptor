/- Arithmetic and termination facts behind `src/relations.js` and the recurrence
   lowering in `src/termination.js`, over the unbounded integers.
   Raptor `/` and `%` truncate toward zero: `Int.tdiv` and `Int.tmod`. -/

/-- One elimination step: a positive combination of two facts is a fact. -/
theorem combine (p q x y : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ x * p + y * q :=
  Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hx) hp) (Int.mul_nonneg (Int.le_of_lt hy) hq)

/-- Integer tightening: divide by a common factor and round the constant down. -/
theorem tighten (c g t : Int) (hg : 0 < g) (h : 0 ≤ c + g * t) : 0 ≤ c / g + t := by
  have h1 : (c + g * t) / g = c / g + t := Int.add_mul_ediv_left c t (by omega)
  have h2 : 0 ≤ (c + g * t) / g := Int.ediv_nonneg h (Int.le_of_lt hg)
  omega

/-- The square of an integer is at least its magnitude. -/
theorem square_bounds (x : Int) : x ≤ x * x ∧ -x ≤ x * x := by
  have pos : ∀ y : Int, 0 ≤ y → y ≤ y * y := by
    intro y hy
    rcases Int.lt_or_eq_of_le hy with h | h
    · have := Int.mul_le_mul_of_nonneg_left (a := 1) (b := y) (c := y) (by omega) hy
      omega
    · subst h; simp
  rcases Int.le_total 0 x with h | h
  · have := pos x h; omega
  · have := pos (-x) (by omega)
    rw [Int.neg_mul_neg] at this
    omega

/-- Facts recorded for `x / y` and `x % y` when `x ≥ 0` and `y ≥ 1`. -/
theorem quotient_facts (x y : Int) (hx : 0 ≤ x) (hy : 1 ≤ y) :
    0 ≤ x.tdiv y ∧ x.tdiv y ≤ x ∧ (2 ≤ y → 2 * x.tdiv y ≤ x) ∧
    x.tmod y = x - x.tdiv y * y ∧ 0 ≤ x.tmod y ∧ x.tmod y ≤ y - 1 := by
  have hq : 0 ≤ x.tdiv y := Int.tdiv_nonneg hx (by omega)
  have hr : 0 ≤ x.tmod y := Int.tmod_nonneg y hx
  have hlt : x.tmod y < y := Int.tmod_lt_of_pos x (by omega)
  have heq : y * x.tdiv y + x.tmod y = x := Int.mul_tdiv_add_tmod x y
  have hcomm : x.tdiv y * y = y * x.tdiv y := Int.mul_comm _ _
  have one : 1 * x.tdiv y ≤ y * x.tdiv y := Int.mul_le_mul_of_nonneg_right hy hq
  refine ⟨hq, by omega, ?_, by omega, hr, by omega⟩
  intro h2
  have two : 2 * x.tdiv y ≤ y * x.tdiv y := Int.mul_le_mul_of_nonneg_right h2 hq
  omega

/-- Negating the dividend negates both results, so the facts carry over to `x ≤ 0`. -/
theorem quotient_negated (x y : Int) :
    (-x).tdiv y = -(x.tdiv y) ∧ (-x).tmod y = -(x.tmod y) :=
  ⟨Int.neg_tdiv .., Int.neg_tmod ..⟩

/-- A negative divisor is replaced by its magnitude. -/
theorem divisor_negated (x y : Int) :
    x.tdiv y = -(x.tdiv (-y)) ∧ x.tmod y = x.tmod (-y) := by
  constructor
  · rw [Int.tdiv_neg, Int.neg_neg]
  · rw [Int.tmod_neg]

/-- With only `y ≠ 0`, results still never exceed a nonnegative dividend. -/
theorem quotient_any_sign (x y : Int) (hx : 0 ≤ x) :
    x.tdiv y ≤ x ∧ -x ≤ x.tdiv y ∧ 0 ≤ x.tmod y ∧ x.tmod y ≤ x := by
  have h1 : (x.tdiv y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  have h2 : (x.tmod y).natAbs ≤ x.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have h3 : 0 ≤ x.tmod y := Int.tmod_nonneg y hx
  omega

/-- One trip lowers the first measure, or keeps it and lowers a later one. -/
def Lowers {S : Type} : List (S → Int) → S → S → Prop
  | [], _, _ => False
  | m :: ms, s, t => m t < m s ∨ (m t ≤ m s ∧ Lowers ms s t)

/-- Measures that stay at least -1 and fall in dictionary order allow no infinite run. -/
theorem no_infinite_descent {S : Type} (ms : List (S → Int)) :
    ∀ run : Nat → S, (∀ m ∈ ms, ∀ n, -1 ≤ m (run n)) →
      ¬ ∀ n, Lowers ms (run n) (run (n + 1)) := by
  induction ms with
  | nil => intro run _ all; exact all 0
  | cons m ms ih =>
    have key : ∀ k : Nat, ∀ run : Nat → S, (m (run 0) + 1).toNat ≤ k →
        (∀ x ∈ m :: ms, ∀ n, -1 ≤ x (run n)) →
        ¬ ∀ n, Lowers (m :: ms) (run n) (run (n + 1)) := by
      intro k
      induction k with
      | zero =>
        intro run hk low all
        have stay : ∀ n, m (run n) = -1 := by
          intro n
          induction n with
          | zero => have := low m (by simp) 0; omega
          | succ n hn =>
            have h1 := low m (by simp) (n + 1)
            rcases all n with h | ⟨h, _⟩ <;> omega
        refine ih run (fun x hx => low x (by simp [hx])) (fun n => ?_)
        rcases all n with h | ⟨_, h⟩
        · have a := stay n; have b := stay (n + 1); omega
        · exact h
      | succ k hk =>
        intro run bound low all
        refine Classical.byCases (p := ∃ n, m (run (n + 1)) < m (run n)) ?_ ?_
        · rintro ⟨n, hn⟩
          have mono : ∀ n, m (run n) ≤ m (run 0) := by
            intro n
            induction n with
            | zero => omega
            | succ n hn => rcases all n with h | ⟨h, _⟩ <;> omega
          refine hk (fun i => run (n + 1 + i)) ?_ (fun x hx i => low x hx _) (fun i => all (n + 1 + i))
          have a := mono n
          have b := low m (by simp) (n + 1)
          simp only [Nat.add_zero]
          omega
        · intro none
          refine ih run (fun x hx => low x (by simp [hx])) (fun n => ?_)
          rcases all n with h | ⟨_, h⟩
          · exact absurd ⟨n, h⟩ none
          · exact h
    intro run low
    exact key _ run (Nat.le_refl _) low

/-- One trip of the lowered recurrence: compute the next answer, shift the rest back. -/
def slide (g : Int → (Nat → Int) → Int) (i : Int) (w : Nat → Int) : Nat → Int
  | 0 => g i w
  | j + 1 => w j

/-- The window after `n` trips from `k`. Slot `j` holds the answer `j + 1` places back. -/
def window (g : Int → (Nat → Int) → Int) (k : Int) (w : Nat → Int) : Nat → Nat → Int
  | 0 => w
  | n + 1 => slide g (k + n) (window g k w n)

/-- If `f i` depends only on the last `c` answers from `k` on, and the window starts with
    the base answers, then its first slot is the recursive answer after every trip. -/
theorem window_correct (f : Int → Int) (g : Int → (Nat → Int) → Int) (c : Nat) (k : Int)
    (w : Nat → Int) (base : ∀ j, j < c → w j = f (k - 1 - j))
    (local_ : ∀ i u v, (∀ j, j < c → u j = v j) → g i u = g i v)
    (step : ∀ i, k ≤ i → f i = g i (fun j => f (i - 1 - j))) :
    ∀ n j, j < c → window g k w n j = f (k + n - 1 - j) := by
  intro n
  induction n with
  | zero => intro j hj; simpa [window] using base j hj
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      show g (k + n) (window g k w n) = _
      rw [local_ (k + n) _ (fun j => f (k + n - 1 - j)) (fun j hj => ih j hj)]
      rw [← step (k + n) (by omega)]
      congr 1; omega
    | succ j =>
      show window g k w n j = _
      rw [ih j (by omega)]
      congr 1; omega

#print axioms combine
#print axioms tighten
#print axioms square_bounds
#print axioms quotient_facts
#print axioms quotient_negated
#print axioms divisor_negated
#print axioms quotient_any_sign
#print axioms no_infinite_descent
#print axioms window_correct
