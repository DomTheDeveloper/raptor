import Predict
/- Two inputs, without ranges.

   `ranked_halts` and `two_ranks` are the rule that `raptor halt` uses for halting
   regions of two inputs: a rank that keeps falling, or two in order. Together with
   `closed_never` they give exact answers. Two complete ones follow, for all pairs of
   integers: `gcd_exact` and `nested_exact`. No outside library is used. -/

namespace Raptor

/-- **Halts.** From each member of the set the loop returns, or leads to a member of
    lower rank. Ranks may be anything that cannot fall forever. -/
theorem ranked_halts {c b} {I α : Type} {lower : α → α → Prop} (wf : WellFounded lower) (S : I → Store) (rank : I → α)
    (h : ∀ i, Halts free (.while c b) (S i) ∨ ∃ j, lower (rank j) (rank i) ∧ Leads c b (S i) (S j)) :
    ∀ i, Halts free (.while c b) (S i) := by
  have : ∀ a i, rank i = a → Halts free (.while c b) (S i) := by
    intro a
    induction a using wf.induction with
    | _ a ih =>
      intro i e
      rcases h i with g | ⟨j, l, g⟩
      · exact g
      · exact g.back (ih _ (e ▸ l) j rfl)
  exact fun i => this _ i rfl

/-- Two quantities with floors, in order. Each time the first falls, or it stays the
    same and the second falls. When the first falls, the second may jump anywhere. -/
theorem two_ranks {c b} {I : Type} (S : I → Store) (first second : I → Int) (lo₁ lo₂ : Int)
    (floor : ∀ i, lo₁ ≤ first i ∧ lo₂ ≤ second i)
    (h : ∀ i, Halts free (.while c b) (S i) ∨ ∃ j,
      (first j < first i ∨ first j = first i ∧ second j < second i) ∧ Leads c b (S i) (S j)) :
    ∀ i, Halts free (.while c b) (S i) := by
  refine ranked_halts (Prod.lex (α := Nat) (β := Nat) ⟨_, Nat.lt_wfRel.wf⟩ ⟨_, Nat.lt_wfRel.wf⟩).wf S
    (fun i => ((first i - lo₁).toNat, (second i - lo₂).toNat)) fun i => (h i).imp id ?_
  rintro ⟨j, l, g⟩
  refine ⟨j, ?_, g⟩
  have := floor i; have := floor j
  rcases l with l | ⟨e, l⟩
  · exact .left _ _ (show (first j - lo₁).toNat < (first i - lo₁).toNat by omega)
  · show Prod.Lex _ _ ((first j - lo₁).toNat, _) _
    rw [e]
    exact .right _ (show (second j - lo₂).toNat < (second i - lo₂).toNat by omega)

/-! ## The greatest common divisor by subtraction

      while a != b:
          if a > b: a = a - b
          else:     b = b - a                                                      -/

def a : Expr := .var 0
def b : Expr := .var 1
def apart : Test := .not (.eq a b)
def subtract : Stmt := .ite (.lt b a) (.set 0 (.bin .sub a b)) (.set 1 (.bin .sub b a))
def gcd : Stmt := .while apart subtract

/-- The store with these two values and zeros. -/
def pair (p : Int × Int) : Store := fun x => if x = 0 then p.1 else if x = 1 then p.2 else 0

theorem start_pair (m n : Int) : start [m, n] = pair (m, n) := by
  funext x
  match x with
  | 0 => rfl
  | 1 => rfl
  | x + 2 => simp [start, pair]

theorem apart_eval (p : Int × Int) : apart.eval (pair p) = some (!decide (p.1 = p.2)) := rfl

/-- One trip on the two numbers. -/
def down (p : Int × Int) : Int × Int := if p.2 < p.1 then (p.1 - p.2, p.2) else (p.1, p.2 - p.1)

theorem subtract_run (p : Int × Int) : Run free subtract (pair p) (.next (pair (down p))) := by
  unfold down
  by_cases h : p.2 < p.1
  · rw [if_pos h]
    refine .iteTrue (by show some (decide (p.2 < p.1)) = _; rw [decide_eq_true h]) ?_
    have : pair (p.1 - p.2, p.2) = (pair p).put 0 (p.1 - p.2) := by
      funext x
      simp only [pair, Store.put]
      split <;> rfl
    rw [this]
    exact set_next rfl
  · rw [if_neg h]
    refine .iteFalse (by show some (decide (p.2 < p.1)) = _; rw [decide_eq_false h]) ?_
    have : pair (p.1, p.2 - p.1) = (pair p).put 1 (p.2 - p.1) := by
      funext x
      simp only [pair, Store.put]
      by_cases e : x = 1
      · subst e; rfl
      · simp only [if_neg e]
    rw [this]
    exact set_next rfl

theorem gcd_step (p : Int × Int) (h : p.1 ≠ p.2) :
    Leads apart subtract (pair p) (pair (down p)) :=
  .one (by rw [apart_eval, decide_eq_false h]; rfl) (subtract_run p)

/-- **gcd, for all integers.** It halts exactly when the inputs are equal or both positive. -/
theorem gcd_exact (m n : Int) : Halts free gcd (start [m, n]) ↔ m = n ∨ 1 ≤ m ∧ 1 ≤ n := by
  rw [start_pair]
  constructor
  · intro h
    by_cases g : m = n ∨ 1 ≤ m ∧ 1 ≤ n
    · exact g
    · -- The other pairs lead only to each other.
      refine absurd h (closed_never (I := {p : Int × Int // p.1 ≠ p.2 ∧ ¬ (1 ≤ p.1 ∧ 1 ≤ p.2)}) (fun i => pair i.1) ?_
        ⟨(m, n), by simp only; omega⟩)
      rintro ⟨p, h₁, h₂⟩
      refine ⟨⟨down p, ?_⟩, gcd_step p h₁⟩
      simp only [down]
      split <;> constructor <;> simp only <;> omega
  · -- The sum of two positive numbers falls.
    intro h
    refine two_ranks (I := {p : Int × Int // p.1 = p.2 ∨ 1 ≤ p.1 ∧ 1 ≤ p.2}) (fun i => pair i.1)
      (fun i => if i.1.1 = i.1.2 then 0 else i.1.1 + i.1.2) (fun _ => 0) 0 0 ?_ ?_ ⟨(m, n), h⟩
    · rintro ⟨p, h⟩
      refine ⟨?_, Int.le_refl _⟩
      simp only
      split <;> omega
    · rintro ⟨p, h⟩
      by_cases e : p.1 = p.2
      · exact .inl ⟨_, .whileExit (by rw [apart_eval, decide_eq_true e]; rfl)⟩
      · refine .inr ⟨⟨down p, ?_⟩, .inl ?_, gcd_step p e⟩
        · simp only [down]
          split <;> simp only <;> omega
        · simp only [if_neg e, down]
          by_cases l : p.2 < p.1
          · simp only [if_pos l]; split <;> omega
          · simp only [if_neg l]; split <;> omega

/-! ## A loop inside a loop, with an endless inside for some inputs

      while a > 0:
          y = b
          while y != 0: y = y - 1
          a = a - 1                                                                -/

def y : Expr := .var 2
def inner : Stmt := .while (.not (.eq y (.num 0))) (.set 2 (.bin .sub y (.num 1)))
def outer : Stmt := .seq (.set 2 b) (.seq inner (.set 0 (.bin .sub a (.num 1))))
def nested : Stmt := .while (.lt (.num 0) a) outer

theorem inner_test (s : Store) : (Test.not (.eq y (.num 0))).eval s = some (!decide (s 2 = 0)) := rfl
theorem inner_step (s : Store) (h : s 2 ≠ 0) :
    Leads (.not (.eq y (.num 0))) (.set 2 (.bin .sub y (.num 1))) s (s.put 2 (s 2 - 1)) :=
  .one (by rw [inner_test, decide_eq_false h]; rfl) (set_next rfl)

/-- The inner loop ends exactly when it starts at 0 or above, and it changes only `y`. -/
theorem inner_ends (n : Nat) : ∀ s : Store, s 2 = n → Run free inner s (.next (s.put 2 0)) := by
  induction n with
  | zero =>
    intro s h
    have : s.put 2 0 = s := by funext x; simp only [Store.put]; split <;> simp_all
    rw [this]
    exact .whileExit (by rw [inner_test, h]; rfl)
  | succ n ih =>
    intro s h
    have e : (s.put 2 (s 2 - 1)).put 2 0 = s.put 2 0 := by funext x; simp only [Store.put]; split <;> rfl
    have g := ih (s.put 2 (s 2 - 1)) (by simp only [Store.put, if_true]; omega)
    rw [e] at g
    exact .whileMore (by rw [inner_test, decide_eq_false (by omega)]; rfl) (set_next rfl) g

theorem inner_endless (s : Store) (h : s 2 < 0) : ¬ Halts free inner s :=
  closed_never (I := {s : Store // s 2 < 0}) (·.1)
    (fun ⟨s, h⟩ => ⟨⟨s.put 2 (s 2 - 1), show s 2 - 1 < 0 by omega⟩, inner_step s (by omega)⟩) ⟨s, h⟩

theorem outer_test (s : Store) : (Test.lt (.num 0) a).eval s = some (decide (0 < s 0)) := rfl

/-- **The nested loop, for all integers.** It halts exactly when `a <= 0` or `b >= 0`. -/
theorem nested_exact (m n : Int) : Halts free nested (start [m, n]) ↔ m ≤ 0 ∨ 0 ≤ n := by
  constructor
  · rintro ⟨o, r⟩
    by_cases g : m ≤ 0 ∨ 0 ≤ n
    · exact g
    · -- The first trip enters the inner loop below 0 and never leaves it.
      have never : ∀ o, ¬ Run free outer (start [m, n]) o := by
        intro o r
        have first : Run free (.set 2 b) (start [m, n]) (.next ((start [m, n]).put 2 n)) := set_next rfl
        have no := inner_endless ((start [m, n]).put 2 n) (by simp only [Store.put, if_true]; omega)
        cases r with
        | seq r₁ r₂ =>
          cases first.unique r₁
          cases r₂ with
          | seq r _ => exact no ⟨_, r⟩
          | seqStop r => exact no ⟨_, r⟩
        | seqStop r₁ => cases first.unique r₁
      cases r with
      | whileExit e => rw [outer_test] at e; simp [start] at e; omega
      | whileError e => rw [outer_test] at e; cases e
      | whileStop _ r => exact absurd r (never _)
      | whileMore _ r _ => exact absurd r (never _)
  · intro h
    refine two_ranks (I := {s : Store // s 0 ≤ 0 ∨ 0 ≤ s 1}) (·.1) (fun s => if s.1 0 ≤ 0 then 0 else s.1 0) (fun _ => 0) 0 0
      ?_ ?_ ⟨start [m, n], h⟩
    · rintro ⟨s, h⟩
      refine ⟨?_, Int.le_refl _⟩
      simp only
      split <;> omega
    · rintro ⟨s, h⟩
      by_cases e : s 0 ≤ 0
      · exact .inl ⟨_, .whileExit (by rw [outer_test, decide_eq_false (show ¬ 0 < s 0 by omega)])⟩
      · have hb : 0 ≤ s 1 := by omega
        have r₁ : Run free (.set 2 b) s (.next (s.put 2 (s 1))) := set_next rfl
        have r₂ := inner_ends (s 1).toNat (s.put 2 (s 1)) (by simp only [Store.put, if_true]; omega)
        have r₃ : Run free (.set 0 (.bin .sub a (.num 1))) ((s.put 2 (s 1)).put 2 0)
            (.next (((s.put 2 (s 1)).put 2 0).put 0 (s 0 - 1))) := set_next rfl
        refine .inr ⟨⟨_, .inr (show 0 ≤ (((s.put 2 (s 1)).put 2 0).put 0 (s 0 - 1)) 1 from hb)⟩, .inl ?_,
          .one (by rw [outer_test, decide_eq_true (show 0 < s 0 by omega)]) (.seq r₁ (.seq r₂ r₃))⟩
        have : (((s.put 2 (s 1)).put 2 0).put 0 (s 0 - 1)) 0 = s 0 - 1 := rfl
        simp only [this, if_neg e]
        split <;> omega

end Raptor

#print axioms Raptor.ranked_halts
#print axioms Raptor.two_ranks
#print axioms Raptor.gcd_exact
#print axioms Raptor.nested_exact
