/- What the halting machine's three answers mean, and why its evidence is enough.
   A program is a step function: from a state it either continues or returns. -/

inductive Step (S A : Type) where
  | go (next : S)
  | done (answer : A)

/-- `s` returns `a` after finitely many steps. -/
inductive Returns {S A : Type} (step : S → Step S A) : S → A → Prop where
  | stop {s a} : step s = .done a → Returns step s a
  | next {s t a} : step s = .go t → Returns step t a → Returns step s a

def Halts {S A : Type} (step : S → Step S A) (s : S) : Prop := ∃ a, Returns step s a

/-- NEVER, by a condition that every trip keeps. If all states in `P` continue
    inside `P`, no state in `P` returns. -/
theorem never_by_closed_set {S A : Type} (step : S → Step S A) (P : S → Prop)
    (keep : ∀ s, P s → ∃ t, step s = .go t ∧ P t) (s : S) (h : P s) : ¬ Halts step s := by
  rintro ⟨a, r⟩
  induction r with
  | stop e => obtain ⟨t, g, _⟩ := keep _ h; rw [e] at g; cases g
  | next e _ ih =>
    obtain ⟨t, g, p⟩ := keep _ h
    rw [e] at g; cases g; exact ih p

/-- `n` steps lead from `s` to `t`. -/
inductive Reaches {S A : Type} (step : S → Step S A) : Nat → S → S → Prop where
  | here (s) : Reaches step 0 s s
  | more {n s t u} : step s = .go t → Reaches step n t u → Reaches step (n + 1) s u

theorem reaches_halts {S A : Type} (step : S → Step S A) {n s t}
    (r : Reaches step n s t) : Halts step s → Halts step t := by
  induction r with
  | here _ => exact id
  | more e _ ih =>
    rintro ⟨a, h⟩
    cases h with
    | stop d => rw [e] at d; cases d
    | next g h => rw [e] at g; cases g; exact ih ⟨a, h⟩

/-- NEVER, by repetition. `same` compares only what can steer the program, so a
    counter may differ. If two such states step alike and one comes back, no return exists. -/
theorem never_by_repeat {S A : Type} (step : S → Step S A) (same : S → S → Prop)
    (alike : ∀ s t, same s t →
      (∃ s' t', step s = .go s' ∧ step t = .go t' ∧ same s' t') ∨
      (∃ a b, step s = .done a ∧ step t = .done b))
    {n s t} (r : Reaches step (n + 1) s t) (back : same s t) : ¬ Halts step s := by
  -- A return after k steps from s would mean a return after k steps from t too,
  -- but t is n + 1 steps later on the same path.
  have count : ∀ k u a, (∃ v, Reaches step k u v ∧ step v = .done a) → ∀ w, same u w →
      ∃ v b, Reaches step k w v ∧ step v = .done b := by
    intro k
    induction k with
    | zero =>
      rintro u a ⟨v, h, d⟩ w sw
      cases h
      rcases alike _ _ sw with ⟨_, _, g, _⟩ | ⟨_, b, _, e⟩
      · rw [d] at g; cases g
      · exact ⟨w, b, .here w, e⟩
    | succ k ih =>
      rintro u a ⟨v, h, d⟩ w sw
      cases h with
      | more e h =>
        rcases alike _ _ sw with ⟨s', t', g, g', q⟩ | ⟨_, _, g, _⟩
        · rw [e] at g; cases g
          obtain ⟨x, b, y, z⟩ := ih _ a ⟨v, h, d⟩ t' q
          exact ⟨x, b, .more g' y, z⟩
        · rw [e] at g; cases g
  have unique : ∀ m k u v w a b, Reaches step m u v → step v = .done a →
      Reaches step k u w → step w = .done b → m = k := by
    intro m
    induction m with
    | zero =>
      intro k u v w a b h d h' _
      cases h
      cases h' with
      | here _ => rfl
      | more e _ => rw [d] at e; cases e
    | succ m ih =>
      intro k u v w a b h d h' d'
      cases h with
      | more e h =>
        cases h' with
        | here _ => rw [d'] at e; cases e
        | more e' h' =>
          rw [e] at e'; cases e'
          exact congrArg (· + 1) (ih _ _ _ _ _ _ h d h' d')
  have join : ∀ m k u v w, Reaches step m u v → Reaches step k v w → Reaches step (m + k) u w := by
    intro m k u v w h
    induction h with
    | here _ => intro h'; simpa using h'
    | more e _ ih => intro h'; rw [Nat.add_right_comm]; exact .more e (ih h')
  have length : ∀ u a, Returns step u a → ∃ k v, Reaches step k u v ∧ step v = .done a := by
    intro u a h
    induction h with
    | stop e => exact ⟨0, _, .here _, e⟩
    | next e _ ih => obtain ⟨k, v, h, d⟩ := ih; exact ⟨k + 1, v, .more e h, d⟩
  rintro ⟨a, h⟩
  obtain ⟨k, v, h, d⟩ := length s a h
  obtain ⟨w, b, h', d'⟩ := count k s a ⟨v, h, d⟩ t back
  have := unique _ _ _ _ _ _ _ h d (join _ _ _ _ _ r h') d'
  omega

/-- HALTS, by a measure. One bounded quantity that falls on every trip is enough.
    `no_infinite_descent` in Relations.lean covers several measures in order. -/
theorem halts_by_measure {S A : Type} (step : S → Step S A) (P : S → Prop) (m : S → Int)
    (keep : ∀ s t, P s → step s = .go t → P t)
    (low : ∀ s t, P s → step s = .go t → -1 ≤ m t ∧ m t < m s) (s : S) (h : P s) : Halts step s := by
  have : ∀ k : Nat, ∀ s, P s → (m s + 1).toNat ≤ k → Halts step s := by
    intro k
    induction k with
    | zero =>
      intro s p b
      cases e : step s with
      | done a => exact ⟨a, .stop e⟩
      | go t => have := low s t p e; omega
    | succ k ih =>
      intro s p b
      cases e : step s with
      | done a => exact ⟨a, .stop e⟩
      | go t =>
        have := low s t p e
        obtain ⟨a, r⟩ := ih t (keep s t p e) (by omega)
        exact ⟨a, .next e r⟩
  exact this _ s h (Nat.le_refl _)

/-- DEPENDS ON THE INPUT needs one input of each kind. Then neither "always" is true. -/
theorem depends {S A : Type} (step : S → Step S A) (s t : S)
    (h : Halts step s) (n : ¬ Halts step t) :
    ¬ (∀ x, Halts step x) ∧ ¬ (∀ x, ¬ Halts step x) :=
  ⟨fun all => n (all t), fun none => none s h⟩

/-- Recursion with several calls: a call finishes when all the calls it makes do. -/
inductive Done {S : Type} (calls : S → List S) : S → Prop where
  | all {s} : (∀ c ∈ calls s, Done calls c) → Done calls s

/-- It is enough to follow one call at a time. No infinite chain means every call finishes. -/
theorem calls_halt {S : Type} (calls : S → List S)
    (none : ¬ ∃ run : Nat → S, ∀ n, run (n + 1) ∈ calls (run n)) (s : S) : Done calls s := by
  refine Classical.byContradiction fun bad => none ?_
  have next : ∀ x : {x // ¬ Done calls x}, ∃ y : {y // ¬ Done calls y}, y.1 ∈ calls x.1 := by
    rintro ⟨x, hx⟩
    refine Classical.byContradiction fun no => hx (.all fun c hc => ?_)
    exact Classical.byContradiction fun nc => no ⟨⟨c, nc⟩, hc⟩
  let f : {x // ¬ Done calls x} → {x // ¬ Done calls x} := fun x => Classical.choose (next x)
  let run : Nat → {x // ¬ Done calls x} := fun n => Nat.rec ⟨s, bad⟩ (fun _ x => f x) n
  exact ⟨fun n => (run n).1, fun n => Classical.choose_spec (next (run n))⟩

/-- If every call in `P` makes another call in `P`, none of them finishes. -/
theorem calls_never {S : Type} (calls : S → List S) (P : S → Prop)
    (keep : ∀ s, P s → ∃ c ∈ calls s, P c) (s : S) (h : P s) : ¬ Done calls s := by
  intro d
  induction d with
  | all _ ih => obtain ⟨c, m, p⟩ := keep _ h; exact ih c m p

/-- Why UNKNOWN can never be removed. Suppose `H p x` always said correctly whether
    program `p` halts on input `x`. A program `d` that halts on `p` exactly when `H`
    says `p` does not halt on itself would be easy to write, and cannot exist. -/
theorem no_perfect_machine {P : Type} (halts : P → P → Prop) (H : P → P → Bool)
    (right : ∀ p x, H p x = true ↔ halts p x) (d : P)
    (diagonal : ∀ p, halts d p ↔ H p p = false) : False := by
  have a := right d d
  have b := diagonal d
  cases h : H d d <;> simp_all

#print axioms never_by_closed_set
#print axioms never_by_repeat
#print axioms halts_by_measure
#print axioms depends
#print axioms calls_halt
#print axioms calls_never
#print axioms no_perfect_machine
