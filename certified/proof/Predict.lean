import Decide
/- No ranges are declared here. The machine finds them.

   `hunt` guesses that all numbers stay between -k and k, and checks the guess by
   running. It answers for some k exactly when the run has a range at all.
   What is left are runs whose numbers grow without limit. `stuck` settles the
   ones that grow in a straight line, and `straight_loops` names a kind of loop that is
   always settled. Turing.lean proves that no predictor works for every program.
   No outside library is used. -/

namespace Raptor

/-! ## Guess a range and check it -/

/-- The guess that every number stays between -k and k. -/
def within (k : Nat) : Ranges := fun _ => some (-(k : Int), (k : Int))

theorem ranged_within (k p) : Ranged (within k) p := fun _ _ => ⟨_, rfl⟩

/-- Somewhere in the run of `p` from `s`, a variable is given the value `v`. -/
inductive Assigns : Stmt → Store → Int → Prop
  | set {s x e v} : e.eval s = some v → Assigns (.set x e) s v
  | seqLeft {a b s v} : Assigns a s v → Assigns (.seq a b) s v
  | seqRight {a b s t v} : Run free a s (.next t) → Assigns b t v → Assigns (.seq a b) s v
  | iteTrue {c a b s v} : c.eval s = some true → Assigns a s v → Assigns (.ite c a b) s v
  | iteFalse {c a b s v} : c.eval s = some false → Assigns b s v → Assigns (.ite c a b) s v
  | whileNow {c b s v} : c.eval s = some true → Assigns b s v → Assigns (.while c b) s v
  | whileLater {c b s t v} : c.eval s = some true → Run free b s (.next t) →
      Assigns (.while c b) t v → Assigns (.while c b) s v

/-- The run has a range: some number bounds every value it ever assigns. -/
def Bounded (p : Stmt) (s : Store) : Prop := ∃ k : Nat, ∀ v, Assigns p s v → -(k : Int) ≤ v ∧ v ≤ k

/-- With ranges, the run is the same or it stops early at the edge. -/
theorem same_or_edge {R p s o} (h : Run free p s o) : Run R p s o ∨ Run R p s (.stop none) := by
  induction h with
  | skip => exact .inl .skip
  | @set s x e =>
    cases g : e.eval s with
    | none =>
      left
      have : assign free s x e = assign R s x e := by simp [assign, g]
      exact this ▸ .set
    | some v =>
      by_cases f : Fits R x v
      · left
        have : assign free s x e = assign R s x e := by simp [assign, g, f, fits_free]
        exact this ▸ .set
      · right
        have : assign R s x e = .stop none := by simp [assign, g, f]
        exact this ▸ .set
  | ret => exact .inl .ret
  | seq _ _ iha ihb =>
    rcases iha with a | a
    · exact ihb.imp (.seq a) (.seq a)
    · exact .inr (.seqStop a)
  | seqStop _ ih => exact ih.imp .seqStop .seqStop
  | iteTrue e _ ih => exact ih.imp (.iteTrue e) (.iteTrue e)
  | iteFalse e _ ih => exact ih.imp (.iteFalse e) (.iteFalse e)
  | iteError e => exact .inl (.iteError e)
  | whileExit e => exact .inl (.whileExit e)
  | whileError e => exact .inl (.whileError e)
  | whileStop e _ ih => exact ih.imp (.whileStop e) (.whileStop e)
  | whileMore e _ _ iha ihb =>
    rcases iha with a | a
    · exact ihb.imp (.whileMore e a) (.whileMore e a)
    · exact .inr (.whileStop e a)

/-- A run inside the ranges is a real run, unless a value that does not fit was assigned. -/
theorem real_or_left {R p s o} (h : Run R p s o) :
    Run free p s o ∨ (o = .stop none ∧ ∃ x v, Assigns p s v ∧ ¬ Fits R x v) := by
  induction h with
  | skip => exact .inl .skip
  | @set s x e =>
    cases g : e.eval s with
    | none =>
      left
      have : assign R s x e = assign free s x e := by simp [assign, g]
      exact this ▸ .set
    | some v =>
      by_cases f : Fits R x v
      · left
        have : assign R s x e = assign free s x e := by simp [assign, g, f, fits_free]
        exact this ▸ .set
      · exact .inr ⟨by simp [assign, g, f], x, v, .set g, f⟩
  | ret => exact .inl .ret
  | seq _ _ iha ihb =>
    rcases iha with a | ⟨a, _⟩
    · exact ihb.imp (.seq a) fun ⟨e, x, v, h, f⟩ => ⟨e, x, v, .seqRight a h, f⟩
    · cases a
  | seqStop _ ih => exact ih.imp .seqStop fun ⟨e, x, v, h, f⟩ => ⟨e, x, v, .seqLeft h, f⟩
  | iteTrue e _ ih => exact ih.imp (.iteTrue e) fun ⟨g, x, v, h, f⟩ => ⟨g, x, v, .iteTrue e h, f⟩
  | iteFalse e _ ih => exact ih.imp (.iteFalse e) fun ⟨g, x, v, h, f⟩ => ⟨g, x, v, .iteFalse e h, f⟩
  | iteError e => exact .inl (.iteError e)
  | whileExit e => exact .inl (.whileExit e)
  | whileError e => exact .inl (.whileError e)
  | whileStop e _ ih => exact ih.imp (.whileStop e) fun ⟨g, x, v, h, f⟩ => ⟨g, x, v, .whileNow e h, f⟩
  | whileMore e _ _ iha ihb =>
    rcases iha with a | ⟨a, _⟩
    · exact ihb.imp (.whileMore e a) fun ⟨g, x, v, h, f⟩ => ⟨g, x, v, .whileLater e a h, f⟩
    · cases a

/-- Assigning a value that fits no variable stops the run. -/
theorem edge_stops {R p s v} (h : Assigns p s v) (f : ∀ x, ¬ Fits R x v) : Run R p s (.stop none) := by
  induction h with
  | @set s x e v g =>
    have : assign R s x e = .stop none := by simp [assign, g, f x]
    exact this ▸ .set
  | seqLeft _ ih => exact .seqStop (ih f)
  | seqRight a _ ih => exact (same_or_edge (R := R) a).elim (fun a => .seq a (ih f)) .seqStop
  | iteTrue e _ ih => exact .iteTrue e (ih f)
  | iteFalse e _ ih => exact .iteFalse e (ih f)
  | whileNow e _ ih => exact .whileStop e (ih f)
  | whileLater e a _ ih => exact (same_or_edge (R := R) a).elim (fun a => .whileMore e a (ih f)) (.whileStop e)

theorem Bounded.both {p q a b} (h : Bounded p s) (g : Bounded q t)
    (w : ∀ v, Assigns a b v → Assigns p s v ∨ Assigns q t v) : Bounded a b := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, g⟩ := g
  refine ⟨k + m, fun v hv => ?_⟩
  rcases w v hv with r | r
  · have := h v r; omega
  · have := g v r; omega

/-- A run that halts has a range. -/
theorem halts_bounded {p s o} (h : Run free p s o) : Bounded p s := by
  induction h with
  | skip => exact ⟨0, fun v h => by cases h⟩
  | ret => exact ⟨0, fun v h => by cases h⟩
  | @set s x e =>
    cases g : e.eval s with
    | none => exact ⟨0, fun v h => by cases h with | set h => rw [g] at h; cases h⟩
    | some v => exact ⟨v.natAbs, fun w h => by cases h with | set h => rw [g] at h; cases h; omega⟩
  | seq a _ iha ihb =>
    refine iha.both ihb fun v h => ?_
    cases h with
    | seqLeft h => exact .inl h
    | seqRight r h => cases a.unique r; exact .inr h
  | seqStop a ih =>
    refine ih.both ih fun v h => ?_
    cases h with
    | seqLeft h => exact .inl h
    | seqRight r h => cases a.unique r
  | iteTrue e _ ih =>
    refine ih.both ih fun v h => ?_
    cases h with
    | iteTrue _ h => exact .inl h
    | iteFalse g _ => rw [e] at g; cases g
  | iteFalse e _ ih =>
    refine ih.both ih fun v h => ?_
    cases h with
    | iteFalse _ h => exact .inl h
    | iteTrue g _ => rw [e] at g; cases g
  | iteError e => exact ⟨0, fun v h => by cases h with | iteTrue g _ => rw [e] at g; cases g | iteFalse g _ => rw [e] at g; cases g⟩
  | whileExit e => exact ⟨0, fun v h => by cases h with | whileNow g _ => rw [e] at g; cases g | whileLater g _ _ => rw [e] at g; cases g⟩
  | whileError e => exact ⟨0, fun v h => by cases h with | whileNow g _ => rw [e] at g; cases g | whileLater g _ _ => rw [e] at g; cases g⟩
  | whileStop e a ih =>
    refine ih.both ih fun v h => ?_
    cases h with
    | whileNow _ h => exact .inl h
    | whileLater _ r _ => cases a.unique r
  | whileMore e a _ iha ihb =>
    refine iha.both ihb fun v h => ?_
    cases h with
    | whileNow _ h => exact .inl h
    | whileLater _ r h => cases a.unique r; exact .inr h

/-! ## Growing in a straight line

   A run that comes back to the same store never halts. The same is true when it
   comes back shifted by a fixed step, if the shift changes no decision. -/

/-- The store after `n` steps of `d`. -/
def along (s d : Store) (n : Nat) : Store := fun x => s x + n * d x

/-- The value `p.1 + n * p.2` at every step `n`, for expressions that are straight lines. -/
def Op.line : Op → Int × Int → Int × Int → Option (Int × Int)
  | .add, p, q => some (p.1 + q.1, p.2 + q.2)
  | .sub, p, q => some (p.1 - q.1, p.2 - q.2)
  | .mul, p, q => if p.2 = 0 then some (p.1 * q.1, p.1 * q.2) else if q.2 = 0 then some (p.1 * q.1, p.2 * q.1) else none
  | .div, p, q => if p.2 = 0 ∧ q.2 = 0 ∧ q.1 ≠ 0 then some (p.1.tdiv q.1, 0) else none
  | .mod, p, q => if q.2 = 0 ∧ q.1 ≠ 0 ∧ q.1 ∣ p.2 ∧ (0 ≤ p.1 ∧ 0 ≤ p.2 ∨ p.1 ≤ 0 ∧ p.2 ≤ 0) then some (p.1.tmod q.1, 0) else none

def Expr.line (s d : Store) : Expr → Option (Int × Int)
  | .num v => some (v, 0)
  | .var x => some (s x, d x)
  | .bin op a b => do op.line (← a.line s d) (← b.line s d)

theorem tmod_line {a b m : Int} (n : Nat) (h : m ∣ b) (g : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0) :
    (a + n * b).tmod m = a.tmod m := by
  have up : ∀ a b : Int, m ∣ b → 0 ≤ a → 0 ≤ b → (a + n * b).tmod m = a.tmod m := by
    intro a b ⟨c, h⟩ ha hb
    have : 0 ≤ (n : Int) * b := Int.mul_nonneg (by omega) hb
    rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg ha, h,
      show (n : Int) * (m * c) = m * (n * c) by rw [Int.mul_left_comm], Int.add_mul_emod_self_left]
  rcases g with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact up a b h ha hb
  · have := up (-a) (-b) (Int.dvd_neg.2 h) (by omega) (by omega)
    rw [show -a + (n : Int) * -b = -(a + n * b) by rw [Int.mul_neg]; omega, Int.neg_tmod, Int.neg_tmod] at this
    omega

theorem Op.line_eval {op : Op} {p q r : Int × Int} (h : op.line p q = some r) (n : Nat) :
    op.eval (p.1 + n * p.2) (q.1 + n * q.2) = some (r.1 + n * r.2) := by
  cases op <;> simp only [Op.line] at h
  · cases h; simp only [Op.eval, Int.mul_add]; congr 1; omega
  · cases h; simp only [Op.eval, Int.mul_sub]; congr 1; omega
  · split at h
    · next z => cases h; simp only [Op.eval, z, Int.mul_zero, Int.add_zero, Int.mul_add]; congr 2; rw [Int.mul_left_comm]
    · split at h
      · next z => cases h; simp only [Op.eval, z, Int.mul_zero, Int.add_zero, Int.add_mul]; congr 2; rw [Int.mul_assoc]
      · cases h
  · split at h
    · next z => cases h; simp [Op.eval, z.1, z.2.1, z.2.2]
    · cases h
  · split at h
    · next z => cases h; simp [Op.eval, z.1, z.2.1, tmod_line n z.2.2.1 z.2.2.2]
    · cases h

theorem Expr.line_eval {s d e r} (h : Expr.line s d e = some r) (n : Nat) :
    e.eval (along s d n) = some (r.1 + n * r.2) := by
  induction e generalizing r with
  | num v => cases h; simp [Expr.eval]
  | var x => cases h; rfl
  | bin op a b iha ihb =>
    simp only [Expr.line, bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    simp only [Expr.eval, bind, Option.bind, iha hp, ihb hq, Op.line_eval h n]

/-- The answer of a test, if it is the same at every step from here on. -/
def Test.sure (s d : Store) : Test → Option Bool
  | .lt a b => do
      let p ← a.line s d; let q ← b.line s d
      if p.1 < q.1 ∧ p.2 ≤ q.2 then some true else if q.1 ≤ p.1 ∧ q.2 ≤ p.2 then some false else none
  | .le a b => do
      let p ← a.line s d; let q ← b.line s d
      if p.1 ≤ q.1 ∧ p.2 ≤ q.2 then some true else if q.1 < p.1 ∧ q.2 ≤ p.2 then some false else none
  | .eq a b => do
      let p ← a.line s d; let q ← b.line s d
      if p = q then some true else if p.1 < q.1 ∧ p.2 ≤ q.2 ∨ q.1 < p.1 ∧ q.2 ≤ p.2 then some false else none
  | .not a => do return !(← a.sure s d)
  | .and a b => do if ← a.sure s d then b.sure s d else return false
  | .or a b => do if ← a.sure s d then return true else b.sure s d

theorem steps_le (n : Nat) {a b : Int} (h : a ≤ b) : (n : Int) * a ≤ n * b := Int.mul_le_mul_of_nonneg_left h (by omega)

theorem Test.sure_eval {s d t r} (h : Test.sure s d t = some r) (n : Nat) : t.eval (along s d n) = some r := by
  induction t generalizing r with
  | lt a b | le a b | eq a b =>
    simp only [Test.sure, bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    simp only [Test.eval, bind, Option.bind, Expr.line_eval hp n, Expr.line_eval hq n, pure]
    split at h
    · next g =>
      cases h
      first
      | (subst g; simp; done)
      | (have := steps_le n g.2; simp only [Option.some.injEq, decide_eq_true_eq]; omega)
    · split at h
      · next g =>
        cases h
        simp only [Option.some.injEq, decide_eq_false_iff_not]
        first
        | (have := steps_le n g.2; omega)
        | (rcases g with g | g <;> (have := steps_le n g.2; omega))
      · cases h
  | not a ih =>
    simp only [Test.sure, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    simp only [Test.eval, bind, Option.bind, ih hv, ← h]
  | and a b iha ihb | or a b iha ihb =>
    simp only [Test.sure, bind, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    simp only [Test.eval, bind, Option.bind, iha hv]
    cases v <;> simp only [if_true, if_false, Bool.false_eq_true] at h ⊢ <;> first | exact ihb h | exact h

/-- Run a statement at every step at once. It succeeds if every decision is the same at each step. -/
def glideLoop (body : Store → Store → Option (Store × Store)) (c : Test) : Nat → Store → Store → Option (Store × Store)
  | 0, _, _ => none
  | k + 1, s, d => match c.sure s d with
    | some true => match body s d with
      | some (t, e) => glideLoop body c k t e
      | none => none
    | some false => some (s, d)
    | none => none

def glide (k : Nat) : Stmt → Store → Store → Option (Store × Store)
  | .skip, s, d => some (s, d)
  | .set x e, s, d => match e.line s d with
    | some p => some (s.put x p.1, d.put x p.2)
    | none => none
  | .seq a b, s, d => match glide k a s d with
    | some (t, e) => glide k b t e
    | none => none
  | .ite c a b, s, d => match c.sure s d with
    | some true => glide k a s d
    | some false => glide k b s d
    | none => none
  | .while c b, s, d => glideLoop (glide k b) c k s d
  | .ret _, _, _ => none

theorem set_next {s x e v} (h : Expr.eval s e = some v) : Run free (.set x e) s (.next (s.put x v)) := by
  have : assign free s x e = .next (s.put x v) := by simp [assign, h, fits_free]
  exact this ▸ .set

theorem put_along (s d : Store) (x : Var) (p : Int × Int) (n : Nat) :
    (along s d n).put x (p.1 + n * p.2) = along (s.put x p.1) (d.put x p.2) n := by
  funext y; simp only [along, Store.put]; split <;> rfl

theorem glide_run {k p s d t e} (h : glide k p s d = some (t, e)) (n : Nat) :
    Run free p (along s d n) (.next (along t e n)) := by
  induction p generalizing s d t e with
  | skip => cases h; exact .skip
  | set x a =>
    simp only [glide] at h
    split at h
    · next p hp =>
      cases h
      exact put_along s d x p n ▸ set_next (Expr.line_eval hp n)
    · cases h
  | seq a b iha ihb =>
    simp only [glide] at h
    split at h
    · next g => exact .seq (iha g) (ihb h)
    · cases h
  | ite c a b iha ihb =>
    simp only [glide] at h
    split at h
    · next g => exact .iteTrue (Test.sure_eval g n) (iha h)
    · next g => exact .iteFalse (Test.sure_eval g n) (ihb h)
    · cases h
  | ret => cases h
  | «while» c b ih =>
    simp only [glide] at h
    suffices all : ∀ m s d, glideLoop (glide k b) c m s d = some (t, e) →
        Run free (.while c b) (along s d n) (.next (along t e n)) from all k s d h
    clear h
    intro m
    induction m with
    | zero => intro s d h; cases h
    | succ m im =>
      intro s d h
      simp only [glideLoop] at h
      split at h
      · next g =>
        split at h
        · next g' => exact .whileMore (Test.sure_eval g n) (ih g') (im _ _ h)
        · cases h
      · next g => cases h; exact .whileExit (Test.sure_eval g n)
      · cases h

/-- A variable that the statement does not write stays as it was. -/
theorem glide_keeps {k p s d t e} (h : glide k p s d = some (t, e)) {x} (m : x ∉ p.writes) : t x = s x ∧ e x = d x := by
  induction p generalizing s d t e with
  | skip => cases h; exact ⟨rfl, rfl⟩
  | set y a =>
    simp only [glide] at h
    split at h
    · cases h
      have : x ≠ y := fun e => m (by simp [Stmt.writes, e])
      simp [Store.put, this]
    · cases h
  | seq a b iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at m
    simp only [glide] at h
    split at h
    · next g =>
      have p := iha g m.1
      have q := ihb h m.2
      exact ⟨q.1.trans p.1, q.2.trans p.2⟩
    · cases h
  | ite c a b iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at m
    simp only [glide] at h
    split at h
    · exact iha h m.1
    · exact ihb h m.2
    · cases h
  | ret => cases h
  | «while» c b ih =>
    simp only [glide] at h
    suffices all : ∀ j s d, glideLoop (glide k b) c j s d = some (t, e) → t x = s x ∧ e x = d x from all k s d h
    clear h
    intro j
    induction j with
    | zero => intro s d h; cases h
    | succ j im =>
      intro s d h
      simp only [glideLoop] at h
      split at h
      · split at h
        · next g' =>
          have p := ih g' m
          have q := im _ _ h
          exact ⟨q.1.trans p.1, q.2.trans p.2⟩
        · cases h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h

/-- How much one trip changed each variable. -/
def shift (b : Stmt) (s t : Store) : Store := fun x => if x ∈ b.writes then t x - s x else 0

/-- From `s`, every trip of the loop does the same thing, one step further. -/
def grows (k : Nat) (c : Test) (b : Stmt) (s : Store) : Bool :=
  match eval free (fun _ => k) b s with
  | some (.next t) =>
    c.sure s (shift b s t) == some true && match glide k b s (shift b s t) with
      | some (u, e) => b.writes.all fun x => u x == s x + shift b s t x && e x == shift b s t x
      | none => false
  | _ => false

theorem along_zero (s d) : along s d 0 = s := by funext x; simp [along]

theorem grows_never {k c b s} (h : grows k c b s = true) : ¬ Halts free (.while c b) s := by
  unfold grows at h
  split at h
  · next t _ =>
    generalize hd : shift b s t = d at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨sure, h⟩ := h
    split at h
    · next u e g =>
      simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      have hu : ∀ x, u x = s x + d x ∧ e x = d x := by
        intro x
        by_cases m : x ∈ b.writes
        · exact h x m
        · have z : d x = 0 := by rw [← hd]; simp [shift, m]
          have := glide_keeps g m
          rw [z] at this ⊢; exact ⟨by rw [this.1]; omega, this.2⟩
      have next : ∀ n, along u e n = along s d (n + 1) := by
        intro n; funext x
        simp only [along, (hu x).1, (hu x).2, Int.natCast_add, Int.add_mul]; omega
      rintro ⟨o, r⟩
      obtain ⟨m, r⟩ := trips_of_run r
      have : ∀ m n o, ¬ Trips free c b m (along s d n) o := by
        intro m
        induction m with
        | zero =>
          intro n o r
          have a := Test.sure_eval sure n
          have b := next n ▸ glide_run g n
          cases r with
          | exit g => rw [a] at g; cases g
          | error g => rw [a] at g; cases g
          | stop _ r => cases r.unique b
        | succ m ih =>
          intro n o r
          have b := next n ▸ glide_run g n
          cases r with
          | more _ r q => cases r.unique b; exact ih _ _ q
      exact this m 0 o (by rw [along_zero]; exact r)
    · cases h
  · cases h

/-! ## The machine that needs no ranges -/

def stuckLoop (body : Store → Option Outcome) (never grow : Store → Bool) (c : Test) : Nat → Store → Bool
  | 0, _ => false
  | n + 1, s => c.eval s == some true && (never s || grow s || match body s with
      | some (.next t) => stuckLoop body never grow c n t
      | _ => false)

/-- Follow the run for a while. Say `true` if it reaches a loop that grows in a straight line. -/
def stuck (k : Nat) : Stmt → Store → Bool
  | .seq a b, s => stuck k a s || match eval free (fun _ => k) a s with
      | some (.next t) => stuck k b t
      | _ => false
  | .ite c a b, s => match c.eval s with
      | some true => stuck k a s
      | some false => stuck k b s
      | none => false
  | .while c b, s => stuckLoop (eval free (fun _ => k) b) (stuck k b) (grows k c b) c k s
  | _, _ => false

theorem stuck_never {k p s} (h : stuck k p s = true) : ¬ Halts free p s := by
  induction p generalizing s with
  | skip | set | ret => cases h
  | seq a b iha ihb =>
    simp only [stuck, Bool.or_eq_true] at h
    rintro ⟨o, r⟩
    rcases h with h | h
    · cases r with
      | seq r _ => exact iha h ⟨_, r⟩
      | seqStop r => exact iha h ⟨_, r⟩
    · split at h
      · next t g =>
        have g := eval_sound g
        cases r with
        | seq r q => cases r.unique g; exact ihb h ⟨_, q⟩
        | seqStop r => cases r.unique g
      · cases h
  | ite c a b iha ihb =>
    simp only [stuck] at h
    rintro ⟨o, r⟩
    split at h
    · next e => cases r with
      | iteTrue _ r => exact iha h ⟨_, r⟩
      | iteFalse g _ => rw [e] at g; cases g
      | iteError g => rw [e] at g; cases g
    · next e => cases r with
      | iteFalse _ r => exact ihb h ⟨_, r⟩
      | iteTrue g _ => rw [e] at g; cases g
      | iteError g => rw [e] at g; cases g
    · cases h
  | «while» c b ih =>
    simp only [stuck] at h
    have all : ∀ m s, stuckLoop (eval free (fun _ => k) b) (stuck k b) (grows k c b) c m s = true → ¬ Halts free (.while c b) s := by
      intro m
      induction m with
      | zero => intro s h; cases h
      | succ m im =>
        intro s h
        simp only [stuckLoop, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨e, (h | h) | h⟩ := h
        · rintro ⟨o, r⟩
          cases r with
          | whileExit g => rw [e] at g; cases g
          | whileError g => rw [e] at g; cases g
          | whileStop _ r => exact ih h ⟨_, r⟩
          | whileMore _ r _ => exact ih h ⟨_, r⟩
        · exact grows_never h
        · split at h
          · next t g =>
            have g := eval_sound g
            rintro ⟨o, r⟩
            cases r with
            | whileExit g => rw [e] at g; cases g
            | whileError g => rw [e] at g; cases g
            | whileStop _ r => cases r.unique g
            | whileMore _ r q => cases r.unique g; exact im _ h ⟨_, q⟩
          · cases h
    exact all k s h

/-- One attempt, with every guess set to `k`. `none` means: try a larger `k`. -/
def hunt (p : Stmt) (s : Store) (k : Nat) : Option Answer :=
  if (eval free (fun _ => k) p s).isSome then some .finite
  else if stuck k p s || (machine (within k) p s).isNone then some .forever
  else none

/-- **An answer is never wrong**, for any program without ranges. -/
theorem hunt_right {p s k a} (h : hunt p s k = some a) : a = .finite ↔ Halts free p s := by
  unfold hunt at h
  split at h
  · next g => cases h; simpa using (halts_iff_found free p s).2 ⟨k, g⟩
  · split at h
    · next g =>
      cases h
      simp only [reduceCtorEq, false_iff]
      rcases Bool.or_eq_true _ _ ▸ g with g | g
      · exact stuck_never g
      · rintro ⟨o, r⟩
        have : Halts (within k) p s := (same_or_edge r).elim (fun r => ⟨_, r⟩) (fun r => ⟨_, r⟩)
        rw [← machine_halts (ranged_within k p)] at this
        simp_all
    · cases h

/-- **Ranges can be predicted whenever there are any.** If the numbers of a run stay
    within some range, the machine finds one that works and gives the answer. Nobody has
    to tell it the range. A run that halts always has one. -/
theorem hunt_finds {p s} (h : Bounded p s) : ∃ k, (hunt p s k).isSome := by
  by_cases g : Halts free p s
  · obtain ⟨k, g⟩ := (halts_iff_found free p s).1 g
    exact ⟨k, by simp [hunt, g]⟩
  · obtain ⟨k, h⟩ := h
    have : machine (within k) p s = none := by
      cases e : machine (within k) p s with
      | none => rfl
      | some o =>
        rcases real_or_left ((machine_correct (ranged_within k p) s o).1 e) with r | ⟨_, x, v, a, f⟩
        · exact absurd ⟨o, r⟩ g
        · exact absurd (fun r e => by cases e; exact h v a) f
    refine ⟨k, ?_⟩
    unfold hunt
    split <;> simp [this]

/-- So every run is one of three kinds, and only the third can keep the machine waiting:
    it halts, it stays in a range forever, or it passes every range. -/
theorem three_kinds (p s) :
    (∃ k, hunt p s k = some .finite) ∨ (∃ k, hunt p s k = some .forever) ∨
    (¬ Halts free p s ∧ ∀ k : Nat, ∃ v, Assigns p s v ∧ (v < -(k : Int) ∨ k < v)) := by
  by_cases b : Bounded p s
  · obtain ⟨k, h⟩ := hunt_finds b
    obtain ⟨a, h⟩ := Option.isSome_iff_exists.1 h
    cases a
    · exact .inl ⟨k, h⟩
    · exact .inr (.inl ⟨k, h⟩)
  · refine .inr (.inr ⟨fun ⟨o, r⟩ => b (halts_bounded r), fun k => ?_⟩)
    refine Classical.byContradiction fun g => b ⟨k, fun v a => ?_⟩
    refine Classical.byContradiction fun h => g ⟨v, a, ?_⟩
    omega

/-! ## Loops that are always settled, for every integer

       while TEST:
           x = x + STEP
           y = y + STEP
           ...

   There can be any number of variables. A STEP may use numbers and variables that the
   loop does not change. TEST may use sums of all variables, products with something the
   loop does not change, comparisons, `and`, `or` and `not`. No ranges are needed. -/

/-- An expression that the loop does not change. `W` lists the variables it writes. -/
inductive Still (W : List Var) : Expr → Prop
  | num (v) : Still W (.num v)
  | var {x} : x ∉ W → Still W (.var x)
  | add {a b} : Still W a → Still W b → Still W (.bin .add a b)
  | sub {a b} : Still W a → Still W b → Still W (.bin .sub a b)
  | mul {a b} : Still W a → Still W b → Still W (.bin .mul a b)

inductive Straight (W : List Var) : Expr → Prop
  | num (v) : Straight W (.num v)
  | var (x) : Straight W (.var x)
  | add {a b} : Straight W a → Straight W b → Straight W (.bin .add a b)
  | sub {a b} : Straight W a → Straight W b → Straight W (.bin .sub a b)
  | mulLeft {a b} : Still W a → Straight W b → Straight W (.bin .mul a b)
  | mulRight {a b} : Straight W a → Still W b → Straight W (.bin .mul a b)

inductive StraightTest (W : List Var) : Test → Prop
  | lt {a b} : Straight W a → Straight W b → StraightTest W (.lt a b)
  | le {a b} : Straight W a → Straight W b → StraightTest W (.le a b)
  | eq {a b} : Straight W a → Straight W b → StraightTest W (.eq a b)
  | not {a} : StraightTest W a → StraightTest W (.not a)
  | and {a b} : StraightTest W a → StraightTest W b → StraightTest W (.and a b)
  | or {a b} : StraightTest W a → StraightTest W b → StraightTest W (.or a b)

/-- The body: `x = x + e` for each pair `(x, e)`, in order. -/
def steps : List (Var × Expr) → Stmt
  | [] => .skip
  | (x, e) :: l => .seq (.set x (.bin .add (.var x) e)) (steps l)

/-- A store that differs from `s` only in the variables of `W`. -/
def Same (W : List Var) (s u : Store) : Prop := ∀ y, y ∉ W → u y = s y

theorem still_line {W e} (h : Still W e) (s : Store) :
    ∃ v, ∀ u d, Same W s u → Same W (fun _ => 0) d → e.line u d = some (v, 0) := by
  induction h with
  | num v => exact ⟨v, fun _ _ _ _ => rfl⟩
  | @var x m => exact ⟨s x, fun u d hu hd => by simp [Expr.line, hu x m, hd x m]⟩
  | add _ _ iha ihb | sub _ _ iha ihb | mul _ _ iha ihb =>
    obtain ⟨v, a⟩ := iha
    obtain ⟨w, b⟩ := ihb
    exact ⟨_, fun u d hu hd => by simp [Expr.line, a u d hu hd, b u d hu hd, Op.line]; rfl⟩

theorem straight_line {W e} (h : Straight W e) {s d : Store} (hd : Same W (fun _ => 0) d) :
    ∃ p, e.line s d = some p := by
  have refl : Same W s s := fun _ _ => rfl
  induction h with
  | num v => exact ⟨_, rfl⟩
  | var x => exact ⟨_, rfl⟩
  | add _ _ iha ihb | sub _ _ iha ihb =>
    obtain ⟨p, a⟩ := iha
    obtain ⟨q, b⟩ := ihb
    simp [Expr.line, a, b, Op.line]
  | mulLeft a _ ihb =>
    obtain ⟨v, a⟩ := still_line a s
    obtain ⟨q, b⟩ := ihb
    simp [Expr.line, a s d refl hd, b, Op.line]
  | mulRight _ b iha =>
    obtain ⟨p, a⟩ := iha
    obtain ⟨v, b⟩ := still_line b s
    simp only [Expr.line, a, b s d refl hd, Op.line, bind, Option.bind]
    split <;> simp

/-- A line seen from a later step is the same line. -/
theorem Op.line_along {op : Op} {p q r : Int × Int} (h : op.line p q = some r) (n : Nat) :
    op.line (p.1 + n * p.2, p.2) (q.1 + n * q.2, q.2) = some (r.1 + n * r.2, r.2) := by
  have value := Op.line_eval h n
  cases op <;> simp only [Op.line] at h ⊢
  · cases h; simp only [Op.eval, Option.some.injEq] at value; rw [value]
  · cases h; simp only [Op.eval, Option.some.injEq] at value; rw [value]
  · simp only [Op.eval, Option.some.injEq] at value
    split at h
    · next z => cases h; rw [if_pos z, value]; simp [z]
    · next z =>
      split at h
      · next w => cases h; rw [if_neg z, if_pos w, value]; simp [w]
      · cases h
  · split at h
    · next z => cases h; simp [z.1, z.2.1, z.2.2]
    · cases h
  · split at h
    · next z =>
      cases h
      have t := tmod_line n z.2.2.1 z.2.2.2
      have g : 0 ≤ p.1 + n * p.2 ∧ 0 ≤ p.2 ∨ p.1 + n * p.2 ≤ 0 ∧ p.2 ≤ 0 := by
        rcases z.2.2.2 with ⟨a, b⟩ | ⟨a, b⟩
        · have := Int.mul_nonneg (show (0 : Int) ≤ n by omega) b; exact .inl ⟨by omega, b⟩
        · have := steps_le n b; exact .inr ⟨by omega, b⟩
      rw [if_pos ⟨z.1, by simpa [z.1] using z.2.1, by simpa [z.1] using z.2.2.1, g⟩]
      simp [z.1, t]
    · cases h

theorem line_along {s d e p} (h : Expr.line s d e = some p) (n : Nat) :
    e.line (along s d n) d = some (p.1 + n * p.2, p.2) := by
  induction e generalizing p with
  | num v => cases h; simp [Expr.line]
  | var x => cases h; rfl
  | bin op a b iha ihb =>
    simp only [Expr.line, bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, q, hq, h⟩ := h
    simp only [Expr.line, bind, Option.bind, iha hp, ihb hq, Op.line_along h n]

/-- Sooner or later the difference of two lines keeps its sign. -/
theorem settles (a b : Int) : ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (0 < a + n * b ∧ 0 ≤ b) ∨ (a + n * b < 0 ∧ b ≤ 0) ∨ (a = 0 ∧ b = 0) := by
  refine ⟨a.natAbs + 1, fun n hn => ?_⟩
  rcases Int.lt_trichotomy b 0 with h | h | h
  · have := steps_le n (show b ≤ -1 by omega); rw [Int.mul_neg, Int.mul_one] at this; omega
  · have : (n : Int) * b = 0 := by rw [h, Int.mul_zero]
    omega
  · have := steps_le n (show 1 ≤ b by omega); rw [Int.mul_one] at this; omega

theorem test_settles {W c} (h : StraightTest W c) {s d : Store} (hd : Same W (fun _ => 0) d) :
    ∃ N : Nat, ∀ n, N ≤ n → ∃ r, c.sure (along s d n) d = some r := by
  induction h with
  | lt a b | le a b | eq a b =>
    obtain ⟨p, hp⟩ := straight_line a (s := s) hd
    obtain ⟨q, hq⟩ := straight_line b (s := s) hd
    obtain ⟨N, h⟩ := settles (q.1 - p.1) (q.2 - p.2)
    refine ⟨N, fun n hn => ?_⟩
    have h := h n hn
    rw [Int.mul_sub] at h
    simp only [Test.sure, line_along hp n, line_along hq n, bind, Option.bind]
    let P := (n : Int) * p.2
    let Q := (n : Int) * q.2
    change 0 < q.1 - p.1 + (Q - P) ∧ _ ∨ _ at h
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · next g g' =>
        exfalso
        first
        | omega
        | (rcases h with h | h | h
           · exact g' (.inl ⟨by omega, by omega⟩)
           · exact g' (.inr ⟨by omega, by omega⟩)
           · have e : p.2 = q.2 := by omega
             have : P = Q := by simp only [P, Q, e]
             exact g (by rw [Prod.mk.injEq]; omega))
  | not _ ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨r, h⟩ := h n hn
    exact ⟨!r, by simp [Test.sure, h]⟩
  | and _ _ iha ihb | or _ _ iha ihb =>
    obtain ⟨N, a⟩ := iha
    obtain ⟨M, b⟩ := ihb
    refine ⟨N + M, fun n hn => ?_⟩
    obtain ⟨r, a⟩ := a n (by omega)
    obtain ⟨q, b⟩ := b n (by omega)
    cases r <;> simp [Test.sure, a, b]

theorem along_step (s d : Store) (n : Nat) : along (along s d n) d 1 = along s d (n + 1) := by
  funext x; simp only [along, Int.natCast_add, Int.add_mul]; omega

theorem straight_total {W c} (h : StraightTest W c) (u : Store) : ∃ r, c.eval u = some r := by
  have still : ∀ {e}, Still W e → ∃ v, e.eval u = some v := by
    intro e h
    induction h with
    | num | var => exact ⟨_, rfl⟩
    | add _ _ a b | sub _ _ a b | mul _ _ a b =>
      obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; simp [Expr.eval, a, b, Op.eval]
  have line : ∀ {e}, Straight W e → ∃ v, e.eval u = some v := by
    intro e h
    induction h with
    | num | var => exact ⟨_, rfl⟩
    | add _ _ a b | sub _ _ a b =>
      obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := b; simp [Expr.eval, a, b, Op.eval]
    | mulLeft a _ b => obtain ⟨_, a⟩ := still a; obtain ⟨_, b⟩ := b; simp [Expr.eval, a, b, Op.eval]
    | mulRight _ b a => obtain ⟨_, a⟩ := a; obtain ⟨_, b⟩ := still b; simp [Expr.eval, a, b, Op.eval]
  induction h with
  | lt a b | le a b | eq a b => obtain ⟨_, a⟩ := line a; obtain ⟨_, b⟩ := line b; simp [Test.eval, a, b]
  | not _ a => obtain ⟨_, a⟩ := a; simp [Test.eval, a]
  | and _ _ a b | or _ _ a b => obtain ⟨p, a⟩ := a; obtain ⟨_, b⟩ := b; cases p <;> simp [Test.eval, a, b]

/-- Each trip adds the same amounts, wherever the changing variables are. -/
theorem steps_shift {W} {l : List (Var × Expr)} (h : ∀ p ∈ l, p.1 ∈ W ∧ Still W p.2) (s : Store) :
    ∃ D, Same W (fun _ => 0) D ∧ ∀ u, Same W s u → ∀ k,
      (∀ d, Same W (fun _ => 0) d → glide k (steps l) u d = some (along u D 1, d)) ∧
      eval free (fun _ => k) (steps l) u = some (.next (along u D 1)) := by
  induction l with
  | nil =>
    have z : ∀ u, along u (fun _ => 0) 1 = u := by intro u; funext x; simp [along]
    exact ⟨fun _ => 0, fun _ _ => rfl, fun u _ k => ⟨fun d _ => by simp [steps, glide, z], by simp [steps, eval, z]⟩⟩
  | cons p l ih =>
    obtain ⟨x, e⟩ := p
    obtain ⟨D, hD, ih⟩ := ih fun p m => h p (List.mem_cons_of_mem _ m)
    obtain ⟨mem, still⟩ := h (x, e) List.mem_cons_self
    obtain ⟨v, line⟩ := still_line still s
    refine ⟨fun y => D y + if y = x then v else 0, fun y m => ?_, fun u hu k => ?_⟩
    · have : y ≠ x := fun e => m (e ▸ mem)
      simp [this, hD y m]
    · have hu' : Same W s (u.put x (u x + v)) := fun y m => by
        have : y ≠ x := fun e => m (e ▸ mem)
        simp [Store.put, this, hu y m]
      have move : along (u.put x (u x + v)) D 1 = along u (fun y => D y + if y = x then v else 0) 1 := by
        funext y; simp only [along, Store.put]; split
        · next e => subst e; omega
        · omega
      obtain ⟨g, ev⟩ := ih _ hu' k
      constructor
      · intro d hd
        have same : d.put x (d x + 0) = d := by funext y; simp only [Store.put]; split <;> simp_all
        simp only [steps, glide, Expr.line, line u d hu hd, Op.line, bind, Option.bind, same, g d hd, move]
      · have zero : Same W (fun _ => 0) (fun _ => (0 : Int)) := fun _ _ => rfl
        have val : e.eval u = some v := by
          have := Expr.line_eval (line u _ hu zero) 0
          rwa [along_zero, show v + ((0 : Nat) : Int) * 0 = v by omega] at this
        simp only [steps, eval, assign, Expr.eval, Op.eval, val, bind, Option.bind, fits_free, if_true, ev, move]

theorem writes_steps (l : List (Var × Expr)) : (steps l).writes = l.map (·.1) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [steps, Stmt.writes, ih]

/-- **Every loop of this shape is settled for every integer input, without ranges.** -/
theorem straight_loops (c : Test) (l : List (Var × Expr)) (hc : StraightTest (l.map (·.1)) c)
    (hl : ∀ p ∈ l, Still (l.map (·.1)) p.2) (s : Store) :
    ∃ k, (hunt (.while c (steps l)) s k).isSome := by
  obtain ⟨D, hD, trip⟩ := steps_shift (W := l.map (·.1)) (l := l)
    (fun p m => ⟨List.mem_map_of_mem m, hl p m⟩) s
  have same : ∀ n, Same (l.map (·.1)) s (along s D n) := fun n y m => by simp [along, hD y m]
  obtain ⟨N, settled⟩ := test_settles hc (s := s) hD
  have go : ∀ n, Run free (steps l) (along s D n) (.next (along s D (n + 1))) := fun n =>
    along_step s D n ▸ eval_sound (trip _ (same n) 0).2
  by_cases all : ∀ n, n ≤ N → c.eval (along s D n) = some true
  · -- The test is still true when it has settled, so it stays true.
    refine ⟨N + 1, ?_⟩
    have last : grows (N + 1) c (steps l) (along s D N) = true := by
      obtain ⟨r, g⟩ := settled N (Nat.le_refl _)
      have := Test.sure_eval g 0
      rw [along_zero, all N (Nat.le_refl _)] at this
      cases this
      have hs : shift (steps l) (along s D N) (along (along s D N) D 1) = D := by
        funext x
        simp only [shift, writes_steps]
        split
        · simp [along]; omega
        · next m => exact (hD x m).symm
      simp only [grows, (trip _ (same N) (N + 1)).2, hs, g, (trip _ (same N) (N + 1)).1 D hD]
      simp [along]
    have reach : ∀ m n, n ≤ N → N < n + m →
        stuckLoop (eval free (fun _ => N + 1) (steps l)) (stuck (N + 1) (steps l)) (grows (N + 1) c (steps l)) c m (along s D n) = true := by
      intro m
      induction m with
      | zero => intro n _ _; omega
      | succ m ih =>
        intro n h₁ h₂
        simp only [stuckLoop, all n h₁, beq_self_eq_true, Bool.true_and, Bool.or_eq_true]
        by_cases e : n = N
        · subst e; exact .inl (.inr last)
        · right
          simp only [(trip _ (same n) (N + 1)).2, along_step]
          exact ih (n + 1) (by omega) (by omega)
    have : stuck (N + 1) (.while c (steps l)) s = true := by
      have := reach (N + 1) 0 (by omega) (by omega)
      rwa [along_zero] at this
    unfold hunt
    split <;> simp [this]
  · -- The test fails at some step, so the loop halts, and a run that halts has a range.
    have total : ∀ n, ∃ r, c.eval (along s D n) = some r := fun n => straight_total hc _
    have halt : ∀ m n, c.eval (along s D (n + m)) = some false → Halts free (.while c (steps l)) (along s D n) := by
      intro m
      induction m with
      | zero => intro n h; exact ⟨_, .whileExit h⟩
      | succ m ih =>
        intro n h
        obtain ⟨r, e⟩ := total n
        cases r with
        | false => exact ⟨_, .whileExit e⟩
        | true => obtain ⟨o, r⟩ := ih (n + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc]); exact ⟨o, .whileMore e (go n) r⟩
    simp only [Classical.not_forall] at all
    obtain ⟨n, _, h⟩ := all
    obtain ⟨r, e⟩ := total n
    cases r with
    | true => exact absurd e h
    | false =>
      obtain ⟨o, r⟩ := halt n 0 (by rwa [Nat.zero_add])
      rw [along_zero] at r
      exact hunt_finds (halts_bounded r)

/-! ## The two rules that `raptor halt` uses for predicted inputs

   `S u` is the store at the start of a loop for number `u`. The tool follows whole
   classes of numbers at once, and these rules turn what it finds into an answer. -/

/-- One or more trips of the loop lead from `s` to `t`. -/
inductive Leads (c : Test) (b : Stmt) : Store → Store → Prop
  | one {s t} : c.eval s = some true → Run free b s (.next t) → Leads c b s t
  | more {s t u} : c.eval s = some true → Run free b s (.next t) → Leads c b t u → Leads c b s u

theorem Leads.back {c b s t} (h : Leads c b s t) (g : Halts free (.while c b) t) : Halts free (.while c b) s := by
  induction h with
  | one e r => obtain ⟨o, g⟩ := g; exact ⟨o, .whileMore e r g⟩
  | more e r _ ih => obtain ⟨o, g⟩ := ih g; exact ⟨o, .whileMore e r g⟩

theorem Leads.fewer {c b s t n o} (h : Leads c b s t) (g : Trips free c b n s o) : ∃ m, m < n ∧ Trips free c b m t o := by
  have step : ∀ {s t n o}, c.eval s = some true → Run free b s (.next t) → Trips free c b n s o →
      ∃ m, m < n ∧ Trips free c b m t o := by
    intro s t n o e r g
    cases g with
    | exit g => rw [e] at g; cases g
    | error g => rw [e] at g; cases g
    | stop _ q => cases r.unique q
    | more _ q g => cases r.unique q; exact ⟨_, Nat.lt_succ_self _, g⟩
  induction h generalizing n with
  | one e r => exact step e r g
  | more e r _ ih =>
    obtain ⟨m, l, g⟩ := step e r g
    obtain ⟨k, l', g⟩ := ih g
    exact ⟨k, by omega, g⟩

/-- **Halts.** Every number returns, or leads to a smaller one of the same set. -/
theorem smaller_halts {c b} (S : Nat → Store) (H : Nat → Prop)
    (h : ∀ u, H u → Halts free (.while c b) (S u) ∨ ∃ w, w < u ∧ H w ∧ Leads c b (S u) (S w)) :
    ∀ u, H u → Halts free (.while c b) (S u) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    rcases h u hu with g | ⟨w, l, hw, g⟩
    · exact g
    · exact g.back (ih w l hw)

/-- **Never halts.** Every member of the set leads only to members of the set. -/
theorem closed_never {c b} {I : Type} (S : I → Store) (h : ∀ i, ∃ j, Leads c b (S i) (S j)) :
    ∀ i, ¬ Halts free (.while c b) (S i) := by
  rintro i ⟨o, r⟩
  obtain ⟨n, t⟩ := trips_of_run r
  have : ∀ n i, ¬ Trips free c b n (S i) o := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i t
      obtain ⟨j, l⟩ := h i
      obtain ⟨m, lt, t⟩ := l.fewer t
      exact ih m lt j t
  exact this n i t

end Raptor

#print axioms Raptor.hunt_right
#print axioms Raptor.hunt_finds
#print axioms Raptor.three_kinds
#print axioms Raptor.straight_loops
#print axioms Raptor.smaller_halts
#print axioms Raptor.closed_never
