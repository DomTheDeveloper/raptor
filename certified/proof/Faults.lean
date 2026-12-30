import Limits
/- When can we tell whether a program divides by zero or leaves an array?

   The question is turned into the one about halting. `probe W p` is the program `p`,
   changed so that it returns as soon as something watched for happens, and runs forever
   when `p` ends in any other way. So

     probe_halts    the changed program halts exactly when `p` meets what is watched for

   With three things to watch for, every division has one of three answers:
     never   the divisor is not zero in any run that gets there
     always  the divisor is zero in every run that gets there
     may     some input makes it zero, and some input does not
   An index is the same question: `outside` writes it as a test of two comparisons.

   If every variable that changes has a range, the answers can be computed
   (`fault_correct`, `faults_exact`). For all programs they cannot (`no_fault_judge`).
   The rules for calls, at any depth, are at the end. -/

namespace Raptor

/-! ## Expressions without their errors -/

def Test.yes : Test := .eq (.num 0) (.num 0)
def Test.no : Test := .not .yes

def Op.divides : Op → Bool
  | .div | .mod => true
  | _ => false

/-- True exactly when `e` has a value. It never fails itself. -/
def Expr.fine : Expr → Test
  | .num _ | .var _ => .yes
  | .bin op a b => .and (.and a.fine b.fine) (if op.divides then .not (.eq b (.num 0)) else .yes)

def Test.fine : Test → Test
  | .lt a b | .le a b | .eq a b => .and a.fine b.fine
  | .not a => a.fine
  | .and a b => .and a.fine (.or (.not a) b.fine)
  | .or a b => .and a.fine (.or a b.fine)

theorem yes_eval (s) : Test.yes.eval s = some true := rfl
theorem no_eval (s) : Test.no.eval s = some false := rfl

theorem fine_eval (s : Store) (e : Expr) : e.fine.eval s = some (e.eval s).isSome := by
  induction e with
  | num | var => rfl
  | bin op a b iha ihb =>
    simp only [Expr.fine, Test.eval, iha, ihb, Expr.eval]
    cases ha : a.eval s with
    | none => simp
    | some x =>
      cases hb : b.eval s with
      | none => simp
      | some y =>
        cases op <;> simp [Op.divides, Op.eval, Test.eval, Test.yes, Expr.eval, hb] <;>
          by_cases h : y = 0 <;> simp [h]

theorem fineT_eval (s : Store) (t : Test) : t.fine.eval s = some (t.eval s).isSome := by
  induction t with
  | lt a b | le a b | eq a b =>
    simp only [Test.fine, Test.eval, fine_eval]
    cases a.eval s <;> cases b.eval s <;> simp
  | not a ih =>
    simp only [Test.fine, Test.eval, ih]
    cases a.eval s <;> simp
  | and a b iha ihb =>
    simp only [Test.fine, Test.eval, iha, ihb]
    cases a.eval s with
    | none => simp
    | some x => cases x <;> cases b.eval s <;> simp
  | or a b iha ihb =>
    simp only [Test.fine, Test.eval, iha, ihb]
    cases a.eval s with
    | none => simp
    | some x => cases x <;> cases b.eval s <;> simp

/-! ## What to watch for -/

/-- A test for each expression and each test that a run computes. It never fails. -/
structure Watch where
  expr : Expr → Test
  test : Test → Test
  sureE : ∀ s e, ∃ v, (expr e).eval s = some v
  sureT : ∀ s t, ∃ v, (test t).eval s = some v

/-- A run of `p` from `s` comes to an expression or a test where the watched thing happens. -/
inductive Meets (R : Ranges) (W : Watch) : Stmt → Store → Prop
  | set {s x e} : (W.expr e).eval s = some true → Meets R W (.set x e) s
  | ret {s e} : (W.expr e).eval s = some true → Meets R W (.ret e) s
  | first {a b s} : Meets R W a s → Meets R W (.seq a b) s
  | second {a b s t} : Run R a s (.next t) → Meets R W b t → Meets R W (.seq a b) s
  | choose {c a b s} : (W.test c).eval s = some true → Meets R W (.ite c a b) s
  | yes {c a b s} : c.eval s = some true → Meets R W a s → Meets R W (.ite c a b) s
  | no {c a b s} : c.eval s = some false → Meets R W b s → Meets R W (.ite c a b) s
  | head {c b s} : (W.test c).eval s = some true → Meets R W (.while c b) s
  | body {c b s} : c.eval s = some true → Meets R W b s → Meets R W (.while c b) s
  | trip {c b s t} : c.eval s = some true → Run R b s (.next t) → Meets R W (.while c b) t → Meets R W (.while c b) s

/-- Return if `hit`, run forever if the expression has no value, and go on otherwise. -/
def check (hit fine : Test) : Stmt := .ite hit (.ret (.num 0)) (.ite fine .skip spin)

/-- `e` fits the range of `x`. Without a range it always does. -/
def inside (R : Ranges) (x : Var) (e : Expr) : Test :=
  match R x with
  | none => .yes
  | some r => .and (.le (.num r.1) e) (.le e (.num r.2))

def aim (R : Ranges) (W : Watch) : Stmt → Stmt
  | .skip => .skip
  | .set x e => .seq (check (W.expr e) e.fine) (.ite (inside R x e) (.set x e) spin)
  | .seq a b => .seq (aim R W a) (aim R W b)
  | .ite c a b => .seq (check (W.test c) c.fine) (.ite c (aim R W a) (aim R W b))
  | .while c b => .seq (check (W.test c) c.fine) (.while c (.seq (aim R W b) (check (W.test c) c.fine)))
  | .ret e => .seq (check (W.expr e) e.fine) spin

/-- Reaching the end of the program is an ordinary end too. -/
def probe (R : Ranges) (W : Watch) (p : Stmt) : Stmt := .seq (aim R W p) spin

/-! ## The changed program halts exactly when the original meets it -/

theorem no_spin {R s o} : ¬ Run R spin s o := fun h => spin_never ⟨o, h⟩

theorem check_hit {R hit fine s} (h : Test.eval s hit = some true) : Run R (check hit fine) s (.stop (some 0)) :=
  .iteTrue h .ret

theorem check_go {R hit fine s} (h : Test.eval s hit = some false) (g : Test.eval s fine = some true) :
    Run R (check hit fine) s (.next s) := .iteFalse h (.iteTrue g .skip)

theorem check_run {R hit fine s o} (sure : ∃ v, Test.eval s hit = some v) (sure' : ∃ v, Test.eval s fine = some v)
    (h : Run R (check hit fine) s o) :
    (Test.eval s hit = some true ∧ o = .stop (some 0)) ∨
    (Test.eval s hit = some false ∧ Test.eval s fine = some true ∧ o = .next s) := by
  obtain ⟨v, hv⟩ := sure
  obtain ⟨w, hw⟩ := sure'
  cases h with
  | iteTrue e r => cases r; exact .inl ⟨e, rfl⟩
  | iteFalse e r =>
    cases r with
    | iteTrue g r => cases r; exact .inr ⟨e, g, rfl⟩
    | iteFalse _ r => exact absurd r no_spin
    | iteError g => rw [hw] at g; cases g
  | iteError e => rw [hv] at e; cases e

theorem inside_eval {R x e s v} (h : Expr.eval s e = some v) : (inside R x e).eval s = some (decide (Fits R x v)) := by
  cases k : R x with
  | none => simp [inside, Fits, k, yes_eval]
  | some r =>
    simp only [inside, k, Test.eval, Expr.eval, h]
    by_cases a : r.1 ≤ v <;> by_cases b : v ≤ r.2 <;> simp [Fits, k, a, b]

theorem is_fine {s : Store} {e : Expr} : e.fine.eval s = some true ↔ ∃ v, e.eval s = some v := by
  rw [fine_eval]; cases e.eval s <;> simp

theorem is_fineT {s : Store} {t : Test} : t.fine.eval s = some true ↔ ∃ v, t.eval s = some v := by
  rw [fineT_eval]; cases t.eval s <;> simp

/-- What the changed program does, in terms of the original. -/
theorem aim_sound {R W p s o} (h : Run R (aim R W p) s o) :
    (∃ t, o = .next t ∧ Run R p s (.next t)) ∨ (∃ v, o = .stop v ∧ Meets R W p s) := by
  induction p generalizing s o with
  | skip => cases h; exact .inl ⟨_, rfl, .skip⟩
  | set x e =>
    cases h with
    | seqStop a =>
      rcases check_run (W.sureE _ _) ⟨_, fine_eval _ _⟩ a with ⟨g, k⟩ | ⟨_, _, k⟩
      · exact .inr ⟨_, rfl, .set g⟩
      · cases k
    | seq a b =>
      rcases check_run (W.sureE _ _) ⟨_, fine_eval _ _⟩ a with ⟨_, k⟩ | ⟨_, f, k⟩
      · cases k
      · cases k
        obtain ⟨v, hv⟩ := is_fine.1 f
        cases b with
        | iteTrue i r =>
          rw [inside_eval hv] at i
          have fit : Fits R x v := by simpa using i
          cases r
          refine .inl ⟨s.put x v, ?_, ?_⟩
          · simp [assign, hv, fit]
          · have := Run.set (R := R) (s := s) (x := x) (e := e)
            simpa [assign, hv, fit] using this
        | iteFalse _ r => exact absurd r no_spin
        | iteError i => rw [inside_eval hv] at i; cases i
  | seq a b iha ihb =>
    cases h with
    | seqStop g =>
      rcases iha g with ⟨t, k, _⟩ | ⟨v, k, m⟩
      · cases k
      · exact .inr ⟨_, rfl, .first m⟩
    | seq g k =>
      rcases iha g with ⟨t, e, r⟩ | ⟨v, e, _⟩
      · cases e
        rcases ihb k with ⟨u, e, r'⟩ | ⟨v, e, m⟩
        · exact .inl ⟨u, e, .seq r r'⟩
        · exact .inr ⟨v, e, .second r m⟩
      · cases e
  | ite c a b iha ihb =>
    cases h with
    | seqStop g =>
      rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ g with ⟨g, k⟩ | ⟨_, _, k⟩
      · exact .inr ⟨_, rfl, .choose g⟩
      · cases k
    | seq g k =>
      rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ g with ⟨_, e⟩ | ⟨_, f, e⟩
      · cases e
      · cases e
        cases k with
        | iteTrue e r =>
          rcases iha r with ⟨t, k, r⟩ | ⟨v, k, m⟩
          · exact .inl ⟨t, k, .iteTrue e r⟩
          · exact .inr ⟨v, k, .yes e m⟩
        | iteFalse e r =>
          rcases ihb r with ⟨t, k, r⟩ | ⟨v, k, m⟩
          · exact .inl ⟨t, k, .iteFalse e r⟩
          · exact .inr ⟨v, k, .no e m⟩
        | iteError e => obtain ⟨v, f⟩ := is_fineT.1 f; rw [e] at f; cases f
  | «while» c b ih =>
    cases h with
    | seqStop g =>
      rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ g with ⟨g, k⟩ | ⟨_, _, k⟩
      · exact .inr ⟨_, rfl, .head g⟩
      · cases k
    | seq g k =>
      rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ g with ⟨_, e⟩ | ⟨_, f, e⟩
      · cases e
      · cases e
        obtain ⟨n, trips⟩ := trips_of_run k
        clear k g
        induction trips with
        | exit e => exact .inl ⟨_, rfl, .whileExit e⟩
        | error e => obtain ⟨v, f⟩ := is_fineT.1 f; rw [e] at f; cases f
        | stop e r =>
          cases r with
          | seqStop r =>
            rcases ih r with ⟨t, k, _⟩ | ⟨v, k, m⟩
            · cases k
            · exact .inr ⟨_, rfl, .body e m⟩
          | seq r q =>
            rcases ih r with ⟨t, k, r⟩ | ⟨v, k, _⟩
            · cases k
              rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ q with ⟨g, k⟩ | ⟨_, _, k⟩
              · exact .inr ⟨_, rfl, .trip e r (.head g)⟩
              · cases k
            · cases k
        | more e r _ iht =>
          cases r with
          | seq r q =>
            rcases ih r with ⟨t, k, r⟩ | ⟨v, k, _⟩
            · cases k
              rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ q with ⟨_, k⟩ | ⟨g', f', k⟩
              · cases k
              · cases k
                rcases iht g' f' with ⟨t, k, r'⟩ | ⟨v, k, m⟩
                · exact .inl ⟨t, k, .whileMore e r r'⟩
                · exact .inr ⟨v, k, .trip e r m⟩
            · cases k
  | ret e =>
    cases h with
    | seqStop a =>
      rcases check_run (W.sureE _ _) ⟨_, fine_eval _ _⟩ a with ⟨g, k⟩ | ⟨_, _, k⟩
      · exact .inr ⟨_, rfl, .ret g⟩
      · cases k
    | seq _ r => exact absurd r no_spin

/-- Either nothing watched for happens and the changed program goes on in the same store, or it returns. -/
theorem aim_next {R W p s t} (h : Run R p s (.next t)) :
    Run R (aim R W p) s (.next t) ∨ ∃ v, Run R (aim R W p) s (.stop v) := by
  generalize ho : Outcome.next t = o at h
  induction h generalizing t with
  | skip => cases ho; exact .inl .skip
  | @set s x e =>
    obtain ⟨w, hw⟩ := W.sureE s e
    cases w with
    | true => exact .inr ⟨_, .seqStop (check_hit hw)⟩
    | false =>
      rw [← ho]
      unfold assign at ho
      cases hv : e.eval s with
      | none => simp [hv] at ho
      | some v =>
        by_cases fit : Fits R x v
        · have g : Run R (.set x e) s (.next t) := by
            have := Run.set (R := R) (s := s) (x := x) (e := e)
            simp only [hv, fit, if_true] at ho
            simpa [assign, hv, fit, ho] using this
          have i : (inside R x e).eval s = some true := by rw [inside_eval hv]; simp [fit]
          have q : Run R (.ite (inside R x e) (.set x e) spin) s (.next t) := .iteTrue i g
          exact .inl (Run.seq (o := .next t) (check_go hw (is_fine.2 ⟨v, hv⟩)) q)
        · simp [hv, fit] at ho
  | ret => cases ho
  | seq _ _ iha ihb =>
    rcases iha rfl with r | ⟨v, r⟩
    · rcases ihb ho with q | ⟨v, q⟩
      · exact .inl (.seq r q)
      · exact .inr ⟨v, .seq r q⟩
    · exact .inr ⟨_, .seqStop r⟩
  | seqStop => cases ho
  | @iteTrue c a b s o e _ ih =>
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact .inr ⟨_, .seqStop (check_hit hw)⟩
    | false =>
      rcases ih ho with r | ⟨v, r⟩
      · exact .inl (.seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteTrue e r))
      · exact .inr ⟨v, .seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteTrue e r)⟩
  | @iteFalse c a b s o e _ ih =>
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact .inr ⟨_, .seqStop (check_hit hw)⟩
    | false =>
      rcases ih ho with r | ⟨v, r⟩
      · exact .inl (.seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteFalse e r))
      · exact .inr ⟨v, .seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteFalse e r)⟩
  | iteError => cases ho
  | @whileExit c b s e =>
    cases ho
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact .inr ⟨_, .seqStop (check_hit hw)⟩
    | false => exact .inl (.seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.whileExit e))
  | whileError => cases ho
  | whileStop => cases ho
  | @whileMore c b s u o e _ _ ih₁ ih₂ =>
    subst ho
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact .inr ⟨_, .seqStop (check_hit hw)⟩
    | false =>
      have start := check_go (R := R) hw (is_fineT.2 ⟨_, e⟩)
      rcases ih₁ rfl with r | ⟨v, r⟩
      · rcases ih₂ rfl with q | ⟨v, q⟩
        · cases q with
          | seq q k =>
            rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ q with ⟨_, j⟩ | ⟨h, f, j⟩
            · cases j
            · cases j; exact .inl (.seq start (.whileMore e (.seq r (check_go h f)) k))
        · cases q with
          | seqStop q => exact .inr ⟨_, .seq start (.whileStop e (.seq r q))⟩
          | seq q k =>
            rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ q with ⟨_, j⟩ | ⟨h, f, j⟩
            · cases j
            · cases j; exact .inr ⟨_, .seq start (.whileMore e (.seq r (check_go h f)) k)⟩
      · exact .inr ⟨_, .seq start (.whileStop e (.seqStop r))⟩

theorem aim_meets {R W p s} (h : Meets R W p s) : ∃ v, Run R (aim R W p) s (.stop v) := by
  induction h with
  | set g => exact ⟨_, .seqStop (check_hit g)⟩
  | ret g => exact ⟨_, .seqStop (check_hit g)⟩
  | first _ ih => obtain ⟨v, r⟩ := ih; exact ⟨_, .seqStop r⟩
  | second a _ ih =>
    obtain ⟨v, r⟩ := ih
    rcases aim_next (W := W) a with q | ⟨w, q⟩
    · exact ⟨_, .seq q r⟩
    · exact ⟨_, .seqStop q⟩
  | choose g => exact ⟨_, .seqStop (check_hit g)⟩
  | @yes c a b s e _ ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact ⟨_, .seqStop (check_hit hw)⟩
    | false => exact ⟨_, .seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteTrue e r)⟩
  | @no c a b s e _ ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact ⟨_, .seqStop (check_hit hw)⟩
    | false => exact ⟨_, .seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.iteFalse e r)⟩
  | head g => exact ⟨_, .seqStop (check_hit g)⟩
  | @body c b s e _ ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact ⟨_, .seqStop (check_hit hw)⟩
    | false => exact ⟨_, .seq (check_go hw (is_fineT.2 ⟨_, e⟩)) (.whileStop e (.seqStop r))⟩
  | @trip c b s t e a _ ih =>
    obtain ⟨v, r⟩ := ih
    obtain ⟨w, hw⟩ := W.sureT s c
    cases w with
    | true => exact ⟨_, .seqStop (check_hit hw)⟩
    | false =>
      have start := check_go (R := R) hw (is_fineT.2 ⟨_, e⟩)
      rcases aim_next (W := W) a with q | ⟨w, q⟩
      · cases r with
        | seqStop k => exact ⟨_, .seq start (.whileStop e (.seq q k))⟩
        | seq k k' =>
          rcases check_run (W.sureT _ _) ⟨_, fineT_eval _ _⟩ k with ⟨_, j⟩ | ⟨h, f, j⟩
          · cases j
          · cases j; exact ⟨_, .seq start (.whileMore e (.seq q (check_go h f)) k')⟩
      · exact ⟨_, .seq start (.whileStop e (.seqStop q))⟩

/-- **The reduction.** The changed program halts exactly when a run of `p` meets what is watched for. -/
theorem probe_halts (R W p s) : Halts R (probe R W p) s ↔ Meets R W p s := by
  constructor
  · rintro ⟨o, h⟩
    cases h with
    | seqStop g =>
      rcases aim_sound g with ⟨t, k, _⟩ | ⟨v, _, m⟩
      · cases k
      · exact m
    | seq _ r => exact absurd r no_spin
  · intro m
    obtain ⟨v, r⟩ := aim_meets m
    exact ⟨_, .seqStop r⟩

/-! ## Three things to watch for -/

/-- Any error in an expression. -/
def anyError : Watch where
  expr e := .not e.fine
  test t := .not t.fine
  sureE s e := ⟨_, by simp only [Test.eval, fine_eval]; rfl⟩
  sureT s t := ⟨_, by simp only [Test.eval, fineT_eval]; rfl⟩

/-- Some divisor marked by `P` is worked out before anything fails, and `good` holds there. -/
def Expr.sees (P : Expr → Bool) (zero : Bool) : Expr → Test
  | .num _ | .var _ => .no
  | .bin op a b => .or (a.sees P zero) (.and a.fine (.or (b.sees P zero) (.and b.fine
      (if op.divides && P b then (if zero then .eq b (.num 0) else .not (.eq b (.num 0))) else .no))))

def Test.sees (P : Expr → Bool) (zero : Bool) : Test → Test
  | .lt a b | .le a b | .eq a b => .or (a.sees P zero) (.and a.fine (b.sees P zero))
  | .not a => a.sees P zero
  | .and a b => .or (a.sees P zero) (.and a.fine (.and a (b.sees P zero)))
  | .or a b => .or (a.sees P zero) (.and a.fine (.and (.not a) (b.sees P zero)))

theorem sees_sure (P zero) (s : Store) (e : Expr) : ∃ v, (e.sees P zero).eval s = some v := by
  induction e with
  | num | var => exact ⟨_, no_eval s⟩
  | bin op a b iha ihb =>
    obtain ⟨x, hx⟩ := iha
    obtain ⟨y, hy⟩ := ihb
    simp only [Expr.sees, Test.eval, hx, hy, fine_eval]
    cases ha : a.eval s <;> cases hb : b.eval s <;> cases x <;> cases y <;>
      cases h : (op.divides && P b) <;> cases zero <;> simp [Test.eval, Expr.eval, hb, no_eval] <;> omega

theorem seesT_sure (P zero) (s : Store) (t : Test) : ∃ v, (t.sees P zero).eval s = some v := by
  induction t with
  | lt a b | le a b | eq a b =>
    obtain ⟨x, hx⟩ := sees_sure P zero s a
    obtain ⟨y, hy⟩ := sees_sure P zero s b
    simp only [Test.sees, Test.eval, hx, hy, fine_eval]
    cases a.eval s <;> cases x <;> simp
  | not a ih => exact ih
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨x, hx⟩ := iha
    obtain ⟨y, hy⟩ := ihb
    simp only [Test.sees, Test.eval, hx, hy, fineT_eval]
    cases ha : a.eval s with
    | none => cases x <;> simp
    | some v => cases v <;> cases x <;> simp

/-- The divisors marked by `P`: `zeroAt` watches for zero, `nonzeroAt` for any other value. -/
def zeroAt (P : Expr → Bool) : Watch := ⟨Expr.sees P true, Test.sees P true, sees_sure P true, seesT_sure P true⟩
def nonzeroAt (P : Expr → Bool) : Watch := ⟨Expr.sees P false, Test.sees P false, sees_sure P false, seesT_sure P false⟩

/-! ## Whole programs -/

/-- Without ranges, a division by zero is the only way to stop with an error. -/
theorem fails_iff (p s) : Run free p s (.stop none) ↔ Meets free anyError p s := by
  have E (s : Store) (e : Expr) : (Test.not e.fine).eval s = some true ↔ e.eval s = none := by
    simp only [Test.eval, fine_eval]; cases e.eval s <;> simp
  have T (s : Store) (t : Test) : (Test.not t.fine).eval s = some true ↔ t.eval s = none := by
    simp only [Test.eval, fineT_eval]; cases t.eval s <;> simp
  constructor
  · intro h
    generalize ho : Outcome.stop none = o at h
    induction h with
    | skip => cases ho
    | @set s x e =>
      refine .set ((E s e).2 ?_)
      cases hv : e.eval s with
      | none => rfl
      | some v => simp [assign, hv, fits_free] at ho
    | ret => exact .ret ((E _ _).2 (by simpa using ho.symm))
    | seq a _ _ ih => exact .second a (ih ho)
    | seqStop _ ih => exact .first (ih ho)
    | iteTrue e _ ih => exact .yes e (ih ho)
    | iteFalse e _ ih => exact .no e (ih ho)
    | iteError e => exact .choose ((T _ _).2 e)
    | whileExit => cases ho
    | whileError e => exact .head ((T _ _).2 e)
    | whileStop e _ ih => exact .body e (ih ho)
    | whileMore e a _ _ ih => exact .trip e a (ih ho)
  · intro h
    induction h with
    | @set s x e g =>
      have := Run.set (R := free) (s := s) (x := x) (e := e)
      simpa [assign, (E _ _).1 g] using this
    | @ret s e g => have := Run.ret (R := free) (s := s) (e := e); rwa [(E _ _).1 g] at this
    | first _ ih => exact .seqStop ih
    | second a _ ih => exact .seq a ih
    | choose g => exact .iteError ((T _ _).1 g)
    | yes e _ ih => exact .iteTrue e ih
    | no e _ ih => exact .iteFalse e ih
    | head g => exact .whileError ((T _ _).1 g)
    | body e _ ih => exact .whileStop e ih
    | trip e a _ ih => exact .whileMore e a ih

/-- **Failing is halting.** A program divides by zero exactly when the changed program halts. -/
theorem fails_is_halts (p s) : Run free p s (.stop none) ↔ Halts free (probe free anyError p) s :=
  (fails_iff p s).trans (probe_halts _ _ _ _).symm

/-! ## With ranges, the answers can be computed -/

theorem aim_writes (R W p) : ∀ x ∈ (aim R W p).writes, x ∈ p.writes := by
  induction p with
  | skip => exact fun _ h => h
  | set | ret => simp [aim, check, spin, Stmt.writes]
  | seq a b iha ihb =>
    intro x h
    simp only [aim, Stmt.writes, List.mem_append] at h ⊢
    exact h.imp (iha x) (ihb x)
  | ite c a b iha ihb =>
    intro x h
    simp only [aim, check, spin, Stmt.writes, List.mem_append, List.append_nil, List.nil_append] at h ⊢
    exact h.imp (iha x) (ihb x)
  | «while» c b ih =>
    intro x h
    simp only [aim, check, spin, Stmt.writes, List.append_nil, List.nil_append] at h ⊢
    exact ih x h

theorem probe_ranged {R p} (W) (r : Ranged R p) : Ranged R (probe R W p) := by
  intro x h
  simp only [probe, spin, Stmt.writes, List.append_nil] at h
  exact r x (aim_writes R W p x h)

/-- Does a run of `p` from `s` meet it? A program can compute this. -/
def meets (R : Ranges) (W : Watch) (p : Stmt) (s : Store) : Bool := (machine R (probe R W p) s).isSome

theorem fault_correct {R p} (W) (r : Ranged R p) (s) : meets R W p s = true ↔ Meets R W p s :=
  (machine_halts (probe_ranged W r) s).trans (probe_halts R W p s)

/-- The inputs within `rs` that meet it. -/
def faultInputs (R : Ranges) (W : Watch) (p : Stmt) (rs : List (Int × Int)) : List (List Int) :=
  finiteInputs R (probe R W p) rs

/-- **Exactly those inputs.** -/
theorem faults_exact (R W p) (r : Ranged R p) (rs : List (Int × Int)) (inputs : List Int) :
    inputs ∈ faultInputs R W p rs ↔ Admits rs inputs ∧ Meets R W p (start inputs) :=
  (proof3 R _ (probe_ranged W r) rs inputs).1.trans (and_congr_right fun _ => probe_halts R W p _)

/-- The answer about one divisor, or about several that are written the same. -/
inductive Divisor | nonzero | zero | may
  deriving DecidableEq, Repr

def divisor (R : Ranges) (P : Expr → Bool) (p : Stmt) (rs : List (Int × Int)) : Divisor :=
  if (faultInputs R (zeroAt P) p rs).isEmpty then .nonzero
  else if (faultInputs R (nonzeroAt P) p rs).isEmpty then .zero else .may

/-- **IS NOT zero, IS zero, or MAY BE zero.** The computed answer is always the true one. -/
theorem divisor_correct (R P p) (r : Ranged R p) (rs : List (Int × Int)) :
    (divisor R P p rs = .nonzero ↔ ∀ i, Admits rs i → ¬ Meets R (zeroAt P) p (start i)) ∧
    (divisor R P p rs = .zero ↔ (∃ i, Admits rs i ∧ Meets R (zeroAt P) p (start i)) ∧
      ∀ i, Admits rs i → ¬ Meets R (nonzeroAt P) p (start i)) ∧
    (divisor R P p rs = .may ↔ (∃ i, Admits rs i ∧ Meets R (zeroAt P) p (start i)) ∧
      ∃ i, Admits rs i ∧ Meets R (nonzeroAt P) p (start i)) := by
  have empty (W) : (faultInputs R W p rs).isEmpty = true ↔ ∀ i, Admits rs i → ¬ Meets R W p (start i) := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    refine forall_congr' fun i => ?_
    rw [faults_exact R W p r]
    exact ⟨fun h a m => h ⟨a, m⟩, fun h ⟨a, m⟩ => h a m⟩
  have full (W) : ¬ (faultInputs R W p rs).isEmpty = true ↔ ∃ i, Admits rs i ∧ Meets R W p (start i) := by
    rw [empty]
    constructor
    · intro h
      exact Classical.byContradiction fun n => h fun i a m => n ⟨i, a, m⟩
    · exact fun ⟨i, a, m⟩ h => h i a m
  unfold divisor
  split
  · next h => exact ⟨⟨fun _ => (empty _).1 h, fun _ => rfl⟩, ⟨nofun, fun g => absurd h ((full _).2 g.1)⟩, ⟨nofun, fun g => absurd h ((full _).2 g.1)⟩⟩
  · next h =>
    split
    · next k => exact ⟨⟨nofun, fun g => absurd ((empty _).2 g) h⟩, ⟨fun _ => ⟨(full _).1 h, (empty _).1 k⟩, fun _ => rfl⟩, ⟨nofun, fun g => absurd k ((full _).2 g.2)⟩⟩
    · next k => exact ⟨⟨nofun, fun g => absurd ((empty _).2 g) h⟩, ⟨nofun, fun g => absurd ((empty _).2 g.2) k⟩, ⟨fun _ => ⟨(full _).1 h, (full _).1 k⟩, fun _ => rfl⟩⟩

/-! ### An example that Lean runs

       def share(n: int[0..9]) -> int:
           return 60 / ((n - 3) * (n - 7))                                  -/

def share : Stmt :=
  .ret (.bin .div (.num 60) (.bin .mul (.bin .sub (.var 0) (.num 3)) (.bin .sub (.var 0) (.num 7))))

example : faultInputs free (zeroAt fun _ => true) share [(0, 9)] = [[3], [7]] := by decide
example : divisor free (fun _ => true) share [(0, 9)] = .may := by decide
example : divisor free (fun _ => true) share [(4, 6)] = .nonzero := by decide
example : divisor free (fun _ => true) share [(3, 3)] = .zero := by decide

/-! ## An index is the same question -/

/-- Read place `i` of an array with `n` elements: go on if it is inside, and fail if not. -/
def index (i n : Expr) : Stmt := .ite (.and (.le (.num 0) i) (.lt i n)) .skip (.ret (.bin .div (.num 1) (.num 0)))

theorem index_fails {R s i n} {x m : Int} (hi : Expr.eval s i = some x) (hn : Expr.eval s n = some m) :
    (Run R (index i n) s (.stop none) ↔ ¬ (0 ≤ x ∧ x < m)) ∧ (Run R (index i n) s (.next s) ↔ 0 ≤ x ∧ x < m) := by
  have t : (Test.and (.le (.num 0) i) (.lt i n)).eval s = some (decide (0 ≤ x ∧ x < m)) := by
    simp only [Test.eval, Expr.eval, hi, hn]
    by_cases a : 0 ≤ x <;> by_cases b : x < m <;> simp [a, b]
  by_cases h : 0 ≤ x ∧ x < m
  · have go : Run R (index i n) s (.next s) := .iteTrue (by rw [t]; simp [h]) .skip
    exact ⟨⟨fun f => (nomatch go.unique f), fun g => absurd h g⟩, ⟨fun _ => h, fun _ => go⟩⟩
  · have go : Run R (index i n) s (.stop none) := .iteFalse (by rw [t]; simp [h]) (.ret (s := s) (e := .bin .div (.num 1) (.num 0)))
    exact ⟨⟨fun _ => h, fun _ => go⟩, ⟨fun f => (nomatch go.unique f), fun g => absurd g h⟩⟩

/-- A test that has to hold here: pop needs `1 <= length`, append needs `length < room`. -/
def fail : Stmt := .ret (.bin .div (.num 1) (.num 0))
def need (t : Test) : Stmt := .ite t .skip fail

theorem fail_run {R s} : Run R fail s (.stop none) := .ret (s := s) (e := .bin .div (.num 1) (.num 0))

theorem need_fails {R s t b} (h : Test.eval s t = some b) :
    (Run R (need t) s (.stop none) ↔ b = false) ∧ (Run R (need t) s (.next s) ↔ b = true) := by
  cases b with
  | true =>
    have go : Run R (need t) s (.next s) := .iteTrue h .skip
    exact ⟨⟨fun f => (nomatch go.unique f), nofun⟩, ⟨fun _ => rfl, fun _ => go⟩⟩
  | false =>
    have go : Run R (need t) s (.stop none) := .iteFalse h fail_run
    exact ⟨⟨fun _ => rfl, fun _ => go⟩, ⟨fun f => (nomatch go.unique f), nofun⟩⟩

/-! ## Overflow and underflow

A variable with a range holds only the numbers in it. A run that stores another number
stops with an error. `guard` writes that as a test before each store. -/

def Stmt.guard (R : Ranges) : Stmt → Stmt
  | .set x e => .ite (inside R x e) (.set x e) fail
  | .seq a b => .seq (a.guard R) (b.guard R)
  | .ite c a b => .ite c (a.guard R) (b.guard R)
  | .while c b => .while c (b.guard R)
  | .skip => .skip
  | .ret e => .ret e

/-- One store: it goes wrong above the range, below it, and nowhere else. -/
theorem store_fails {R x e s v lo hi} (r : R x = some (lo, hi)) (h : Expr.eval s e = some v) :
    Run R (.set x e) s (.stop none) ↔ hi < v ∨ v < lo := by
  have go := Run.set (R := R) (s := s) (x := x) (e := e)
  have fit : Fits R x v ↔ lo ≤ v ∧ v ≤ hi := by simp [Fits, r]
  by_cases f : Fits R x v
  · simp only [assign, h, f, if_true] at go
    refine ⟨fun g => (nomatch go.unique g), fun g => ?_⟩
    have := fit.1 f
    omega
  · simp only [assign, h, f, if_false] at go
    refine ⟨fun _ => ?_, fun _ => go⟩
    have := mt fit.2 f
    omega

theorem guard_set {R x e s} : Run R (Stmt.guard R (.set x e)) s (assign R s x e) := by
  have go := Run.set (R := R) (s := s) (x := x) (e := e)
  cases hv : e.eval s with
  | none =>
    cases k : R x with
    | none => exact .iteTrue (by simp [inside, k, yes_eval]) go
    | some r =>
      have : assign R s x e = .stop none := by simp [assign, hv]
      rw [this]
      exact .iteError (by simp [inside, k, Test.eval, Expr.eval, hv])
  | some v =>
    by_cases f : Fits R x v
    · exact .iteTrue (by rw [inside_eval hv]; simp [f]) go
    · have : assign R s x e = .stop none := by simp [assign, hv, f]
      rw [this]
      exact .iteFalse (by rw [inside_eval hv]; simp [f]) fail_run

/-- The tests change nothing. -/
theorem guard_run {R p s o} (h : Run R p s o) : Run R (p.guard R) s o := by
  induction h with
  | skip => exact .skip
  | set => exact guard_set
  | ret => exact .ret
  | seq _ _ iha ihb => exact .seq iha ihb
  | seqStop _ ih => exact .seqStop ih
  | iteTrue e _ ih => exact .iteTrue e ih
  | iteFalse e _ ih => exact .iteFalse e ih
  | iteError e => exact .iteError e
  | whileExit e => exact .whileExit e
  | whileError e => exact .whileError e
  | whileStop e _ ih => exact .whileStop e ih
  | whileMore e _ _ iha ihb => exact .whileMore e iha ihb

theorem run_guard {R p s o} (h : Run R (p.guard R) s o) : Run R p s o := by
  generalize hq : p.guard R = q at h
  induction h generalizing p with
  | skip => cases p <;> simp [Stmt.guard] at hq; exact .skip
  | set => cases p <;> simp [Stmt.guard] at hq
  | ret => cases p <;> simp [Stmt.guard] at hq; subst hq; exact .ret
  | seq _ _ iha ihb => cases p <;> simp [Stmt.guard] at hq; exact .seq (iha hq.1) (ihb hq.2)
  | seqStop _ ih => cases p <;> simp [Stmt.guard] at hq; exact .seqStop (ih hq.1)
  | iteTrue e r ih =>
    cases p <;> simp [Stmt.guard] at hq
    · obtain ⟨rfl, rfl, rfl⟩ := hq
      exact (guard_set.unique (.iteTrue e r)) ▸ .set
    · obtain ⟨rfl, ha, _⟩ := hq; exact .iteTrue e (ih ha)
  | iteFalse e r ih =>
    cases p <;> simp [Stmt.guard] at hq
    · obtain ⟨rfl, rfl, rfl⟩ := hq
      exact (guard_set.unique (.iteFalse e r)) ▸ .set
    · obtain ⟨rfl, _, hb⟩ := hq; exact .iteFalse e (ih hb)
  | iteError e =>
    cases p <;> simp [Stmt.guard] at hq
    · obtain ⟨rfl, rfl, rfl⟩ := hq
      exact (guard_set.unique (.iteError e)) ▸ .set
    · obtain ⟨rfl, _⟩ := hq; exact .iteError e
  | whileExit e => cases p <;> simp [Stmt.guard] at hq; obtain ⟨rfl, _⟩ := hq; exact .whileExit e
  | whileError e => cases p <;> simp [Stmt.guard] at hq; obtain ⟨rfl, _⟩ := hq; exact .whileError e
  | whileStop e _ ih => cases p <;> simp [Stmt.guard] at hq; obtain ⟨rfl, hb⟩ := hq; exact .whileStop e (ih hb)
  | whileMore e _ _ iha ihb =>
    cases p <;> simp [Stmt.guard] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact .whileMore e (iha rfl) (ihb rfl)

/-- After `guard`, every error is an expression without a value. -/
theorem error_iff (R p s) : Run R p s (.stop none) ↔ Meets R anyError (p.guard R) s := by
  have E (s : Store) (e : Expr) : (Test.not e.fine).eval s = some true ↔ e.eval s = none := by
    simp only [Test.eval, fine_eval]; cases e.eval s <;> simp
  have T (s : Store) (t : Test) : (Test.not t.fine).eval s = some true ↔ t.eval s = none := by
    simp only [Test.eval, fineT_eval]; cases t.eval s <;> simp
  constructor
  · intro h
    generalize ho : Outcome.stop none = o at h
    induction h with
    | skip => cases ho
    | @set s x e =>
      have bad : Meets R anyError fail s := .ret ((E _ _).2 rfl)
      cases hv : e.eval s with
      | none =>
        cases k : R x with
        | none => exact .yes (by simp [inside, k, yes_eval]) (.set ((E _ _).2 hv))
        | some r => exact .choose ((T _ _).2 (by simp [inside, k, Test.eval, Expr.eval, hv]))
      | some v =>
        by_cases f : Fits R x v
        · simp [assign, hv, f] at ho
        · exact .no (by rw [inside_eval hv]; simp [f]) bad
    | ret => exact .ret ((E _ _).2 (by simpa using ho.symm))
    | seq a _ _ ih => exact .second (guard_run a) (ih ho)
    | seqStop _ ih => exact .first (ih ho)
    | iteTrue e _ ih => exact .yes e (ih ho)
    | iteFalse e _ ih => exact .no e (ih ho)
    | iteError e => exact .choose ((T _ _).2 e)
    | whileExit => cases ho
    | whileError e => exact .head ((T _ _).2 e)
    | whileStop e _ ih => exact .body e (ih ho)
    | whileMore e a _ _ ih => exact .trip e (guard_run a) (ih ho)
  · intro h
    refine run_guard ?_
    generalize p.guard R = q at h
    induction h with
    | @set s x e g =>
      have := Run.set (R := R) (s := s) (x := x) (e := e)
      simpa [assign, (E _ _).1 g] using this
    | @ret s e g => have := Run.ret (R := R) (s := s) (e := e); rwa [(E _ _).1 g] at this
    | first _ ih => exact .seqStop ih
    | second a _ ih => exact .seq a ih
    | choose g => exact .iteError ((T _ _).1 g)
    | yes e _ ih => exact .iteTrue e ih
    | no e _ ih => exact .iteFalse e ih
    | head g => exact .whileError ((T _ _).1 g)
    | body e _ ih => exact .whileStop e ih
    | trip e a _ ih => exact .whileMore e a ih

/-- **Every error is halting.** A program with ranges overflows, underflows or divides by zero
    exactly when the changed program halts. -/
theorem errors_are_halts (R p s) : Run R p s (.stop none) ↔ Halts R (probe R anyError (p.guard R)) s :=
  (error_iff R p s).trans (probe_halts _ _ _ _).symm

theorem guard_ranged {R p} (r : Ranged R p) : Ranged R (p.guard R) := by
  have w : ∀ p : Stmt, (p.guard R).writes = p.writes := by
    intro p
    induction p with
    | seq a b iha ihb | ite _ a b iha ihb => simp [Stmt.guard, Stmt.writes, iha, ihb]
    | «while» _ b ih => simp [Stmt.guard, Stmt.writes, ih]
    | set | skip | ret => simp [Stmt.guard, Stmt.writes, fail]
  intro x h
  exact r x (w p ▸ h)

/-- **Exactly the inputs that go wrong.** If every variable that changes has a range, a program
    can list all inputs that overflow, underflow or divide by zero. No other input does. -/
theorem errors_exact (R p) (r : Ranged R p) (rs : List (Int × Int)) (inputs : List Int) :
    inputs ∈ faultInputs R anyError (p.guard R) rs ↔ Admits rs inputs ∧ Run R p (start inputs) (.stop none) :=
  (faults_exact R _ _ (guard_ranged r) rs inputs).trans (and_congr_right fun _ => (error_iff R p _).symm)

/-! ### An example that Lean runs

       def twice(n: int[0..9]) -> int[0..12]:
           return n * 2 - 1                                                 -/

def small : Ranges := fun x => if x = 1 then some (0, 12) else none
def twice : Stmt := .seq (.set 1 (.bin .sub (.bin .mul (.var 0) (.num 2)) (.num 1))) (.ret (.var 1))

example : faultInputs small anyError (twice.guard small) [(0, 9)] = [[0], [7], [8], [9]] := by decide

/-! ## For all programs, no program can tell -/

/-- `p` divides by zero, or fails in another expression, when it is run from `s`. -/
def Fails (p : Stmt) (s : Store) : Prop := Run free p s (.stop none)

/-- The same program, except that it returns `1 / e` where it returned `e`. -/
def Stmt.invert : Stmt → Stmt
  | .ret e => .ret (.bin .div (.num 1) e)
  | .seq a b => .seq a.invert b.invert
  | .ite c a b => .ite c a.invert b.invert
  | .while c b => .while c b.invert
  | .skip => .skip
  | .set x e => .set x e

def Outcome.invert : Outcome → Outcome
  | .next t => .next t
  | .stop none => .stop none
  | .stop (some v) => .stop (if v = 0 then none else some ((1 : Int).tdiv v))

theorem invert_run {p s o} (h : Run free p s o) : Run free p.invert s o.invert := by
  induction h with
  | skip => exact .skip
  | @set s x e =>
    show Run free (.set x e) s _
    have := Run.set (R := free) (s := s) (x := x) (e := e)
    unfold assign at this ⊢
    cases hv : e.eval s with
    | none => simpa [hv, Outcome.invert] using this
    | some v => simpa [hv, fits_free, Outcome.invert] using this
  | @ret s e =>
    show Run free (.ret (.bin .div (.num 1) e)) s _
    have := Run.ret (R := free) (s := s) (e := .bin .div (.num 1) e)
    cases hv : e.eval s with
    | none => simpa [Expr.eval, hv, Outcome.invert] using this
    | some v => simpa [Expr.eval, hv, Outcome.invert, Op.eval] using this
  | seq _ _ iha ihb => exact .seq iha ihb
  | @seqStop a b s v _ ih => cases v <;> exact .seqStop ih
  | iteTrue e _ ih => exact .iteTrue e ih
  | iteFalse e _ ih => exact .iteFalse e ih
  | iteError e => exact .iteError e
  | whileExit e => exact .whileExit e
  | whileError e => exact .whileError e
  | @whileStop c b s v e _ ih => cases v <;> exact .whileStop e ih
  | whileMore e _ _ iha ihb => exact .whileMore e iha ihb

theorem bake_fails (n : Int) (p : Stmt) (s : Store) (h : ∀ x, x ≠ 0 → s x = 0) :
    Fails (bake n p) s ↔ Fails p (start [n]) := by
  have e : s.put 0 n = start [n] := by
    funext x
    cases x with
    | zero => rfl
    | succ x => simp only [Store.put]; rw [if_neg (Nat.succ_ne_zero x), h _ (Nat.succ_ne_zero x)]; rfl
  have r := e ▸ set_free s 0 (.num n) n rfl
  constructor
  · intro g
    cases g with
    | seqStop a => cases a.unique r
    | seq a b => cases a.unique r; exact b
  · exact fun g => .seq r g

/-- The heart of it. No program `D` can say 1 when a baked program fails and 0 when it does not. -/
theorem no_fault_judge (D : Stmt)
    (yes : ∀ n p, Fails p (start [n]) → Run free D (start [((bake n p).code : Int)]) (.stop (some 1)))
    (no : ∀ n p, ¬ Fails p (start [n]) → Run free D (start [((bake n p).code : Int)]) (.stop (some 0))) :
    False := by
  let Q : Stmt := .seq (.set 0 selfCode) D.invert
  have r := start_put _ _ ▸ set_free _ 0 _ _ (selfCode_eval Q)
  by_cases h : Fails Q (start [(Q.code : Int)])
  · -- D says 1, so Q returns 1 / 1.
    have := h.unique (Run.seq r (invert_run (yes _ _ h)))
    simp [Outcome.invert] at this
  · -- D says 0, so Q divides by it.
    exact h (Run.seq r (invert_run (no _ _ h)))

/-- No Raptor program tells, for every program without inputs, whether it ever divides by zero. -/
theorem fault_limit : ¬ ∃ D, ∀ p : Stmt, Says D [(p.code : Int)] (Fails p blank) := by
  rintro ⟨D, h⟩
  exact no_fault_judge D (fun n p k => (h (bake n p)).1 ((bake_fails n p blank fun _ _ => rfl).2 k))
    (fun n p k => (h (bake n p)).2 (mt (bake_fails n p blank fun _ _ => rfl).1 k))

/-- Nor one that only tells programs that fail for every input from programs that fail for none. -/
theorem fault_limit_inputs : ¬ ∃ D, ∀ p : Stmt,
    ((∀ n, Fails p (start [n])) → Run free D (start [(p.code : Int)]) (.stop (some 1))) ∧
    ((∀ n, ¬ Fails p (start [n])) → Run free D (start [(p.code : Int)]) (.stop (some 0))) := by
  rintro ⟨D, h⟩
  have z : ∀ n : Int, ∀ x, x ≠ 0 → start [n] x = 0 := by intro n x hx; cases x with | zero => exact absurd rfl hx | succ x => rfl
  exact no_fault_judge D (fun n p k => (h (bake n p)).1 fun m => (bake_fails n p _ (z m)).2 k)
    (fun n p k => (h (bake n p)).2 fun m => mt (bake_fails n p _ (z m)).1 k)

end Raptor

/-! ## Functions that call each other, or themselves

A body returns, fails, or makes a call and goes on with the result. `α` says which
function is called and with which arguments. -/

namespace Faulty
universe u v
variable {α : Type u} {β : Type v}

inductive Body (α : Type u) (β : Type v) where
  | ret (value : β)
  | fail
  | call (arg : α) (next : β → Body α β)

inductive Run (f : α → Body α β) : Body α β → β → Prop where
  | ret (v : β) : Run f (.ret v) v
  | call {a k r v} : Run f (f a) r → Run f (k r) v → Run f (.call a k) v

/-- This body stops with an error, here or in a call that it makes. -/
inductive Fails (f : α → Body α β) : Body α β → Prop where
  | here : Fails f .fail
  | within {a k} : Fails f (f a) → Fails f (.call a k)
  | after {a k r} : Run f (f a) r → Fails f (k r) → Fails f (.call a k)

/-- No path fails by itself, and every call stays among the inputs `N`. Results may use a promise `P`. -/
def Safe (N : α → Prop) (P : α → β → Prop) : Body α β → Prop
  | .ret _ => True
  | .fail => False
  | .call a k => N a ∧ ∀ r, P a r → Safe N P (k r)

/-- **A claim covers every callee.** `N` holds the inputs for which each function claims not to
    fail. If each body, for such an input, only makes calls that some claim covers, then no
    call fails at any depth, also between functions that call each other. -/
theorem never_fails {N : α → Prop} {P : α → β → Prop} {f : α → Body α β}
    (promise : ∀ a r, Run f (f a) r → P a r) (safe : ∀ x, N x → Safe N P (f x)) :
    ∀ x, N x → ¬ Fails f (f x) := by
  intro x nx h
  suffices all : ∀ b, Fails f b → ¬ Safe N P b from all _ h (safe x nx)
  intro b h
  induction h with
  | here => exact fun h => h
  | within _ ih => exact fun h => ih (safe _ h.1)
  | after r _ ih => exact fun h => ih (h.2 _ (promise _ _ r))

/-- Why every callee must be covered: the body of this caller is safe in itself, and still it fails. -/
theorem callee_matters : ∃ f : Bool → Body Bool Unit,
    Safe (fun _ => True) (fun _ _ => True) (f true) ∧ Fails f (f true) :=
  ⟨fun b => if b then .call false .ret else .fail, ⟨trivial, fun _ _ => trivial⟩, .within .here⟩

/-- How `fault.js` rewrites a call of a function to itself. The changed program chooses: either
    the failure is inside the call, so it goes there, or the call returned some value that the
    function promises. `May` says that some choices make it return, `Must` that all do. -/
inductive May (f : α → Body α β) (P : α → β → Prop) : Body α β → Prop where
  | here : May f P .fail
  | within {a k} : May f P (f a) → May f P (.call a k)
  | after {a k r} : P a r → May f P (k r) → May f P (.call a k)

inductive Must (f : α → Body α β) (P : α → β → Prop) : Body α β → Prop where
  | here : Must f P .fail
  | call {a k} : Must f P (f a) → (∀ r, P a r → Must f P (k r)) → Must f P (.call a k)

/-- If no choice makes the changed program return, the function never fails. -/
theorem no_choice {P : α → β → Prop} {f : α → Body α β} (promise : ∀ a r, Run f (f a) r → P a r)
    {b : Body α β} (no : ¬ May f P b) : ¬ Fails f b := by
  intro h
  refine no ?_
  clear no
  induction h with
  | here => exact .here
  | within _ ih => exact .within ih
  | after r _ ih => exact .after (promise _ _ r) ih

/-- If every choice makes it return, the function fails. -/
theorem every_choice {P : α → β → Prop} {f : α → Body α β} {b : Body α β} (h : Must f P b) : Fails f b := by
  induction h with
  | here => exact .here
  | call _ _ ih _ => exact .within ih

/-- `C` holds a set of inputs. Every path of this body fails, if a call may return any value that
    the function promises, and if no call with arguments in `C` returns. -/
def Sure (C : α → Prop) (P : α → β → Prop) : Body α β → Prop
  | .ret _ => False
  | .fail => True
  | .call a k => C a ∨ ∀ r, P a r → Sure C P (k r)

/-- **Failing by induction.** If that is so for the body of each input in `C`, then each such
    input fails, as long as its run ends at all. The halting proof gives that. -/
theorem sure_fails {C : α → Prop} {P : α → β → Prop} {f : α → Body α β}
    (promise : ∀ a r, Run f (f a) r → P a r) (sure : ∀ x, C x → Sure C P (f x)) :
    ∀ x, C x → (∃ v, Run f (f x) v) ∨ Fails f (f x) → Fails f (f x) := by
  intro x cx ends
  refine ends.resolve_left fun ⟨v, run⟩ => ?_
  suffices all : ∀ b v, Run f b v → ¬ Sure C P b from all _ _ run (sure x cx)
  intro b v run
  induction run with
  | ret => exact fun h => h
  | call first _ one rest =>
    intro h
    cases h with
    | inl ca => exact one (sure _ ca)
    | inr h => exact rest (h _ (promise _ _ first))

end Faulty

#print axioms Raptor.probe_halts
#print axioms Raptor.fails_is_halts
#print axioms Raptor.fault_correct
#print axioms Raptor.faults_exact
#print axioms Raptor.divisor_correct
#print axioms Raptor.index_fails
#print axioms Raptor.need_fails
#print axioms Raptor.store_fails
#print axioms Raptor.error_iff
#print axioms Raptor.errors_are_halts
#print axioms Raptor.errors_exact
#print axioms Raptor.no_fault_judge
#print axioms Raptor.fault_limit
#print axioms Raptor.fault_limit_inputs
#print axioms Faulty.never_fails
#print axioms Faulty.callee_matters
#print axioms Faulty.no_choice
#print axioms Faulty.every_choice
#print axioms Faulty.sure_fails
