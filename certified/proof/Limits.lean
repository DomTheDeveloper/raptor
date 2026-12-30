import Decide
/- Why the ranges in Decide.lean cannot be dropped.

   With unlimited integers, no Raptor program can answer any of the three
   questions for every Raptor program. The argument is Turing's: give the
   machine a program that asks about itself and then does the opposite.
   Turing.lean extends this from Raptor programs to every algorithm. -/

namespace Raptor

/-! ## A number for every program -/

def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

theorem pair_inj {a b c d} (h : pair a b = pair c d) : a = c ∧ b = d := by
  unfold pair at h
  have key : ∀ m n : Nat, m < n → m * m + m < n * n := fun m n l => by
    have := Nat.mul_le_mul (show m + 1 ≤ n from l) (show m + 1 ≤ n from l)
    rw [Nat.add_mul, Nat.mul_add] at this; omega
  rcases Nat.lt_trichotomy (a + b) (c + d) with l | l | l
  · have := key _ _ l; omega
  · rw [l] at h; omega
  · have := key _ _ l; omega

/-- 0, -1, 1, -2, 2 and so on become 0, 1, 2, 3, 4. -/
def whole (n : Int) : Nat := if 0 ≤ n then 2 * n.toNat else 2 * (-n).toNat - 1

def Op.code : Op → Nat | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4

def Expr.code : Expr → Nat
  | .num n => 3 * whole n
  | .var x => 3 * x + 1
  | .bin op a b => 3 * pair op.code (pair a.code b.code) + 2

def Test.code : Test → Nat
  | .lt a b => 6 * pair a.code b.code
  | .le a b => 6 * pair a.code b.code + 1
  | .eq a b => 6 * pair a.code b.code + 2
  | .not a => 6 * a.code + 3
  | .and a b => 6 * pair a.code b.code + 4
  | .or a b => 6 * pair a.code b.code + 5

def Stmt.code : Stmt → Nat
  | .skip => 0
  | .set x e => 6 * pair x e.code + 1
  | .seq a b => 6 * pair a.code b.code + 2
  | .ite c a b => 6 * pair c.code (pair a.code b.code) + 3
  | .while c b => 6 * pair c.code b.code + 4
  | .ret e => 6 * e.code + 5

theorem three {a b : Nat} (h : 3 * a + 1 = 3 * b + 1) : a = b := by omega

theorem six {a b r : Nat} (h : 6 * a + r = 6 * b + r) : a = b := by omega

theorem Expr.code_inj : ∀ {a b : Expr}, a.code = b.code → a = b := by
  intro a
  induction a with
  | num n =>
    intro b h
    cases b <;> simp only [Expr.code] at h
    · next m => have : whole n = whole m := by omega
                unfold whole at this; congr 1; split at this <;> split at this <;> omega
    all_goals omega
  | var x =>
    intro b h
    cases b <;> simp only [Expr.code] at h
    · omega
    · rw [three h]
    · omega
  | bin op a b iha ihb =>
    intro e h
    cases e <;> simp only [Expr.code] at h
    · omega
    · omega
    · next op' _ _ =>
      obtain ⟨p, q⟩ := pair_inj (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h))
      obtain ⟨q, r⟩ := pair_inj q
      rw [iha q, ihb r]
      congr 1
      cases op <;> cases op' <;> first | rfl | (simp [Op.code] at p)

theorem Test.code_inj : ∀ {a b : Test}, a.code = b.code → a = b := by
  intro a
  induction a with
  | not a ih =>
    intro b h
    cases b <;> simp only [Test.code] at h <;> first | omega | skip
    rw [ih (six h)]
  | and _ _ iha ihb | or _ _ iha ihb =>
    intro b h
    cases b <;> simp only [Test.code] at h <;> first | omega | skip
    obtain ⟨p, q⟩ := pair_inj (six h)
    rw [iha p, ihb q]
  | lt | le | eq =>
    intro b h
    cases b <;> simp only [Test.code] at h <;> first | omega | skip
    try replace h : 6 * pair _ _ + 0 = 6 * pair _ _ + 0 := h
    obtain ⟨p, q⟩ := pair_inj (six h)
    rw [Expr.code_inj p, Expr.code_inj q]

/-- Different programs have different numbers. -/
theorem Stmt.code_inj : ∀ {a b : Stmt}, a.code = b.code → a = b := by
  intro a
  induction a with
  | skip => intro b h; cases b <;> simp only [Stmt.code] at h <;> first | rfl | omega
  | set x e =>
    intro b h
    cases b <;> simp only [Stmt.code] at h <;> first | omega | skip
    obtain ⟨p, q⟩ := pair_inj (six h)
    rw [p, Expr.code_inj q]
  | seq _ _ iha ihb =>
    intro b h
    cases b <;> simp only [Stmt.code] at h <;> first | omega | skip
    obtain ⟨p, q⟩ := pair_inj (six h)
    rw [iha p, ihb q]
  | ite _ _ _ iha ihb =>
    intro b h
    cases b <;> simp only [Stmt.code] at h <;> first | omega | skip
    obtain ⟨p, q⟩ := pair_inj (six h)
    obtain ⟨q, r⟩ := pair_inj q
    rw [Test.code_inj p, iha q, ihb r]
  | «while» _ _ ih =>
    intro b h
    cases b <;> simp only [Stmt.code] at h <;> first | omega | skip
    obtain ⟨p, q⟩ := pair_inj (six h)
    rw [Test.code_inj p, ih q]
  | ret e =>
    intro b h
    cases b <;> simp only [Stmt.code] at h <;> first | omega | skip
    rw [Expr.code_inj (six h)]

/-! ## Doing the opposite -/

/-- `while true: pass` -/
def spin : Stmt := .while (.eq (.num 0) (.num 0)) .skip

theorem spin_never {R s} : ¬ Halts R spin s := by
  rintro ⟨o, h⟩
  generalize e : spin = p at h
  unfold spin at e
  induction h with
  | whileExit g => cases e; simp [Test.eval, Expr.eval] at g
  | whileError g => cases e; simp [Test.eval, Expr.eval] at g
  | whileStop _ r _ => cases e; cases r
  | whileMore _ _ _ _ ih => exact ih e
  | _ => cases e

/-- The same program, except that it runs forever where it would have returned anything but 0. -/
def Stmt.flip : Stmt → Stmt
  | .ret e => .ite (.eq e (.num 0)) (.ret e) spin
  | .seq a b => .seq a.flip b.flip
  | .ite c a b => .ite c a.flip b.flip
  | .while c b => .while c b.flip
  | .skip => .skip
  | .set x e => .set x e

theorem flip_run {R p s o} (h : Run R p s o) (z : ∀ v, o = .stop (some v) → v = 0) : Run R p.flip s o := by
  induction h with
  | skip => exact .skip
  | set => exact .set
  | @ret s e =>
    cases g : e.eval s with
    | none => exact .iteError (by simp [Test.eval, g])
    | some v =>
      have := z v (by rw [g]); subst this
      exact .iteTrue (by simp [Test.eval, Expr.eval, g]) (g ▸ .ret)
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ nofun) (ih₂ z)
  | seqStop _ ih => exact .seqStop (ih z)
  | iteTrue e _ ih => exact .iteTrue e (ih z)
  | iteFalse e _ ih => exact .iteFalse e (ih z)
  | iteError e => exact .iteError e
  | whileExit e => exact .whileExit e
  | whileError e => exact .whileError e
  | whileStop e _ ih => exact .whileStop e (ih z)
  | whileMore e _ _ ih₁ ih₂ => exact .whileMore e (ih₁ nofun) (ih₂ z)

theorem run_flip {R p s o} (h : Run R p.flip s o) : Run R p s o ∧ ∀ v, o = .stop (some v) → v = 0 := by
  induction p generalizing s o with
  | skip => cases h; exact ⟨.skip, nofun⟩
  | set x e =>
    cases h
    refine ⟨.set, fun v g => ?_⟩
    unfold assign at g; split at g
    · split at g <;> cases g
    · cases g
  | ret e =>
    cases h with
    | iteTrue g r =>
      cases r
      refine ⟨.ret, fun v h => ?_⟩
      simp only [Outcome.stop.injEq] at h
      simpa [Test.eval, Expr.eval, h] using g
    | iteFalse _ r => exact absurd ⟨_, r⟩ spin_never
    | iteError g =>
      cases k : e.eval s with
      | none => exact ⟨k ▸ .ret, nofun⟩
      | some v => simp [Test.eval, Expr.eval, k] at g
  | seq a b iha ihb =>
    cases h with
    | seq p q => exact ⟨.seq (iha p).1 (ihb q).1, (ihb q).2⟩
    | seqStop p => exact ⟨.seqStop (iha p).1, (iha p).2⟩
  | ite c a b iha ihb =>
    cases h with
    | iteTrue e p => exact ⟨.iteTrue e (iha p).1, (iha p).2⟩
    | iteFalse e p => exact ⟨.iteFalse e (ihb p).1, (ihb p).2⟩
    | iteError e => exact ⟨.iteError e, nofun⟩
  | «while» c b ih =>
    obtain ⟨n, t⟩ := trips_of_run h
    clear h
    induction t with
    | exit e => exact ⟨.whileExit e, nofun⟩
    | error e => exact ⟨.whileError e, nofun⟩
    | stop e r => exact ⟨.whileStop e (ih r).1, (ih r).2⟩
    | more e r _ iht => exact ⟨.whileMore e (ih r).1 iht.1, iht.2⟩

/-! ## The program that asks about itself -/

/-- The program `p` with the number `n` written into it. It has no inputs left. -/
def bake (n : Int) (p : Stmt) : Stmt := .seq (.set 0 (.num n)) p

theorem set_free (s x e v) (h : Expr.eval s e = some v) : Run free (.set x e) s (.next (s.put x v)) := by
  have : assign free s x e = .next (s.put x v) := by simp [assign, h, fits_free]
  exact this ▸ .set

/-- Whatever it is given, the baked program does what `p` does on `n`. -/
theorem bake_halts (n : Int) (p : Stmt) (s : Store) (h : ∀ x, x ≠ 0 → s x = 0) :
    Halts free (bake n p) s ↔ Halts free p (start [n]) := by
  have same : s.put 0 n = start [n] := by
    funext x
    cases x with
    | zero => rfl
    | succ x => simp [Store.put, start, h]
  have r := same ▸ set_free s 0 (.num n) n rfl
  constructor
  · rintro ⟨o, h⟩
    cases h with
    | seq a b => cases a.unique r; exact ⟨o, b⟩
    | seqStop a => cases a.unique r
  · rintro ⟨o, h⟩; exact ⟨o, .seq r h⟩

def Expr.pair (a b : Expr) : Expr := .bin .add (.bin .mul (.bin .add a b) (.bin .add a b)) a

/-- Computes the number of `bake v p` from `v`, when `v` is also the number of `p`. -/
def selfCode : Expr :=
  let v : Expr := .var 0
  let times (k : Int) (e : Expr) (r : Int) : Expr := .bin .add (.bin .mul (.num k) e) (.num r)
  times 6 (.pair (times 6 (.pair (.num 0) (times 6 v 0)) 1) v) 2

theorem selfCode_eval (p : Stmt) : selfCode.eval (start [(p.code : Int)]) = some ((bake p.code p).code : Int) := by
  have w : (whole (p.code : Int) : Int) = 2 * p.code := by simp [whole]
  have z : (3 : Int) * (2 * p.code) = 6 * p.code + 0 := by omega
  simp only [bake, Stmt.code, Expr.code, Raptor.pair, Int.natCast_add, Int.natCast_mul, w,
    selfCode, Expr.pair, Expr.eval, Op.eval, start, List.getD_cons_zero, bind, Option.bind,
    Int.cast_ofNat_Int, z]

theorem start_put (n m : Int) : (start [n]).put 0 m = start [m] := by funext x; cases x <;> rfl

/-- Given the number of a program, ask D about that program run on its own number, and do the opposite. -/
def opposite (D : Stmt) : Stmt := .seq (.set 0 selfCode) D.flip

/-- The heart of it. No program `D` can say 1 when a baked program halts and 0 when it does not. -/
theorem no_judge (D : Stmt)
    (yes : ∀ n p, Halts free p (start [n]) → Run free D (start [((bake n p).code : Int)]) (.stop (some 1)))
    (no : ∀ n p, ¬ Halts free p (start [n]) → Run free D (start [((bake n p).code : Int)]) (.stop (some 0))) :
    False := by
  let Q := opposite D
  have r := start_put _ _ ▸ set_free _ 0 _ _ (selfCode_eval Q)
  by_cases h : Halts free Q (start [(Q.code : Int)])
  · -- D says 1, so Q runs forever.
    obtain ⟨o, h'⟩ := id h
    change Run free (.seq _ _) _ _ at h'
    cases h' with
    | seqStop a => cases a.unique r
    | seq a b =>
      cases a.unique r
      obtain ⟨b, z⟩ := run_flip b
      have := z 1 (b.unique (yes _ _ h))
      omega
  · -- D says 0, so Q halts.
    exact h ⟨_, .seq r (flip_run (no _ _ h) (by intro v e; cases e; rfl))⟩

/-! ## None of the three questions has a machine for all programs -/

/-- `D` returns 1 on these inputs if `P` is true, and 0 if it is false. -/
def Says (D : Stmt) (inputs : List Int) (P : Prop) : Prop :=
  (P → Run free D (start inputs) (.stop (some 1))) ∧ (¬ P → Run free D (start inputs) (.stop (some 0)))

/-- **Limit 1.** No Raptor program tells, for every program without inputs, whether it halts. -/
theorem limit1 : ¬ ∃ D, ∀ p : Stmt, Says D [(p.code : Int)] (Halts free p blank) := by
  rintro ⟨D, h⟩
  exact no_judge D (fun n p k => (h (bake n p)).1 ((bake_halts n p blank fun _ _ => rfl).2 k))
    (fun n p k => (h (bake n p)).2 (mt (bake_halts n p blank fun _ _ => rfl).1 k))

/-- **Limit 2.** No Raptor program tells, for every program and known input, whether it halts. -/
theorem limit2 : ¬ ∃ D, ∀ (p : Stmt) (n : Int), Says D [(p.code : Int), n] (Halts free p (start [n])) := by
  rintro ⟨D, h⟩
  refine limit1 ⟨D, fun p => ?_⟩
  have a : start [(p.code : Int), 0] = start [(p.code : Int)] := by funext x; match x with | 0 | 1 | _ + 2 => rfl
  have b : start [0] = blank := by funext x; cases x <;> rfl
  have := h p 0
  rwa [Says, a, b] at this

/-- **Limit 3.** No Raptor program tells programs that halt on every input from programs that
    halt on none, even if it may answer anything at all about the others. So no machine
    can find the range of halting inputs for every program. -/
theorem limit3 : ¬ ∃ D, ∀ p : Stmt,
    ((∀ n, Halts free p (start [n])) → Run free D (start [(p.code : Int)]) (.stop (some 1))) ∧
    ((∀ n, ¬ Halts free p (start [n])) → Run free D (start [(p.code : Int)]) (.stop (some 0))) := by
  rintro ⟨D, h⟩
  have z : ∀ n : Int, ∀ x, x ≠ 0 → start [n] x = 0 := by intro n x hx; cases x with | zero => exact absurd rfl hx | succ x => rfl
  exact no_judge D (fun n p k => (h (bake n p)).1 fun m => (bake_halts n p _ (z m)).2 k)
    (fun n p k => (h (bake n p)).2 fun m => mt (bake_halts n p _ (z m)).1 k)

/-- Still, every program has an answer. Only a method that finds it for all of them is missing. -/
theorem one_or_the_other (R p s) : Halts R p s ∨ ¬ Halts R p s := Classical.em _

end Raptor

#print axioms Raptor.limit1
#print axioms Raptor.limit2
#print axioms Raptor.limit3
