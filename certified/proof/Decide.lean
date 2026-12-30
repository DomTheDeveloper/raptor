/- When can we always tell whether a program halts?

   The model is the core of Raptor: exact integers, + - * / %, comparisons,
   and/or/not, assignment, if, while and return. A variable may have a declared
   range such as int[0..15]. Leaving it, or dividing by zero, ends the run with
   an error, so it also counts as stopping.

   If every variable that the program changes has a range, all three questions
   have an answer that a program can compute:
     proof1   no inputs: finite or forever
     proof2   known inputs: finite or forever
     proof3   the exact inputs that halt and the exact inputs that never do
   No axioms beyond Lean's own are used and no library is needed.
   Limits.lean and Turing.lean prove that none of the three holds for all programs
   without ranges. -/

namespace Raptor

/-- Variables are numbered. -/
notation "Var" => Nat
abbrev Store := Var → Int

inductive Op | add | sub | mul | div | mod

inductive Expr
  | num (n : Int)
  | var (x : Var)
  | bin (op : Op) (a b : Expr)

inductive Test
  | lt (a b : Expr)
  | le (a b : Expr)
  | eq (a b : Expr)
  | not (a : Test)
  | and (a b : Test)
  | or (a b : Test)

inductive Stmt
  | skip
  | set (x : Var) (e : Expr)
  | seq (a b : Stmt)
  | ite (c : Test) (a b : Stmt)
  | while (c : Test) (b : Stmt)
  | ret (e : Expr)

/-- Division truncates toward zero, as in Raptor. `none` is an error. -/
def Op.eval : Op → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b = 0 then none else some (a.tdiv b)
  | .mod, a, b => if b = 0 then none else some (a.tmod b)

def Expr.eval (s : Store) : Expr → Option Int
  | .num n => some n
  | .var x => some (s x)
  | .bin op a b => do op.eval (← a.eval s) (← b.eval s)

def Test.eval (s : Store) : Test → Option Bool
  | .lt a b => do return decide ((← a.eval s) < (← b.eval s))
  | .le a b => do return decide ((← a.eval s) ≤ (← b.eval s))
  | .eq a b => do return decide ((← a.eval s) = (← b.eval s))
  | .not a => do return !(← a.eval s)
  | .and a b => do if ← a.eval s then b.eval s else return false
  | .or a b => do if ← a.eval s then return true else b.eval s

def Store.put (s : Store) (x : Var) (v : Int) : Store := fun y => if y = x then v else s y

/-- The declared range of each variable. `none` means any integer. -/
abbrev Ranges := Var → Option (Int × Int)

def Fits (R : Ranges) (x : Var) (v : Int) : Prop := ∀ r, R x = some r → r.1 ≤ v ∧ v ≤ r.2

instance (R x v) : Decidable (Fits R x v) :=
  match h : R x with
  | none => .isTrue (by intro r e; rw [h] at e; cases e)
  | some r => if g : r.1 ≤ v ∧ v ≤ r.2 then .isTrue (by intro r' e; rw [h] at e; cases e; exact g)
      else .isFalse (fun f => g (f r h))

/-- How a statement can end: go on with a store, or stop the whole program. -/
inductive Outcome
  | next (s : Store)
  | stop (answer : Option Int)   -- `some v` was returned, `none` is an error

def assign (R : Ranges) (s : Store) (x : Var) (e : Expr) : Outcome :=
  match e.eval s with
  | some v => if Fits R x v then .next (s.put x v) else .stop none
  | none => .stop none

/-- The same step, with the first eight variables kept in an array. Lean uses it when it
    runs the machine, because of the proof of equality. No other theorem mentions it. -/
def look (a : Array Int) (s : Store) (y : Var) : Int := a.getD y (s y)
def assignFast (R : Ranges) (s : Store) (x : Var) (e : Expr) : Outcome :=
  match e.eval s with
  | some v => if Fits R x v then
      .next (look (Array.ofFn fun i : Fin 8 => if i.val = x then v else s i) (s.put x v))
    else .stop none
  | none => .stop none
@[csimp] theorem assign_fast : @assign = @assignFast := by
  have : ∀ (s : Store) x v, look (Array.ofFn fun i : Fin 8 => if i.val = x then v else s i) (s.put x v) = s.put x v := by
    intro s x v
    funext y
    simp only [Store.put, look, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split <;> split <;> simp_all
  funext R s x e
  simp only [assign, assignFast, this]

/-- What a run does. This is the definition of the language. A program that never
    halts is one that has no outcome. -/
inductive Run (R : Ranges) : Stmt → Store → Outcome → Prop
  | skip {s} : Run R .skip s (.next s)
  | set {s x e} : Run R (.set x e) s (assign R s x e)
  | ret {s e} : Run R (.ret e) s (.stop (e.eval s))
  | seq {a b s t o} : Run R a s (.next t) → Run R b t o → Run R (.seq a b) s o
  | seqStop {a b s v} : Run R a s (.stop v) → Run R (.seq a b) s (.stop v)
  | iteTrue {c a b s o} : c.eval s = some true → Run R a s o → Run R (.ite c a b) s o
  | iteFalse {c a b s o} : c.eval s = some false → Run R b s o → Run R (.ite c a b) s o
  | iteError {c a b s} : c.eval s = none → Run R (.ite c a b) s (.stop none)
  | whileExit {c b s} : c.eval s = some false → Run R (.while c b) s (.next s)
  | whileError {c b s} : c.eval s = none → Run R (.while c b) s (.stop none)
  | whileStop {c b s v} : c.eval s = some true → Run R b s (.stop v) → Run R (.while c b) s (.stop v)
  | whileMore {c b s t o} : c.eval s = some true → Run R b s (.next t) →
      Run R (.while c b) t o → Run R (.while c b) s o

def Halts (R : Ranges) (p : Stmt) (s : Store) : Prop := ∃ o, Run R p s o

/-- A run has one outcome. -/
theorem Run.unique {R p s o o'} (h : Run R p s o) (h' : Run R p s o') : o = o' := by
  induction h generalizing o' with
  | skip => cases h'; rfl
  | set => cases h'; rfl
  | ret => cases h'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq a b => cases ih₁ a; exact ih₂ b
    | seqStop a => cases ih₁ a
  | seqStop _ ih =>
    cases h' with
    | seq a _ => cases ih a
    | seqStop a => exact ih a
  | iteTrue e _ ih =>
    cases h' with
    | iteTrue _ a => exact ih a
    | iteFalse g _ => rw [e] at g; cases g
    | iteError g => rw [e] at g; cases g
  | iteFalse e _ ih =>
    cases h' with
    | iteFalse _ a => exact ih a
    | iteTrue g _ => rw [e] at g; cases g
    | iteError g => rw [e] at g; cases g
  | iteError e =>
    cases h' with
    | iteFalse g _ => rw [e] at g; cases g
    | iteTrue g _ => rw [e] at g; cases g
    | iteError g => rfl
  | whileExit e =>
    cases h' with
    | whileExit _ => rfl
    | whileError g => rw [e] at g; cases g
    | whileStop g _ => rw [e] at g; cases g
    | whileMore g _ _ => rw [e] at g; cases g
  | whileError e =>
    cases h' with
    | whileExit g => rw [e] at g; cases g
    | whileError _ => rfl
    | whileStop g _ => rw [e] at g; cases g
    | whileMore g _ _ => rw [e] at g; cases g
  | whileStop e _ ih =>
    cases h' with
    | whileExit g => rw [e] at g; cases g
    | whileError g => rw [e] at g; cases g
    | whileStop _ a => exact ih a
    | whileMore _ a _ => cases ih a
  | whileMore e _ _ ih₁ ih₂ =>
    cases h' with
    | whileExit g => rw [e] at g; cases g
    | whileError g => rw [e] at g; cases g
    | whileStop _ a => cases ih₁ a
    | whileMore _ a b => cases ih₁ a; exact ih₂ b

/-! ## An evaluator with a trip limit for each loop -/

def loop (body : Store → Option Outcome) (c : Test) : Nat → Store → Option Outcome
  | 0, _ => none
  | n + 1, s =>
    match c.eval s with
    | none => some (.stop none)
    | some false => some (.next s)
    | some true =>
      match body s with
      | none => none
      | some (.stop v) => some (.stop v)
      | some (.next t) => loop body c n t

/-- `limit b` is the number of times the test of a loop with body `b` may run. -/
def eval (R : Ranges) (limit : Stmt → Nat) : Stmt → Store → Option Outcome
  | .skip, s => some (.next s)
  | .set x e, s => some (assign R s x e)
  | .ret e, s => some (.stop (e.eval s))
  | .seq a b, s =>
    match eval R limit a s with
    | none => none
    | some (.stop v) => some (.stop v)
    | some (.next t) => eval R limit b t
  | .ite c a b, s =>
    match c.eval s with
    | none => some (.stop none)
    | some true => eval R limit a s
    | some false => eval R limit b s
  | .while c b, s => loop (eval R limit b) c (limit b) s

/-- An answer from the evaluator is always right, whatever the limits are. -/
theorem eval_sound {R limit p s o} (h : eval R limit p s = some o) : Run R p s o := by
  induction p generalizing s o with
  | skip => cases h; exact .skip
  | set x e => cases h; exact .set
  | ret e => cases h; exact .ret
  | seq a b iha ihb =>
    simp only [eval] at h
    split at h
    · cases h
    · cases h; exact .seqStop (iha (by assumption))
    · exact .seq (iha (by assumption)) (ihb h)
  | ite c a b iha ihb =>
    simp only [eval] at h
    split at h
    · cases h; exact .iteError (by assumption)
    · exact .iteTrue (by assumption) (iha h)
    · exact .iteFalse (by assumption) (ihb h)
  | «while» c b ih =>
    simp only [eval] at h
    generalize limit b = n at h
    induction n generalizing s with
    | zero => cases h
    | succ n ihn =>
      simp only [loop] at h
      split at h
      · cases h; exact .whileError (by assumption)
      · cases h; exact .whileExit (by assumption)
      · split at h
        · cases h
        · cases h; exact .whileStop (by assumption) (ih (by assumption))
        · exact .whileMore (by assumption) (ih (by assumption)) (ihn h)

/-! ## Counting the trips of one loop -/

/-- The loop ends with `o` after exactly `n` complete trips. -/
inductive Trips (R : Ranges) (c : Test) (b : Stmt) : Nat → Store → Outcome → Prop
  | exit {s} : c.eval s = some false → Trips R c b 0 s (.next s)
  | error {s} : c.eval s = none → Trips R c b 0 s (.stop none)
  | stop {s v} : c.eval s = some true → Run R b s (.stop v) → Trips R c b 0 s (.stop v)
  | more {n s t o} : c.eval s = some true → Run R b s (.next t) → Trips R c b n t o →
      Trips R c b (n + 1) s o

theorem trips_of_run {R c b s o} (h : Run R (.while c b) s o) : ∃ n, Trips R c b n s o := by
  generalize e : Stmt.while c b = p at h
  induction h with
  | whileExit g => cases e; exact ⟨0, .exit g⟩
  | whileError g => cases e; exact ⟨0, .error g⟩
  | whileStop g r _ => cases e; exact ⟨0, .stop g r⟩
  | whileMore g r _ _ ih => cases e; obtain ⟨n, t⟩ := ih rfl; exact ⟨n + 1, .more g r t⟩
  | _ => cases e

theorem Trips.unique {R c b n m s o o'} (h : Trips R c b n s o) (h' : Trips R c b m s o') : n = m := by
  induction h generalizing m o' with
  | exit e => cases h' with
    | more g _ _ => rw [e] at g; cases g
    | _ => rfl
  | error e => cases h' with
    | more g _ _ => rw [e] at g; cases g
    | _ => rfl
  | stop e r => cases h' with
    | more _ r' _ => cases r.unique r'
    | _ => rfl
  | more e r _ ih => cases h' with
    | exit g => rw [e] at g; cases g
    | error g => rw [e] at g; cases g
    | stop _ r' => cases r.unique r'
    | more _ r' h => cases r.unique r'; rw [ih h]

/-- The stores at the loop head, in order. -/
theorem Trips.path {R c b n s o} (h : Trips R c b n s o) :
    ∃ H : Nat → Store, H 0 = s ∧ (∀ i, i < n → Run R b (H i) (.next (H (i + 1)))) ∧
      ∀ i, i ≤ n → Trips R c b (n - i) (H i) o := by
  induction h with
  | exit e => exact ⟨fun _ => _, rfl, by omega, fun i _ => by rw [Nat.zero_sub]; exact .exit e⟩
  | error e => exact ⟨fun _ => _, rfl, by omega, fun i _ => by rw [Nat.zero_sub]; exact .error e⟩
  | stop e r => exact ⟨fun _ => _, rfl, by omega, fun i _ => by rw [Nat.zero_sub]; exact .stop e r⟩
  | @more n s t o e r h ih =>
    obtain ⟨H, h0, hr, ht⟩ := ih
    refine ⟨fun i => match i with | 0 => s | i + 1 => H i, rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa [h0] using r
      | succ i => exact hr i (by omega)
    · intro i hi
      cases i with
      | zero => exact .more e r h
      | succ i => simpa [Nat.add_sub_add_right] using ht i (by omega)

/-- If the limit exceeds the number of trips and the body is answered, so is the loop. -/
theorem loop_complete {R c b n s o} {body : Store → Option Outcome}
    (ok : ∀ s o, Run R b s o → body s = some o) (h : Trips R c b n s o) :
    ∀ k, n < k → loop body c k s = some o := by
  induction h with
  | exit e => intro k hk; cases k with | zero => omega | succ k => simp [loop, e]
  | error e => intro k hk; cases k with | zero => omega | succ k => simp [loop, e]
  | stop e r => intro k hk; cases k with | zero => omega | succ k => simp [loop, e, ok _ _ r]
  | more e r _ ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => simp only [loop, e, ok _ _ r]; exact ih k (by omega)

/-! ## Half of the answer needs no ranges

   If a program halts, running it long enough shows it. So "it halts" can always
   be confirmed. Only "it never halts" can stay open. -/

theorem halts_iff_found (R p s) : Halts R p s ↔ ∃ k, (eval R (fun _ => k) p s).isSome := by
  constructor
  · rintro ⟨o, h⟩
    have : ∃ k, ∀ m, k ≤ m → eval R (fun _ => m) p s = some o := by
      induction p generalizing s o with
      | skip => cases h; exact ⟨0, fun _ _ => rfl⟩
      | set => cases h; exact ⟨0, fun _ _ => rfl⟩
      | ret => cases h; exact ⟨0, fun _ _ => rfl⟩
      | seq a b iha ihb =>
        cases h with
        | seq p q =>
          obtain ⟨k₁, h₁⟩ := iha _ _ p; obtain ⟨k₂, h₂⟩ := ihb _ _ q
          exact ⟨k₁ + k₂, fun m hm => by simp only [eval, h₁ m (by omega), h₂ m (by omega)]⟩
        | seqStop p => obtain ⟨k, h⟩ := iha _ _ p; exact ⟨k, fun m hm => by simp only [eval, h m hm]⟩
      | ite c a b iha ihb =>
        cases h with
        | iteTrue e p => obtain ⟨k, h⟩ := iha _ _ p; exact ⟨k, fun m hm => by simp only [eval, e, h m hm]⟩
        | iteFalse e p => obtain ⟨k, h⟩ := ihb _ _ p; exact ⟨k, fun m hm => by simp only [eval, e, h m hm]⟩
        | iteError e => exact ⟨0, fun m _ => by simp only [eval, e]⟩
      | «while» c b ih =>
        -- The limit must cover the number of trips and every run of the body.
        obtain ⟨n, t⟩ := trips_of_run h
        have : ∃ k, ∀ m, k ≤ m → ∀ j, n < j → loop (eval R (fun _ => m) b) c j s = some o := by
          clear h
          induction t with
          | exit e => exact ⟨0, fun m _ j hj => by cases j with | zero => omega | succ j => simp only [loop, e]⟩
          | error e => exact ⟨0, fun m _ j hj => by cases j with | zero => omega | succ j => simp only [loop, e]⟩
          | stop e r =>
            obtain ⟨k, h⟩ := ih _ _ r
            exact ⟨k, fun m hm j hj => by cases j with | zero => omega | succ j => simp only [loop, e, h m hm]⟩
          | more e r _ iht =>
            obtain ⟨k₁, h₁⟩ := ih _ _ r; obtain ⟨k₂, h₂⟩ := iht
            exact ⟨k₁ + k₂, fun m hm j hj => by
              cases j with
              | zero => omega
              | succ j => simp only [loop, e, h₁ m (by omega)]; exact h₂ m (by omega) j (by omega)⟩
        obtain ⟨k, h⟩ := this
        exact ⟨k + n + 1, fun m hm => h m (by omega) m (by omega)⟩
    obtain ⟨k, h⟩ := this
    exact ⟨k, by simp [h k (Nat.le_refl _)]⟩
  · rintro ⟨k, h⟩
    obtain ⟨o, e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨o, eval_sound e⟩

/-! ## With ranges, a loop can only see so many stores -/

def Stmt.writes : Stmt → List Var
  | .set x _ => [x]
  | .seq a b | .ite _ a b => a.writes ++ b.writes
  | .while _ b => b.writes
  | .skip | .ret _ => []

/-- Every variable that the program changes has a declared range. -/
def Ranged (R : Ranges) (p : Stmt) : Prop := ∀ x ∈ p.writes, ∃ r, R x = some r

/-- A statement changes only what it writes, and what it writes fits. -/
theorem Run.changes {R p s t} (h : Run R p s (.next t)) (x : Var) :
    t x = s x ∨ (x ∈ p.writes ∧ Fits R x (t x)) := by
  generalize e : Outcome.next t = o at h
  induction h generalizing t with
  | skip => cases e; exact .inl rfl
  | @set s y f =>
    unfold assign at e
    split at e
    · split at e
      · cases e
        by_cases g : x = y
        · subst g; right; simpa [Stmt.writes, Store.put] using by assumption
        · left; simp [Store.put, g]
      · cases e
    · cases e
  | seq _ _ ih₁ ih₂ =>
    rcases ih₂ e with a | ⟨a, f⟩
    · rcases ih₁ rfl with b | ⟨b, f⟩
      · exact .inl (a.trans b)
      · exact .inr ⟨by simp [Stmt.writes, b], a ▸ f⟩
    · exact .inr ⟨by simp [Stmt.writes, a], f⟩
  | iteTrue _ _ ih => exact (ih e).imp id fun ⟨a, f⟩ => ⟨by simp [Stmt.writes, a], f⟩
  | iteFalse _ _ ih => exact (ih e).imp id fun ⟨a, f⟩ => ⟨by simp [Stmt.writes, a], f⟩
  | whileExit _ => cases e; exact .inl rfl
  | whileMore _ _ _ ih₁ ih₂ =>
    rcases ih₂ e with a | ⟨a, f⟩
    · rcases ih₁ rfl with b | ⟨b, f⟩
      · exact .inl (a.trans b)
      · exact .inr ⟨b, a ▸ f⟩
    · exact .inr ⟨a, f⟩
  | ret | seqStop | iteError | whileError | whileStop => cases e

/-- The values a variable can have at a loop head: its range, or its value before the loop. -/
def size (R : Ranges) (x : Var) : Nat :=
  match R x with
  | some (lo, hi) => (hi - lo + 1).toNat + 1
  | none => 1

def digit (R : Ranges) (s₀ : Store) (x : Var) (v : Int) : Nat :=
  match R x with
  | some (lo, _) => if v = s₀ x then 0 else (v - lo).toNat + 1
  | none => 0

def states (R : Ranges) : List Var → Nat
  | [] => 1
  | x :: xs => size R x * states R xs

/-- A number for the store, in mixed radix. -/
def key (R : Ranges) (s₀ : Store) : List Var → Store → Nat
  | [], _ => 0
  | x :: xs, s => digit R s₀ x (s x) + size R x * key R s₀ xs s

def Near (R : Ranges) (s₀ : Store) (x : Var) (v : Int) : Prop := v = s₀ x ∨ Fits R x v

theorem digit_lt {R s₀ x v r} (e : R x = some r) (h : Near R s₀ x v) : digit R s₀ x v < size R x := by
  obtain ⟨lo, hi⟩ := r
  simp only [digit, size, e]
  split
  · omega
  · rcases h with h | h
    · contradiction
    · have := h _ e; simp only at this; omega

theorem digit_inj {R s₀ x v w r} (e : R x = some r) (hv : Near R s₀ x v) (hw : Near R s₀ x w)
    (h : digit R s₀ x v = digit R s₀ x w) : v = w := by
  obtain ⟨lo, hi⟩ := r
  simp only [digit, e] at h
  split at h <;> split at h
  · simp_all
  · omega
  · omega
  · rcases hv with hv | hv <;> rcases hw with hw | hw <;> try contradiction
    have := hv _ e; have := hw _ e; simp only at *; omega

theorem key_lt {R s₀} {xs : List Var} {s : Store} (r : ∀ x ∈ xs, ∃ r, R x = some r)
    (h : ∀ x ∈ xs, Near R s₀ x (s x)) : key R s₀ xs s < states R xs := by
  induction xs with
  | nil => simp [key, states]
  | cons x xs ih =>
    obtain ⟨_, e⟩ := r x (by simp)
    have a := digit_lt e (h x (by simp))
    have b := ih (fun y m => r y (by simp [m])) (fun y m => h y (by simp [m]))
    simp only [key, states]
    calc _ < size R x + size R x * key R s₀ xs s := by omega
      _ = size R x * (key R s₀ xs s + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ b

theorem key_inj {R s₀} {xs : List Var} {s t : Store} (r : ∀ x ∈ xs, ∃ r, R x = some r)
    (hs : ∀ x ∈ xs, Near R s₀ x (s x)) (ht : ∀ x ∈ xs, Near R s₀ x (t x))
    (h : key R s₀ xs s = key R s₀ xs t) : ∀ x ∈ xs, s x = t x := by
  induction xs with
  | nil => intro x m; cases m
  | cons x xs ih =>
    obtain ⟨_, e⟩ := r x (by simp)
    have a := digit_lt e (hs x (by simp))
    have b := digit_lt e (ht x (by simp))
    simp only [key] at h
    have d : digit R s₀ x (s x) = digit R s₀ x (t x) := by
      have := congrArg (· % size R x) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] using this
    have k : key R s₀ xs s = key R s₀ xs t := by
      rw [d] at h
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
    intro y m
    cases m with
    | head => exact digit_inj e (hs _ (by simp)) (ht _ (by simp)) d
    | tail _ m =>
      exact ih (fun y m => r y (by simp [m])) (fun y m => hs y (by simp [m]))
        (fun y m => ht y (by simp [m])) k y m

/-- Among more numbers than there are values, two are equal. -/
theorem pigeonhole (n : Nat) (f : Nat → Nat) (h : ∀ i, i ≤ n → f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  induction n generalizing f with
  | zero => exact absurd (h 0 (Nat.le_refl _)) (by omega)
  | succ n ih =>
    -- Either the last value comes back, or it can be removed and the rest closed up.
    by_cases g : ∃ i, i ≤ n ∧ f i = f (n + 1)
    · obtain ⟨i, hi, e⟩ := g; exact ⟨i, n + 1, by omega, Nat.le_refl _, e⟩
    · have ne : ∀ i, i ≤ n → f i ≠ f (n + 1) := fun i hi e => g ⟨i, hi, e⟩
      have last := h (n + 1) (Nat.le_refl _)
      obtain ⟨i, j, a, b, e⟩ := ih (fun i => if f i < f (n + 1) then f i else f i - 1) (by
        intro i hi
        have := ne i hi; have := h i (by omega)
        split <;> omega)
      refine ⟨i, j, a, by omega, ?_⟩
      have := ne i (by omega); have := ne j b
      split at e <;> split at e <;> omega

/-! ## The machine -/

/-- How many stores the loop with body `b` can see: the sizes of the ranges of the
    variables it changes, multiplied. Each range counts one extra for the first value. -/
def room (R : Ranges) (b : Stmt) : Nat := states R b.writes.eraseDups

/-- Run each loop at most once for every store it can see. `none` means it never halts. -/
def machine (R : Ranges) : Stmt → Store → Option Outcome := eval R (room R)

/-- A loop that halts makes fewer trips than there are stores. -/
theorem trips_lt {R c b n s o} (r : Ranged R b) (h : Trips R c b n s o) : n < room R b := by
  have mem : ∀ x, x ∈ b.writes.eraseDups ↔ x ∈ b.writes := fun x => List.mem_eraseDups
  have r' : ∀ x ∈ b.writes.eraseDups, ∃ r, R x = some r := fun x h => r x ((mem x).1 h)
  obtain ⟨H, h0, hr, ht⟩ := h.path
  refine Nat.lt_of_not_le fun big => ?_
  unfold room at big
  have near : ∀ i, i ≤ n → ∀ x, H i x = s x ∨ (x ∈ b.writes ∧ Fits R x (H i x)) := by
    intro i
    induction i with
    | zero => intro _ x; exact .inl (by rw [h0])
    | succ i ih =>
      intro hi x
      rcases (hr i (by omega)).changes x with a | a
      · rcases ih (by omega) x with b | ⟨m, f⟩
        · exact .inl (a.trans b)
        · exact .inr ⟨m, a ▸ f⟩
      · exact .inr a
  have near' : ∀ i, i ≤ n → ∀ x ∈ b.writes.eraseDups, Near R s x (H i x) :=
    fun i hi x _ => (near i hi x).imp id And.right
  obtain ⟨i, j, a, hj, e⟩ := pigeonhole _ (fun i => key R s b.writes.eraseDups (H i))
    (fun i hi => key_lt r' (near' i (by omega)))
  have same : H i = H j := by
    funext x
    by_cases m : x ∈ b.writes
    · exact key_inj r' (near' i (by omega)) (near' j (by omega)) e x ((mem x).2 m)
    · have p := (near i (by omega) x).resolve_right (fun h => m h.1)
      have q := (near j (by omega) x).resolve_right (fun h => m h.1)
      rw [p, q]
  -- The same store has the same number of trips left, but `j` comes later.
  have := (ht i (by omega)).unique (same ▸ ht j (by omega))
  omega

theorem machine_complete {R p s o} (r : Ranged R p) (h : Run R p s o) : machine R p s = some o := by
  unfold machine
  induction p generalizing s o with
  | skip => cases h; rfl
  | set x e => cases h; rfl
  | ret e => cases h; rfl
  | seq a b iha ihb =>
    have ra : Ranged R a := fun x m => r x (by simp [Stmt.writes, m])
    have rb : Ranged R b := fun x m => r x (by simp [Stmt.writes, m])
    cases h with
    | seq p q => simp only [eval, iha ra p, ihb rb q]
    | seqStop p => simp only [eval, iha ra p]
  | ite c a b iha ihb =>
    have ra : Ranged R a := fun x m => r x (by simp [Stmt.writes, m])
    have rb : Ranged R b := fun x m => r x (by simp [Stmt.writes, m])
    cases h with
    | iteTrue e p => simp only [eval, e, iha ra p]
    | iteFalse e p => simp only [eval, e, ihb rb p]
    | iteError e => simp only [eval, e]
  | «while» c b ih =>
    obtain ⟨n, t⟩ := trips_of_run h
    exact loop_complete (fun _ _ q => ih r q) t _ (trips_lt r t)

/-- The machine is right about every outcome, for every starting store. -/
theorem machine_correct {R p} (r : Ranged R p) (s : Store) (o : Outcome) :
    machine R p s = some o ↔ Run R p s o := ⟨eval_sound, machine_complete r⟩

theorem machine_halts {R p} (r : Ranged R p) (s : Store) : (machine R p s).isSome ↔ Halts R p s := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun o => machine_correct r s o

/-! ## Proof 1. No inputs -/

inductive Answer | finite | forever
  deriving DecidableEq, Repr

/-- The store of a program without inputs. -/
def blank : Store := fun _ => 0

def answer1 (R : Ranges) (p : Stmt) : Answer := if (machine R p blank).isSome then .finite else .forever

/-- **Proof 1.** For every program without inputs whose variables have ranges, `answer1`
    says `finite` exactly when it halts and `forever` exactly when it does not. -/
theorem proof1 (R : Ranges) (p : Stmt) (r : Ranged R p) :
    (answer1 R p = .finite ↔ Halts R p blank) ∧ (answer1 R p = .forever ↔ ¬ Halts R p blank) := by
  have := machine_halts r blank
  unfold answer1
  split <;> simp_all

/-! ## Proof 2. Known inputs -/

/-- Inputs go into variables 0, 1, 2 and so on. Everything else starts at 0. -/
def start (inputs : List Int) : Store := fun x => inputs.getD x 0

def answer2 (R : Ranges) (p : Stmt) (inputs : List Int) : Answer :=
  if (machine R p (start inputs)).isSome then .finite else .forever

/-- **Proof 2.** The same for any known inputs. The inputs themselves need no range. -/
theorem proof2 (R : Ranges) (p : Stmt) (r : Ranged R p) (inputs : List Int) :
    (answer2 R p inputs = .finite ↔ Halts R p (start inputs)) ∧
    (answer2 R p inputs = .forever ↔ ¬ Halts R p (start inputs)) := by
  have := machine_halts r (start inputs)
  unfold answer2
  split <;> simp_all

/-! ## Proof 3. Which inputs? -/

def span (r : Int × Int) : List Int := (List.range (r.2 - r.1 + 1).toNat).map fun (i : Nat) => r.1 + (i : Int)

theorem mem_span {r x} : x ∈ span r ↔ r.1 ≤ x ∧ x ≤ r.2 := by
  simp only [span, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, h, rfl⟩; omega
  · intro h; exact ⟨(x - r.1).toNat, by omega, by omega⟩

/-- Every list of inputs that the declared input ranges admit. -/
def box : List (Int × Int) → List (List Int)
  | [] => [[]]
  | r :: rs => (span r).flatMap fun x => (box rs).map (x :: ·)

/-- `inputs` has one value in each range. -/
def Admits : List (Int × Int) → List Int → Prop
  | [], [] => True
  | r :: rs, x :: xs => (r.1 ≤ x ∧ x ≤ r.2) ∧ Admits rs xs
  | _, _ => False

theorem mem_box {rs inputs} : inputs ∈ box rs ↔ Admits rs inputs := by
  induction rs generalizing inputs with
  | nil => cases inputs <;> simp [box, Admits]
  | cons r rs ih =>
    simp only [box, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, xs, hxs, rfl⟩; exact ⟨mem_span.1 hx, ih.1 hxs⟩
    · intro h
      cases inputs with
      | nil => cases h
      | cons x xs => exact ⟨x, mem_span.2 h.1, xs, ih.2 h.2, rfl⟩

def finiteInputs (R : Ranges) (p : Stmt) (rs : List (Int × Int)) : List (List Int) :=
  (box rs).filter fun i => answer2 R p i == .finite

def foreverInputs (R : Ranges) (p : Stmt) (rs : List (Int × Int)) : List (List Int) :=
  (box rs).filter fun i => answer2 R p i == .forever

/-- **Proof 3.** The two lists hold exactly the inputs that halt and exactly the
    inputs that never do. -/
theorem proof3 (R : Ranges) (p : Stmt) (r : Ranged R p) (rs : List (Int × Int)) (inputs : List Int) :
    (inputs ∈ finiteInputs R p rs ↔ Admits rs inputs ∧ Halts R p (start inputs)) ∧
    (inputs ∈ foreverInputs R p rs ↔ Admits rs inputs ∧ ¬ Halts R p (start inputs)) := by
  simp [finiteInputs, foreverInputs, List.mem_filter, mem_box, proof2 R p r inputs]

/-- Which of the three keywords fits. -/
inductive Keyword | finite | forever | «open»
  deriving DecidableEq, Repr

def keyword (R : Ranges) (p : Stmt) (rs : List (Int × Int)) : Keyword :=
  if (foreverInputs R p rs).isEmpty then .finite else if (finiteInputs R p rs).isEmpty then .forever else .open

/-- If there is any input at all, the keyword says exactly what the program does. -/
theorem keyword_correct (R : Ranges) (p : Stmt) (r : Ranged R p) (rs : List (Int × Int))
    (some : ∃ i, Admits rs i) :
    (keyword R p rs = .finite ↔ ∀ i, Admits rs i → Halts R p (start i)) ∧
    (keyword R p rs = .forever ↔ ∀ i, Admits rs i → ¬ Halts R p (start i)) ∧
    (keyword R p rs = .open ↔ (∃ i, Admits rs i ∧ Halts R p (start i)) ∧
      ∃ i, Admits rs i ∧ ¬ Halts R p (start i)) := by
  have none : (foreverInputs R p rs).isEmpty ↔ ∀ i, Admits rs i → Halts R p (start i) := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    refine forall_congr' fun i => ?_
    rw [(proof3 R p r rs i).2]
    exact ⟨fun h a => Classical.byContradiction fun n => h ⟨a, n⟩, fun h ⟨a, n⟩ => n (h a)⟩
  have all : (finiteInputs R p rs).isEmpty ↔ ∀ i, Admits rs i → ¬ Halts R p (start i) := by
    rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
    refine forall_congr' fun i => ?_
    rw [(proof3 R p r rs i).1]
    exact ⟨fun h a n => h ⟨a, n⟩, fun h ⟨a, n⟩ => h a n⟩
  obtain ⟨i, a⟩ := some
  unfold keyword
  split
  · next h =>
    have h := none.1 h
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨nofun, fun g => absurd (h i a) (g i a)⟩,
      ⟨nofun, fun ⟨_, j, b, n⟩ => absurd (h j b) n⟩⟩
  · next h =>
    have h := fun g => h (none.2 g)
    split
    · next k =>
      have k := all.1 k
      exact ⟨⟨nofun, fun g => absurd g h⟩, ⟨fun _ => k, fun _ => rfl⟩, ⟨nofun, fun ⟨⟨j, b, n⟩, _⟩ => absurd n (k j b)⟩⟩
    · next k =>
      have k := fun g => k (all.2 g)
      refine ⟨⟨nofun, fun g => absurd g h⟩, ⟨nofun, fun g => absurd g k⟩, ⟨fun _ => ?_, fun _ => rfl⟩⟩
      exact ⟨Classical.byContradiction fun n => k fun j b c => n ⟨j, b, c⟩,
        Classical.byContradiction fun n => h fun j b => Classical.byContradiction fun c => n ⟨j, b, c⟩⟩

/-! ### Written as ranges -/

/-- The longest runs of consecutive values from `lo` on that satisfy `P`. -/
def ranges (P : Int → Bool) : Nat → Int → List (Int × Int)
  | 0, _ => []
  | n + 1, lo =>
    if P lo then
      match ranges P n (lo + 1) with
      | (a, b) :: rest => if a = lo + 1 then (lo, b) :: rest else (lo, lo) :: (a, b) :: rest
      | [] => [(lo, lo)]
    else ranges P n (lo + 1)

/-- They cover exactly the values that satisfy `P`. There is a gap between any two of
    them, so none can be made longer. -/
theorem ranges_correct (P : Int → Bool) (n : Nat) (lo : Int) :
    (∀ x, (∃ r ∈ ranges P n lo, r.1 ≤ x ∧ x ≤ r.2) ↔ (lo ≤ x ∧ x < lo + n) ∧ P x) ∧
    (ranges P n lo).Pairwise (fun a b => a.2 + 1 < b.1) ∧
    (∀ r ∈ ranges P n lo, lo ≤ r.1 ∧ r.1 ≤ r.2) := by
  induction n generalizing lo with
  | zero => simp [ranges]; intro x a b; omega
  | succ n ih =>
    obtain ⟨c, g, l⟩ := ih (lo + 1)
    have skip : ∀ x, x ≠ lo → ((lo ≤ x ∧ x < lo + (n + 1 : Nat)) ↔ (lo + 1 ≤ x ∧ x < lo + 1 + n)) := by omega
    simp only [ranges]
    split
    · next h =>
      split
      · next a b rest e =>
        rw [e] at c g l
        have la := l (a, b) (by simp)
        rw [List.pairwise_cons] at g
        split
        · next q =>
          refine ⟨fun x => ?_, ?_, ?_⟩
          · by_cases hx : x = lo
            · subst hx
              exact ⟨fun _ => ⟨by omega, h⟩, fun _ => ⟨(x, b), by simp, by simp only at *; omega⟩⟩
            · rw [skip x hx, ← c x]
              simp only [List.mem_cons, exists_eq_or_imp]
              refine or_congr ?_ Iff.rfl
              omega
          · exact List.pairwise_cons.2 ⟨fun r m => g.1 r m, g.2⟩
          · intro r m
            rcases List.mem_cons.1 m with rfl | m
            · simp only at *; omega
            · have := l r (by simp [m]); omega
        · next q =>
          refine ⟨fun x => ?_, ?_, ?_⟩
          · by_cases hx : x = lo
            · subst hx
              exact ⟨fun _ => ⟨by omega, h⟩, fun _ => ⟨(x, x), by simp, by simp⟩⟩
            · rw [skip x hx, ← c x]
              constructor
              · rintro ⟨r, m, i⟩
                rcases List.mem_cons.1 m with rfl | m
                · simp only at i; omega
                · exact ⟨r, m, i⟩
              · rintro ⟨r, m, i⟩; exact ⟨r, List.mem_cons_of_mem _ m, i⟩
          · refine List.pairwise_cons.2 ⟨fun r m => ?_, List.pairwise_cons.2 g⟩
            rcases List.mem_cons.1 m with rfl | m
            · show lo + 1 < _; have := la.1; simp only at *; omega
            · have := g.1 r m; simp only at *; omega
          · intro r m
            rcases List.mem_cons.1 m with rfl | m
            · simp
            · have := l r m; omega
      · next e =>
        rw [e] at c
        refine ⟨fun x => ?_, by simp, by simp⟩
        by_cases hx : x = lo
        · subst hx; simp [h]; omega
        · rw [skip x hx, ← c x]; simp; omega
    · next h =>
      refine ⟨fun x => ?_, g, fun r m => by have := l r m; omega⟩
      rw [c x]
      by_cases hx : x = lo
      · subst hx; simp [h]
      · rw [skip x hx]

/-- For one input in `lo..hi`: the exact ranges of values for which the program is finite. -/
def finiteRanges (R : Ranges) (p : Stmt) (lo hi : Int) : List (Int × Int) :=
  ranges (fun x => answer2 R p [x] == .finite) (hi - lo + 1).toNat lo

def foreverRanges (R : Ranges) (p : Stmt) (lo hi : Int) : List (Int × Int) :=
  ranges (fun x => answer2 R p [x] == .forever) (hi - lo + 1).toNat lo

/-- **Proof 3, as ranges.** -/
theorem proof3_ranges (R : Ranges) (p : Stmt) (r : Ranged R p) (lo hi x : Int) (h : lo ≤ x ∧ x ≤ hi) :
    ((∃ r ∈ finiteRanges R p lo hi, r.1 ≤ x ∧ x ≤ r.2) ↔ Halts R p (start [x])) ∧
    ((∃ r ∈ foreverRanges R p lo hi, r.1 ≤ x ∧ x ≤ r.2) ↔ ¬ Halts R p (start [x])) := by
  have b : lo ≤ x ∧ x < lo + (hi - lo + 1).toNat := by omega
  unfold finiteRanges foreverRanges
  rw [(ranges_correct _ _ _).1, (ranges_correct _ _ _).1]
  simp only [b, and_self, true_and, beq_iff_eq]
  exact proof2 R p r [x]

/-! ### An example that Lean runs

       splithalt def slide(n: int[0..9]) -> int:
           var x: int[0..9] = n
           while x > 0:
               if x < 5:
                   x = x - 1
               else:
                   x = 5 + (x + 1) % 5
           return x                                                        -/

def slide : Stmt :=
  .seq (.set 1 (.var 0)) (.seq
    (.while (.lt (.num 0) (.var 1))
      (.ite (.lt (.var 1) (.num 5))
        (.set 1 (.bin .sub (.var 1) (.num 1)))
        (.set 1 (.bin .add (.num 5) (.bin .mod (.bin .add (.var 1) (.num 1)) (.num 5))))))
    (.ret (.var 1)))

def slideRanges : Ranges := fun x => if x = 1 then some (0, 9) else none

example : finiteRanges slideRanges slide 0 9 = [(0, 4)] := by decide
example : foreverRanges slideRanges slide 0 9 = [(5, 9)] := by decide

/-! ## Proof 3 without any ranges, for one shape of loop

       while x < c:
           x = x + d

   Here x, c and d can be any integers at all, and the halting inputs are known
   exactly. The same holds for each of the six comparisons. -/

/-- No variable has a range. -/
def free : Ranges := fun _ => none

theorem fits_free (x v) : Fits free x v := by intro r e; cases e

def x : Expr := .var 0
def c : Expr := .var 1
def d : Expr := .var 2

def counter (t : Test) : Stmt := .while t (.set 0 (.bin .add x d))

/-- The loop halts if and only if the test fails after some number of steps. -/
theorem counter_halts (t : Test) (P : Int → Int → Prop) [∀ a b, Decidable (P a b)]
    (test : ∀ s, t.eval s = some (decide (P (s 0) (s 1)))) (s : Store) :
    Halts free (counter t) s ↔ ∃ n : Nat, ¬ P (s 0 + n * s 2) (s 1) := by
  have move : ∀ s, Run free (.set 0 (.bin .add x d)) s (.next (s.put 0 (s 0 + s 2))) := by
    intro s
    have : assign free s 0 (.bin .add x d) = .next (s.put 0 (s 0 + s 2)) := by
      simp [assign, Expr.eval, Op.eval, x, d, fits_free]
    exact this ▸ .set
  constructor
  · rintro ⟨o, h⟩
    obtain ⟨n, k⟩ := trips_of_run h
    clear h
    refine ⟨n, ?_⟩
    induction k with
    | exit e => rw [test] at e; simpa using e
    | error e => rw [test] at e; cases e
    | stop _ r => cases r.unique (move _)
    | @more k s _ _ _ r _ ih =>
      cases r.unique (move _)
      simp only [Store.put, if_true, if_neg (show (1 : Nat) ≠ 0 by decide),
        if_neg (show (2 : Nat) ≠ 0 by decide)] at ih
      rwa [show s 0 + ((k + 1 : Nat) : Int) * s 2 = s 0 + s 2 + (k : Int) * s 2 by
        rw [Int.natCast_add, Int.add_mul]; omega]
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => exact ⟨_, .whileExit (by rw [test]; simpa using h)⟩
    | succ n ih =>
      by_cases p : P (s 0) (s 1)
      · obtain ⟨o, r⟩ := ih (s.put 0 (s 0 + s 2)) (by
          simp only [Store.put, if_true, if_neg (show (1 : Nat) ≠ 0 by decide),
            if_neg (show (2 : Nat) ≠ 0 by decide)]
          rwa [show s 0 + ((n + 1 : Nat) : Int) * s 2 = s 0 + s 2 + (n : Int) * s 2 by
            rw [Int.natCast_add, Int.add_mul]; omega] at h)
        exact ⟨o, .whileMore (by rw [test]; simpa using p) (move s) r⟩
      · exact ⟨_, .whileExit (by rw [test]; simpa using p)⟩

/-- Moving up from below passes every bound. Not moving up never does. -/
theorem climbs (a b e : Int) : (∃ n : Nat, b ≤ a + n * e) ↔ b ≤ a ∨ 0 < e := by
  constructor
  · rintro ⟨n, h⟩
    refine Classical.byContradiction fun g => ?_
    have : (n : Int) * e ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  · intro h
    by_cases g : b ≤ a
    · exact ⟨0, by omega⟩
    · refine ⟨(b - a).toNat, ?_⟩
      have : ((b - a).toNat : Int) * 1 ≤ (b - a).toNat * e := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

theorem falls (a b e : Int) : (∃ n : Nat, a + n * e ≤ b) ↔ a ≤ b ∨ e < 0 := by
  have := climbs (-a) (-b) (-e)
  simp only [Int.mul_neg] at this
  rw [show (∃ n : Nat, a + n * e ≤ b) ↔ ∃ n : Nat, -b ≤ -a + -(n * e) from exists_congr fun n => by omega, this]
  omega

theorem counter_lt (s) : Halts free (counter (.lt x c)) s ↔ s 1 ≤ s 0 ∨ 0 < s 2 := by
  rw [counter_halts _ (· < ·) (fun _ => rfl), ← climbs]; simp only [Int.not_lt]

theorem counter_le (s) : Halts free (counter (.le x c)) s ↔ s 1 < s 0 ∨ 0 < s 2 := by
  rw [counter_halts _ (· ≤ ·) (fun _ => rfl)]; simp only [Int.not_le]; exact climbs (s 0) (s 1 + 1) (s 2)

theorem counter_gt (s) : Halts free (counter (.lt c x)) s ↔ s 0 ≤ s 1 ∨ s 2 < 0 := by
  rw [counter_halts _ (fun a b => b < a) (fun _ => rfl), ← falls]; simp only [Int.not_lt]

theorem counter_ge (s) : Halts free (counter (.le c x)) s ↔ s 0 < s 1 ∨ s 2 < 0 := by
  rw [counter_halts _ (fun a b => b ≤ a) (fun _ => rfl)]; simp only [Int.not_le]
  have := falls (s 0) (s 1 - 1) (s 2)
  rw [show (∃ n : Nat, s 0 + n * s 2 < s 1) ↔ ∃ n : Nat, s 0 + n * s 2 ≤ s 1 - 1 from exists_congr fun n => by omega, this]
  omega

theorem counter_eq (s) : Halts free (counter (.eq x c)) s ↔ s 0 ≠ s 1 ∨ s 2 ≠ 0 := by
  rw [counter_halts _ (· = ·) (fun _ => rfl)]
  constructor
  · rintro ⟨n, h⟩
    refine Classical.byContradiction fun g => h ?_
    rw [show s 2 = 0 by omega, Int.mul_zero]; omega
  · intro h
    by_cases g : s 0 = s 1
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩

/-- `!=` halts only by landing exactly on `c`: the step must point that way and divide the distance. -/
theorem counter_ne (s) : Halts free (counter (.not (.eq x c))) s ↔
    s 0 = s 1 ∨ (s 2 ∣ s 1 - s 0 ∧ (0 < s 2 ∧ s 0 < s 1 ∨ s 2 < 0 ∧ s 1 < s 0)) := by
  rw [counter_halts _ (· ≠ ·) (fun s => by simp [Test.eval, Expr.eval, x, c])]
  simp only [ne_eq, Classical.not_not]
  constructor
  · rintro ⟨n, h⟩
    by_cases g : s 0 = s 1
    · exact .inl g
    · refine .inr ⟨⟨n, by rw [Int.mul_comm]; omega⟩, ?_⟩
      rcases Int.lt_trichotomy (s 2) 0 with e | e | e
      · have : (n : Int) * s 2 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      · rw [e, Int.mul_zero] at h; omega
      · have : 0 ≤ (n : Int) * s 2 := Int.mul_nonneg (by omega) (by omega)
        omega
  · rintro (h | ⟨⟨k, h⟩, g⟩)
    · exact ⟨0, by omega⟩
    · have : 0 ≤ k := by
        refine Classical.byContradiction fun n => ?_
        rcases g with g | g
        · have := Int.mul_neg_of_pos_of_neg g.1 (show k < 0 by omega); omega
        · have := Int.mul_pos_of_neg_of_neg g.1 (show k < 0 by omega); omega
      exact ⟨k.toNat, by rw [Int.toNat_of_nonneg this, Int.mul_comm]; omega⟩

end Raptor

#print axioms Raptor.proof1
#print axioms Raptor.proof2
#print axioms Raptor.proof3
#print axioms Raptor.proof3_ranges
#print axioms Raptor.keyword_correct
#print axioms Raptor.halts_iff_found
#print axioms Raptor.counter_ne
