import Std

/-!
Ordered one-pass iterator lowering. A captured environment is fixed at the
call site. The first model uses total callbacks and compares a fused loop
with separate list operations. A separate model compares a fallible
lazy iterator with its inlined consumer in the presence of observable
state. The last model specializes named callbacks with fixed captures.
No commutativity or associativity is required of the reducer.
-/
namespace Raptor.Functional

/-- A pipeline has an input type and the current item type. -/
inductive Pipe (Env A : Type) : Type → Type 1 where
  | input : Pipe Env A A
  | map {B C : Type} : Pipe Env A B → (Env → B → C) → Pipe Env A C
  | filter {B : Type} : Pipe Env A B → (Env → B → Bool) → Pipe Env A B

variable {Env A B C Acc : Type}

/-- Materialize every intermediate list, in source order. -/
def Pipe.collect {B : Type} (p : Pipe Env A B) (env : Env) (xs : List A) : List B :=
  match p with
  | .input => xs
  | .map prev f => (prev.collect env xs).map (f env)
  | .filter prev f => (prev.collect env xs).filter (f env)

/-- A single row either reaches the consumer or is skipped. -/
def Pipe.row {B : Type} (p : Pipe Env A B) (env : Env) (x : A) : Option B :=
  match p with
  | .input => some x
  | .map prev f => (prev.row env x).map (f env)
  | .filter prev f => (prev.row env x).filter (f env)

theorem fusion (p : Pipe Env A B) (env : Env) (xs : List A) :
    p.collect env xs = xs.filterMap (p.row env) := by
  induction p with
  | input => change xs = xs.filterMap some; simp
  | map prev f ih => rw [Pipe.collect, ih, List.map_filterMap]; rfl
  | filter prev f ih => rw [Pipe.collect, ih, List.filter_filterMap]; rfl

/-- The environment used by two captured functions can be specialized
    into one callback with the same result on all admitted inputs. -/
theorem compose (p : Pipe Env A B) (env : Env) (f : Env → B → C)
    (g : Env → C → Acc) (xs : List A) :
    ((p.map f).map g).collect env xs =
      (p.map (fun e x => g e (f e x))).collect env xs := by
  simp [Pipe.collect, Function.comp_def]

/-- Fold in a single pass over the original input. -/
def loop (p : Pipe Env A B) (env : Env) (step : Env → Acc → B → Acc)
    (seed : Acc) (xs : List A) : Acc :=
  xs.foldl (fun a x =>
    match p.row env x with
    | none => a
    | some y => step env a y) seed

theorem fold_fusion (p : Pipe Env A B) (env : Env)
    (step : Env → Acc → B → Acc) (seed : Acc) (xs : List A) :
    loop p env step seed xs = (p.collect env xs).foldl (step env) seed := by
  rw [fusion]
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p.row env x <;>
      simp only [loop, List.foldl_cons, List.filterMap_cons, hx] at *
    · exact ih seed
    · apply ih

theorem split_ordered (p : Pipe Env A B) (env : Env)
    (step : Env → Acc → B → Acc) (seed : Acc) (xs ys : List A) :
    loop p env step seed (xs ++ ys) =
    loop p env step (loop p env step seed xs) ys := by
  exact List.foldl_append

/-- `stop = true` implements any. `stop = false` implements all.
    The counter measures input rows visited, including skipped rows. -/
def search (stop : Bool) (test : A → Option Bool) : List A → Bool × Nat
  | [] => (!stop, 0)
  | x :: xs =>
    if test x = some stop then (stop, 1)
    else
      let r := search stop test xs
      (r.1, r.2 + 1)

theorem any_fusion (p : Pipe Env A B) (env : Env) (f : Env → B → Bool)
    (xs : List A) :
    (search true (fun x => (p.row env x).map (f env)) xs).1 =
      (p.collect env xs).any (f env) := by
  rw [fusion]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p.row env x with
    | none => simp [search, List.filterMap_cons, hx, ih]
    | some y => cases hy : f env y <;> simp [search, List.filterMap_cons, hx, hy, ih]

theorem all_fusion (p : Pipe Env A B) (env : Env) (f : Env → B → Bool)
    (xs : List A) :
    (search false (fun x => (p.row env x).map (f env)) xs).1 =
      (p.collect env xs).all (f env) := by
  rw [fusion]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : p.row env x with
    | none => simp [search, List.filterMap_cons, hx, ih]
    | some y => cases hy : f env y <;> simp [search, List.filterMap_cons, hx, hy, ih]

/-- The first decisive item determines the result and the exact amount
    of input consumed, independently of the suffix. -/
theorem first_decision (stop : Bool) (test : A → Option Bool)
    (before after : List A) (x : A)
    (miss : ∀ y ∈ before, test y ≠ some stop) (hit : test x = some stop) :
    search stop test (before ++ x :: after) = (stop, before.length + 1) := by
  induction before with
  | nil => simp [search, hit]
  | cons y ys ih =>
    have h := miss y (by simp)
    have tail := ih (fun z hz => miss z (by simp [hz]))
    simp [search, h, tail]

theorem exhausted (stop : Bool) (test : A → Option Bool) (xs : List A)
    (miss : ∀ y ∈ xs, test y ≠ some stop) :
    search stop test xs = (!stop, xs.length) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have h := miss y (by simp)
    have tail := ih (fun z hz => miss z (by simp [hz]))
    simp [search, h, tail]

/-!
Fallible lazy evaluation. A producer sends events in input order to a
consumer. A producer failure terminates the stream. The consumer can stop
early or raise its own error. Observation includes the state at the exit,
so the state may encode a log of which callbacks actually ran.
-/
namespace Lazy

variable {Err State : Type}

/-- The remaining computation is represented by a thunk with a state
    parameter. Skipped inputs produce no item. -/
inductive Stream (State Err B : Type) where
  | done (s : State)
  | failed (s : State) (err : Err)
  | yield (s : State) (item : B) (tail : State → Stream State Err B)

abbrev Produce (State Err A B : Type) :=
  State → A → State × Except Err (Option B)

abbrev Consume (State Err Acc B : Type) :=
  State → Acc → B → State × Except Err (ForInStep Acc)

/-- Pull until the next emitted item, failure or end. -/
def produce (row : Produce State Err A B) :
    List A → State → Stream State Err B
  | [], s => .done s
  | x :: xs, s =>
    match row s x with
    | (t, .error e) => .failed t e
    | (t, .ok none) => produce row xs t
    | (t, .ok (some y)) => .yield t y (produce row xs)

/-- The reference consumer resumes the producer only when needed. -/
def consume (step : Consume State Err Acc B) (acc : Acc)
    (current : Stream State Err B) : State × Except Err Acc :=
  match current with
  | .done s => (s, .ok acc)
  | .failed s e => (s, .error e)
  | .yield s y tail =>
    match step s acc y with
    | (t, .error e) => (t, .error e)
    | (t, .ok (.done a)) => (t, .ok a)
    | (t, .ok (.yield a)) => consume step a (tail t)

/-- The lowered loop carries state and accumulator directly, without
    constructing streams. -/
def singlePass (row : Produce State Err A B) (step : Consume State Err Acc B) :
    List A → State → Acc → State × Except Err Acc
  | [], s, acc => (s, .ok acc)
  | x :: xs, s, acc =>
    match row s x with
    | (t, .error e) => (t, .error e)
    | (t, .ok none) => singlePass row step xs t acc
    | (t, .ok (some y)) =>
      match step t acc y with
      | (u, .error e) => (u, .error e)
      | (u, .ok (.done a)) => (u, .ok a)
      | (u, .ok (.yield a)) => singlePass row step xs u a

theorem inline_iterator (row : Produce State Err A B) (step : Consume State Err Acc B)
    (xs : List A) (s : State) (a : Acc) :
    singlePass row step xs s a = consume step a (produce row xs s) := by
  induction xs generalizing s a with
  | nil => rfl
  | cons x xs ih =>
    rcases hr : row s x with ⟨t,r⟩
    rw [singlePass, produce, hr]
    cases r with
    | error => rfl
    | ok v =>
      cases v with
      | none => exact ih t a
      | some y =>
        simp only [consume]
        rcases hc : step t a y with ⟨u,c⟩
        cases c with
        | error => rfl
        | ok z => cases z with
          | done => rfl
          | yield b => exact ih u b

end Lazy

namespace Specialization

variable {Key State Err : Type}

/-- A call-by-value fragment. A callback receives an argument once.
    A branch executes only the selected arm. -/
inductive Expr (Key A : Type) where
  | literal (x : A)
  | call (k : Key) (arg : Expr Key A)
  | branch (condition : Expr Key A) (test : A → Bool) (yes no : Expr Key A)

abbrev Callback (State Err A : Type) := State → A → State × Except Err A

def eval (lookup : Key → Callback State Err A) :
    Expr Key A → State → State × Except Err A
  | .literal x, s => (s, .ok x)
  | .call k arg, s =>
    match eval lookup arg s with
    | (t, .error e) => (t, .error e)
    | (t, .ok x) => lookup k t x
  | .branch condition test yes no, s =>
    match eval lookup condition s with
    | (t, .error e) => (t, .error e)
    | (t, .ok x) => if test x then eval lookup yes t else eval lookup no t

/-- Bind every callback key to a direct function before evaluation. -/
def specialize (code : Key → Env → Callback State Err A) (env : Env) :
    Expr Key A → Expr (Callback State Err A) A
  | .literal x => .literal x
  | .call k arg => .call (code k env) (specialize code env arg)
  | .branch condition test yes no =>
    .branch (specialize code env condition) test
      (specialize code env yes) (specialize code env no)

/-- Direct calls preserve the returned value or first error and all
    observable state, including an event trace if one is recorded. -/
theorem direct_calls (code : Key → Env → Callback State Err A)
    (env : Env) (program : Expr Key A) :
    eval id (specialize code env program) = eval (fun k => code k env) program := by
  induction program with
  | literal => rfl
  | call k arg ih =>
    funext s
    simp only [specialize, eval, ih, id_eq]
  | branch condition test yes no hc hy hn =>
    funext s
    simp only [specialize, eval, hc, hy, hn]

end Specialization
end Raptor.Functional
