import Std

/-!
Independent scan fusion. Each scan owns a state of its own type and takes
a zero-based position and an immutable row as input. The row may hold many
streams, and any number of scans may project the same component. Seeds and
step functions cannot depend on another scan's evolving state.

The lemmas concern total reductions. The recognizer must establish independence
and the native lowering must discharge its arithmetic bounds separately.
-/
namespace Raptor.JoinedLoops

variable {I Row : Type} {State : I → Type}

/-- One loop over the supplied indices. Each source row is shared by all scans. -/
def joined (load : Nat → Row) (step : (i : I) → State i → Nat → Row → State i)
    (seed : (i : I) → State i) (order : List Nat) : (i : I) → State i :=
  order.foldl (fun s k =>
    let row := load k
    fun i => step i (s i) k row) seed

/-- Projecting any scan from the joined traversal gives that scan alone.
    This holds for all index sequences, including every partial prefix. -/
theorem project (load : Nat → Row) (step : (i : I) → State i → Nat → Row → State i)
    (seed : (i : I) → State i) (order : List Nat) (i : I) :
    joined load step seed order i =
      order.foldl (fun s k => step i s k (load k)) (seed i) := by
  induction order generalizing seed with
  | nil => rfl
  | cons k rest ih =>
    exact ih (fun j => step j (seed j) k (load k))

/-- Two independent folds of the very same list need one traversal. -/
theorem share {A B X : Type} (xs : List X) (f : A → X → A) (g : B → X → B)
    (a : A) (b : B) :
    xs.foldl (fun p x => (f p.1 x, g p.2 x)) (a,b) =
      (xs.foldl f a, xs.foldl g b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x rest ih => exact ih (f a x) (g b x)

/-- Two distinct streams can share a trip count after an equality guard. -/
theorem paired {A B X Y : Type} (xs : List X) (ys : List Y)
    (f : A → X → A) (g : B → Y → B) (a : A) (b : B)
    (guard : xs.length = ys.length) :
    (xs.zip ys).foldl (fun p xy => (f p.1 xy.1, g p.2 xy.2)) (a,b) =
      (xs.foldl f a, ys.foldl g b) := by
  induction xs generalizing a b ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp guard.symm
    subst ys
    rfl
  | cons x rest ih =>
    cases ys with
    | nil => simp at guard
    | cons y tail =>
      exact ih tail (f a x) (g b y) (Nat.succ.inj guard)

/-- Full blocks in memory order, then exactly the remaining scalar positions. -/
def indices (n w : Nat) : List Nat :=
  (List.range (n/w)).flatMap (fun b => (List.range w).map (b*w + ·)) ++
    (List.range (n%w)).map (n/w*w + ·)

theorem full (blocks w : Nat) :
    (List.range blocks).flatMap (fun b => (List.range w).map (b*w + ·)) =
      List.range (blocks*w) := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]
    simp

theorem coverage (n w : Nat) : indices n w = List.range n := by
  unfold indices
  rw [full, ← List.range_add, Nat.div_add_mod']

theorem safeLoads (n w : Nat) (length : I → Nat) (guard : ∀ i, length i = n) :
    (indices n w).Nodup ∧ ∀ k ∈ indices n w, ∀ i, k < length i := by
  rw [coverage]
  exact ⟨List.nodup_range, fun k hk i => by rw [guard]; exact List.mem_range.mp hk⟩

/-- For all widths and scan counts the vector windows and tail implement
    the original independent traversals in source order. -/
theorem fused (load : Nat → Row) (step : (i : I) → State i → Nat → Row → State i)
    (seed : (i : I) → State i) (length : I → Nat) (n w : Nat)
    (guard : ∀ i, length i = n) :
    joined load step seed (indices n w) =
      fun i => (List.range (length i)).foldl (fun s k => step i s k (load k)) (seed i) := by
  funext i
  rw [project, coverage, guard]

/-- Independent lane accumulation can change visit order when each
    individual reduction has commuting updates on the admitted rows. -/
theorem permuted (load : Nat → Row) (step : (i : I) → State i → Nat → Row → State i)
    (seed : (i : I) → State i) (n w : Nat) (order : List Nat)
    (schedule : order.Perm (indices n w))
    (commute : ∀ i x, x < n → ∀ y, y < n → ∀ s,
      step i (step i s x (load x)) y (load y) =
        step i (step i s y (load y)) x (load x)) :
    joined load step seed order = joined load step seed (List.range n) := by
  rw [coverage] at schedule
  funext i
  rw [project, project]
  exact schedule.foldl_eq' (fun x hx y hy s =>
    commute i x (List.mem_range.mp (schedule.mem_iff.mp hx)) y
      (List.mem_range.mp (schedule.mem_iff.mp hy)) s) (seed i)

inductive Op where
  | add | minimum | maximum

/-- The optional term encodes a filter. A skipped write leaves the state alone. -/
def update (op : Op) (s : Int) (term : Option Int) : Int :=
  match term with
  | none => s
  | some x =>
    match op with
    | .add => s+x
    | .minimum => min s x
    | .maximum => max s x

theorem commuteUpdate (op : Op) (a b : Option Int) (s : Int) :
    update op (update op s a) b = update op (update op s b) a := by
  cases a <;> cases b <;> cases op <;> simp [update] <;> omega

/-- Concrete filtered sums, minima and maxima, including mixed operations.
    A schedule preserving the element multiset may visit lanes in any order. -/
theorem reductions (load : Nat → Row) (op : I → Op)
    (term : I → Nat → Row → Option Int) (seed : I → Int)
    (length : I → Nat) (n w : Nat) (guard : ∀ i, length i = n)
    (order : List Nat) (schedule : order.Perm (indices n w)) :
    joined (State := fun _ : I => Int) load
      (fun i s k row => update (op i) s (term i k row)) seed order =
      fun i => (List.range (length i)).foldl
        (fun s k => update (op i) s (term i k (load k))) (seed i) := by
  rw [permuted _ _ _ n w _ schedule (fun i x _ y _ s => commuteUpdate (op i) _ _ s)]
  funext i
  rw [project, guard]

#print axioms reductions
#print axioms share
#print axioms paired
#print axioms safeLoads
#print axioms fused
#print axioms permuted
end Raptor.JoinedLoops
