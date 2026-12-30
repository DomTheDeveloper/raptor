import Std

/-!
A value semantics for the straight-line pure call planner in width.js.
An invocation is specialized to the caller's operand references. Its body
can emit arbitrarily many new nodes, invoke other helpers, return an alias
or return a constant. The memo table is shared across activations.

This models a single evaluation of a plan, universally quantified over input
values. Interval facts about actual operands come from the arithmetic proof.
The translation to the model, rejection of effects and cycles, and the C++
backend are outside this theorem.
-/

namespace Raptor.CallPlan

structure Bounds where
  lo : Int
  hi : Int
  nonzero : Bool

def Bounds.has (b : Bounds) (v : Int) : Prop :=
  b.lo ≤ v ∧ v ≤ b.hi ∧ (b.nonzero = true → v ≠ 0)

/-- Normalize constant-on-left comparisons by reversing the operator.
Domain endpoints, floors/ceilings and recorded under/over checks are ge/le.
A nonzero requirement is ne 0. Conjunctions are lists of these atoms. -/
inductive Guard where
  | lt | le | gt | ge | eq | ne

structure Test where
  op : Guard
  limit : Int

def Test.holds (t : Test) (v : Int) : Prop :=
  match t.op with
  | .lt => v < t.limit
  | .le => v ≤ t.limit
  | .gt => v > t.limit
  | .ge => v ≥ t.limit
  | .eq => v = t.limit
  | .ne => v ≠ t.limit

def Test.check (t : Test) (b : Bounds) : Bool :=
  match t.op with
  | .lt => decide (b.hi < t.limit)
  | .le => decide (b.hi ≤ t.limit)
  | .gt => decide (b.lo > t.limit)
  | .ge => decide (b.lo ≥ t.limit)
  | .eq => decide (b.lo = t.limit ∧ b.hi = t.limit)
  | .ne => decide (b.hi < t.limit ∨ b.lo > t.limit ∨ (t.limit = 0 ∧ b.nonzero = true))

theorem Test.sound {t : Test} {b : Bounds} {v : Int}
    (hv : b.has v) (ht : t.check b = true) : t.holds v := by
  obtain ⟨lo, hi, nz⟩ := hv
  cases t with
  | mk op k =>
    cases op <;> simp only [check, holds, decide_eq_true_eq] at *
    all_goals first | omega | rcases ht with h | h | ⟨rfl, h⟩ <;> first | omega | exact nz h

inductive Ref where
  | input (i : Nat)
  | literal (x : Int)
  | node (i : Nat)
  deriving DecidableEq

structure DAG where
  input : Nat → Int
  size : Nat
  nodes : Nat → Int

def DAG.read (d : DAG) : Ref → Int
  | .input i => d.input i
  | .literal x => x
  | .node i => d.nodes i

def DAG.live (d : DAG) : Ref → Prop
  | .node i => i < d.size
  | _ => True

def DAG.Extends (d e : DAG) : Prop :=
  ∀ r, d.live r → e.live r ∧ e.read r = d.read r

theorem DAG.Extends.refl (d : DAG) : d.Extends d := fun _ h => ⟨h, rfl⟩

theorem DAG.Extends.trans {d e f : DAG} (h : d.Extends e) (g : e.Extends f) :
    d.Extends f := by
  intro r hr
  obtain ⟨he, eq⟩ := h r hr
  obtain ⟨hf, eq'⟩ := g r he
  exact ⟨hf, eq'.trans eq⟩

def DAG.push (d : DAG) (x : Int) : DAG :=
  ⟨d.input, d.size + 1, fun i => if i = d.size then x else d.nodes i⟩

theorem DAG.push_extends (d : DAG) (x : Int) : d.Extends (d.push x) := by
  intro r h
  cases r with
  | node i =>
    change i < d.size at h
    simp [push, live, read, Nat.ne_of_lt h, Nat.lt_succ_of_lt h]
  | _ => exact ⟨trivial, rfl⟩

/-- Operations and helper names inhabit disjoint tables. Argument order is
part of the key, even for commutative operations. -/
inductive Target where
  | helper (name : String)
  | op (name : String)
  deriving DecidableEq

structure Key where
  target : Target
  refs : List Ref
  deriving DecidableEq

def Key.live (k : Key) (d : DAG) := ∀ r ∈ k.refs, d.live r
def Key.args (k : Key) (d : DAG) := k.refs.map d.read

theorem Key.persist {k : Key} {d e : DAG} (h : k.live d) (g : d.Extends e) :
    k.live e ∧ k.args e = k.args d := by
  refine ⟨fun r hr => (g r (h r hr)).1, ?_⟩
  apply List.map_congr_left
  exact fun r hr => (g r (h r hr)).2

/-- A partial denotation can model failure. Equal arguments give the same
answer for a given target. No global state or caller frame is in scope. -/
abbrev Sem := Target → List Int → Option Int
abbrev Memo := Key → Option Ref

structure State where
  dag : DAG
  memo : Memo

def State.valid (s : State) (E : Sem) :=
  ∀ k r, s.memo k = some r →
    k.live s.dag ∧ s.dag.live r ∧ E k.target (k.args s.dag) = some (s.dag.read r)

def State.emit (s : State) (x : Int) : State := ⟨s.dag.push x, s.memo⟩

theorem State.emit_valid {s : State} {E : Sem} (h : s.valid E) (x : Int) :
    (s.emit x).valid E := by
  intro k r hit
  obtain ⟨hk, hr, eval⟩ := h k r hit
  have g := s.dag.push_extends x
  obtain ⟨hk', args⟩ := Key.persist hk g
  obtain ⟨hr', val⟩ := g r hr
  refine ⟨hk', hr', ?_⟩
  simp only [emit, args, val, eval]

def State.save (s : State) (k : Key) (r : Ref) : State :=
  ⟨s.dag, fun k' => if k' = k then some r else s.memo k'⟩

theorem State.save_valid {s : State} {E : Sem} {k : Key} {r : Ref}
    (h : s.valid E) (hk : k.live s.dag) (hr : s.dag.live r)
    (he : E k.target (k.args s.dag) = some (s.dag.read r)) :
    (s.save k r).valid E := by
  intro j v hit
  by_cases eq : j = k
  · subst j
    have : r = v := by simpa [save] using hit
    subst v
    exact ⟨hk, hr, he⟩
  · exact h j v (by simpa [save, eq] using hit)

structure Actual where
  ref : Ref
  bounds : Bounds

abbrev Checks := List (List Test)

def Actual.valid (a : Actual) (d : DAG) :=
  d.live a.ref ∧ a.bounds.has (d.read a.ref)

def ValidArgs (d : DAG) (as : List Actual) := ∀ a ∈ as, a.valid d

def admits : Checks → List Actual → Bool
  | [], [] => true
  | ts :: cs, a :: rest => ts.all (fun t => t.check a.bounds) && admits cs rest
  | _, _ => false

def Satisfies : Checks → List Int → Prop
  | [], [] => True
  | ts :: cs, x :: xs => (∀ t ∈ ts, t.holds x) ∧ Satisfies cs xs
  | _, _ => False

def key (f : Target) (as : List Actual) : Key := ⟨f, as.map Actual.ref⟩

theorem ValidArgs.live {as : List Actual} {d : DAG} (h : ValidArgs d as) (f : Target) :
    (key f as).live d := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact (h a ha).1

theorem admits_sound {d : DAG} {as : List Actual} {cs : Checks}
    (f : Target) (h : ValidArgs d as) (ok : admits cs as = true) :
    Satisfies cs ((key f as).args d) := by
  induction cs generalizing as with
  | nil =>
    cases as with
    | nil => trivial
    | cons => simp [admits] at ok
  | cons ts cs ih =>
    cases as with
    | nil => simp [admits] at ok
    | cons a rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
      constructor
      · intro t ht
        exact Test.sound (h a (by simp)).2 (List.all_eq_true.mp head t ht)
      · exact ih (fun b hb => h b (by simp [hb])) tail

/-- Evaluation of a specialized subplan may decline. Whenever it succeeds,
the source also succeeds, the output is live, and all old references and
the meaning of the memo survive. -/
abbrev Plan := State → Option (Ref × State)
abbrev Body := List Ref → Plan

structure Sound (E : Sem) (s : State) (expected : Option Int) (r : Ref) (u : State) : Prop where
  extendsDag : s.dag.Extends u.dag
  valid : u.valid E
  live : u.dag.live r
  agrees : expected = some (u.dag.read r)

def Correct (E : Sem) (s : State) (p : Plan) (expected : Option Int) :=
  ∀ r u, p s = some (r, u) → Sound E s expected r u

def aliasRef (r : Ref) : Plan := fun s => some (r, s)

theorem alias_correct {E : Sem} {s : State} {r : Ref}
    (h : s.valid E) (hr : s.dag.live r) :
    Correct E s (aliasRef r) (some (s.dag.read r)) := by
  intro v u run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
  exact ⟨DAG.Extends.refl _, h, hr, rfl⟩

/-- A fresh node records the concrete value of an operation. To instantiate
this rule for a machine instruction, supply its arithmetic agreement. -/
def emit (x : Int) : Plan := fun s => some (.node s.dag.size, s.emit x)

theorem emit_correct {E : Sem} {s : State} {x : Int} {expected : Option Int}
    (h : s.valid E) (eq : expected = some x) :
    Correct E s (emit x) expected := by
  intro v u run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj run)
  refine ⟨s.dag.push_extends x, State.emit_valid h x, Nat.lt_succ_self _, ?_⟩
  simpa [State.emit, DAG.push, DAG.read] using eq

/-- Only the ordered operands are passed as the callee's initial frame.
Call-site checks run even on a hit. A miss installs the result in the
*returned* state, retaining entries added by inner calls. -/
def invoke (f : Target) (cs : Checks) (as : List Actual) (body : Body) : Plan :=
  fun s =>
    let k := key f as
    if admits cs as then
      match s.memo k with
      | some r => some (r, s)
      | none => do
        let (r, u) ← body k.refs s
        return (r, u.save k r)
    else none

theorem invoke_sound {E : Sem} {s : State} {as : List Actual} {cs : Checks}
    {f : Target} {body : Body}
    (hs : s.valid E) (ha : ValidArgs s.dag as)
    (hb : s.memo (key f as) = none → Satisfies cs ((key f as).args s.dag) →
      Correct E s (body (key f as).refs) (E f ((key f as).args s.dag))) :
    Correct E s (invoke f cs as body) (E f ((key f as).args s.dag)) ∧
    (∀ r u, invoke f cs as body s = some (r, u) →
      Satisfies cs ((key f as).args s.dag) ∧ u.memo (key f as) = some r) := by
  by_cases ok : admits cs as = true
  · have guards := admits_sound f ha ok
    cases hit : s.memo (key f as) with
    | some old =>
      obtain ⟨_, live, eq⟩ := hs _ _ hit
      constructor <;> intro r u run <;>
        simp [invoke, ok, hit] at run <;> obtain ⟨rfl, rfl⟩ := run
      · exact ⟨DAG.Extends.refl _, hs, live, eq⟩
      · exact ⟨guards, hit⟩
    | none =>
      cases step : body (key f as).refs s with
      | none =>
        constructor <;> intro r u run <;> simp [invoke, ok, hit, step] at run
      | some pair =>
        obtain ⟨v, t⟩ := pair
        have sound := hb hit guards v t step
        obtain ⟨hk, args⟩ := Key.persist (ValidArgs.live ha f) sound.extendsDag
        have saved := State.save_valid sound.valid hk sound.live (by
          rw [args]
          exact sound.agrees)
        constructor <;> intro r u run <;>
          simp [invoke, ok, hit, step] at run <;> obtain ⟨rfl, rfl⟩ := run
        · exact ⟨sound.extendsDag, saved, sound.live, sound.agrees⟩
        · exact ⟨guards, by simp [State.save]⟩
  · constructor <;> intro r u run <;> simp [invoke, ok] at run

/-- The same operand identities at another site allow reuse regardless of
the new interval annotations. The new checks still have veto power. -/
theorem reuse {E : Sem} {s : State} {as bs : List Actual} {cs : Checks}
    {f : Target} {r : Ref}
    (hs : s.valid E) (ha : ValidArgs s.dag bs)
    (hit : s.memo (key f as) = some r)
    (same : as.map Actual.ref = bs.map Actual.ref) (body : Body) :
    (admits cs bs = true →
      invoke f cs bs body s = some (r, s) ∧
      Satisfies cs ((key f bs).args s.dag) ∧
      E f ((key f bs).args s.dag) = some (s.dag.read r)) ∧
    (admits cs bs = false → invoke f cs bs body s = none) := by
  have eq : key f as = key f bs := by simp [key, same]
  rw [eq] at hit
  constructor
  · intro ok
    exact ⟨by simp [invoke, ok, hit], admits_sound f ha ok, (hs _ _ hit).2.2⟩
  · intro failed
    simp [invoke, failed]

/-- A frame is a positional list after source name resolution. On assigning
a local, subsequent references can use the newly bound slot. Saved frames
keep referring to the old operands. -/
def Frame (d : DAG) (refs : List Ref) (vals : List Int) :=
  (∀ r ∈ refs, d.live r) ∧ refs.map d.read = vals

theorem Frame.keep {d e : DAG} {rs : List Ref} {vs : List Int}
    (h : Frame d rs vs) (g : d.Extends e) : Frame e rs vs := by
  refine ⟨fun r hr => (g r (h.1 r hr)).1, ?_⟩
  apply Eq.trans _ h.2
  apply List.map_congr_left
  exact fun r hr => (g r (h.1 r hr)).2

theorem Frame.bind {d : DAG} {rs : List Ref} {vs : List Int} {r : Ref}
    (h : Frame d rs vs) (live : d.live r) :
    Frame d (r :: rs) (d.read r :: vs) := by
  constructor
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact live
    · exact h.1 v hm
  · simp [h.2]

theorem fresh_frames {E : Sem} {s t : State} {as : List Actual} {cs : Checks}
    {f : Target} {body : Body} {r : Ref} {outer : List Ref} {values : List Int}
    (hs : s.valid E) (ha : ValidArgs s.dag as) (caller : Frame s.dag outer values)
    (hb : s.memo (key f as) = none → Satisfies cs ((key f as).args s.dag) →
      Correct E s (body (key f as).refs) (E f ((key f as).args s.dag)))
    (run : invoke f cs as body s = some (r, t)) :
    Frame t.dag outer values ∧
    Frame t.dag (key f as).refs ((key f as).args s.dag) ∧
    Frame t.dag (r :: outer) (t.dag.read r :: values) := by
  have sound := (invoke_sound hs ha hb).1 _ _ run
  have localArgs : Frame s.dag (key f as).refs ((key f as).args s.dag) :=
    ⟨ValidArgs.live ha f, rfl⟩
  have preserved := caller.keep sound.extendsDag
  exact ⟨preserved, localArgs.keep sound.extendsDag, preserved.bind sound.live⟩

def bindResult (p : Plan) (next : Ref → Plan) : Plan := fun s => do
  let (r, u) ← p s
  next r u

/-- A finite expansion certificate. Leaves are references or individually
verified arithmetic steps. A bind composes an expression with the rest of
its frame. A miss requires a derivation at the actual arguments. A hit uses
the cache invariant and needs no body proof. The denotation E uses unbounded
integers and is fixed for the entire expansion. -/
inductive Derivation (E : Sem) : State → Plan → Option Int → Prop where
  | read {s : State} {r : Ref} (live : s.dag.live r) :
      Derivation E s (aliasRef r) (some (s.dag.read r))
  | arithmetic {s : State} {x : Int} {v : Option Int} (eq : v = some x) :
      Derivation E s (emit x) v
  | bind {s : State} {p : Plan} {next : Ref → Plan}
      {v : Option Int} {cont : Int → Option Int}
      (first : Derivation E s p v)
      (rest : ∀ r t, p s = some (r, t) → Sound E s v r t →
        Derivation E t (next r) (cont (t.dag.read r))) :
      Derivation E s (bindResult p next) (v.bind cont)
  | call {s : State} {as : List Actual} {cs : Checks} {f : Target} {body : Body}
      (args : ValidArgs s.dag as)
      (callee : s.memo (key f as) = none → Satisfies cs ((key f as).args s.dag) →
        Derivation E s (body (key f as).refs) (E f ((key f as).args s.dag))) :
      Derivation E s (invoke f cs as body) (E f ((key f as).args s.dag))

theorem Derivation.sound {E : Sem} {s : State} {p : Plan} {v : Option Int}
    (proof : Derivation E s p v) (valid : s.valid E) : Correct E s p v := by
  induction proof with
  | read live => exact alias_correct valid live
  | arithmetic eq => exact emit_correct valid eq
  | call args _ ih => exact (invoke_sound valid args (fun miss h => ih miss h valid)).1
  | @bind s p next v cont _ _ first rest =>
    intro r u run
    cases step : p s with
    | none => simp [bindResult, step] at run
    | some pair =>
      obtain ⟨a, t⟩ := pair
      have ha := first valid a t step
      have ht := rest a t step ha ha.valid r u (by simpa [bindResult, step] using run)
      refine ⟨DAG.Extends.trans ha.extendsDag ht.extendsDag, ht.valid, ht.live, ?_⟩
      rw [ha.agrees]
      exact ht.agrees

def initial (inputs : Nat → Int) : State :=
  ⟨⟨inputs, 0, fun _ => 0⟩, fun _ => none⟩

/-- From an empty DAG and empty cache, every successful certified expansion
computes the uncached source result. Each saved intermediate call still
denotes its own source result in the final graph. -/
theorem whole_plan {E : Sem} {inputs : Nat → Int} {p : Plan} {v : Option Int}
    {r : Ref} {t : State}
    (proof : Derivation E (initial inputs) p v)
    (run : p (initial inputs) = some (r, t)) :
    v = some (t.dag.read r) ∧ t.dag.live r ∧ t.valid E := by
  have empty : (initial inputs).valid E := by
    intro k a hit
    cases hit
  have h := proof.sound empty r t run
  exact ⟨h.agrees, h.live, h.valid⟩

/-! Regression: a repeated helper application must share the first node.
The second body deliberately declines, so success genuinely requires a hit.
A tighter bound at that same site must nevertheless reject the plan. -/
namespace Regression

private def inc : Target := .helper "inc"
private def actuals : List Actual := [⟨.input 0, ⟨0, 255, false⟩⟩]
private def guards : Checks := [[⟨.ge, 0⟩, ⟨.le, 255⟩]]
private def semantics : Sem := fun f xs =>
  if f = inc then
    match xs with
    | [x] => some (x + 1)
    | _ => none
  else none

private def firstBody (x : Int) : Body := fun _ => emit (x + 1)
private def twice (x : Int) (checks : Checks) : Plan :=
  bindResult (invoke inc guards actuals (firstBody x))
    (fun _ => invoke inc checks actuals (fun _ _ => none))

private def observe (x : Int) (cs : Checks) : Option (Int × Nat) := do
  let (r, t) ← twice x cs (initial (fun _ => x))
  return (t.dag.read r, t.dag.size)

example (x : Int) : observe x guards = some (x + 1, 1) := by rfl
example (x : Int) : observe x [[⟨.lt, 255⟩]] = none := by rfl
example (x : Int) : observe x [] = none := by rfl

example (x : Int) (lo : 0 ≤ x) (hi : x ≤ 255) :
    Derivation semantics (initial (fun _ => x)) (twice x guards) (some (x + 1)) := by
  have ha : ValidArgs (initial (fun _ => x)).dag actuals := by
    intro a h
    simp [actuals] at h
    subst a
    exact ⟨trivial, lo, hi, by simp⟩
  unfold twice
  refine Derivation.bind (v := some (x + 1)) (cont := fun _ => some (x + 1)) ?_ ?_
  · exact Derivation.call ha (fun _ _ => .arithmetic rfl)
  · intro r t step _
    change some (_, _) = some (r, t) at step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj step)
    refine Derivation.call ?_ ?_
    · intro a h
      simp [actuals] at h
      subst a
      exact ⟨trivial, lo, hi, by simp⟩
    · intro miss
      change some _ = none at miss
      cases miss

end Regression

#print axioms admits_sound
#print axioms invoke_sound
#print axioms reuse
#print axioms fresh_frames
#print axioms whole_plan

end Raptor.CallPlan
