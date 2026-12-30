/-!
# Calls inside calls

The rules in relations.js for functions that call themselves anywhere: inside
an argument, in a test, or several times. A body is a tree. It either returns,
or makes a call and goes on with the result, whatever that is.
-/
set_option autoImplicit false
namespace Calls
universe u v
variable {α : Type u} {β : Type v}

inductive Body (α : Type u) (β : Type v) where
  | ret (value : β)
  | call (arg : α) (next : β → Body α β)

/-- The function `f` runs this body to its end and gives `v`. An endless run has no such proof. -/
inductive Run (f : α → Body α β) : Body α β → β → Prop where
  | ret (v : β) : Run f (.ret v) v
  | call {a : α} {k : β → Body α β} {r v : β} : Run f (f a) r → Run f (k r) v → Run f (.call a k) v

def Halts (f : α → Body α β) (x : α) : Prop := ∃ v, Run f (f x) v

/-- What each return must show, if the result of every call may be trusted to keep the promise `P`. -/
def Keeps (P : α → β → Prop) (x : α) : Body α β → Prop
  | .ret v => P x v
  | .call a k => ∀ r, P a r → Keeps P x (k r)

/-- A promise that is proved while assuming it of the function's own calls holds for every run that returns. -/
theorem promise {P : α → β → Prop} {f : α → Body α β} (h : ∀ x, Keeps P x (f x))
    {x : α} {v : β} (run : Run f (f x) v) : P x v := by
  suffices all : ∀ b v, Run f b v → ∀ x, Keeps P x b → P x v from all _ _ run x (h x)
  intro b v run
  induction run with
  | ret v => intro x k; exact k
  | call _ _ first rest => intro x k; exact rest x (k _ (first _ (h _)))

/-- Every call has an admitted argument that is lower than `x`. Results may use the promise. -/
def Lowers (D : α → Prop) (P : α → β → Prop) (lower : α → α → Prop) (x : α) : Body α β → Prop
  | .ret _ => True
  | .call a k => D a ∧ lower a x ∧ ∀ r, P a r → Lowers D P lower x (k r)

/-- If every call lowers a measure that cannot fall forever, every admitted input returns. -/
theorem falls {D : α → Prop} {P : α → β → Prop} {f : α → Body α β} {lower : α → α → Prop}
    (wf : WellFounded lower) (keeps : ∀ x, Keeps P x (f x)) (lowers : ∀ x, D x → Lowers D P lower x (f x)) :
    ∀ x, D x → Halts f x := by
  intro x
  induction x using wf.induction with
  | _ x ih =>
    intro dx
    have go : ∀ b, Lowers D P lower x b → ∃ v, Run f b v := by
      intro b
      induction b with
      | ret v => intro _; exact ⟨v, .ret v⟩
      | call a k next =>
        intro ⟨da, la, rest⟩
        obtain ⟨r, hr⟩ := ih a la da
        obtain ⟨v, hv⟩ := next r (rest r (promise keeps hr))
        exact ⟨v, .call hr hv⟩
    exact go _ (lowers x dx)

/-- Every path makes a call that stays in the case `C` before it can return. -/
def Stuck (C : α → Prop) (P : α → β → Prop) : Body α β → Prop
  | .ret _ => False
  | .call a k => C a ∨ ∀ r, P a r → Stuck C P (k r)

/-- If every run of a case must first finish another call of the same case, none of them returns. -/
theorem same_case {C : α → Prop} {P : α → β → Prop} {f : α → Body α β}
    (keeps : ∀ x, Keeps P x (f x)) (stuck : ∀ x, C x → Stuck C P (f x)) :
    ∀ x, C x → ¬ Halts f x := by
  intro x cx ⟨v, run⟩
  suffices all : ∀ b v, Run f b v → ¬ Stuck C P b from all _ _ run (stuck x cx)
  intro b v run
  induction run with
  | ret v => exact fun h => h
  | call first _ one rest =>
    intro h
    cases h with
    | inl ca => exact one (stuck _ ca)
    | inr h => exact rest (h _ (promise keeps first))

/-! ## The two claims with a condition

`somehalt def f ... when D` claims `∀ x, D x → Halts f x`, which is what `falls` gives.
`splithalt` also claims that no other input returns. -/

/-- A checked `splithalt` condition is exact: it holds for the inputs that halt and for no others. -/
theorem split_exact {D : α → Prop} {f : α → Body α β} (inside : ∀ x, D x → Halts f x)
    (outside : ∀ x, ¬ D x → ¬ Halts f x) : ∀ x, Halts f x ↔ D x :=
  fun x => ⟨fun h => Classical.byContradiction fun no => outside x no h, inside x⟩

/-- Zero calls itself, and every other number calls the number below it. -/
def Slide : Nat → Body Nat Nat
  | 0 => .call 0 .ret
  | n + 1 => .call n .ret

/-- Why `Lowers` asks that a call stays in the case. Under the condition `x > 0` every call of
    `Slide` goes to a smaller number, and still no input returns, because the calls leave the case. -/
theorem leaving : (∀ x, x > 0 → Lowers (fun _ => True) (fun _ _ => True) (· < ·) x (Slide x)) ∧
    ∀ x, ¬ Halts Slide x := by
  constructor
  · intro x hx
    cases x with
    | zero => exact absurd hx (Nat.lt_irrefl 0)
    | succ n => exact ⟨trivial, Nat.lt_succ_self n, fun _ _ => trivial⟩
  · intro x
    refine same_case (C := fun _ => True) (P := fun _ _ => True) ?_ ?_ x trivial
    · intro x; cases x <;> exact fun _ _ => trivial
    · intro x _; cases x <;> exact .inl trivial

/-- The measure is a list of integers, always of the same length. Some entry falls and was at least
`floor`, and no entry before it rises. Those earlier entries may fall too, and need no floor. -/
def Falls (floor : Int) : List Int → List Int → Prop
  | b :: bs, a :: as => (b < a ∧ floor ≤ a ∧ bs.length = as.length) ∨ (b ≤ a ∧ Falls floor bs as)
  | _, _ => False

theorem same_length {floor : Int} : ∀ {l m : List Int}, Falls floor l m → l.length = m.length
  | [], _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, .inl h => by simp [h.2.2]
  | _ :: _, _ :: _, .inr h => by simp [same_length h.2]

/-- Such a list cannot fall forever, whatever its length. -/
theorem list_wf (floor : Int) : WellFounded (Falls floor) := by
  refine ⟨fun l => ?_⟩
  suffices h : ∀ n (l : List Int), l.length = n → Acc (Falls floor) l from h _ l rfl
  intro n
  induction n with
  | zero =>
    intro l h
    cases l with
    | nil => exact ⟨_, fun b hb => by cases b <;> exact hb.elim⟩
    | cons => simp at h
  | succ n ih =>
    -- Only the height above the floor counts.
    have go : ∀ m : Nat, ∀ as, Acc (Falls floor) as → as.length = n →
        ∀ a : Int, (a - floor + 1).toNat = m → Acc (Falls floor) (a :: as) := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m low =>
        intro as acc
        induction acc with
        | intro as _ step =>
          intro len a ha
          refine ⟨_, fun l hl => ?_⟩
          cases l with
          | nil => exact hl.elim
          | cons b bs =>
            have size : bs.length = n := by have := same_length hl; simp at this; omega
            by_cases lt : (b - floor + 1).toNat < m
            · exact low _ lt bs (ih bs size) size b rfl
            · cases hl with
              | inl h => exact absurd h.1 (by omega)
              | inr h => exact step bs h.2 size b (by omega)
    intro l h
    cases l with
    | nil => simp at h
    | cons a as => exact go _ as (ih as (by simpa using h)) (by simpa using h) a rfl

/-! ## The last trip

A loop runs `step` while `test` holds. A trip after which the test surely fails
was the last one, so it needs neither the invariant nor a fall. This is how
`break` is proved. -/
inductive Ends {σ : Type u} (test : σ → Prop) (step : σ → σ) : σ → Prop where
  | done {s : σ} : ¬ test s → Ends test step s
  | trip {s : σ} : test s → Ends test step (step s) → Ends test step s

theorem last_trip {σ : Type u} {test : σ → Prop} {step : σ → σ} {inv : σ → Prop} {lower : σ → σ → Prop}
    (wf : WellFounded lower)
    (trip : ∀ s, inv s → test s → test (step s) → inv (step s) ∧ lower (step s) s) :
    ∀ s, inv s → Ends test step s := by
  intro s
  induction s using wf.induction with
  | _ s ih =>
    intro i
    by_cases t : test s
    · by_cases n : test (step s)
      · obtain ⟨i', l⟩ := trip s i t n
        exact .trip t (ih _ l i')
      · exact .trip t (.done n)
    · exact .done t

#print axioms promise
#print axioms falls
#print axioms same_case
#print axioms split_exact
#print axioms leaving
#print axioms list_wf
#print axioms last_trip
end Calls
