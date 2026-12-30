import Init

/- Checked intervals cover each virtual cell from assignment to final use.
   Reading old operands and committing a new cell have consecutive times.
   All accesses in a parallel group have one common time. -/
namespace Slots
structure Life where
  id : Nat
  slot : Nat
  born : Nat
  last : Nat
  deriving DecidableEq, Repr
def Live (a : Life) (t : Nat) : Prop := a.born ≤ t ∧ t ≤ a.last
def pair (a b : Life) : Bool :=
  decide (a = b ∨ (a.id ≠ b.id ∧
    (a.slot ≠ b.slot ∨ a.last < b.born ∨ b.last < a.born)))
def check (cap : Nat) (ls : List Life) : Bool :=
  ls.all fun a => decide (a.born ≤ a.last ∧ a.slot < cap) && ls.all (pair a)

theorem bound {cap : Nat} {ls : List Life} (ok : check cap ls = true)
    {a : Life} (mem : a ∈ ls) : a.slot < cap := by
  have h := List.all_eq_true.mp ok a mem
  simp only [Bool.and_eq_true] at h
  exact (of_decide_eq_true h.1).2

theorem pair_ok {cap : Nat} {ls : List Life} (ok : check cap ls = true)
    {a b : Life} (ma : a ∈ ls) (mb : b ∈ ls) :
    a = b ∨ (a.id ≠ b.id ∧
    (a.slot ≠ b.slot ∨ a.last < b.born ∨ b.last < a.born)) := by
  have h := List.all_eq_true.mp ok a ma
  simp only [Bool.and_eq_true] at h
  have k := List.all_eq_true.mp h.2 b mb
  exact of_decide_eq_true k

theorem no_alias {cap t : Nat} {ls : List Life} (ok : check cap ls = true)
    {a b : Life} (ma : a ∈ ls) (mb : b ∈ ls) (ha : Live a t) (hb : Live b t)
    (different : a.id ≠ b.id) : a.slot ≠ b.slot := by
  rcases pair_ok ok ma mb with eq | h
  · exact False.elim (different (congrArg Life.id eq))
  · unfold Live at ha hb
    omega

abbrev Mem := Nat → Int
def put (m : Mem) (k : Nat) (v : Int) : Mem := fun i => if i = k then v else m i
def Agrees (ls : List Life) (t : Nat) (logical packed : Mem) : Prop :=
  ∀ a ∈ ls, Live a t → logical a.id = packed a.slot

/- During a write, the virtual map and compact array still agree for
   all live allocations, even when the destination has prior generations. -/
theorem write_preserves {cap t : Nat} {ls : List Life} (ok : check cap ls = true)
    {m p : Mem} (same : Agrees ls t m p) {a : Life} (ma : a ∈ ls)
    (ha : Live a t) (v : Int) :
    Agrees ls t (put m a.id v) (put p a.slot v) := by
  intro b mb hb
  by_cases eq : b.id = a.id
  · have k : b = a := (pair_ok ok mb ma).resolve_right (fun h => h.1 eq)
    subst b
    simp [put]
  · exact (by simp [put, eq, no_alias ok mb ma hb ha eq, same b mb hb])

/- A write at a birth may replace an expired generation immediately.
   Surviving values keep their logical and physical meanings. -/
theorem reuse_preserves {cap t : Nat} {ls : List Life} (ok : check cap ls = true)
    {m p : Mem} (same : Agrees ls t m p) {a : Life} (ma : a ∈ ls)
    (birth : a.born = t + 1) (ha : Live a (t+1))
    (unique : ∀ b ∈ ls, b.born = t + 1 → b = a) (v : Int) :
    Agrees ls (t+1) (put m a.id v) (put p a.slot v) := by
  intro b mb hb
  by_cases eq : b = a
  · subst b
    simp [put]
  · have k : b.id ≠ a.id := ((pair_ok ok mb ma).resolve_left eq).1
    have diff : b.slot ≠ a.slot := no_alias ok mb ma hb ha k
    have before : Live b t := by
      have : b.born ≠ a.born := fun h => eq (unique b mb (h.trans birth))
      unfold Live at hb ⊢
      omega
    simp [put, k, diff, same b mb before]

example : check 1 [⟨0,0,1,4⟩,⟨1,0,5,6⟩,⟨2,0,7,8⟩] = true := by decide
example : check 1 [⟨0,0,1,8⟩,⟨1,0,5,6⟩] = false := by decide

#print axioms bound
#print axioms pair_ok
#print axioms no_alias
#print axioms write_preserves
#print axioms reuse_preserves
end Slots
