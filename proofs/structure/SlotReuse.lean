import Std

/-!
# Storage reuse in the checked native path

The model starts after the escape analysis of `certified/src/slots.js`.
Each admitted local has an inclusive interval of top-level statement positions.
All accesses, including those in nested control flow, must fall in that interval.
The owner remains allocated throughout the function. The proofs apply to any
eligible slot selected by the best-fit scan. They do not certify the frontend's
lifetime analysis or the C++ allocator.
-/

namespace Raptor.SlotReuse

structure Local where
  kind : String
  size : Nat
  first : Nat
  last : Nat
  positive : 0 < size
  ordered : first ≤ last

def Live (x : Local) (t : Nat) := x.first ≤ t ∧ t ≤ x.last

def Fits (owner x : Local) := x.kind = owner.kind ∧ x.size ≤ owner.size

/-- List the slot's assignments in reverse chronological order. Retain the
owner for the physical size and type, updating only the last-use position. -/
inductive Chain (owner : Local) : Nat → List Local → Prop where
  | initial : Chain owner owner.last [owner]
  | reuse {last xs} (prior : Chain owner last xs) (x : Local)
      (dead : last < x.first) (fits : Fits owner x) :
      Chain owner x.last (x :: xs)

theorem invariant {owner : Local} {last : Nat} {xs : List Local}
    (h : Chain owner last xs) :
    (∀ x ∈ xs, Fits owner x ∧ x.last ≤ last) ∧
    xs.Pairwise (fun later earlier => earlier.last < later.first) := by
  induction h with
  | initial => simp [Fits]
  | reuse prior x dead fits ih =>
    obtain ⟨bounds, apart⟩ := ih
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨fits, Nat.le_refl _⟩
      · obtain ⟨ok, bound⟩ := bounds y hy
        exact ⟨ok, Nat.le_trans bound (Nat.le_trans (Nat.le_of_lt dead) x.ordered)⟩
    · exact List.pairwise_cons.mpr ⟨fun y hy => Nat.lt_of_le_of_lt (bounds y hy).2 dead, apart⟩

/-- Live variables assigned to one slot cannot alias at any position.
A strict inequality is essential when the initializer reads a previous local. -/
theorem exclusive {owner : Local} {last : Nat} {xs : List Local}
    (h : Chain owner last xs) (t : Nat) :
    xs.Pairwise (fun x y => ¬(Live x t ∧ Live y t)) := by
  apply (invariant h).2.imp
  intro x y separated both
  exact Nat.not_lt_of_ge (Nat.le_trans both.1.1 both.2.2) separated

theorem inBounds {owner x : Local} {last i : Nat} {xs : List Local}
    (h : Chain owner last xs) (member : x ∈ xs) (index : i < x.size) :
    x.kind = owner.kind ∧ i < owner.size := by
  obtain ⟨same, capacity⟩ := ((invariant h).1 x member).1
  exact ⟨same, Nat.lt_of_lt_of_le index capacity⟩

/-- Size in bytes is bounded for an arbitrary element-width table. -/
theorem capacityBytes {owner x : Local} {last : Nat} {xs : List Local}
    (h : Chain owner last xs) (member : x ∈ xs) (bytes : String → Nat) :
    x.size * bytes x.kind ≤ owner.size * bytes owner.kind := by
  obtain ⟨same, capacity⟩ := ((invariant h).1 x member).1
  rw [same]
  exact Nat.mul_le_mul_right _ capacity

/-- Reassigning this storage cannot change the value of an earlier
local that still has an allowed access. -/
theorem noEarlierAccess {owner : Local} {last : Nat} {xs : List Local}
    (h : Chain owner last xs) {x y : Local} (dead : last < x.first)
    (member : y ∈ xs) {t : Nat} (reassigned : x.first ≤ t) :
    ¬ Live y t := by
  intro earlier
  have bound := ((invariant h).1 y member).2
  exact Nat.not_lt_of_ge (Nat.le_trans reassigned (Nat.le_trans earlier.2 bound)) dead

/-! ## Selecting a slot

A candidate carries its own history proof. The executable choice scans the
slot list from left to right and keeps the first smallest eligible owner.
The size comparison always uses the original capacity.
-/

structure Slot where
  owner : Local
  last : Nat
  history : List Local
  valid : Chain owner last history

def Eligible (x : Local) (s : Slot) :=
  s.last < x.first ∧ x.kind = s.owner.kind ∧ x.size ≤ s.owner.size

instance (x : Local) (s : Slot) : Decidable (Eligible x s) := by
  unfold Eligible
  infer_instance

def consider (x : Local) (best : Option Slot) (s : Slot) : Option Slot :=
  if Eligible x s then
    match best with
    | none => some s
    | some old => if s.owner.size < old.owner.size then some s else best
  else best

def Wins (x : Local) (seen : List Slot) (best : Option Slot) : Prop :=
  match best with
  | none => ∀ s ∈ seen, ¬Eligible x s
  | some b => b ∈ seen ∧ Eligible x b ∧
      ∀ s ∈ seen, Eligible x s → b.owner.size ≤ s.owner.size

theorem consider_correct {x : Local} {seen : List Slot} {best : Option Slot}
    (prior : Wins x seen best) (s : Slot) : Wins x (s :: seen) (consider x best s) := by
  cases best with
  | none =>
    by_cases h : Eligible x s
    · simp only [consider, if_pos h, Wins]
      refine ⟨List.mem_cons_self, h, ?_⟩
      intro t ht et
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Nat.le_refl _
      · exact False.elim (prior t ht et)
    · simp [consider, h, Wins] at prior ⊢
      exact prior
  | some b =>
    simp only [Wins] at prior
    obtain ⟨mem, ok, bound⟩ := prior
    by_cases h : Eligible x s
    · by_cases k : s.owner.size < b.owner.size
      · simp only [consider, if_pos h, if_pos k, Wins]
        refine ⟨List.mem_cons_self, h, ?_⟩
        intro t ht et
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_of_lt k) (bound t ht et)
      · simp only [consider, if_pos h, if_neg k, Wins]
        refine ⟨List.mem_cons_of_mem _ mem, ok, ?_⟩
        intro t ht et
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_of_not_lt k
        · exact bound t ht et
    · simp only [consider, if_neg h, Wins]
      refine ⟨List.mem_cons_of_mem _ mem, ok, ?_⟩
      intro t ht et
      rcases List.mem_cons.mp ht with rfl | ht
      · exact False.elim (h et)
      · exact bound t ht et

theorem minimal (x : Local) (slots : List Slot) :
    Wins x slots (slots.foldl (consider x) none) := by
  have scan : ∀ (todo seen : List Slot) (b : Option Slot), Wins x seen b →
      Wins x (todo.reverse ++ seen) (todo.foldl (consider x) b) := by
    intro todo
    induction todo with
    | nil => simp
    | cons s todo ih =>
      intro seen b good
      simpa using ih (s :: seen) (consider x b s) (consider_correct good s)
  have h := scan slots [] none (by simp [Wins])
  cases result : slots.foldl (consider x) none <;> simpa [Wins, result] using h

theorem selectedChain {x : Local} {slots : List Slot} {s : Slot}
    (selected : slots.foldl (consider x) none = some s) :
    Chain s.owner x.last (x :: s.history) := by
  have h := minimal x slots
  rw [selected] at h
  exact .reuse s.valid x h.2.1.1 h.2.1.2

/-! ## Reinitialization

Use a total function as backing storage. A logical read is checked against
the new length. A store outside that length leaves the backing array intact.
The `inBounds` result above justifies each admitted physical read or write.
-/

variable {α : Type}

def fill (old : Nat → α) (size : Nat) (value : α) : Nat → α :=
  fun i => if i < size then value else old i

def read (data : Nat → α) (size i : Nat) : Option α :=
  if i < size then some (data i) else none

def write (size : Nat) (data : Nat → α) (w : Nat × α) : Nat → α :=
  fun i => if w.1 < size ∧ i = w.1 then w.2 else data i

theorem frame (old : Nat → α) (size i : Nat) (value : α) (outside : size ≤ i) :
    fill old size value i = old i := by
  simp [fill, Nat.not_lt_of_ge outside]

theorem matchingCell (size : Nat) (writes : List (Nat × α)) (i : Nat)
    (a b : Nat → α) (same : a i = b i) :
    writes.foldl (write size) a i = writes.foldl (write size) b i := by
  induction writes generalizing a b with
  | nil => exact same
  | cons w ws ih =>
    simp only [List.foldl_cons]
    apply ih
    simp [write, same]

/-- Every legal read after initialization and a sequence of stores agrees
with fresh storage. An index in the unused suffix still fails its check. -/
theorem freshRead (old : Nat → α) (size : Nat) (value : α)
    (writes : List (Nat × α)) (i : Nat) :
    read (writes.foldl (write size) (fill old size value)) size i =
      read (writes.foldl (write size) (fun _ => value)) size i := by
  unfold read
  split
  · rename_i inside
    exact congrArg some (matchingCell size writes i _ _ (by simp [fill, inside]))
  · rfl

/-- A blank allocation need not be filled if every observed index has
already been written. The guarantee is per index, for any prior contents. -/
theorem blankRead (a b : Nat → α) (size i : Nat)
    (writes : List (Nat × α)) (initialized : ∃ v, (i,v) ∈ writes) :
    read (writes.foldl (write size) a) size i =
      read (writes.foldl (write size) b) size i := by
  by_cases hi : i < size
  · simp only [read, if_pos hi]
    apply congrArg some
    induction writes generalizing a b with
    | nil => simp at initialized
    | cons w ws ih =>
      obtain ⟨v, hv⟩ := initialized
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hv with h | h
      · subst w
        apply matchingCell
        simp [write, hi]
      · exact ih _ _ ⟨v, h⟩
  · simp [read, hi]

#print axioms minimal
#print axioms selectedChain
#print axioms invariant
#print axioms exclusive
#print axioms capacityBytes
#print axioms freshRead
#print axioms blankRead

end Raptor.SlotReuse
