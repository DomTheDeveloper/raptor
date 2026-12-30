import Init

namespace Raptor.ColumnBlocks

/-- The first and last stores can overlap the aligned body. -/
def start (n off s : Nat) : Prop :=
  s = 0 ∨ (∃ j : Nat, s = off + 8*j ∧ s ≤ n-8) ∨ s = n-8

theorem safe {n off s lane : Nat} (hn : 8 ≤ n) (hs : start n off s)
    (hl : lane < 8) : s + lane < n := by
  rcases hs with rfl | ⟨_, _, h⟩ | rfl <;> omega

theorem cover {n off i : Nat} (hn : 8 ≤ n) (ho : off < 8) (hi : i < n) :
    ∃ s, start n off s ∧ s ≤ i ∧ i < s+8 := by
  by_cases head : i < off
  · exact ⟨0, Or.inl rfl, by omega, by omega⟩
  by_cases tail : n-8 ≤ i
  · exact ⟨n-8, Or.inr (Or.inr rfl), tail, by omega⟩
  let j := (i-off)/8
  have h : off + 8*j ≤ i ∧ i < off + 8*j + 8 := by unfold j; omega
  exact ⟨off+8*j, Or.inr (Or.inl ⟨j, rfl, by omega⟩), h⟩

variable {α : Type}

/-- Inputs are immutable and disjoint from the output, so the answer at
each index is independent of the previous stores. -/
def store (answer old : Nat → α) (s i : Nat) : α :=
  if s ≤ i ∧ i < s+8 then answer i else old i

theorem writes (answer old : Nat → α) (blocks : List Nat) (i : Nat) :
    (blocks.foldl (store answer) old) i = answer i ↔
    old i = answer i ∨ ∃ s ∈ blocks, s ≤ i ∧ i < s+8 := by
  induction blocks generalizing old with
  | nil => simp
  | cons s blocks ih =>
    rw [List.foldl_cons, ih]
    by_cases h : s ≤ i ∧ i < s+8
    · simp [store, h]
    · simp [store, h]

/-- Any order and any repetitions produce exactly the requested rows,
and no elements outside those rows are modified. -/
theorem complete (answer old : Nat → α) (blocks : List Nat)
    {n off : Nat} (hn : 8 ≤ n) (ho : off < 8)
    (schedule : ∀ s, s ∈ blocks ↔ start n off s) (i : Nat) :
    (blocks.foldl (store answer) old) i = if i < n then answer i else old i := by
  split
  next hi =>
    obtain ⟨s, hs, h⟩ := cover hn ho hi
    exact (writes answer old blocks i).mpr (Or.inr ⟨s, (schedule s).mpr hs, h⟩)
  next hi =>
    have none : ∀ s ∈ blocks, ¬ (s ≤ i ∧ i < s+8) := by
      intro s hs h
      have := safe (lane := i-s) hn ((schedule s).mp hs) (by omega)
      omega
    clear schedule
    induction blocks generalizing old with
    | nil => rfl
    | cons s blocks ih =>
      rw [List.foldl_cons, ih _ (fun u hu => none u (List.mem_cons_of_mem _ hu))]
      exact if_neg (none s (by simp))

/-- The upper lanes may have any result. Applying the low mask to the
repacked saturating sum yields the original branch, for any lane width. -/
theorem low_sat (x y upper bits : Nat) :
    let lo := x % 2^bits + y % 2^bits
    ((min lo (2^bits-1) + 2^bits * upper) &&& (2^bits-1)) =
      if lo > 2^bits-1 then 2^bits-1 else lo := by
  intro lo
  have pos : 0 < 2^bits := Nat.two_pow_pos _
  have small : min lo (2^bits-1) < 2^bits :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  split
  · exact Nat.min_eq_right (by omega)
  · exact Nat.min_eq_left (by omega)

#print axioms low_sat
#print axioms safe
#print axioms cover
#print axioms writes
#print axioms complete
end Raptor.ColumnBlocks
