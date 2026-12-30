import Init

/- Correctness of the collision-free classifier used in core/bytes/classify.js.
   The table is a mathematical function. Machine encoding and lowering are
   checked separately by differential tests. -/
namespace Raptor.ByteScan

def slot (width i : Nat) (keys : List Nat) : Nat :=
  match keys with
  | [] => i ^^^ 1
  | x :: xs => if x % width = i then x else slot width i xs

def UniqueKeys (width : Nat) (keys : List Nat) : Prop :=
  ∀ x ∈ keys, ∀ y ∈ keys, x % width = y % width → x = y

theorem empty_misses (width x : Nat) (hw : width = 64 ∨ width = 128) :
    (x % width ^^^ 1) ≠ x := by
  have absent : ∀ i : Fin width, (i.val ^^^ 1) % width ≠ i.val := by
    rcases hw with rfl | rfl <;> decide
  intro eq
  exact absent ⟨x % width, Nat.mod_lt x (by omega)⟩ (congrArg (fun k => k % width) eq)

theorem exact_lookup (width x : Nat) (keys : List Nat)
    (hw : width = 64 ∨ width = 128) (hu : UniqueKeys width keys) :
    slot width (x % width) keys = x ↔ x ∈ keys := by
  induction keys with
  | nil => simp [slot, empty_misses width x hw]
  | cons a rest ih =>
    have unique : UniqueKeys width rest :=
      fun i hi j hj => hu i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    simp only [slot, List.mem_cons]
    split
    · rename_i h
      constructor
      · exact fun e => Or.inl e.symm
      · intro hx
        exact hu a (by simp) x (by simpa using hx) h
    · rename_i h
      have ne : x ≠ a := by intro e; exact h (congrArg (fun k => k % width) e.symm)
      simp [ih unique, ne]

def count (p : Nat → Prop) [DecidablePred p] : List Nat → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

theorem scan_correct (width : Nat) (keys bytes : List Nat)
    (hw : width = 64 ∨ width = 128) (hu : UniqueKeys width keys) :
    count (fun x => slot width (x % width) keys = x) bytes =
    count (fun x => x ∈ keys) bytes := by
  induction bytes with
  | nil => rfl
  | cons a xs ih =>
    simp only [count, ih]
    simp only [exact_lookup width a keys hw hu]

end Raptor.ByteScan
