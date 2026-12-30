import Std
namespace Raptor.NeutralPrefix

/-- A parenthesis walk is valid if no prefix, including the empty prefix,
    takes the current depth below zero. The byte classifier maps all
    other bytes to zero. -/
def safeFrom (depth : Int) : List Int → Prop
  | [] => depth ≥ 0
  | x :: xs => depth ≥ 0 ∧ safeFrom (depth + x) xs

theorem safeStart (depth : Int) (xs : List Int) :
    safeFrom depth xs → depth ≥ 0 := by
  cases xs with
  | nil => exact fun h => h
  | cons x xs => exact fun h => h.1

theorem neutralAppend (depth : Int) (pre suffix : List Int)
    (neutral : ∀ x ∈ pre, x = 0) :
    safeFrom depth (pre ++ suffix) ↔ safeFrom depth suffix := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    have xzero : x = 0 := neutral x (by simp)
    have tailZero : ∀ y ∈ xs, y = 0 := by
      intro y hy
      exact neutral y (by simp [hy])
    subst x
    simp only [List.cons_append, safeFrom, Int.add_zero]
    rw [ih tailZero]
    constructor
    · exact And.right
    · intro h
      exact ⟨safeStart depth suffix h, h⟩

theorem firstCloseInvalid (suffix : List Int) :
    ¬ safeFrom 0 ((-1) :: suffix) := by
  intro h
  have hneg := safeStart (0 + (-1)) suffix h.2
  omega

theorem neutralFirstClose (pre suffix : List Int)
    (neutral : ∀ x ∈ pre, x = 0) :
    ¬ safeFrom 0 (pre ++ (-1) :: suffix) := by
  rw [neutralAppend 0 pre ((-1) :: suffix) neutral]
  exact firstCloseInvalid suffix

theorem neutralSum (pre suffix : List Int)
    (neutral : ∀ x ∈ pre, x = 0) :
    (pre ++ suffix).sum = suffix.sum := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    have xzero : x = 0 := neutral x (by simp)
    have tailZero : ∀ y ∈ xs, y = 0 := by
      intro y hy
      exact neutral y (by simp [hy])
    simp [xzero, ih tailZero]

#print axioms neutralAppend
#print axioms neutralFirstClose
#print axioms neutralSum
end Raptor.NeutralPrefix
