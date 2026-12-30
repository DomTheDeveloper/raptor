/-
The rules behind the sum of the elements of an array in src/relations.js, and what of it is
still to come while a loop goes over the array. A loop comes to each place once at most, in any
order: its places are a list without repeats. `come f ps` adds f up over the places ps.
-/
namespace Sums

/-- The element at a place. Outside the array it counts as 0. -/
def at_ (a : List Int) (i : Nat) : Int := a[i]?.getD 0

/-- What the places ps still bring. -/
def come (f : Nat → Int) (ps : List Nat) : Int := (ps.map f).sum

/-! A put, a new array, and the limits of a sum. -/

theorem sum_put (a : List Int) (i : Nat) (v : Int) (h : i < a.length) : (a.set i v).sum + a[i] = a.sum + v := by
  induction a generalizing i with
  | nil => simp at h
  | cons x a ih =>
    cases i with
    | zero => simp; omega
    | succ i => have := ih i (by simpa using h); simp; omega

/-- What one element gives and another gets leaves the sum as it is. -/
theorem sum_move (a : List Int) (i j : Nat) (x : Int) (h : i < a.length) (k : j < a.length) :
    ((a.set i (a[i] - x)).set j ((a.set i (a[i] - x))[j]'(by simpa using k) + x)).sum = a.sum := by
  have p := sum_put a i (a[i] - x) h
  have q := sum_put (a.set i (a[i] - x)) j ((a.set i (a[i] - x))[j]'(by simpa using k) + x) (by simpa using k)
  omega

theorem sum_new (n : Nat) (v : Int) : (List.replicate n v).sum = n * v := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Int.natCast_succ, Int.add_mul]; omega

theorem sum_least (a : List Int) (low : Int) (h : ∀ x ∈ a, low ≤ x) : a.length * low ≤ a.sum := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have := ih fun y m => h y (List.mem_cons_of_mem _ m); have := h x List.mem_cons_self
    rw [List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul]; omega

theorem sum_most (a : List Int) (high : Int) (h : ∀ x ∈ a, x ≤ high) : a.sum ≤ a.length * high := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have := ih fun y m => h y (List.mem_cons_of_mem _ m); have := h x List.mem_cons_self
    rw [List.sum_cons, List.length_cons, Int.natCast_succ, Int.add_mul]; omega

/-! What is still to come. -/

/-- A trip takes the element of its own place away. -/
theorem come_trip (f : Nat → Int) (p : Nat) (ps : List Nat) : come f ps = come f (p :: ps) - f p := by simp [come]; omega

/-- Behind the last place nothing is left. -/
theorem come_end (f : Nat → Int) : come f [] = 0 := rfl

theorem come_floor (f : Nat → Int) (ps : List Nat) (h : ∀ p ∈ ps, 0 ≤ f p) : 0 ≤ come f ps := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih =>
    have := ih fun q m => h q (List.mem_cons_of_mem _ m); have := h p List.mem_cons_self
    have := come_trip f p ps; omega

/-- The element of this trip is one of those to come. -/
theorem come_here (f : Nat → Int) (p : Nat) (ps : List Nat) (h : ∀ q ∈ ps, 0 ≤ f q) : f p ≤ come f (p :: ps) := by
  have := come_floor f ps h; have := come_trip f p ps; omega

theorem come_perm (f : Nat → Int) {ps qs : List Nat} (h : ps.Perm qs) : come f ps = come f qs := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [come, List.map_cons, List.sum_cons] at *; omega
  | swap x y l => simp only [come, List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

/-- Some of the places bring no more than all of them, if nothing is below 0. -/
theorem come_part (f : Nat → Int) (ps qs : List Nat) (once : ps.Nodup) (sub : ∀ p ∈ ps, p ∈ qs) (h : ∀ q ∈ qs, 0 ≤ f q) :
    come f ps ≤ come f qs := by
  induction ps generalizing qs with
  | nil => exact come_floor f qs h
  | cons p ps ih =>
    have ⟨new, once⟩ := List.nodup_cons.mp once
    have m := sub p List.mem_cons_self
    have e := come_perm f (List.perm_cons_erase m)
    have := ih (qs.erase p) once
      (fun q k => (List.mem_erase_of_ne (fun e : q = p => new (by rw [← e]; exact k))).mpr (sub q (List.mem_cons_of_mem _ k)))
      (fun q k => h q (List.mem_of_mem_erase k))
    have := come_trip f p ps; have := come_trip f p (qs.erase p); omega

theorem places (a : List Int) : (List.range a.length).map (at_ a) = a := by
  apply List.ext_getElem (by simp); intro i h k; simp [at_, k]

/-- A loop over every place starts with the whole sum. -/
theorem come_all (a : List Int) (ps : List Nat) (h : ps.Perm (List.range a.length)) : come (at_ a) ps = a.sum := by
  rw [come_perm _ h, come, places]

theorem at_floor (a : List Int) (h : ∀ x ∈ a, 0 ≤ x) (i : Nat) : 0 ≤ at_ a i := by
  unfold at_; cases e : a[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? e)

/-- A loop over some of the places starts with no more than the whole sum. -/
theorem come_some (a : List Int) (ps : List Nat) (once : ps.Nodup) (inside : ∀ p ∈ ps, p < a.length) (h : ∀ x ∈ a, 0 ≤ x) :
    come (at_ a) ps ≤ a.sum := by
  rw [← come_all a _ (List.Perm.refl _)]
  exact come_part _ _ _ once (fun p m => List.mem_range.mpr (inside p m)) fun q _ => at_floor a h q

/-- No element is above the sum of all, if none is below 0. -/
theorem one_of_all (a : List Int) (i : Nat) (h : i < a.length) (k : ∀ x ∈ a, 0 ≤ x) : a[i] ≤ a.sum := by
  have := come_some a [i] (by simp) (by simpa using h) k; simpa [come, at_, h] using this

/-! The loops inside. Trip k of the outer loop makes `made k` trips inside, never more than its element. -/

theorem inner_paid (f : Nat → Int) (made : Nat → Int) (ps : List Nat) (h : ∀ p ∈ ps, made p ≤ f p) : come made ps ≤ come f ps := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih =>
    have := ih fun q m => h q (List.mem_cons_of_mem _ m); have := h p List.mem_cons_self
    have := come_trip f p ps; have := come_trip made p ps; omega

/-- So a list that starts empty and gets one element in each of them has room for the sum. -/
theorem inner_fits (a : List Int) (ps : List Nat) (made : Nat → Int) (room : Int) (once : ps.Nodup) (inside : ∀ p ∈ ps, p < a.length)
    (floor : ∀ x ∈ a, 0 ≤ x) (h : ∀ p ∈ ps, made p ≤ at_ a p) (r : a.sum ≤ room) : come made ps ≤ room :=
  Int.le_trans (inner_paid _ _ ps h) (Int.le_trans (come_some a ps once inside floor) r)

/-- Counting: each x adds one at its own place, so all counts together are as many as there are x. -/
theorem counts (xs : List Nat) (n : Nat) (h : ∀ x ∈ xs, x < n) :
    (xs.foldl (fun a x => a.set x (at_ a x + 1)) (List.replicate n 0)).sum = xs.length := by
  have go : ∀ (xs : List Nat) (a : List Int), (∀ x ∈ xs, x < a.length) →
      (xs.foldl (fun a x => a.set x (at_ a x + 1)) a).sum = a.sum + xs.length := by
    intro xs; induction xs with
    | nil => intro a _; simp
    | cons x xs ih =>
      intro a h
      have b := h x List.mem_cons_self
      have p := sum_put a x (at_ a x + 1) b
      have e : at_ a x = a[x] := by simp [at_, b]
      rw [List.foldl_cons, ih _ (by intro y m; simpa using h y (List.mem_cons_of_mem _ m)), List.length_cons]
      omega
  rw [go xs _ (by simpa using h), sum_new]; simp

/-! How many of the elements that pass a test are still to come. f is one for such a place and zero for any other. -/

theorem come_room (f : Nat → Int) (ps : List Nat) (h : ∀ p ∈ ps, f p ≤ 1) : come f ps ≤ ps.length := by
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p ps ih =>
    have := ih fun q m => h q (List.mem_cons_of_mem _ m); have := h p List.mem_cons_self
    have := come_trip f p ps; rw [List.length_cons]; omega

/-- The places that a loop leaves out hide no more than one each. -/
theorem left_out (f : Nat → Int) (ps qs : List Nat) (once : ps.Nodup) (sub : ∀ p ∈ ps, p ∈ qs) (h : ∀ q ∈ qs, f q ≤ 1) :
    come f qs ≤ come f ps + (qs.length - ps.length) := by
  have := come_part (fun p => 1 - f p) ps qs once sub fun q m => by have := h q m; omega
  have e : ∀ l : List Nat, come (fun p => 1 - f p) l = l.length - come f l := by
    intro l; induction l with
    | nil => rfl
    | cons p l ih => have := come_trip f p l; have := come_trip (fun p => 1 - f p) p l; simp only [List.length_cons] at *; omega
  have := e ps; have := e qs; omega

/-- A search that takes every place that passes finds one, if there is one: from u = none on, u stays empty only
    as long as no place passed, and in the end nothing is left. -/
theorem search_finds (f : Nat → Int) (ps : List Nat) (some : 0 < come f ps) : ∃ p ∈ ps, 0 < f p := by
  induction ps with
  | nil => simp [come] at some
  | cons p ps ih =>
    by_cases h : 0 < f p
    · exact ⟨p, List.mem_cons_self, h⟩
    · have := come_trip f p ps
      have ⟨q, m, k⟩ := ih (by omega); exact ⟨q, List.mem_cons_of_mem _ m, k⟩

/-- The same as a number, as the checker keeps it: size * (u - none) + what is to come never falls below what was there. -/
theorem search_keeps (size none u v here left all : Int) (k : size * (u - none) + (here + left) ≥ all) (room : all ≤ size) (up : none < v) (l : 0 ≤ left) (s : 0 ≤ size) :
    size * (v - none) + left ≥ all ∧ (here = 0 → size * (u - none) + left ≥ all) := by
  constructor
  · have : size * 1 ≤ size * (v - none) := Int.mul_le_mul_of_nonneg_left (by omega) s
    omega
  · intro z; omega

#print axioms sum_put
#print axioms sum_move
#print axioms sum_new
#print axioms sum_least
#print axioms sum_most
#print axioms come_trip
#print axioms come_end
#print axioms come_floor
#print axioms come_here
#print axioms come_perm
#print axioms come_part
#print axioms come_all
#print axioms come_some
#print axioms one_of_all
#print axioms inner_paid
#print axioms inner_fits
#print axioms counts
#print axioms come_room
#print axioms left_out
#print axioms search_finds
#print axioms search_keeps
end Sums
