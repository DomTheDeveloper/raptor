import Init

namespace Kernel

abbrev Row := Int × Int

/-- Total semantic projection. Theorems valid and mapped_valid establish that
    every lookup in a matched index range returns a genuine element. -/
def atI (xs : List Int) (i : Nat) : Int := (xs[i]?).getD 0

def aligned (xs : List Row) (f : Nat → Int) : List Int :=
  (List.range xs.length).map f

theorem valid {α : Type} {xs : List α} {i : Nat}
    (h : i ∈ List.range xs.length) : ∃ r, xs[i]? = some r := by
  exact ⟨xs[i]'(List.mem_range.mp h), List.getElem?_eq_getElem (List.mem_range.mp h)⟩

theorem mapped_valid {xs : List Row} {i : Nat} (f : Row → Int)
    (h : i ∈ List.range xs.length) :
    ∃ r, xs[i]? = some r ∧ (xs.map f)[i]? = some (f r) := by
  obtain ⟨r, hr⟩ := valid h
  exact ⟨r, hr, by rw [List.getElem?_map, hr]; rfl⟩

theorem read {xs : List Row} {i : Nat} {r : Row} (f : Row → Int)
    (h : xs[i]? = some r) : atI (xs.map f) i = f r := by
  unfold atI
  rw [List.getElem?_map, h]
  rfl

theorem align {xs : List Row} {f : Nat → Int} {g : Row → Int}
    (h : ∀ i : Nat, ∀ r : Row, xs[i]? = some r → f i = g r) :
    aligned xs f = xs.map g := by
  unfold aligned
  apply List.ext_getElem (by simp)
  intro i hl hr
  rw [List.getElem_map, List.getElem_range, List.getElem_map]
  exact h i _ (List.getElem?_eq_getElem (by simpa using hr))

theorem stream_from (xs : List Row) (f : Row → Int) (z : Int) :
    xs.foldl (fun s r => s + f r) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Int.add_assoc]

theorem stream (xs : List Row) (f : Row → Int) :
    xs.foldl (fun s r => s + f r) (0:Int) = (xs.map f).sum := by
  rw [stream_from, Int.zero_add]

theorem acc_bound (xs : List Row) (f : Row → Int) (M : Nat)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M) : (xs.map f).sum.natAbs ≤ M * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := term x (by simp)
    have ht := ih (fun r hr => term r (List.mem_cons_of_mem x hr))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)

theorem acc_safe (xs : List Row) (f : Row → Int) (M N : Nat)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M) (len : xs.length ≤ N)
    (cap : M * N < 2^127) : (xs.map f).sum.natAbs < 2^127 := by
  exact Nat.lt_of_le_of_lt (Nat.le_trans (acc_bound xs f M term) (Nat.mul_le_mul_left M len)) cap

/-- Every prefix sum is safe under one input envelope. -/
theorem prefix_safe (xs : List Row) (f : Row → Int) (M N : Nat)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M) (len : xs.length ≤ N)
    (cap : M * N < 2^127) (k : Nat) :
    ((xs.take k).foldl (fun s r => s + f r) (0:Int)).natAbs < 2^127 := by
  rw [stream]
  apply acc_safe _ f M N (fun r hr => term r (List.mem_of_mem_take hr)) _ cap
  rw [List.length_take]
  exact Nat.le_trans (Nat.min_le_right _ _) len

/-- Balanced remainder models a signed 128-bit result. -/
def signed128 (a : Int) := a.bmod (2^128 : Nat)

theorem exact128 (a : Int) (h : a.natAbs < 2^127) : signed128 a = a := by
  unfold signed128 Int.bmod
  dsimp only
  split <;> omega

theorem wrapped_from (xs : List Row) (f : Row → Int) (M : Nat) (z : Int)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M)
    (room : z.natAbs + M * xs.length < 2^127) :
    xs.foldl (fun s r => signed128 (s + signed128 (f r))) z =
      xs.foldl (fun s r => s + f r) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ] at room
    have hx := term x (by simp)
    have ha := Int.natAbs_add_le z (f x)
    rw [List.foldl_cons, List.foldl_cons, exact128 (f x) (by omega),
        exact128 (z + f x) (by omega)]
    exact ih _ (fun r hr => term r (List.mem_cons_of_mem x hr)) (by omega)

theorem wrapped (xs : List Row) (f : Row → Int) (M N : Nat)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M) (len : xs.length ≤ N)
    (cap : M * N < 2^127) :
    xs.foldl (fun s r => signed128 (s + signed128 (f r))) (0:Int) =
      (xs.map f).sum := by
  have hm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left M len) cap
  rw [wrapped_from xs f M 0 term (by simpa using hm), stream]

end Kernel

namespace Kernel

theorem sq (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem bm {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x*y).natAbs ≤ a*b := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

theorem ba {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x+y).natAbs ≤ a+b :=
  Nat.le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx hy)

theorem bs {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x-y).natAbs ≤ a+b :=
  Nat.le_trans (Int.natAbs_sub_le x y) (Nat.add_le_add hx hy)

theorem prefixes (xs : List Row) (f : Row → Int) (M C : Nat)
    (term : ∀ r ∈ xs, (f r).natAbs ≤ M) (cap : M * xs.length < C) (k : Nat) :
    ((xs.take k).foldl (fun s r => s + f r) (0:Int)).natAbs < C := by
  rw [stream]
  apply Nat.lt_of_le_of_lt (acc_bound _ f M (fun r hr => term r (List.mem_of_mem_take hr)))
  apply Nat.lt_of_le_of_lt _ cap
  rw [List.length_take]
  exact Nat.mul_le_mul_left M (Nat.min_le_right _ _)

theorem constantFold (xs : List Row) (z : Int) :
    (xs.map (fun _ => z)).sum = Int.ofNat xs.length * z := by
  induction xs with
  | nil => simp
  | cons x rs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    change z + (rs.length : Int)*z = ((rs.length : Int) + 1)*z
    grind

end Kernel

namespace Kernel

def splitSum (xs : List Int) : Int :=
  if _h : xs.length < 2 then xs.sum
  else
    let m := xs.length / 2
    splitSum (xs.take m) + splitSum (xs.drop m)
termination_by xs.length
decreasing_by
  all_goals simp <;> omega

theorem split_correct (xs : List Int) : splitSum xs = xs.sum := by
  induction xs using splitSum.induct with
  | case1 xs h => rw [splitSum, dif_pos h]
  | case2 xs h m a b =>
    rw [splitSum, dif_neg h]
    dsimp only
    rw [a,b,← List.sum_append,List.take_append_drop]

end Kernel
