import Std

/-!
The loop vectorizer transposes a block of full rows into lane accumulators.
Each statement's map is pure and already defined on inactive lanes. These
lemmas concern the reduction schedule after that map. They are independent of
the parser, the interval analyzer and the C++ compiler.
-/

namespace Raptor.LoopVector

-- Loads are signed or unsigned according to the physical input ABI. The map
-- uses a signed lane, so an unsigned input requires strictly more bits.
theorem signedLoad {w v : Nat} (x : BitVec w) (h : w ≤ v) :
    (x.signExtend v).toInt = x.toInt :=
  BitVec.toInt_signExtend_of_le h

theorem unsignedLoad {w v : Nat} (x : BitVec w) (h : w < v) :
    (x.setWidth v).toInt = (x.toNat : Int) := by
  have lower := x.isLt
  have upper := Nat.pow_le_pow_right (n:=2) (by decide) (show w + 1 ≤ v by omega)
  rw [Nat.pow_succ] at upper
  have same : (x.setWidth v).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [same]; omega), same]

variable (op : Int → Int → Int)
  (assoc : ∀ a b c, op (op a b) c = op a (op b c))
  (comm : ∀ a b, op a b = op b a)

include assoc comm

theorem swap (x y z : Int) : op (op x y) z = op (op x z) y := by
  rw [assoc, comm y z, ← assoc]

theorem carry (xs : List Int) (acc y : Int) :
    xs.foldl op (op acc y) = op (xs.foldl op acc) y := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [swap op assoc comm, ih]

theorem oneRow (xs ys : List Int) (acc : Int) (h : xs.length = ys.length) :
    (List.zipWith op xs ys).foldl op acc = ys.foldl op (xs.foldl op acc) := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, List.foldl_cons]
      rw [ih ys _ h, ← assoc, carry op assoc comm]

theorem rows (block : List (List Int)) (lanes : List Int) (acc : Int)
    (h : ∀ row ∈ block, row.length = lanes.length) :
    (block.foldl (List.zipWith op) lanes).foldl op acc =
      block.flatten.foldl op (lanes.foldl op acc) := by
  induction block generalizing lanes with
  | nil => rfl
  | cons row rest ih =>
    have he := h row (by simp)
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    rw [ih, oneRow op assoc comm _ _ _ he.symm]
    intro r hr
    simp [he, h r (by simp [hr])]

-- The initial lane seed is zero for addition or the current value for min/max.
-- The scalar tail follows the final horizontal reduction unchanged.
theorem blockTail (width : Nat) (block : List (List Int)) (tail : List Int)
    (acc seed : Int) (hs : op acc seed = acc) (h : ∀ row ∈ block, row.length = width) :
    tail.foldl op ((block.foldl (List.zipWith op) (List.replicate width seed)).foldl op acc)
      = (block.flatten ++ tail).foldl op acc := by
  have init : (List.replicate width seed).foldl op acc = acc := by
    clear h
    induction width with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,hs,ih]
  rw [rows op assoc comm, init, List.foldl_append]
  simpa using h

-- Predication may add copies of a seed which is neutral on the running state.
theorem masks (xs : List Int) (p : Int → Bool) (acc seed : Int) (hs : op acc seed = acc) :
    (xs.map (fun x => if p x then x else seed)).foldl op acc =
      (xs.filter p).foldl op acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x with
    | false => simp [h, hs, ih acc hs]
    | true =>
      have keep : op (op acc x) seed = op acc x := by rw [swap op assoc comm, hs]
      simp [h, ih _ keep]

omit assoc comm in
theorem sumBound (xs : List Int) (step init : Int)
    (bounds : ∀ x ∈ xs, -step ≤ x ∧ x ≤ step) :
    init - xs.length * step ≤ xs.foldl (· + ·) init ∧
      xs.foldl (· + ·) init ≤ init + xs.length * step := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    have hx := bounds x (by simp)
    have ht := ih (init+x) (fun y hy => bounds y (by simp [hy]))
    simp only [List.foldl_cons, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

omit assoc comm in
theorem laneFits (xs : List Int) (step limit : Int)
    (bounds : ∀ x ∈ xs, -step ≤ x ∧ x ≤ step)
    (flush : (xs.length : Int) * step ≤ limit) :
    -limit ≤ xs.foldl (· + ·) 0 ∧ xs.foldl (· + ·) 0 ≤ limit := by
  have h := sumBound xs step 0 bounds
  omega

omit assoc comm in
theorem sumSchedule (w : Nat) (b : List (List Int)) (tail : List Int) (acc : Int)
    (h : ∀ row ∈ b, row.length = w) :
    tail.foldl (· + ·) ((b.foldl (List.zipWith (· + ·)) (List.replicate w 0)).foldl (· + ·) acc)
      = (b.flatten ++ tail).foldl (· + ·) acc :=
  blockTail (· + ·) Int.add_assoc Int.add_comm w b tail acc 0 (by omega) h

omit assoc comm in
theorem minSchedule (w : Nat) (b : List (List Int)) (tail : List Int) (acc : Int)
    (h : ∀ row ∈ b, row.length = w) :
    tail.foldl min ((b.foldl (List.zipWith min) (List.replicate w acc)).foldl min acc)
      = (b.flatten ++ tail).foldl min acc :=
  blockTail min Int.min_assoc Int.min_comm w b tail acc acc (by omega) h

omit assoc comm in
theorem maxSchedule (w : Nat) (b : List (List Int)) (tail : List Int) (acc : Int)
    (h : ∀ row ∈ b, row.length = w) :
    tail.foldl max ((b.foldl (List.zipWith max) (List.replicate w acc)).foldl max acc)
      = (b.flatten ++ tail).foldl max acc :=
  blockTail max Int.max_assoc Int.max_comm w b tail acc acc (by omega) h

end Raptor.LoopVector
