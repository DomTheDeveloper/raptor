import Std

/-! Sound interval checks for the scalar schedule in certified/src/chip.js.
The graph lemmas assume that the exposed transitions and weights are valid.
The source extractor and generation of Verilog remain outside this proof. -/
namespace Raptor.ChipBounds

structure Box where
  lo : Int
  hi : Int

def Contains (r : Box) (x : Int) := r.lo ≤ x ∧ x ≤ r.hi

def Safe (r : Box) := -2^63 ≤ r.lo ∧ r.hi < 2^63

inductive Op where
  | add | sub | smaller | larger | diff | lt | eq

def applyOp (op : Op) (x y : Int) : Int :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .smaller => min x y
  | .larger => max x y
  | .diff => max x y - min x y
  | .lt => if x < y then 1 else 0
  | .eq => if x = y then 1 else 0

def infer (op : Op) (a b : Box) : Box :=
  match op with
  | .add => ⟨a.lo+b.lo, a.hi+b.hi⟩
  | .sub => ⟨a.lo-b.hi, a.hi-b.lo⟩
  | .smaller => ⟨min a.lo b.lo, min a.hi b.hi⟩
  | .larger => ⟨max a.lo b.lo, max a.hi b.hi⟩
  | .diff => ⟨0, max (a.hi-b.lo) (b.hi-a.lo)⟩
  | .lt | .eq => ⟨0,1⟩

theorem scalar (op : Op) (hx : Contains a x) (hy : Contains b y) :
    Contains (infer op a b) (applyOp op x y) := by
  unfold Contains at *
  cases op <;> simp only [infer,applyOp] <;> (try split) <;> omega

theorem fits (held : Contains box v) (ok : Safe box) :
    -2^63 ≤ v ∧ v < 2^63 := by
  unfold Contains at held
  unfold Safe at ok
  omega

theorem identical (v : Int) : Contains ⟨0,0⟩ (applyOp .sub v v) := by
  simp [Contains,applyOp]

theorem symmetric (op : Op) (h : op ≠ .lt ∧ op ≠ .sub) (x y : Int) :
    applyOp op x y = applyOp op y x := by
  cases op <;> simp_all [applyOp] <;> omega

theorem state_bound (next : Int → Int) (closed : ∀ x, Contains box x → Contains box (next x))
    (initial : Contains box seed) (n : Nat) :
    Contains box (Nat.repeat next n seed) := by
  induction n with
  | zero => exact initial
  | succ n ih => exact closed _ ih

/-- A zero-inclusive interval for one step bounds any partial sum up to
the caller's bound, even when some weights are negative. -/
theorem gain_bound (a : Box) (hz : Contains a 0) (weights : List Int)
    (hw : ∀ x ∈ weights, Contains a x) (limit : Nat) (hn : weights.length ≤ limit) :
    Contains ⟨limit * a.lo, limit * a.hi⟩ weights.sum := by
  unfold Contains at *
  induction limit generalizing weights with
  | zero =>
    have h : weights = [] := by simpa using hn
    simp [h]
  | succ n ih =>
    have step : ((n.succ : Nat) : Int) = (n : Int) + 1 := by omega
    rw [step, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
    cases weights with
    | nil =>
      have := ih [] (by simp) (by simp)
      simp only [List.sum_nil] at *
      omega
    | cons x xs =>
      have head := hw x (by simp)
      have tail := ih xs (fun y hy => hw y (by simp [hy])) (by simpa using hn)
      rw [List.sum_cons]
      change (n : Int)*a.lo ≤ xs.sum ∧ xs.sum ≤ (n : Int)*a.hi at tail
      change (n : Int)*a.lo+a.lo ≤ x+xs.sum ∧ x+xs.sum ≤ (n : Int)*a.hi+a.hi
      omega

#print axioms scalar
#print axioms fits
#print axioms identical
#print axioms symmetric
#print axioms state_bound
#print axioms gain_bound

end Raptor.ChipBounds
