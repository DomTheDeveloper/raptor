/-
The rules behind smart ints (src/smart.js and src/walk.js).
A loop is a list of states: s 0 is the state before it, and s (k+1) is what trip k makes of s k.
-/
namespace Smart

/-- Sharpen a limit. P holds at the start of every trip. If Q holds before the loop and one
trip from any state in P leads to Q, then Q holds at the start of every trip as well. -/
theorem sharpen {S : Type} (s : Nat → S) (P Q : S → Prop) (n : Nat) (all : ∀ k ≤ n, P (s k))
    (first : Q (s 0)) (trip : ∀ k < n, P (s k) → Q (s (k+1))) : ∀ k ≤ n, Q (s k) := by
  intro k hk
  cases k with
  | zero => exact first
  | succ k => exact trip k (by omega) (all k (by omega))

/-- If each trip adds at most h, then k trips add at most k * h. -/
theorem total_above (x : Nat → Int) (h : Int) (n : Nat) (trip : ∀ k < n, x (k+1) - x k ≤ h) :
    ∀ k ≤ n, x k ≤ x 0 + k * h := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega); have b := trip k (by omega)
    have c : ((k+1 : Nat) : Int) * h = k * h + h := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [c]; omega

theorem total_below (x : Nat → Int) (l : Int) (n : Nat) (trip : ∀ k < n, l ≤ x (k+1) - x k) :
    ∀ k ≤ n, x 0 + k * l ≤ x k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (by omega); have b := trip k (by omega)
    have c : ((k+1 : Nat) : Int) * l = k * l + l := by rw [Int.natCast_add, Int.add_mul]; simp
    rw [c]; omega

/-- So at most n trips keep x between these two limits, at the start of every trip and after the last. -/
theorem total (x : Nat → Int) (l h : Int) (n : Nat) (trip : ∀ k < n, l ≤ x (k+1) - x k ∧ x (k+1) - x k ≤ h) :
    ∀ k ≤ n, x 0 + n * min l 0 ≤ x k ∧ x k ≤ x 0 + n * max h 0 := by
  intro k hk
  have a := total_above x (max h 0) n (fun k hk => Int.le_trans (trip k hk).2 (Int.le_max_left h 0)) k hk
  have b := total_below x (min l 0) n (fun k hk => Int.le_trans (Int.min_le_left l 0) (trip k hk).1) k hk
  have c : (k : Int) * max h 0 ≤ n * max h 0 := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_max_right h 0)
  have d : (n : Int) * min l 0 ≤ k * min l 0 := Int.mul_le_mul_of_nonpos_right (by omega) (Int.min_le_right l 0)
  omega

/-- A number that grows by at least l > 0 and starts every trip at or below top allows
at most (top - x 0) / l + 1 trips. -/
theorem trips (x : Nat → Int) (l top : Int) (n : Nat) (hl : 0 < l) (hn : 0 < n)
    (trip : ∀ k < n, l ≤ x (k+1) - x k) (test : ∀ k < n, x k ≤ top) : (n : Int) ≤ (top - x 0) / l + 1 := by
  have a := total_below x l n trip (n-1) (by omega)
  have b := test (n-1) (by omega)
  have c : ((n - 1 : Nat) : Int) ≤ (top - x 0) / l := (Int.le_ediv_iff_mul_le hl).2 (by omega)
  omega

/-- What is before the loop or left by some trip: enough for a value or an element that a loop overwrites. -/
theorem overwritten (x : Nat → Int) (lo hi l h : Int) (n : Nat) (first : lo ≤ x 0 ∧ x 0 ≤ hi)
    (trip : ∀ k < n, l ≤ x (k+1) ∧ x (k+1) ≤ h) : ∀ k ≤ n, min lo l ≤ x k ∧ x k ≤ max hi h := by
  intro k hk
  cases k with
  | zero => omega
  | succ k => have := trip k (by omega); omega

/-- Nothing is lost by keeping a number in w bits, if its range fits. -/
theorem kept_unsigned (w : Nat) (x : Int) (h : 0 ≤ x) (g : x < 2 ^ w) : ((BitVec.ofInt w x).toNat : Int) = x := by
  rw [BitVec.toNat_ofInt]
  have : x % ((2 ^ w : Nat) : Int) = x := Int.emod_eq_of_lt h (by rw [Int.natCast_pow]; exact g)
  rw [this]; omega

theorem kept_signed (w : Nat) (hw : 0 < w) (x : Int) (h : -2 ^ (w-1) ≤ x) (g : x < 2 ^ (w-1)) : (BitVec.ofInt w x).toInt = x := by
  exact BitVec.toInt_ofInt_eq_self hw h g

/-- An exact range is the smallest one: any range that holds every value contains it. -/
theorem smallest {I : Type} (x : I → Int) (lo hi : Int) (a b : I) (low : x a = lo) (high : x b = hi)
    (l h : Int) (all : ∀ i, l ≤ x i ∧ x i ≤ h) : l ≤ lo ∧ hi ≤ h := by
  have p := all a; have q := all b; omega

/-- The bits that smart.js reports are enough for 0..hi, and one less is not. -/
theorem bits (hi : Nat) (h : 0 < hi) : hi < 2 ^ (hi.log2 + 1) ∧ ¬ hi < 2 ^ hi.log2 := by
  have a := Nat.lt_log2_self (n := hi); have b := Nat.log2_self_le (n := hi) (by omega); omega

end Smart
#print axioms Smart.sharpen
#print axioms Smart.total_above
#print axioms Smart.total_below
#print axioms Smart.total
#print axioms Smart.trips
#print axioms Smart.overwritten
#print axioms Smart.kept_unsigned
#print axioms Smart.kept_signed
#print axioms Smart.smallest
#print axioms Smart.bits
