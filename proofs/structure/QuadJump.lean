import Std

/-!
Quadratic arm of certified/src/recjump.js for two unit projections x,d
and a constant second difference c. We model the checked builtins by
signed range tests on mathematical integers and C++ division by Int.tdiv.
The step count and projected differences are inputs from the general jump.
-/
namespace Raptor.QuadJump

/-- Pascal's recurrence, with the same indexing as RecJump.choose. -/
def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

theorem chooseOne (n : Nat) : choose n 1 = n := by
  have hz (m : Nat) : choose m 0 = 1 := by cases m <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, hz, ih, Int.natCast_succ, Int.add_comm]

def product (t : Nat) := (t : Int) * (t - (1 : Int))
def half (t : Nat) := (product t).tdiv 2

theorem twiceChoose (t : Nat) : product t = choose t 2 * 2 := by
  unfold product
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Int.natCast_succ, choose, chooseOne]
    grind

theorem halfExact (t : Nat) : half t = choose t 2 := by
  rw [half, twiceChoose, Int.mul_tdiv_cancel _ (by decide)]

def candidate (x d c : Int) (t : Nat) := (t : Int) * d + x + half t * c

theorem expansion (x d c : Int) (t : Nat) :
    candidate x d c t = x + t * d + c * choose t 2 := by
  rw [candidate, halfExact, Int.mul_comm _ c, Int.add_comm _ x]

/-- This specialization only needs the two observable transition laws. -/
theorem projectedExact (u v : Nat → Int) (c : Int)
    (hu : ∀ j, u (j+1) = u j + v j) (hv : ∀ j, v (j+1) = v j + c)
    (t : Nat) : candidate (u 0) (v 0) c t = u t := by
  have h (j : Nat) : v j = v 0 + (j : Int) * c := by
    induction j with
    | zero => simp
    | succ j ih => rw [hv, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc]
  rw [expansion]
  induction t with
  | zero => simp [choose]
  | succ t ih =>
    rw [hu, h, ← ih, Int.natCast_succ, choose, chooseOne]
    grind

/-- b excludes the sign bit. -/
def fits (b : Nat) (z : Int) : Prop := -(2^b) ≤ z ∧ z < 2^b
instance (b : Nat) (z : Int) : Decidable (fits b z) := by unfold fits; infer_instance

/-- At emission time, the JavaScript loop halves e until this holds. -/
def limitOK (e : Nat) (c : Int) : Prop :=
  e ≤ 2^31 - 1 ∧ e * (e-1) / 2 * c.natAbs ≤ 2^63 - 1

/-- The subtraction, undivided product, truncating quotient and signed
    product by c are the unchecked operations in the guarded expression. -/
theorem guardSafe (t e : Nat) (c : Int) (lo : 2 ≤ t) (hi : t ≤ e)
    (ok : limitOK e c) :
    fits 63 ((t : Int) - 1) ∧ fits 63 (product t) ∧
    fits 63 (half t) ∧ fits 63 (half t * c) := by
  obtain ⟨cap,bound⟩ := ok
  have mono : t * (t - 1) ≤ e * (e - 1) := Nat.mul_le_mul hi (by omega)
  have maxProd : e * (e - 1) ≤ (2^31 - 1) * (2^31 - 1) :=
    Nat.mul_le_mul cap (by omega)
  have monoHalf : t * (t - 1) / 2 ≤ e * (e - 1) / 2 := Nat.div_le_div_right mono
  have mag := Nat.le_trans (Nat.mul_le_mul_right c.natAbs monoHalf) bound
  have hp : product t = ↑(t * (t - 1)) := by
    rw [product, Int.natCast_mul, Int.natCast_sub (by omega), Int.natCast_one]
  have hq : half t = ↑(t * (t - 1) / 2) := by rw [half, hp, Int.ofNat_tdiv]; rfl
  have hmag : (half t * c).natAbs ≤ 2^63 - 1 := by
    rw [Int.natAbs_mul, hq, Int.natAbs_natCast]
    exact mag
  unfold fits
  omega

/-- Successful int64_t short circuit. The 31-bit bound is tested first. -/
def wordOK (x d c : Int) (t e : Nat) : Prop :=
  t ≤ e ∧ fits 63 (t * d) ∧ fits 63 (t * d + x) ∧ fits 63 (candidate x d c t)

instance (x d c : Int) (t e : Nat) : Decidable (wordOK x d c t e) := by
  unfold wordOK
  infer_instance

/-- On a miss the wide schedule starts afresh from the original operands.
    Narrowing the final sum to int64_t also guarantees that it fits int128. -/
def wideOK (x d c : Int) (t : Nat) : Prop :=
  fits 127 (t * d) ∧ fits 127 (x + t * d) ∧ fits 127 (product t) ∧
  fits 127 (half t * c) ∧ fits 127 (candidate x d c t) ∧ fits 63 (candidate x d c t)

instance (x d c : Int) (t : Nat) : Decidable (wideOK x d c t) := by
  unfold wideOK
  infer_instance

def wide (x d c : Int) (t : Nat) : Option Int :=
  if wideOK x d c t then some (x + t * d + half t * c) else none

def attempt (x d c : Int) (t e : Nat) : Option Int :=
  if wordOK x d c t e then some (candidate x d c t) else wide x d c t

theorem retryWide (x d c : Int) (t e : Nat) (miss : ¬wordOK x d c t e) :
    attempt x d c t e = wide x d c t := by rw [attempt, if_neg miss]

/-- Whenever the word shortcut succeeds, every checked wide operation
    would have succeeded too, with the same value. -/
theorem sameAsWide (x d c : Int) (t e : Nat) (lo : 2 ≤ t) (ok : limitOK e c) :
    attempt x d c t e = wide x d c t := by
  by_cases hit : wordOK x d c t e
  · have safe := guardSafe t e c lo hit.1 ok
    have big : wideOK x d c t := by
      unfold wordOK fits at hit
      unfold fits at safe
      unfold wideOK fits
      omega
    rw [attempt, if_pos hit, wide, if_pos big, candidate, Int.add_comm _ x]
  · exact retryWide _ _ _ _ _ hit

theorem acceptedExact (x d c z : Int) (t e : Nat) (lo : 2 ≤ t)
    (ok : limitOK e c) (h : attempt x d c t e = some z) :
    fits 63 z ∧ z = x + t * d + c * choose t 2 := by
  rw [sameAsWide _ _ _ _ _ lo ok, wide] at h
  split at h
  · rename_i hw
    have eq : candidate x d c t = z := by
      rw [candidate, Int.add_comm _ x]
      exact Option.some.inj h
    rw [← eq]
    exact ⟨hw.2.2.2.2.2, expansion _ _ _ _⟩
  · contradiction

/-- If both speculative attempts miss, the exact recurrence supplies u t.
    No bound on that fallback result is required. -/
theorem retryExact (u v : Nat → Int) (c : Int) (t e : Nat) (lo : 2 ≤ t)
    (ok : limitOK e c) (hu : ∀ j, u (j+1) = u j + v j)
    (hv : ∀ j, v (j+1) = v j + c) :
    (attempt (u 0) (v 0) c t e).getD (u t) = u t := by
  cases h : attempt (u 0) (v 0) c t e with
  | none => rfl
  | some z =>
    change z = u t
    rw [(acceptedExact _ _ _ _ _ _ lo ok h).2, ← expansion, projectedExact u v c hu hv]

/-- The linear product is 2^63. The other terms cancel two units,
    so the wide retry recovers a representable result. -/
theorem cancellation :
    ¬wordOK (-1) (2^62) (-1) 2 (2^31 - 1) ∧
    attempt (-1) (2^62) (-1) 2 (2^31 - 1) = some (2^63 - 2) := by decide

#print axioms halfExact
#print axioms expansion
#print axioms projectedExact
#print axioms guardSafe
#print axioms retryWide
#print axioms sameAsWide
#print axioms acceptedExact
#print axioms retryExact
#print axioms cancellation
end Raptor.QuadJump
