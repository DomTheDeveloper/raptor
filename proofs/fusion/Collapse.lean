import Std

/-! Integer identities and machine bounds for certified/src/collapse.js.
The matcher admits only total exact arithmetic, unbounded local stores,
immutable operands and mutually independent accumulators. -/

namespace Raptor.Collapse

structure Affine where
  slope : Int
  base : Int

def Affine.eval (f : Affine) (i : Int) := f.slope * i + f.base

theorem affine_add (f g : Affine) (i : Int) :
    Affine.eval ⟨f.slope + g.slope, f.base + g.base⟩ i = f.eval i + g.eval i := by
  unfold Affine.eval
  grind

theorem affine_sub (f g : Affine) (i : Int) :
    Affine.eval ⟨f.slope - g.slope, f.base - g.base⟩ i = f.eval i - g.eval i := by
  unfold Affine.eval
  grind

theorem affine_mul (f g : Affine) (i : Int) (h : f.slope = 0 ∨ g.slope = 0) :
    Affine.eval ⟨if f.slope = 0 then f.base * g.slope else f.slope * g.base,
      f.base * g.base⟩ i = f.eval i * g.eval i := by
  simp only [Affine.eval]
  split <;> grind

def triangle (n : Nat) := n * (n - 1) / 2

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n + n := by
  have step : (n+1) * n = n * (n - 1) + 2 * n := by
    cases n with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one]; grind
  unfold triangle
  rw [Nat.add_sub_cancel, step, Nat.add_mul_div_left _ _ (by decide)]

-- A range starting at any signed offset. The dynamic case uses
-- n = (stop - start).toNat, including the empty descending range.
theorem collapse (f : Affine) (initial start : Int) (n : Nat) :
    (List.range n).foldl (fun s (j : Nat) => s + f.eval (start + ↑j)) initial =
      initial + (f.slope * (start * ↑n + ↑(triangle n)) + f.base * ↑n) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        triangle_succ, Int.natCast_add, Int.natCast_succ]
    unfold Affine.eval
    grind

theorem collapse_sub (f : Affine) (initial start : Int) (n : Nat) :
    (List.range n).foldl (fun s (j : Nat) => s - f.eval (start + ↑j)) initial =
      initial - (f.slope * (start * ↑n + ↑(triangle n)) + f.base * ↑n) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        triangle_succ, Int.natCast_add, Int.natCast_succ]
    unfold Affine.eval
    grind

theorem trip_count (start stop : Int) :
    (↑(stop - start).toNat : Int) = if stop > start then stop - start else 0 := by
  split <;> omega

def triangle64 (n : Nat) : BitVec 64 :=
  if n = 0 then 0#64
  else BitVec.ofNat 64 n * BitVec.ofNat 64 (n-1) / 2#64

theorem triangle64_exact (n : Nat) (h : n ≤ 2^32) :
    (triangle64 n).toNat = triangle n ∧ triangle n < 2^63 := by
  have hp := Nat.mul_le_mul h (show n-1 ≤ 2^32-1 by omega)
  have hm : n * (n-1) < 2^64 := by omega
  unfold triangle64 triangle
  refine ⟨?_, by omega⟩
  split
  · subst n; decide
  · rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show n < 2^64 by omega),
        Nat.mod_eq_of_lt (show n-1 < 2^64 by omega), Nat.mod_eq_of_lt hm]
    rfl

-- Projecting any accumulator of the fused pass recovers its original
-- independent pass. The index type can have any number of components.
variable {α ι : Type}

theorem fuse (xs : List α) (seed : ι → Int) (step : ι → Int → α → Int) (i : ι) :
    xs.foldl (fun acc x j => step j (acc j) x) seed i = xs.foldl (step i) (seed i) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => exact ih _

-- Replacing each consecutive block by a subtotal preserves signed sums.
theorem blocks (groups : List (List α)) (term : α → Int) (seed : Int) :
    groups.foldl (fun s xs => s + xs.foldl (fun t x => t + term x) 0) seed =
      groups.flatten.foldl (fun s x => s + term x) seed := by
  have add (xs : List α) (a b : Int) :
      xs.foldl (fun s x => s + term x) (a+b) =
        a + xs.foldl (fun s x => s + term x) b := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, Int.add_assoc, ih]
  induction groups generalizing seed with
  | nil => rfl
  | cons xs groups ih =>
    rw [List.foldl_cons, List.flatten_cons, List.foldl_append, ih,
        ← add xs seed 0, Int.add_zero]

-- Build a length guard by dividing the available headroom by the
-- greatest movement in each direction. Both quotients have nonnegative
-- numerators and strictly positive divisors, so truncation is exact here
-- in the sense of taking the floor, as in the compiler's BigInt arithmetic.
theorem length_guard (seed low high lo hi first last : Int) (cap : Nat)
    (start : low ≤ first ∧ first ≤ seed ∧ seed ≤ last ∧ last ≤ high)
    (down : lo < 0 → ↑cap ≤ (first - low) / (-lo))
    (up : 0 < hi → ↑cap ≤ (high - last) / hi) :
    low ≤ seed + min 0 lo * ↑cap ∧ seed + max 0 hi * ↑cap ≤ high := by
  constructor
  · by_cases h : lo < 0
    · have bound := (Int.le_ediv_iff_mul_le (by omega : 0 < -lo)).mp (down h)
      rw [Int.mul_neg, Int.mul_comm] at bound
      rw [Int.min_eq_right (by omega)]
      omega
    · rw [Int.min_eq_left (by omega), Int.zero_mul]
      omega
  · by_cases h : 0 < hi
    · have bound := (Int.le_ediv_iff_mul_le h).mp (up h)
      rw [Int.mul_comm] at bound
      rw [Int.max_eq_right (by omega)]
      omega
    · rw [Int.max_eq_left (by omega), Int.zero_mul]
      omega

-- Apply to every prefix of a block (w = 32, cap = 4096) or the entire
-- stream (w = 64, cap from the length guard), including empty prefixes.
theorem prefix_bounds (xs : List α) (term : α → Int) (seed lo hi : Int)
    (cap : Nat) (len : xs.length ≤ cap)
    (bound : ∀ x ∈ xs, lo ≤ term x ∧ term x ≤ hi) :
    let s := xs.foldl (fun a x => a + term x) seed
    seed + min 0 lo * ↑cap ≤ s ∧ s ≤ seed + max 0 hi * ↑cap := by
  induction xs generalizing seed cap with
  | nil =>
    have h₁ := Int.mul_le_mul_of_nonneg_left (by omega : (0:Int) ≤ ↑cap) (by omega : 0 ≤ max 0 hi)
    have h₂ := Int.mul_le_mul_of_nonpos_left (by omega : min 0 lo ≤ 0) (by omega : (0:Int) ≤ ↑cap)
    simp only [List.foldl_nil, Int.mul_zero] at *
    omega
  | cons x xs ih =>
    cases cap with
    | zero => simp at len
    | succ cap =>
      have hx := bound x (by simp)
      have h := ih (seed + term x) cap (by simpa using len)
        (fun y hy => bound y (by simp [hy]))
      simp only [List.foldl_cons, Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega

theorem prefix_word (xs : List α) (term : α → Int) (seed lo hi : Int)
    (cap w : Nat) (hw : 0 < w) (len : xs.length ≤ cap)
    (bound : ∀ x ∈ xs, lo ≤ term x ∧ term x ≤ hi)
    (low : -2 ^ (w-1) ≤ seed + min 0 lo * ↑cap)
    (high : seed + max 0 hi * ↑cap < 2 ^ (w-1)) :
    let s := xs.foldl (fun a x => a + term x) seed
    (BitVec.ofInt w s).toInt = s := by
  have h := prefix_bounds xs term seed lo hi cap len bound
  exact BitVec.toInt_ofInt_eq_self hw (Int.le_trans low h.1) (Int.lt_of_le_of_lt h.2 high)

end Raptor.Collapse

#print axioms Raptor.Collapse.collapse
#print axioms Raptor.Collapse.triangle64_exact
#print axioms Raptor.Collapse.fuse
#print axioms Raptor.Collapse.blocks
#print axioms Raptor.Collapse.length_guard
#print axioms Raptor.Collapse.prefix_word
