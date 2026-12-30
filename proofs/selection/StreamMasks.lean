import Std

/-! Two 32-byte masks can be read as one 64-bit word even when the
loads overlap. Bit zero denotes the earliest position. -/
namespace Raptor.StreamMasks

def merge (lo hi : BitVec 32) (d : Nat) :=
  lo.setWidth 64 ||| (hi.setWidth 64 <<< d)

-- The two loads classify the same bytes on their overlap. This applies
-- equally to decimal digits and to excluded-byte delimiter positions.
theorem mergeExact (lo hi : BitVec 32) (d i : Nat) (test : Nat → Bool)
    (dist : d ≤ 32) (inside : i < d+32)
    (left : ∀ k < 32, lo.getLsbD k = test k)
    (right : ∀ k < 32, hi.getLsbD k = test (d+k)) :
    (merge lo hi d).getLsbD i = test i := by
  have small : i < 64 := by omega
  simp only [merge, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, decide_eq_true small, Bool.true_and]
  by_cases before : i < d
  · simp [before, left i (by omega)]
  have low : i-d < 32 := by omega
  simp only [decide_eq_false before, Bool.not_false, Bool.true_and,
    decide_eq_true (show i-d < 64 by omega), right _ low, Nat.add_sub_of_le (by omega : d ≤ i)]
  by_cases overlap : i < 32
  · simp [left i overlap]
  · simp [BitVec.getLsbD_of_ge lo i (by omega)]

theorem mergeOutside (lo hi : BitVec 32) (d i : Nat) (outside : d+32 ≤ i) :
    (merge lo hi d).getLsbD i = false := by
  simp [merge, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_of_ge lo i (by omega), BitVec.getLsbD_of_ge hi (i-d) (by omega)]

-- For a short final block the load ends at n. Shift away the overlap.
theorem shortTail (mask : BitVec 32) (n k : Nat) (small : n ≤ 32) (index : k < n) :
    ((mask.setWidth 64) >>> (32-n)).getLsbD k = mask.getLsbD (32-n+k) := by
  simp [BitVec.getLsbD_ushiftRight, show 32-n+k < 64 by omega]

def runEnds (bits : BitVec 64) (lookahead : Bool) :=
  bits &&& ~~~((bits >>> 1) ||| ((BitVec.ofBool lookahead).setWidth 64 <<< 63))

-- At the right boundary use the first digit of the next block, or false
-- at end of input. Every end is selected once, including a lone final digit.
theorem runEndsExact (bits : BitVec 64) (lookahead : Bool) (i : Nat) (inside : i < 64) :
    (runEnds bits lookahead).getLsbD i =
      (bits.getLsbD i && !(if i = 63 then lookahead else bits.getLsbD (i+1))) := by
  simp only [runEnds, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ofBool, decide_eq_true inside, Bool.true_and]
  by_cases last : i = 63
  · subst i
    simp
  · simp [last, show i < 63 by omega, Nat.add_comm]

-- When the low set bit is i the high part is a multiple of 2^(i+1).
-- Clearing the bit leaves the high part unchanged and strictly decreases
-- the mask. This applies to both digit ends and delimiter iteration.
theorem clearLowest (high i : Nat) :
    let mask := 2^(i+1)*high + 2^i
    mask &&& (mask-1) = 2^(i+1)*high ∧ 2^(i+1)*high < mask := by
  intro mask
  have h : 0 < 2^i := Nat.pow_pos (by decide)
  have lt : 2^i < 2^(i+1) := by rw [Nat.pow_succ]; omega
  unfold mask
  refine ⟨?_, by omega⟩
  rw [show 2^(i+1)*high + 2^i - 1 = 2^(i+1)*high + (2^i-1) by omega]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add high lt,
    Nat.testBit_two_pow_mul_add high (show 2^i-1 < 2^(i+1) by omega),
    Nat.testBit_two_pow_mul]
  by_cases small : j < i+1
  · rw [if_pos small, if_pos small, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases eq : i = j
    · simp [eq]; omega
    · simp [eq, show ¬j ≥ i+1 by omega]
  · simp [small, show j ≥ i+1 by omega]

-- Scalar scan over absolute delimiter positions. The first component
-- is the next open run's start, the second is the largest closed run.
def advance (start best : Nat) : List Nat → Nat × Nat
  | [] => (start,best)
  | d::ds => advance (d+1) (max best (d-start)) ds

private theorem skip (first last best : Nat) (short : last-first-1 ≤ best)
    (ds : List Nat) (bounded : ∀ d ∈ ds, first ≤ d ∧ d ≤ last)
    (p : Nat) (hp : first ≤ p) :
    advance (p+1) best (ds ++ [last]) = (last+1,best) := by
  induction ds generalizing p with
  | nil =>
    simp only [List.nil_append, advance, Nat.max_eq_left (show last-(p+1) ≤ best by omega)]
  | cons d ds ih =>
    have hd := bounded d (by simp)
    rw [List.cons_append, advance, Nat.max_eq_left (show d-(p+1) ≤ best by omega)]
    exact ih (by intro e he; exact bounded e (by simp [he])) d hd.1

-- A singleton gap closes one run. With two or more gaps, checking the
-- extremes suffices when the interior cannot improve the current record.
theorem extremes (start best first last : Nat) (ds : List Nat)
    (bounded : ∀ d ∈ ds, first ≤ d ∧ d ≤ last)
    (short : last-first-1 ≤ max best (first-start)) :
    advance start best (first :: (ds ++ [last])) = (last+1,max best (first-start)) := by
  rw [advance]
  exact skip first last _ short ds bounded first (Nat.le_refl _)

theorem record62 (base first last best : Nat) (lo : base ≤ first)
    (hi : last < base+64) (record : 62 ≤ best) :
    last-first-1 ≤ best := by omega

theorem consecutive (first best n : Nat) :
    advance first best (List.range' first n) = (first+n,best) := by
  induction n generalizing first with
  | zero => simp [advance]
  | succ n ih =>
    rw [List.range'_succ, advance, Nat.sub_self, Nat.max_zero, ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

end Raptor.StreamMasks
