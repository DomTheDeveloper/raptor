import Std
namespace Raptor.Saturation

/-- The widened sum has exactly one possible overflow bit, and
    testing it selects the source-level upper clamp. -/
theorem addCarry (x y M : Nat) (hx : x < M) (hy : y < M) :
    x + y < 2*M ∧
    (if M ≤ x+y then M-1 else (x+y)%M) =
    (if x+y > M-1 then M-1 else x+y) := by
  constructor
  · omega
  by_cases h : M ≤ x + y
  · rw [if_pos h, if_pos (show x + y > M-1 by omega)]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega), if_neg (by omega)]

/-- Subtracting a carry bit from zero makes an all-ones mask iff
    there is a carry. OR therefore selects saturation or the low sum. -/
theorem satMask {w : Nat} (x : BitVec w) (c : Prop) [Decidable c] :
    (x ||| (0#w - (if c then 1#w else 0#w))) =
    (if c then BitVec.allOnes w else x) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc, BitVec.zero_sub, BitVec.neg_one_eq_allOnes, BitVec.or_allOnes]
  · rw [if_neg hc, if_neg hc, BitVec.sub_zero, BitVec.or_zero]

/-- Model the compiler builtin's unsigned carry as nonrepresentability of
    the exact sum. Applies to every width, including 8, 16 and 32 bits. -/
theorem satAdd {w : Nat} (x y : BitVec w) :
    ((x+y) ||| (0#w - (if 2^w ≤ x.toNat+y.toNat then 1#w else 0#w))).toNat =
    (if x.toNat + y.toNat > 2^w - 1 then 2^w - 1 else x.toNat + y.toNat) := by
  rw [satMask, apply_ite BitVec.toNat, BitVec.toNat_allOnes, BitVec.toNat_add]
  exact (addCarry x.toNat y.toNat (2^w) x.isLt y.isLt).2

#print axioms addCarry
#print axioms satMask
#print axioms satAdd
end Raptor.Saturation
