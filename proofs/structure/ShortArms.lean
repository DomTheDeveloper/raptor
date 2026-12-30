import Std

/-! Checked polynomial jumps with a direct unit-stride count. The remaining
arguments are fixed but arbitrary. The optional column test gates the short
arm separately from the contract checks on all the other arguments. -/
namespace Raptor.ShortArms

def checked (other : Bool) (lo hi x : Int) (body : Option Int) : Option Int :=
  if other ∧ lo ≤ x ∧ x ≤ hi then body else none

def deferred (other hit : Bool) (lo hi x : Int)
    (short general : Option Int) : Option Int :=
  if other then
    if hit then short else if lo ≤ x ∧ x ≤ hi then general else none
  else none

/-- The shortcut only needs to agree on the inputs that reach it.
The ordinary arm can still fail, including on an in-range count. -/
theorem move_check (other hit : Bool) (lo hi x : Int) (short general : Option Int)
    (valid : hit → lo ≤ x ∧ x ≤ hi)
    (agree : other → hit → short = general) :
    deferred other hit lo hi x short general = checked other lo hi x general := by
  by_cases ho : other = true
  · by_cases hh : hit = true
    · obtain ⟨hl, hu⟩ := valid hh
      simp [deferred, checked, ho, hh, hl, hu, agree ho hh]
    · simp [deferred, checked, ho, hh]
  · simp [deferred, checked, ho]

theorem reject_other (hit : Bool) (lo hi x : Int) (short general : Option Int) :
    deferred false hit lo hi x short general = none := rfl

/-- The direct comparison may select either the first or the second step.
At any other count the full interval check still runs. -/
theorem at_target (other column : Bool) (lo hi target : Int)
    (short general : Int → Option Int) (inside : lo ≤ target ∧ target ≤ hi)
    (atStep : other → column → short target = general target) (x : Int) :
    deferred other (decide (x = target) && column) lo hi x (short x) (general x) =
      checked other lo hi x (general x) := by
  apply move_check
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨rfl, _⟩
    exact inside
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ho ⟨rfl, hc⟩
    exact atStep ho hc

/-- Casting the signed argument to a 64-bit word rejects negative inputs
even though the normal lower bound check has yet to run. -/
theorem unsigned_le_one (x : Int) (low : -(2^63) ≤ x) (high : x < 2^63) :
    (BitVec.ofInt 64 x).toNat ≤ 1 ↔ x = 0 ∨ x = 1 := by
  rw [BitVec.toNat_ofInt]
  change (x % 18446744073709551616).toNat ≤ 1 ↔ _
  omega

/-- The symbolic empty and single-step values suffice to replace the
result by the input. The theorem covers every signed input, even those
outside the declared interval, and every outcome of the column check. -/
theorem identity_arm (other column : Bool) (hi : Int) (hasOne : 1 ≤ hi)
    (general : Int → Option Int)
    (empty : other → column → general 0 = some 0)
    (one : other → column → general 1 = some 1)
    (x : Int) (low : -(2^63) ≤ x) (high : x < 2^63) :
    deferred other (decide ((BitVec.ofInt 64 x).toNat ≤ 1) && column)
        0 hi x (some x) (general x) = checked other 0 hi x (general x) := by
  apply move_check
  · simp only [Bool.and_eq_true, decide_eq_true_eq, unsigned_le_one x low high]
    intro h
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq, unsigned_le_one x low high]
    rintro ho ⟨rfl | rfl, hc⟩
    · exact (empty ho hc).symm
    · exact (one ho hc).symm

/-- In a positive signed domain the 64-bit CLZ operand is nonzero.
The new expression gives exactly the old scan of the odd word 2*x+1. -/
theorem positive_width (x : Nat) (pos : 0 < x) (bound : x < 2^63) :
    BitVec.ofNat 64 x ≠ 0#64 ∧
    64 - (BitVec.ofNat 64 x).clz.toNat = (2*x+1).log2 := by
  let v := BitVec.ofNat 64 x
  have hv : v.toNat = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn : v ≠ 0#64 := by
    intro h
    rw [h, BitVec.toNat_zero] at hv
    omega
  refine ⟨hn, ?_⟩
  have lower := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hn
  have upper := BitVec.toNat_lt_two_pow_sub_clz (x := v)
  rw [hv] at lower upper
  have hclz : v.clz.toNat < 64 := (BitVec.clz_lt_iff_ne_zero.mpr hn)
  change 64 - v.clz.toNat = _
  symm
  rw [Nat.log2_eq_iff (by omega)]
  constructor
  · rw [show 64 - v.clz.toNat = (64 - 1 - v.clz.toNat) + 1 by omega, Nat.pow_succ]
    omega
  · rw [Nat.pow_succ]
    omega

#print axioms move_check
#print axioms reject_other
#print axioms at_target
#print axioms unsigned_le_one
#print axioms identity_arm
#print axioms positive_width
end Raptor.ShortArms
