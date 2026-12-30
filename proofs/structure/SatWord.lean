import Std

/-! Register values and CF for instructionfold.js and the separate paired
    scalar entry test in fast.js. Assume distinct live operands as specified
    by the assembly constraints. The model does not verify the recognizer,
    assembler, register allocator or execution time. -/
namespace Raptor.SatWord

def upperMask : BitVec 64 := ~~~(BitVec.setWidth 64 (65535#16))

def writeLow (dst : BitVec 64) (v : BitVec 16) : BitVec 64 :=
  (dst &&& upperMask) ||| v.setWidth 64

theorem writeLow_read (dst : BitVec 64) (v : BitVec 16) :
    (writeLow dst v).setWidth 16 = v := by
  rw [writeLow, BitVec.setWidth_or, BitVec.setWidth_and,
      show upperMask.setWidth 16 = 0#16 by decide,
      BitVec.and_zero, BitVec.zero_or,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem writeLow_preserves (dst : BitVec 64) (v : BitVec 16) (i : Nat)
    (lo : 16 ≤ i) (hi : i < 64) : (writeLow dst v)[i] = dst[i] := by
  rw [writeLow, upperMask, BitVec.getElem_or, BitVec.getElem_and,
      BitVec.getElem_not, BitVec.getElem_setWidth, BitVec.getElem_setWidth,
      BitVec.getLsbD_of_ge _ _ lo, BitVec.getLsbD_of_ge _ _ lo]
  simp

def addw (x y : BitVec 64) : BitVec 64 × Bool :=
  let a := x.setWidth 16
  let b := y.setWidth 16
  (writeLow x (a + b), a.uaddOverflow b)

def cmovncw (dst src : BitVec 64) (cf : Bool) : BitVec 64 :=
  if cf then dst else writeLow dst (src.setWidth 16)

def run (x y : BitVec 64) : BitVec 64 :=
  let (src, cf) := addw x y
  cmovncw 65535#64 src cf

def source (x y : Nat) : Nat :=
  let sum := x % 65536 + y % 65536
  if sum > 65535 then 65535 else sum

/-- Only the low word of the intermediate can reach the destination.
    The destination starts at 65535, so its upper 48 bits remain zero. -/
theorem wholeRegister (x y : BitVec 64) :
    (run x y).toNat = source x.toNat y.toNat := by
  simp only [run, addw, cmovncw, writeLow_read, BitVec.uaddOverflow, decide_eq_true_eq,
    BitVec.toNat_setWidth, source]
  change (if x.toNat % 65536 + y.toNat % 65536 ≥ 65536 then 65535#64 else
    writeLow 65535#64 (x.setWidth 16 + y.setWidth 16)).toNat = _
  rw [writeLow, show (65535#64 &&& upperMask) = 0#64 by decide, BitVec.zero_or,
      apply_ite BitVec.toNat, BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      show (65535#64).toNat = 65535 by decide]
  split <;> split <;> omega

theorem resultRange (x y : BitVec 64) :
    (run x y).toNat ≤ 65535 ∧ (run x y).toInt = ↑(source x.toNat y.toNat) := by
  rw [BitVec.toInt_eq_toNat_cond, wholeRegister]
  have bound : source x.toNat y.toNat ≤ 65535 := by
    dsimp only [source]
    split <;> omega
  exact ⟨bound, if_pos (by omega)⟩

/-- The full signed input word is reinterpreted as unsigned before
    subtracting the lower bound. This includes wrap below the interval. -/
theorem offsetAccept (x : BitVec 64) (lo hi : Nat)
    (ordered : lo ≤ hi) (bounded : hi < 2^63) :
    (x - BitVec.ofNat 64 lo).toNat ≤ hi - lo ↔
    (lo : Int) ≤ x.toInt ∧ x.toInt ≤ (hi : Int) := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lo < 2^64 by omega),
      BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split <;> omega

def rejectPair (x y : BitVec 64) (lo hi : Nat) : Prop :=
  let a := x - BitVec.ofNat 64 lo
  let b := y - BitVec.ofNat 64 lo
  (if a > b then a else b) > BitVec.ofNat 64 (hi - lo)

/-- A single unsigned comparison after selecting the larger offset
    accepts exactly the conjunction of the two original checks. -/
theorem pairAccept (x y : BitVec 64) (lo hi : Nat)
    (ordered : lo ≤ hi) (bounded : hi < 2^63) :
    ¬ rejectPair x y lo hi ↔
      ((lo : Int) ≤ x.toInt ∧ x.toInt ≤ (hi : Int)) ∧
      ((lo : Int) ≤ y.toInt ∧ y.toInt ≤ (hi : Int)) := by
  rw [← offsetAccept x lo hi ordered bounded, ← offsetAccept y lo hi ordered bounded]
  dsimp only [rejectPair, GT.gt]
  rw [BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hi - lo < 2^64 by omega)]
  split <;> rename_i h <;> rw [BitVec.lt_def] at h <;> omega

#print axioms writeLow_read
#print axioms writeLow_preserves
#print axioms wholeRegister
#print axioms resultRange
#print axioms offsetAccept
#print axioms pairAccept
end Raptor.SatWord
