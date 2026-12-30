import Std

/-!
# Checked scalar units in the Raptor processor

Model the combinational expressions in core/chip.py between operand
selection and the response multiplexer. The saved result has 65 bits.
An arithmetic fault is represented by none, as in ChipDispatch.Operation.
This model assumes the chosen unit and operands and does not check the
Verilog generator, timing, or routing.
-/
namespace Raptor.ChipArithmetic

abbrev Word := BitVec 64
abbrev Wide := BitVec 65

def extend (x : Word) : Wide := BitVec.cons x.msb x

def fits (n : Int) := -2^63 ≤ n ∧ n < 2^63
instance (n : Int) : Decidable (fits n) := by unfold fits; infer_instance

def checked (n : Int) : Option Word :=
  if fits n then some (BitVec.ofInt 64 n) else none

def fault (s : Wide) : Bool := s.getLsbD 64 != s.getLsbD 63

def response (s : Wide) : Option Word :=
  if fault s then none else some (s.setWidth 64)

theorem extend_exact (x : Word) : (extend x).toInt = x.toInt := by
  have h : extend x = x.signExtend 65 := by
    rw [extend, BitVec.signExtend_eq_append_of_le (by decide)]
    cases x.msb <;> rfl
  rw [h, BitVec.toInt_signExtend_of_le (by decide)]

theorem word_fits (x : Word) : fits x.toInt :=
  ⟨x.le_toInt, BitVec.toInt_lt⟩

/-- The top two bits agree exactly when the full result is the
sign extension of its low word. -/
theorem no_fault (s : Wide) :
    fault s = false ↔ s = extend (s.setWidth 64) := by
  have top : s.getLsbD 64 = s.msb := (BitVec.msb_eq_getLsbD_last s).symm
  have next : s.getLsbD 63 = (s.setWidth 64).msb := (BitVec.msb_setWidth'' s).symm
  rw [fault, top, next, bne_eq_false_iff_eq]
  constructor
  · intro h
    rw [extend, ← h, BitVec.cons_msb_setWidth]
  · intro h
    simpa only [extend, BitVec.msb_cons] using congrArg BitVec.msb h

theorem fault_exact (s : Wide) : fault s = false ↔ fits s.toInt := by
  rw [no_fault, ← BitVec.toInt_inj, extend_exact]
  constructor
  · intro h
    rw [h]
    exact word_fits _
  · intro h
    rw [← BitVec.signExtend_eq_setWidth_of_le _ (by decide),
        BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide),
        ← BitVec.toInt_ofInt, BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2]

theorem response_exact (s : Wide) : response s = checked s.toInt := by
  cases h : fault s with
  | true =>
    have bad : ¬fits s.toInt := by rw [← fault_exact, h]; decide
    simp [response, checked, bad, h]
  | false =>
    have eq := congrArg BitVec.toInt ((no_fault s).mp h)
    rw [extend_exact] at eq
    rw [response, checked, if_pos ((fault_exact s).mp h), eq, BitVec.ofInt_toInt]
    simp [h]

inductive Op where
  | add | sub | min | max | diff | lt | eq

def integer (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .min => min a b
  | .max => max a b
  | .diff => max a b - min a b
  | .lt => if a < b then 1 else 0
  | .eq => if a = b then 1 else 0

def flag (b : Bool) : Wide := 0#64 ++ BitVec.ofBool b

def arithmetic (op : Op) (a b : Word) : Wide :=
  let x := extend a
  let y := extend b
  match op with
  | .add => x + y
  | .sub => x - y
  | .min => if x.slt y then x else y
  | .max => if y.slt x then x else y
  | .diff => if x.slt y then y - x else x - y
  | .lt => flag (x.slt y)
  | .eq => flag (x == y)

theorem flag_exact (b : Bool) : (flag b).toInt = if b then 1 else 0 := by
  cases b <;> decide

/-- Widening the inputs prevents wrap even at both signed endpoints. -/
theorem arithmetic_exact (op : Op) (a b : Word) :
    (arithmetic op a b).toInt = integer op a.toInt b.toInt := by
  obtain ⟨al, ah⟩ := word_fits a
  obtain ⟨bl, bh⟩ := word_fits b
  cases op <;> simp only [arithmetic, integer]
  case add => rw [BitVec.toInt_add, extend_exact, extend_exact, Int.bmod_eq_of_le] <;> omega
  case sub => rw [BitVec.toInt_sub, extend_exact, extend_exact, Int.bmod_eq_of_le] <;> omega
  case min =>
    simp only [BitVec.slt_iff_toInt_lt, apply_ite BitVec.toInt, extend_exact]
    split <;> omega
  case max =>
    simp only [BitVec.slt_iff_toInt_lt, apply_ite BitVec.toInt, extend_exact]
    split <;> omega
  case diff =>
    simp only [BitVec.slt_iff_toInt_lt, apply_ite BitVec.toInt, extend_exact]
    split <;> rw [BitVec.toInt_sub, extend_exact, extend_exact, Int.bmod_eq_of_le] <;> omega
  case lt => simp only [flag_exact, BitVec.slt_iff_toInt_lt, extend_exact]
  case eq => simp only [flag_exact, beq_iff_eq, ← BitVec.toInt_inj, extend_exact]

theorem alu_checked (op : Op) (a b : Word) :
    response (arithmetic op a b) = checked (integer op a.toInt b.toInt) := by
  rw [response_exact, arithmetic_exact]

theorem alu_overflow (op : Op) (a b : Word) :
    fault (arithmetic op a b) = true ↔
      integer op a.toInt b.toInt < -2^63 ∨ 2^63 ≤ integer op a.toInt b.toInt := by
  rw [← Bool.not_eq_false, fault_exact, arithmetic_exact, fits]
  omega

theorem alu_value (op : Op) (a b v : Word) :
    response (arithmetic op a b) = some v ↔ integer op a.toInt b.toInt = v.toInt := by
  rw [alu_checked, checked]
  split
  · rename_i h
    rw [Option.some.injEq, ← BitVec.toInt_inj,
        BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2]
  · rename_i h
    have ne : integer op a.toInt b.toInt ≠ v.toInt :=
      fun eq => h (eq.symm ▸ word_fits v)
    simp [ne]

#print axioms extend_exact
#print axioms no_fault
#print axioms fault_exact
#print axioms response_exact
#print axioms arithmetic_exact
#print axioms alu_checked
#print axioms alu_overflow
#print axioms alu_value

end Raptor.ChipArithmetic
