import Init

/-!
A translation validator and source-to-code theorem for Raptor's calibration profile.
The external boundary of this development is a String and a list of byte values.
Everything between them is a computable function checked by Lean's kernel.
-/
namespace Kernel

/-! ## Source language

The grammar uses ASCII, LF line endings, and shortest unsigned decimal literals.
A legal whole program has an exact input domain and a postcondition in the same
normal form as its return expression. A and B both fit the nonnegative half of a signed imm8.
-/
def header : String :=
  "def calibrate(x: int) -> int:\n    require x >= 0\n    require x <= 65535\n    ensure result == x * "

def render (a b : Nat) : String :=
  header ++ toString a ++ " + " ++ toString b ++ "\n    return x * " ++
    toString a ++ " + " ++ toString b ++ "\n"

def Grammar (src : String) (a b : Nat) : Prop :=
  a < 128 ∧ b < 128 ∧ src = render a b

def numeral (xs : List Char) : Nat :=
  xs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

/-- Extract the two proposed coefficients from the specification. The next
stage validates the *entire* text, including the independently supplied body. -/
def extract (src : String) : Nat × Nat :=
  let first := src.toList.drop header.toList.length
  let second := (first.dropWhile Char.isDigit).drop 3
  (numeral (first.takeWhile Char.isDigit), numeral (second.takeWhile Char.isDigit))

def parse (src : String) : Option (Nat × Nat) :=
  let p := extract src
  if p.1 < 128 ∧ p.2 < 128 ∧ src = render p.1 p.2 then some p else none

/- Exact decimal round trip on the complete imm8 domain used by the grammar.
This uses the kernel's reduction rules rather than an external evaluator. -/
set_option maxHeartbeats 1000000 in
theorem decimal : ∀ i : Fin 128,
    let digits := (toString i.val).toList
    digits.takeWhile Char.isDigit = digits ∧
    digits.dropWhile Char.isDigit = [] ∧ numeral digits = i.val := by
  decide +kernel

theorem extract_render (a b : Nat) (ha : a < 128) (hb : b < 128) :
    extract (render a b) = (a,b) := by
  have ⟨atake,adrop,anum⟩ := decimal ⟨a,ha⟩
  have ⟨btake,_,bnum⟩ := decimal ⟨b,hb⟩
  simp only [extract, render, String.toList_append, List.append_assoc, List.drop_left]
  have plus : " + ".toList = [' ', '+', ' '] := by decide
  have line : "\n    return x * ".toList = '\n' :: "    return x * ".toList := by decide
  simp only [plus,line,List.cons_append,List.nil_append]
  rw [List.takeWhile_append, atake, if_pos rfl, List.takeWhile_cons_of_neg (by decide),
      List.append_nil, anum, List.dropWhile_append, adrop, if_pos (by decide : ([] : List Char).isEmpty = true),
      List.dropWhile_cons_of_neg (by decide)]
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.takeWhile_append, btake, if_pos rfl, List.takeWhile_cons_of_neg (by decide),
      List.append_nil, bnum]

theorem parse_iff (src : String) (a b : Nat) :
    parse src = some (a,b) ↔ Grammar src a b := by
  constructor
  · intro ok
    simp only [parse] at ok
    split at ok
    · rename_i h
      have eq := Option.some.inj ok
      rw [eq] at h
      exact h
    · contradiction
  · rintro ⟨ha,hb,rfl⟩
    simp [parse, extract_render a b ha hb, ha, hb]

theorem unambiguous (src : String) (a b c d : Nat)
    (h : Grammar src a b) (k : Grammar src c d) : a = c ∧ b = d := by
  have eq := ((parse_iff src a b).mpr h).symm.trans ((parse_iff src c d).mpr k)
  exact Prod.mk.inj (Option.some.inj eq)

def sourceValue (a b : Nat) (x : Int) : Int := x * (a : Int) + (b : Int)

def evalSource (src : String) (x : Int) : Option Int := do
  let (a,b) ← parse src
  if 0 ≤ x ∧ x ≤ 65535 then some (sourceValue a b x) else none

theorem source_eval (src : String) (a b : Nat) (h : Grammar src a b)
    (x : Int) (lo : 0 ≤ x) (hi : x ≤ 65535) :
    evalSource src x = some (sourceValue a b x) := by
  simp [evalSource, (parse_iff src a b).mpr h, lo, hi]

theorem outside_domain (src : String) (x : Int) (bad : x < 0 ∨ 65535 < x) :
    evalSource src x = none := by
  have fail : ¬ (0 ≤ x ∧ x ≤ 65535) := by omega
  cases h : parse src with
  | none => simp [evalSource, h]
  | some p => cases p; simp [evalSource, h, fail]

/-! ## Machine-code generation and validation

The immediate bytes occupy offsets 3 and 7. All other bytes are fixed. -/
def emit (a b : Nat) : List Nat :=
  [0x48, 0x6b, 0xc7, a, 0x48, 0x83, 0xc0, b, 0xc3]

def compile (src : String) : Option (List Nat) :=
  (parse src).map (fun p => emit p.1 p.2)

/-- An independent verifier uses the immediate fields as witnesses. Both the
whole input string and the whole output byte list must match. The next two
theorems establish equivalence to running the source-driven compiler. -/
def verify (src : String) (bytes : List Nat) : Bool :=
  let a := bytes[3]?.getD 128
  let b := bytes[7]?.getD 128
  decide (a < 128 ∧ b < 128 ∧ src = render a b ∧ bytes = emit a b)

theorem verify_iff (src : String) (bytes : List Nat) :
    verify src bytes = true ↔ ∃ a b, Grammar src a b ∧ bytes = emit a b := by
  simp only [verify, decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb,hsrc,hcode⟩
    exact ⟨_,_,⟨ha,hb,hsrc⟩,hcode⟩
  · rintro ⟨a,b,⟨ha,hb,hsrc⟩,rfl⟩
    exact ⟨ha,hb,hsrc,rfl⟩

theorem verify_compile (src : String) (bytes : List Nat) :
    compile src = some bytes ↔ verify src bytes = true := by
  rw [verify_iff]
  constructor
  · intro h
    cases hp : parse src with
    | none => simp [compile, hp] at h
    | some p =>
      obtain ⟨a,b⟩ := p
      exact ⟨a,b,(parse_iff src a b).mp hp, by simpa [compile,hp] using h.symm⟩
  · rintro ⟨a,b,ok,rfl⟩
    simp [compile, (parse_iff src a b).mpr ok]

theorem code_layout (src : String) (bytes : List Nat) (ok : verify src bytes = true) :
    bytes.length = 9 ∧ ∀ v ∈ bytes, v < 256 := by
  obtain ⟨a,b,⟨ha,hb,_⟩,rfl⟩ := (verify_iff src bytes).mp ok
  simp [emit]
  omega

theorem code_unique (src : String) (bytes other : List Nat)
    (ok : verify src bytes = true) (also : verify src other = true) : bytes = other := by
  exact Option.some.inj (((verify_compile src bytes).mpr ok).symm.trans
    ((verify_compile src other).mpr also))

/-! ## Byte fetch, decode and machine execution

This semantics projects the three relevant x86-64 instructions in long mode.
Unobserved arithmetic flags are omitted. Code is immutable and addresses
within it are offsets from the start of the routine. A return transfers
control to the absolute address popped from the caller's stack. -/
abbrev Word := BitVec 64
abbrev Memory := Word → Option Word

inductive Position where
  | code (offset : Nat)
  | returned (address : Word)
  deriving DecidableEq

structure Cpu where
  ip : Position
  rdi : Word
  rax : Word
  rsp : Word
  other : Nat → Word
  read64 : Memory

inductive Op where
  | imul (imm : BitVec 8)
  | add (imm : BitVec 8)
  | ret

def decode (bs : List Nat) : Option Op :=
  match bs with
  | 0xc3 :: _ => some .ret
  | 0x48 :: 0x6b :: 0xc7 :: k :: _ => some (.imul (BitVec.ofNat 8 k))
  | 0x48 :: 0x83 :: 0xc0 :: k :: _ => some (.add (BitVec.ofNat 8 k))
  | _ => none

/-- Fetch and execute one instruction. Invalid fetch and stack reads fail.
The return-address load is the only data-memory access in the model. -/
def step (bytes : List Nat) (s : Cpu) : Option Cpu := do
  let .code atPC := s.ip | none
  let instr ← decode (bytes.drop atPC)
  match instr with
  | .imul k =>
    return { s with ip := .code (atPC + 4), rax := s.rdi * k.signExtend 64 }
  | .add k =>
    return { s with ip := .code (atPC + 4), rax := s.rax + k.signExtend 64 }
  | .ret =>
    let dest ← s.read64 s.rsp
    return { s with ip := .returned dest, rsp := s.rsp + 8 }

def run : Nat → List Nat → Cpu → Option Cpu
  | 0, _, s => some s
  | n+1, bytes, s => (step bytes s).bind (run n bytes)

def sx (k : Nat) : Word := (BitVec.ofNat 8 k).signExtend 64

def middle₁ (s : Cpu) (a : Nat) : Cpu :=
  { s with ip := .code 4, rax := s.rdi * sx a }

def middle₂ (s : Cpu) (a b : Nat) : Cpu :=
  { s with ip := .code 8, rax := s.rdi * sx a + sx b }

def finish (s : Cpu) (dest : Word) (a b : Nat) : Cpu :=
  { s with ip := .returned dest, rsp := s.rsp + 8, rax := s.rdi * sx a + sx b }

theorem step_imul (s : Cpu) (a b : Nat) (entry : s.ip = .code 0) :
    step (emit a b) s = some (middle₁ s a) := by
  unfold step
  rw [entry]
  rfl

theorem step_add (s : Cpu) (a b : Nat) :
    step (emit a b) (middle₁ s a) = some (middle₂ s a b) := by rfl

theorem step_ret (s : Cpu) (dest : Word) (a b : Nat) (stack : s.read64 s.rsp = some dest) :
    step (emit a b) (middle₂ s a b) = some (finish s dest a b) := by
  change (s.read64 s.rsp).bind (fun d => some (finish s d a b)) = _
  rw [stack]
  rfl

theorem run_three (s : Cpu) (dest : Word) (a b : Nat)
    (entry : s.ip = .code 0) (stack : s.read64 s.rsp = some dest) :
    run 3 (emit a b) s = some (finish s dest a b) := by
  simp only [run, step_imul s a b entry, Option.bind_some,
    step_add, step_ret s dest a b stack]

theorem stack_required (s : Cpu) (a b : Nat)
    (entry : s.ip = .code 0) (absent : s.read64 s.rsp = none) :
    run 3 (emit a b) s = none := by
  have stopped : step (emit a b) (middle₂ s a b) = none := by
    change (s.read64 s.rsp).bind (fun d => some (finish s d a b)) = _
    rw [absent]
    rfl
  simp only [run, step_imul s a b entry, Option.bind_some, Option.bind_none, step_add, stopped]

theorem imm_exact (k : Nat) (hk : k < 128) : (sx k).toNat = k := by
  have small : (BitVec.ofNat 8 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have sign : (BitVec.ofNat 8 k).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, small]
    omega
  rw [sx, BitVec.toNat_signExtend, sign, if_neg (by decide), Nat.add_zero,
      BitVec.toNat_setWidth, small, Nat.mod_eq_of_lt (by omega)]

theorem arithmetic (x : Word) (a b : Nat) (ha : a < 128) (hb : b < 128)
    (hx : x.toNat ≤ 65535) :
    (x * sx a).toNat = x.toNat * a ∧
    (x * sx a + sx b).toInt = sourceValue a b x.toInt ∧
    (x * sx a + sx b).toNat ≤ 8323072 := by
  have bound : x.toNat * a ≤ 65535 * 127 :=
    Nat.mul_le_mul hx (by omega)
  have prod : (x * sx a).toNat = x.toNat * a := by
    rw [BitVec.toNat_mul, imm_exact a ha, Nat.mod_eq_of_lt (by omega)]
  have result : (x * sx a + sx b).toNat = x.toNat * a + b := by
    rw [BitVec.toNat_add, prod, imm_exact b hb, Nat.mod_eq_of_lt (by omega)]
  refine ⟨prod, ?_, by omega⟩
  rw [BitVec.toInt_eq_toNat_of_lt (by omega : 2 * (x * sx a + sx b).toNat < 2^64),
    result, sourceValue, BitVec.toInt_eq_toNat_of_lt (by omega : 2 * x.toNat < 2^64),
    Int.natCast_add, Int.natCast_mul]

/-- Caller preconditions. The program assumes the checked input domain and
a readable return cell. The byte routine deliberately has no host input guard. -/
structure Ready (s : Cpu) (dest : Word) : Prop where
  entry : s.ip = .code 0
  argument : s.rdi.toNat ≤ 65535
  returnCell : s.read64 s.rsp = some dest
  stackFits : s.rsp.toNat + 8 < 2^64

/-- Postcondition over the source, the actual byte list and *all three*
machine transitions. The first two instructions leave the stack untouched.
The final instruction reads its caller-provided return word and pops 8 bytes.
RAM, the input register and the remaining observed registers are preserved. -/
def Correct (src : String) (bytes : List Nat) (s : Cpu) (dest : Word) : Prop :=
  ∃ t u v : Cpu,
    step bytes s = some t ∧ step bytes t = some u ∧ step bytes u = some v ∧
    run 3 bytes s = some v ∧ v.ip = .returned dest ∧
    v.rax.toNat ≤ 8323072 ∧
    evalSource src s.rdi.toInt = some v.rax.toInt ∧
    t.read64 = s.read64 ∧ u.read64 = s.read64 ∧ v.read64 = s.read64 ∧
    t.rsp = s.rsp ∧ u.rsp = s.rsp ∧ v.rsp.toNat = s.rsp.toNat + 8 ∧
    v.rdi = s.rdi ∧ v.other = s.other

theorem checked_execution (src : String) (bytes : List Nat) (s : Cpu) (dest : Word)
    (ok : verify src bytes = true) (ready : Ready s dest) :
    Correct src bytes s dest := by
  obtain ⟨a,b,h,rfl⟩ := (verify_iff src bytes).mp ok
  have ⟨_, answer, bound⟩ := arithmetic s.rdi a b h.1 h.2.1 ready.argument
  have cast : s.rdi.toInt = (s.rdi.toNat : Int) :=
    BitVec.toInt_eq_toNat_of_lt (by have := ready.argument; omega)
  have valid : 0 ≤ s.rdi.toInt ∧ s.rdi.toInt ≤ 65535 := by
    have := ready.argument
    omega
  have pop : (s.rsp + 8).toNat = s.rsp.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt ready.stackFits
  exact ⟨middle₁ s a, middle₂ s a b, finish s dest a b,
    step_imul s a b ready.entry, step_add s a b, step_ret s dest a b ready.returnCell,
    run_three s dest a b ready.entry ready.returnCell, rfl, bound,
    (source_eval src a b h s.rdi.toInt valid.1 valid.2).trans (congrArg some answer.symm),
    rfl,rfl,rfl,rfl,rfl,pop,rfl,rfl⟩

/-- The source-driven compiler has the same guarantee as independent validation. -/
theorem source_to_bytes (src : String) (bytes : List Nat)
    (accepted : compile src = some bytes) :
    (∃ a b, Grammar src a b ∧ bytes = emit a b) ∧
    (bytes.length = 9 ∧ ∀ k ∈ bytes, k < 256) ∧
    ∀ (s : Cpu) (dest : Word), Ready s dest → Correct src bytes s dest := by
  have ok := (verify_compile src bytes).mp accepted
  exact ⟨(verify_iff src bytes).mp ok, code_layout src bytes ok,
    fun s d h => checked_execution src bytes s d ok h⟩

/-- Completeness for every source in the declared family, for every caller
satisfying the input and stack preconditions. -/
theorem complete (a b : Nat) (ha : a < 128) (hb : b < 128) :
    compile (render a b) = some (emit a b) ∧
    ∀ (s : Cpu) (dest : Word), Ready s dest → Correct (render a b) (emit a b) s dest := by
  have ok : verify (render a b) (emit a b) = true :=
    (verify_iff _ _).mpr ⟨a,b,⟨ha,hb,rfl⟩,rfl⟩
  exact ⟨(verify_compile _ _).mpr ok,fun s d h => checked_execution _ _ s d ok h⟩

theorem malformed_rejected (src : String) (bytes : List Nat)
    (bad : ∀ a b, ¬ Grammar src a b) : verify src bytes = false := by
  cases h : verify src bytes with
  | false => rfl
  | true =>
    obtain ⟨a,b,hg,_⟩ := (verify_iff src bytes).mp h
    exact False.elim (bad a b hg)

theorem mutation_rejected (src : String) (bytes altered : List Nat)
    (ok : verify src bytes = true) (ne : bytes ≠ altered) :
    verify src altered = false := by
  cases h : verify src altered with
  | false => rfl
  | true => exact False.elim (ne (code_unique src bytes altered ok h))

theorem source_unique (src other : String) (bytes : List Nat)
    (ok : verify src bytes = true) (also : verify other bytes = true) :
    src = other := by
  obtain ⟨a,b,⟨_,_,rfl⟩,rfl⟩ := (verify_iff src bytes).mp ok
  obtain ⟨c,d,⟨_,_,rfl⟩,eq⟩ := (verify_iff other (emit a b)).mp also
  simp [emit] at eq
  rw [eq.1,eq.2]

end Kernel
#print axioms Kernel.decimal
#print axioms Kernel.extract_render
#print axioms Kernel.parse_iff
#print axioms Kernel.unambiguous
#print axioms Kernel.source_eval
#print axioms Kernel.outside_domain
#print axioms Kernel.verify_iff
#print axioms Kernel.verify_compile
#print axioms Kernel.code_layout
#print axioms Kernel.code_unique
#print axioms Kernel.step_imul
#print axioms Kernel.step_add
#print axioms Kernel.step_ret
#print axioms Kernel.run_three
#print axioms Kernel.stack_required
#print axioms Kernel.imm_exact
#print axioms Kernel.arithmetic
#print axioms Kernel.checked_execution
#print axioms Kernel.source_to_bytes
#print axioms Kernel.complete
#print axioms Kernel.malformed_rejected
#print axioms Kernel.mutation_rejected
#print axioms Kernel.source_unique
