import Std

/-!
# RV64 custom-0 dispatch and retirement

A bank has one checked binary operation per installed funct7. The child
contract is a deterministic result (none on a fault) after an arbitrary
finite delay. The delay can depend on the operation and its operands.
The model samples operands on request transfer, and represents delayed
responses by a countdown. This abstracts the children's internal states.
The trace theorem concerns custom instructions between resets. It does
not check the Verilog emitter, child arithmetic, or a base ISA decoder.
-/
namespace Raptor.ChipDispatch

abbrev Word := BitVec 64
abbrev Insn := BitVec 32
abbrev Reg := BitVec 5
abbrev Tag := BitVec 7
abbrev Regs := Reg → Word
abbrev Operation := Word → Word → Option Word

def encode (id : Tag) (rd rs1 rs2 : Reg) : Insn :=
  id ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x0b#7

def tag (w : Insn) := w.extractLsb' 25 7
def dst (w : Insn) := w.extractLsb' 7 5
def src1 (w : Insn) := w.extractLsb' 15 5
def src2 (w : Insn) := w.extractLsb' 20 5
def custom (w : Insn) := w &&& 0x0000707f = 0x0b
instance (w : Insn) : Decidable (custom w) := by unfold custom; infer_instance

def localInsn (w : Insn) := w &&& 0x01ffffff

theorem fields (id : Tag) (rd a b : Reg) :
    let w := encode id rd a b
    custom w ∧ tag w = id ∧ dst w = rd ∧ src1 w = a ∧ src2 w = b := by
  unfold custom tag dst src1 src2 encode
  dsimp
  rw [show 0x0000707f#32 = (0#7 ++ 0#5 ++ 0#5 ++ 7#3 ++ 0#5 ++ 127#7) by decide]
  constructor
  · repeat rw [BitVec.and_append]
    simp
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      repeat rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    all_goals first | exact BitVec.extractLsb'_append_eq_right | simp

theorem format_exact (w : Insn) :
    custom w ↔ w = encode (tag w) (dst w) (src1 w) (src2 w) := by
  unfold custom encode tag dst src1 src2
  constructor
  · intro h
    have op := congrArg (BitVec.extractLsb' 0 7) h
    have f3 := congrArg (BitVec.extractLsb' 12 3) h
    simp [BitVec.extractLsb'_and] at op f3
    rw [show 127#7 = BitVec.allOnes 7 by decide, BitVec.and_allOnes] at op
    rw [show 7#3 = BitVec.allOnes 3 by decide, BitVec.and_allOnes] at f3
    rw [← op, ← f3]
    repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
    simp
  · intro h
    exact h.symm ▸ (fields (tag w) (dst w) (src1 w) (src2 w)).1

/-- The existing single-operation decoder requires funct7 = 0. The
rewritten word passes exactly its mask and retains every register field. -/
theorem local_exact (w : Insn) :
    ((localInsn w &&& 0xfe00707f = 0x0b) ↔ custom w) ∧
    tag (localInsn w) = 0 ∧ dst (localInsn w) = dst w ∧
    src1 (localInsn w) = src1 w ∧ src2 (localInsn w) = src2 w := by
  unfold custom localInsn tag dst src1 src2
  bv_normalize
  next h => rw [BitVec.and_comm] at h; simp at h

structure UnitSpec where
  id : Tag
  op : Operation

abbrev Bank := List UnitSpec
def Unique (bank : Bank) := (bank.map UnitSpec.id).Nodup

def enabled (w : Insn) (u : UnitSpec) := custom w ∧ u.id = tag w
instance (w : Insn) (u : UnitSpec) : Decidable (enabled w u) := by
  unfold enabled
  infer_instance

def select (w : Insn) (bank : Bank) := bank.find? (fun u => decide (enabled w u))

theorem one_hot {bank : Bank} (ok : Unique bank) (w : Insn)
    (i j : Nat) (hi : i < bank.length) (hj : j < bank.length)
    (ei : enabled w bank[i]) (ej : enabled w bank[j]) : i = j := by
  have pairs : bank.Pairwise (fun a b => a.id ≠ b.id) := List.pairwise_map.mp ok
  have same := ei.2.trans ej.2.symm
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (List.pairwise_iff_getElem.mp pairs i j hi hj h same)
  · exact h
  · exact False.elim (List.pairwise_iff_getElem.mp pairs j i hj hi h same.symm)

theorem selected {bank : Bank} (ok : Unique bank) (w : Insn)
    {u : UnitSpec} (installed : u ∈ bank) (hit : enabled w u) :
    select w bank = some u := by
  unfold Unique at ok
  unfold select
  induction bank with
  | nil => simp at installed
  | cons v rest ih =>
    simp only [List.map_cons, List.nodup_cons] at ok
    rcases List.mem_cons.mp installed with h | h
    · subst v
      simp [hit]
    · have miss : ¬enabled w v := fun hv =>
        ok.1 (List.mem_map.mpr ⟨u, h, hit.2.trans hv.2.symm⟩)
      simp [miss, ih ok.2 h]

theorem no_selection (bank : Bank) (w : Insn) :
    select w bank = none ↔ ∀ u ∈ bank, ¬enabled w u := by
  simp [select, List.find?_eq_none]

def read (r : Regs) (i : Reg) : Word := if i = 0 then 0 else r i

structure Reply where
  rd : Reg
  result : Option Word

def dispatch (bank : Bank) (r : Regs) (w : Insn) : Reply :=
  match select w bank with
  | none => ⟨dst w, none⟩
  | some u =>
    let child := localInsn w
    ⟨dst child, if child &&& 0xfe00707f = 0x0b then
      u.op (read r (src1 child)) (read r (src2 child)) else none⟩

theorem dispatch_installed {bank : Bank} (ok : Unique bank)
    {u : UnitSpec} (h : u ∈ bank) (r : Regs) (d a b : Reg) :
    dispatch bank r (encode u.id d a b) =
      ⟨d, u.op (read r a) (read r b)⟩ := by
  obtain ⟨valid, id, rd, rs1, rs2⟩ := fields u.id d a b
  obtain ⟨mask, _, dest, first, second⟩ := local_exact (encode u.id d a b)
  simp only [dispatch, selected ok _ h ⟨valid, id.symm⟩, if_pos (mask.mpr valid),
    dest, first, second, rd, rs1, rs2]

theorem dispatch_fault (bank : Bank) (r : Regs) (w : Insn)
    (bad : ¬custom w ∨ tag w ∉ bank.map UnitSpec.id) :
    dispatch bank r w = ⟨dst w, none⟩ := by
  have miss : select w bank = none := by
    apply (no_selection bank w).mpr
    intro u member hit
    exact bad.elim (fun invalid => invalid hit.1)
      (fun absent => absent (List.mem_map.mpr ⟨u, member, hit.2⟩))
  simp [dispatch, miss]

def commit (r : Regs) (p : Reply) : Regs :=
  match p.result with
  | none => r
  | some v => fun i => if i = p.rd ∧ i ≠ 0 then v else r i

theorem commit_fault (r : Regs) (d : Reg) : commit r ⟨d, none⟩ = r := rfl

theorem commit_dest (r : Regs) (d : Reg) (v : Word) (nz : d ≠ 0) :
    read (commit r ⟨d, some v⟩) d = v := by
  rw [read, if_neg nz, commit]
  exact if_pos ⟨rfl, nz⟩

theorem commit_frame (r : Regs) (p : Reply) (i : Reg) (h : i ≠ p.rd ∨ i = 0) :
    commit r p i = r i := by
  have miss : ¬(i = p.rd ∧ i ≠ 0) := fun write => h.elim (· write.1) write.2
  cases hp : p.result <;> simp only [commit, hp, if_neg miss]

theorem commit_zero (r : Regs) (v : Option Word) : commit r ⟨0, v⟩ = r := by
  funext i
  exact commit_frame r _ i (or_comm.mp (Classical.em (i = 0)))

/-! ## Single outstanding request

The response register captures the checked value *before* updating rd.
The offer bus may change freely after acceptance, even while stalled.
A reset flushes the slot and starts a fresh trace from supplied registers.
-/
structure Input where
  offer : Option Insn
  delay : Nat
  ready : Bool

structure State where
  regs : Regs
  slot : Option (Nat × Reply)

def accept (s : State) (i : Input) : Option Insn :=
  if s.slot.isNone then i.offer else none

def response (s : State) : Option Reply :=
  match s.slot with
  | some (0, p) => some p
  | _ => none

def transfer (s : State) (i : Input) := if i.ready then response s else none

def writeEnable (s : State) (i : Input) : Bool :=
  match transfer s i with
  | some ⟨d, some _⟩ => d != 0
  | _ => false

def tick (bank : Bank) (s : State) (i : Input) : State :=
  match s.slot with
  | none => ⟨s.regs, i.offer.map (fun w => (i.delay, dispatch bank s.regs w))⟩
  | some (n+1, p) => ⟨s.regs, some (n, p)⟩
  | some (0, p) => if i.ready then ⟨commit s.regs p, none⟩ else s

theorem busy (r : Regs) (p : Reply) (n : Nat) (i : Input) :
    accept ⟨r, some (n, p)⟩ i = none := rfl

theorem hold (bank : Bank) (r : Regs) (p : Reply) (i : Input)
    (stall : i.ready = false) :
    let s : State := ⟨r, some (0, p)⟩
    tick bank s i = s ∧ response s = some p ∧ writeEnable s i = false := by
  simp [tick, response, writeEnable, transfer, stall]

theorem countdown (bank : Bank) (r : Regs) (p : Reply) (n : Nat)
    (bus : List Input) (length : bus.length = n) :
    bus.foldl (tick bank) ⟨r, some (n, p)⟩ = ⟨r, some (0, p)⟩ := by
  subst n
  induction bus with
  | nil => rfl
  | cons i bus ih => exact ih

theorem write_iff (s : State) (i : Input) :
    writeEnable s i = true ↔
    ∃ d v, transfer s i = some ⟨d, some v⟩ ∧ d ≠ 0 := by
  unfold writeEnable
  cases transfer s i with
  | none => simp
  | some p => cases p with
    | mk rd result => cases result <;> simp

theorem retire (bank : Bank) (r : Regs) (p : Reply) (i : Input)
    (ready : i.ready = true) :
    let s : State := ⟨r, some (0, p)⟩
    tick bank s i = ⟨commit r p, none⟩ ∧ transfer s i = some p := by
  simp [tick, transfer, response, ready]

/-! ## Sequential refinement

The reference machine executes each instruction atomically in program
order. The next operation reads the updated register file. Responses
include failed calls so that dropping a fault is also observable.
-/
abbrev History := Regs × List Reply

def atomic (bank : Bank) (h : History) (w : Insn) : History :=
  let p := dispatch bank h.1 w
  (commit h.1 p, h.2 ++ [p])

def drain (s : State) (done : List Reply) : History :=
  match s.slot with
  | none => (s.regs, done)
  | some (_, p) => (commit s.regs p, done ++ [p])

theorem step_refines (bank : Bank) (s : State) (i : Input) (done : List Reply) :
    (accept s i).toList.foldl (atomic bank) (drain s done) =
      drain (tick bank s i) (done ++ (transfer s i).toList) := by
  rcases s with ⟨r, _ | ⟨_ | n, p⟩⟩
  · rcases i with ⟨_ | w, delay, _ | _⟩ <;>
      simp [accept, transfer, response, drain, tick, atomic]
  · rcases i with ⟨offer, delay, _ | _⟩ <;> simp [accept, transfer, response, drain, tick]
  · rcases i with ⟨offer, delay, _ | _⟩ <;> simp [accept, transfer, response, drain, tick]

/-- Record actual request and response handshakes over any finite
input stream. A stalled producer or consumer need not make progress. -/
inductive Trace (bank : Bank) (start : Regs) :
    State → List Insn → List Reply → Prop where
  | init : Trace bank start ⟨start, none⟩ [] []
  | step {s issued done} (prev : Trace bank start s issued done) (i : Input) :
      Trace bank start (tick bank s i)
        (issued ++ (accept s i).toList) (done ++ (transfer s i).toList)

variable {bank : Bank} {start : Regs} {s : State}
  {issued : List Insn} {done : List Reply}

theorem trace_refines (h : Trace bank start s issued done) :
    issued.foldl (atomic bank) (start, []) = drain s done := by
  induction h with
  | init => rfl
  | step prev i ih => rw [List.foldl_append, ih, step_refines]

theorem completed (h : Trace bank start s issued done) (empty : s.slot = none) :
    issued.foldl (atomic bank) (start, []) = (s.regs, done) := by
  rw [trace_refines h, drain, empty]

/-- An unencoded call names the operation itself. The direct interpreter
has no opcode checks, routing, child decoder or timing inputs. -/
structure Call where
  unit : UnitSpec
  rd : Reg
  rs1 : Reg
  rs2 : Reg

def assemble (c : Call) := encode c.unit.id c.rd c.rs1 c.rs2

def direct (h : History) (c : Call) : History :=
  let p : Reply := ⟨c.rd, c.unit.op (read h.1 c.rs1) (read h.1 c.rs2)⟩
  (commit h.1 p, h.2 ++ [p])

theorem program_refines (ok : Unique bank) (calls : List Call)
    (linked : ∀ c ∈ calls, c.unit ∈ bank)
    (h : Trace bank start s (calls.map assemble) done) (empty : s.slot = none) :
    calls.foldl direct (start, []) = (s.regs, done) := by
  have compile (x : History) :
      calls.foldl direct x = (calls.map assemble).foldl (atomic bank) x := by
    clear h
    induction calls generalizing x with
    | nil => rfl
    | cons c cs ih =>
      have install := linked c List.mem_cons_self
      have tail : ∀ a ∈ cs, a.unit ∈ bank :=
        fun a ha => linked a (List.mem_cons_of_mem _ ha)
      rw [List.foldl_cons, List.map_cons, List.foldl_cons, ih tail]
      simp only [atomic, assemble, dispatch_installed ok install, direct]
  exact (compile _).trans (completed h empty)

theorem single_outstanding (h : Trace bank start s issued done) :
    issued.length = done.length + s.slot.toList.length := by
  have count (ws : List Insn) (x : History) :
      (ws.foldl (atomic bank) x).2.length = x.2.length + ws.length := by
    induction ws generalizing x with
    | nil => simp
    | cons w ws ih =>
      rw [List.foldl_cons, ih]
      simp only [atomic, List.length_append, List.length_cons, List.length_nil]
      omega
  have c := count issued (start, [])
  rw [trace_refines h] at c
  cases hs : s.slot <;> simpa [drain, hs] using c.symm

/-- These are the four custom words in Scout's actual seven-word boot image.
The two loads have already supplied start x3 and x4. The final EBREAK
observes x5. The corollary is for successful child operations. -/
def scoutBody : List Insn :=
  [0x0041828b, 0x0241820b, 0x0251828b, 0x0452028b]

def scoutBank (advance rotor add : Word → Word → Word) : Bank :=
  [⟨0, fun a b => some (advance a b)⟩, ⟨1, fun a b => some (rotor a b)⟩,
   ⟨2, fun a b => some (add a b)⟩]

theorem scout_result (advance rotor add : Word → Word → Word)
    (h : Trace (scoutBank advance rotor add) start s scoutBody done) (empty : s.slot = none) :
    s.regs 5 = add (rotor (start 3) (start 4)) (rotor (start 3) (advance (start 3) (start 4))) := by
  have observed := congrArg (fun q : History => q.1 5) (completed h empty)
  exact observed.symm

#print axioms scout_result

#print axioms fields
#print axioms format_exact
#print axioms local_exact
#print axioms one_hot
#print axioms dispatch_installed
#print axioms dispatch_fault
#print axioms commit_dest
#print axioms commit_frame
#print axioms commit_zero
#print axioms hold
#print axioms countdown
#print axioms write_iff
#print axioms retire
#print axioms trace_refines
#print axioms completed
#print axioms program_refines
#print axioms single_outstanding

end Raptor.ChipDispatch
