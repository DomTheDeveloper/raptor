import Std

/-!
# Register and spill schedules for the Raptor boot program

Number source names after resolution. An input may be read directly or
cached by introducing a copy at the desired point. A schedule proposes one
home per definition. The checker recomputes live names backwards, treating
the final output as a use. A dead definition needs no home. Its operation
still runs and can fault.

This models instruction blocks at retirement. Literal construction and LD
are abstracted by their values, and a custom unit by a partial function.
The theorem is independent of the free-list policy. It does not verify
the Python emitter, ROM encoding, or the implementation of a unit.
-/

namespace Raptor.ChipSchedule

abbrev Word := BitVec 64
abbrev Tag := BitVec 7
abbrev Inputs := Fin 2 → Word
abbrev Bank := Tag → Word → Word → Option Word

inductive Home where
  | reg (i : Fin 29)   -- x3 through x31
  | spill (i : Fin 254) -- doublewords 2 through 255
  deriving DecidableEq

theorem register_range (i : Fin 29) : 3 ≤ i.val + 3 ∧ i.val + 3 < 32 := by omega

theorem spill_address (i : Fin 254) :
    let offset := 8 * (i.val + 2)
    16 ≤ offset ∧ offset < 2048 ∧ offset % 8 = 0 ∧ offset / 8 = i.val + 2 := by
  dsimp
  omega

inductive Arg (α : Type) where
  | lit (w : Word)
  | input (i : Fin 2)
  | use (x : α)
  deriving DecidableEq

def read {α} (args : Inputs) (s : α → Word) : Arg α → Word
  | .lit w => w
  | .input i => args i
  | .use x => s x

def refs : Arg Nat → List Nat
  | .use x => [x]
  | _ => []

inductive Op where
  | custom (t : Tag)
  | copy

def applyOp (bank : Bank) : Op → Word → Word → Option Word
  | .custom t => bank t
  | .copy => fun a _ => some a

structure Node where
  name : Nat
  op : Op
  a : Arg Nat
  b : Arg Nat
  home : Home

abbrev Layout := Nat → Home
abbrev Values := Nat → Word
abbrev Store := Home → Word

def put {α β : Type} [DecidableEq α] (s : α → β) (x : α) (v : β) :=
  fun y => if y = x then v else s y

/-- Reference semantics has unbounded named storage and no spills. -/
def eval (bank : Bank) (args : Inputs) (out : Arg Nat) : List Node → Values → Option Word
  | [], s => some (read args s out)
  | n :: ns, s =>
    (applyOp bank n.op (read args s n.a) (read args s n.b)).bind fun v =>
      eval bank args out ns (put s n.name v)

def survivors (n : Node) (future : List Nat) := future.filter (· != n.name)

def live (out : Arg Nat) : List Node → List Nat
  | [] => refs out
  | n :: ns => refs n.a ++ refs n.b ++ survivors n (live out ns)

def lower (l : Layout) : Arg Nat → Arg Home
  | .lit w => .lit w
  | .input i => .input i
  | .use x => .use (l x)

def Agrees (xs : List Nat) (l : Layout) (s : Values) (m : Store) :=
  ∀ x ∈ xs, m (l x) = s x

theorem operand {xs l s m} (h : Agrees xs l s m) (args : Inputs) (a : Arg Nat)
    (used : ∀ x ∈ refs a, x ∈ xs) :
    read args m (lower l a) = read args s a := by
  cases a with
  | use x => exact h x (used x List.mem_cons_self)
  | _ => rfl

/-! The two scratch registers are outside the persistent store. A spilled
destination receives the reply in x1 followed by SD. Inputs and literals
are staged like loads, except that zero can use x0. -/

inductive Port where
  | zero | x1 | x2 | reg (i : Fin 29)

structure Machine where
  mem : Store
  x1 : Word
  x2 : Word

def port (scratch : Port) : Arg Home → Port
  | .use (.reg i) => .reg i
  | .lit w => if w = 0 then .zero else scratch
  | _ => scratch

def sample (m : Machine) : Port → Word
  | .zero => 0
  | .x1 => m.x1
  | .x2 => m.x2
  | .reg i => m.mem (.reg i)

def stage (args : Inputs) (m : Machine) (a b : Arg Home) : Machine :=
  let first := if let .x1 := port .x1 a then read args m.mem a else m.x1
  let second := if b = a then m.x2 else
    if let .x2 := port .x2 b then read args m.mem b else m.x2
  ⟨m.mem, first, second⟩

def right (a b : Arg Home) := if b = a then port .x1 a else port .x2 b

theorem staged (args : Inputs) (m : Machine) (a b : Arg Home) :
    let r := stage args m a b
    sample r (port .x1 a) = read args m.mem a ∧
    sample r (right a b) = read args m.mem b := by
  have left : sample (stage args m a b) (port .x1 a) = read args m.mem a := by
    rcases a with w | i | ⟨i⟩ | ⟨i⟩
    · by_cases h : w = 0 <;> simp only [port, stage, sample, read, if_pos, ite_false, h]
    all_goals rfl
  refine ⟨left, ?_⟩
  by_cases eq : b = a
  · subst b
    simpa [right] using left
  · simp only [right, if_neg eq, stage]
    rcases b with w | i | ⟨i⟩ | ⟨i⟩
    · by_cases h : w = 0 <;> simp only [port, sample, read, if_pos, ite_false, h]
    all_goals rfl

def writeback (m : Machine) (v : Word) : Option Home → Machine
  | none => m
  | some (.reg i) => {m with mem := put m.mem (.reg i) v}
  | some (.spill i) =>
    let r := {m with x1 := v}
    {r with mem := put r.mem (.spill i) r.x1}

def dest (n : Node) (future : List Nat) : Option Home :=
  if n.name ∈ future then some n.home else none

/-- A destination may overlap either source on its last use. -/
def free (l : Layout) (n : Node) (future : List Nat) : Bool :=
  (survivors n future).all (fun x => l x != n.home)

theorem preserve {out n ns l s m} (h : Agrees (live out (n :: ns)) l s m.mem)
    (safe : n.name ∈ live out ns → free l n (live out ns) = true) (v : Word) :
    Agrees (live out ns) (put l n.name n.home) (put s n.name v)
      (writeback m v (dest n (live out ns))).mem := by
  intro x hx
  by_cases same : x = n.name
  · subst x
    simp only [put, if_true, dest, if_pos hx]
    cases n.home <;> simp [writeback, put]
  · have stays : x ∈ survivors n (live out ns) := by simp [survivors, hx, same]
    have old := h x (by simp [live, stays])
    simp only [put, if_neg same, dest]
    split
    · next needed =>
      have different := of_decide_eq_true (show decide (l x ≠ n.home) = true by
        simpa using List.all_eq_true.mp (safe needed) x stays)
      cases hp : n.home <;> rw [hp] at different <;> simp [writeback, put, different, old]
    · exact old

structure Block where
  op : Op
  a : Arg Home
  b : Arg Home
  rd : Option Home

structure Program where
  code : List Block
  out : Arg Home

def compile (out : Arg Nat) : List Node → Layout → Option Program
  | [], l => some ⟨[], lower l out⟩
  | n :: ns, l =>
    let future := live out ns
    if n.name ∈ future → free l n future = true then
      (compile out ns (put l n.name n.home)).map fun p =>
        ⟨⟨n.op, lower l n.a, lower l n.b, dest n future⟩ :: p.code, p.out⟩
    else none

def run (bank : Bank) (args : Inputs) (out : Arg Home) : List Block → Machine → Option Word
  | [], m => some (read args m.mem out)
  | c :: cs, m =>
    let r := stage args m c.a c.b
    (applyOp bank c.op (sample r (port .x1 c.a)) (sample r (right c.a c.b))).bind fun v =>
      run bank args out cs (writeback r v c.rd)

/-- Equality of optional results includes faults from unused calls. -/
theorem schedule_correct (bank : Bank) (args : Inputs) (out : Arg Nat)
    (ns : List Node) (l : Layout) (p : Program) (s : Values) (m : Machine)
    (ok : compile out ns l = some p) (h : Agrees (live out ns) l s m.mem) :
    run bank args p.out p.code m = eval bank args out ns s := by
  induction ns generalizing l p s m with
  | nil =>
    simp only [compile, Option.some.injEq] at ok
    subst p
    exact congrArg some (operand h args out (fun _ hx => hx))
  | cons n ns ih =>
    simp only [compile] at ok
    split at ok
    · next safe =>
      obtain ⟨q, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
      have a := operand h args n.a (by intro x hx; simp [live, hx])
      have b := operand h args n.b (by intro x hx; simp [live, hx])
      obtain ⟨first, second⟩ := staged args m (lower l n.a) (lower l n.b)
      simp only [run, eval, first, second, a, b]
      apply congrArg (Option.bind _)
      funext v
      apply ih _ q _ _ tail
      exact preserve (m := stage args m (lower l n.a) (lower l n.b)) h safe v
    · contradiction

/-- For a closed DAG no assumption on register or RAM initialization is needed. -/
theorem boot_correct (bank : Bank) (args : Inputs) (out : Arg Nat)
    (ns : List Node) (l : Layout) (p : Program) (m : Machine)
    (closed : live out ns = []) (ok : compile out ns l = some p) :
    run bank args p.out p.code m = eval bank args out ns (fun _ => 0) := by
  apply schedule_correct bank args out ns l p _ m ok
  simp [Agrees, closed]

#print axioms spill_address
#print axioms staged
#print axioms preserve
#print axioms schedule_correct
#print axioms boot_correct

end Raptor.ChipSchedule
