import Init

/-!
# Raptor's eight-stage compilation cache

The observable result includes every semantic dependency of later checks
(e.g. the program's behavior, interface and compilation context). An artifact
can additionally contain code, certificates and timing data. A failed stage
returns `none`. We compare observable results including rejection, allowing
different executable bytes and optimization histories.

This is a conditional model. `Laws` states the contracts of the compiler,
dependency keys and optimization validator. `Policy.integrity` states the
trust boundary for storage. Neither a digest nor a faster timing by itself
proves program equivalence. The file does not verify a particular compiler,
filesystem, hash implementation or measurement procedure.
-/

namespace Raptor.Cache

inductive Stage where
  | source | types | safety | math | algorithm | machine | performance | executable
  deriving DecidableEq, Repr

def stages : List Stage :=
  [.source, .types, .safety, .math, .algorithm, .machine, .performance, .executable]

theorem all_stages (s : Stage) : s ∈ stages := by
  cases s <;> simp [stages]

structure Model where
  Artifact : Type
  Observation : Type
  Check : Type
  Key : Type
  keyEq : DecidableEq Key
  observe : Artifact → Observation
  checked : Artifact → Check → Prop
  required : Stage → Observation → Check → Prop
  key : Stage → Artifact → Key
  accepts : Stage → Observation → Bool
  compile : Stage → Artifact → Option Artifact
  certify : Artifact → Artifact → Bool
  cost : Artifact → Nat

attribute [instance] Model.keyEq

variable {m : Model}

/-- A replacement must retain the meaning and all prior checks. -/
structure Preserves (m : Model) (x y : m.Artifact) : Prop where
  meaning : m.observe y = m.observe x
  checks : ∀ c, m.checked x c → m.checked y c

/-- A successful pass must also discharge its own obligations. -/
structure Passed (m : Model) (s : Stage) (x y : m.Artifact) : Prop
    extends Preserves m x y where
  discharged : ∀ c, m.required s (m.observe x) c → m.checked y c

structure Laws (m : Model) : Prop where
  completeKey : ∀ s x y, m.key s x = m.key s y →
    m.observe x = m.observe y ∧ ∀ c, m.checked x c ↔ m.checked y c
  compileStatus : ∀ s x, (m.compile s x).isSome = m.accepts s (m.observe x)
  compileSound : ∀ s x y, m.compile s x = some y → Passed m s x y
  certifySound : ∀ x y, m.certify x y = true → Preserves m x y

structure Entry (m : Model) where
  stage : Stage
  key : m.Key
  payload : m.Artifact

/-- Provenance relates the stored payload to its original input. The input
need not be stored on disk. It can be recovered existentially from a write. -/
def Valid (e : Entry m) : Prop :=
  ∃ original, e.key = m.key e.stage original ∧
    m.accepts e.stage (m.observe original) = true ∧
    Passed m e.stage original e.payload

/-- The store can return an old, corrupt or unrelated entry. Only entries
that pass the integrity check need to have valid provenance. -/
structure Policy (m : Model) where
  read : Stage → m.Artifact → Option (Entry m)
  verify : Entry m → Bool
  propose : Stage → m.Artifact → Option m.Artifact
  integrity : ∀ s x e, read s x = some e → verify e = true → Valid e

def lookup (p : Policy m) (s : Stage) (x : m.Artifact) : Option m.Artifact :=
  match p.read s x with
  | none => none
  | some e =>
    if e.stage = s ∧ e.key = m.key s x ∧ p.verify e = true
    then some e.payload else none

theorem lookup_reuses {p : Policy m} {s : Stage} {x : m.Artifact} {e : Entry m}
    (read : p.read s x = some e) (tag : e.stage = s)
    (key : e.key = m.key s x) (ok : p.verify e = true) :
    lookup p s x = some e.payload := by
  simp [lookup, read, tag, key, ok]

theorem lookup_refuses {p : Policy m} {s : Stage} {x : m.Artifact} {e : Entry m}
    (read : p.read s x = some e)
    (bad : e.stage ≠ s ∨ e.key ≠ m.key s x ∨ p.verify e = false) :
    lookup p s x = none := by
  rcases bad with tag | key | invalid
  · simp [lookup, read, tag]
  · simp [lookup, read, key]
  · simp [lookup, read, invalid]

theorem hit_sound (h : Laws m) {p : Policy m} {s : Stage} {x y : m.Artifact}
    (hit : lookup p s x = some y) :
    m.accepts s (m.observe x) = true ∧ Passed m s x y := by
  unfold lookup at hit
  cases read : p.read s x with
  | none => simp [read] at hit
  | some e =>
    rw [read] at hit
    simp only at hit
    split at hit
    · next guard =>
      obtain ⟨tag, key, ok⟩ := guard
      obtain ⟨original, saved, accepted, passed⟩ := p.integrity s x e read ok
      rw [tag] at saved accepted passed
      obtain ⟨obs, checks⟩ := h.completeKey s x original (key.symm.trans saved)
      cases Option.some.inj hit
      rw [obs]
      exact ⟨accepted, ⟨⟨passed.meaning.trans obs.symm,
        fun c hc => passed.checks c ((checks c).mp hc)⟩,
        fun c hc => passed.discharged c (obs ▸ hc)⟩⟩
    · contradiction

/-- A validated proposal may win on equal cost when a probe breaks a tie.
The supplied cost need not predict real elapsed time. -/
def select (m : Model) (current : m.Artifact) (proposal : Option m.Artifact) :
    m.Artifact :=
  match proposal with
  | none => current
  | some next =>
    if m.certify current next = true ∧ m.cost next ≤ m.cost current
    then next else current

theorem select_sound (h : Laws m) (x : m.Artifact) (proposal : Option m.Artifact) :
    Preserves m x (select m x proposal) ∧ m.cost (select m x proposal) ≤ m.cost x := by
  have keep : Preserves m x x := ⟨rfl, fun _ hc => hc⟩
  cases proposal with
  | none => exact ⟨keep, Nat.le_refl _⟩
  | some y =>
    simp only [select]
    split
    · next win => exact ⟨h.certifySound x y win.1, win.2⟩
    · exact ⟨keep, Nat.le_refl _⟩

def base (p : Policy m) (s : Stage) (x : m.Artifact) : Option m.Artifact :=
  match lookup p s x with
  | some y => some y
  | none => m.compile s x

def step (p : Policy m) (s : Stage) (x : m.Artifact) : Option m.Artifact :=
  (base p s x).map fun y => select m y (p.propose s y)

theorem base_spec (h : Laws m) (p : Policy m) (s : Stage) (x : m.Artifact) :
    (base p s x).isSome = m.accepts s (m.observe x) ∧
    ∀ y, base p s x = some y → Passed m s x y := by
  unfold base
  cases hit : lookup p s x with
  | none => exact ⟨h.compileStatus s x, h.compileSound s x⟩
  | some y =>
    obtain ⟨ok, passed⟩ := hit_sound h hit
    exact ⟨ok.symm, fun z hz => Option.some.inj hz ▸ passed⟩

theorem step_status (h : Laws m) (p : Policy m) (s : Stage) (x : m.Artifact) :
    (step p s x).isSome = m.accepts s (m.observe x) := by
  simpa [step] using (base_spec h p s x).1

theorem step_sound (h : Laws m) {p : Policy m} {s : Stage} {x z : m.Artifact}
    (result : step p s x = some z) : Passed m s x z := by
  unfold step at result
  cases before : base p s x with
  | none => simp [before] at result
  | some y =>
    rw [before] at result
    cases Option.some.inj result
    have earlier := (base_spec h p s x).2 y before
    have later := (select_sound h y (p.propose s y)).1
    exact ⟨⟨later.meaning.trans earlier.meaning,
      fun c hc => later.checks c (earlier.checks c hc)⟩,
      fun c hc => later.checks c (earlier.discharged c hc)⟩

/-- Inserting a successful result establishes the provenance required on
future reads, even when this build used a hit and changed its candidate. -/
theorem insertion_valid (h : Laws m) {p : Policy m} {s : Stage} {x y : m.Artifact}
    (result : step p s x = some y) :
    Valid (m := m) ⟨s, m.key s x, y⟩ := by
  have status := step_status h p s x
  rw [result] at status
  exact ⟨x, rfl, status.symm, step_sound h result⟩

def run (p : Policy m) : List Stage → m.Artifact → Option m.Artifact
  | [], x => some x
  | s :: rest, x => (step p s x).bind (run p rest)

/-- The reference uses only the observable input and the admission conditions.
No keys, payloads, candidate selection or storage occur here. -/
def reference (m : Model) : List Stage → m.Observation → Option m.Observation
  | [], obs => some obs
  | s :: rest, obs =>
    if m.accepts s obs then reference m rest obs else none

theorem run_observation (h : Laws m) (p : Policy m) (passes : List Stage)
    (x : m.Artifact) :
    (run p passes x).map m.observe = reference m passes (m.observe x) := by
  induction passes generalizing x with
  | nil => rfl
  | cons s rest ih =>
    have status := step_status h p s x
    cases result : step p s x with
    | none =>
      rw [result] at status
      simp [run, result, reference, ← status]
    | some y =>
      rw [result] at status
      simp [run, result, reference, ← status, ih y, (step_sound h result).meaning]

/-- Each stage retains previous evidence, so every completed stage's
obligations still hold on the final result. -/
theorem run_sound (h : Laws m) {p : Policy m} {passes : List Stage}
    {x z : m.Artifact} (result : run p passes x = some z) :
    Preserves m x z ∧
    ∀ s ∈ passes, ∀ c, m.required s (m.observe x) c → m.checked z c := by
  induction passes generalizing x with
  | nil =>
    cases Option.some.inj result
    exact ⟨⟨rfl, fun _ hc => hc⟩, by simp⟩
  | cons s rest ih =>
    rw [run] at result
    cases first : step p s x with
    | none => simp [first] at result
    | some y =>
      rw [first] at result
      have front := step_sound h first
      obtain ⟨back, obligations⟩ := ih (x := y) result
      refine ⟨⟨back.meaning.trans front.meaning,
        fun c hc => back.checks c (front.checks c hc)⟩, ?_⟩
      intro t included c hc
      rcases List.mem_cons.mp included with same | later
      · subst t
        exact back.checks c (front.discharged c hc)
      · exact obligations t later c (by rwa [front.meaning])

def clean (m : Model) : Policy m where
  read := fun _ _ => none
  verify := fun _ => false
  propose := fun _ _ => none
  integrity := by intros; contradiction

theorem clean_step (m : Model) (s : Stage) (x : m.Artifact) :
    step (clean m) s x = m.compile s x := by
  simp [step, base, lookup, clean, select]

/-- Arbitrary read patterns and optimization histories agree on rejection and
on observable outcomes. The two policies may use entirely different stores. -/
theorem policies_agree (h : Laws m) (p q : Policy m) (passes : List Stage)
    (x : m.Artifact) :
    (run p passes x).map m.observe = (run q passes x).map m.observe := by
  rw [run_observation h, run_observation h]

theorem eight_stage_correct (h : Laws m) (p : Policy m) (x : m.Artifact) :
    (run p stages x).map m.observe = (run (clean m) stages x).map m.observe ∧
    (run p stages x = none ↔ run (clean m) stages x = none) ∧
    ∀ y, run p stages x = some y →
      Preserves m x y ∧
      ∀ s c, m.required s (m.observe x) c → m.checked y c := by
  have agree := policies_agree h p (clean m) stages x
  refine ⟨agree, ?_, ?_⟩
  · have rejected := congrArg Option.isNone agree
    cases left : run p stages x <;> cases right : run (clean m) stages x <;>
      simp [left, right] at rejected ⊢
  · intro y result
    obtain ⟨preserved, obligations⟩ := run_sound h result
    exact ⟨preserved, fun s => obligations s (all_stages s)⟩

end Raptor.Cache
