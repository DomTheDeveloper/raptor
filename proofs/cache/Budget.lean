import Init

/-!
# Cumulative optimization for one unchanged cache key

Each round describes one serialized commit. Its completed ranks are a contiguous
prefix of the remaining search. An interrupted attempt does not advance the
cursor. A clock check can stop new work but cannot preempt an attempt already
running, so measured elapsed time can exceed the grant. Only the charge is
capped. The clock, persistence, locking and candidate validator are external
to this model.
-/

namespace Raptor.Cache.Budget

structure Round where
  grant : Nat
  workNs : Nat
  finished : Nat

/-- A zero grant bypasses the worker, so its report is ignored. -/
def Round.elapsed (r : Round) := if r.grant = 0 then 0 else r.workNs
def Round.completed (r : Round) := if r.grant = 0 then 0 else r.finished

/-- Times are in nanoseconds. A new invocation receives only its new grant. -/
def Round.charge (r : Round) := min r.elapsed r.grant

theorem charge_bounded (r : Round) : r.charge ≤ r.grant ∧ r.charge ≤ r.elapsed :=
  ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-- A rejected proposal has no score and cannot displace the incumbent. -/
structure Search where
  Artifact : Type
  valid : Artifact → Prop
  score : Artifact → Nat
  candidate : Nat → Option Artifact
  admitted : ∀ i a, candidate i = some a → valid a

variable {q : Search}

def choose (q : Search) (best : q.Artifact) : Option q.Artifact → q.Artifact
  | none => best
  | some a => if q.score a < q.score best then a else best

def scan (q : Search) (best : q.Artifact) (start : Nat) : Nat → q.Artifact
  | 0 => best
  | k + 1 => choose q (scan q best start k) (q.candidate (start + k))

theorem scan_add (q : Search) (a : q.Artifact) (i k n : Nat) :
    scan q a i (k + n) = scan q (scan q a i k) (i + k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, scan, ih, scan, Nat.add_assoc i k n]

theorem scan_valid {a : q.Artifact} (ha : q.valid a) (i n : Nat) :
    q.valid (scan q a i n) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [scan]
    cases h : q.candidate (i + n) with
    | none => exact ih
    | some x =>
      simp only [choose]
      split
      · exact q.admitted _ _ h
      · exact ih

theorem scan_step (q : Search) (a : q.Artifact) (i n : Nat) :
    q.score (scan q a i (n + 1)) ≤ q.score (scan q a i n) := by
  rw [scan]
  cases q.candidate (i + n) with
  | none => exact Nat.le_refl _
  | some x =>
    simp only [choose]
    split
    · next h => exact Nat.le_of_lt h
    · exact Nat.le_refl _

theorem scan_best (q : Search) (a : q.Artifact) (i n : Nat) :
    q.score (scan q a i n) ≤ q.score a ∧
    ∀ j < n, ∀ b, q.candidate (i + j) = some b →
      q.score (scan q a i n) ≤ q.score b := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, by simp⟩
  | succ n ih =>
    have improving := scan_step q a i n
    refine ⟨Nat.le_trans improving ih.1, ?_⟩
    intro j hj b hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
    · exact Nat.le_trans improving (ih.2 j lt b hb)
    · subst j
      rw [scan, hb]
      simp only [choose]
      split
      · exact Nat.le_refl _
      · next h => exact Nat.le_of_not_lt h

structure State (q : Search) where
  granted : Nat
  spent : Nat
  measured : Nat
  cursor : Nat
  best : q.Artifact

def commit (s : State q) (r : Round) : State q where
  granted := s.granted + r.grant
  spent := s.spent + r.charge
  measured := s.measured + r.elapsed
  cursor := s.cursor + r.completed
  best := scan q s.best s.cursor r.completed

theorem zero_grant (s : State q) (r : Round) (h : r.grant = 0) : commit s r = s := by
  simp [commit, Round.charge, Round.elapsed, Round.completed, h, scan]

def resume (s : State q) (rounds : List Round) := rounds.foldl commit s

/-- Splitting a history at any invocation boundary preserves the result. -/
theorem resume_append (s : State q) (xs ys : List Round) :
    resume s (xs ++ ys) = resume (resume s xs) ys := by
  simp [resume, List.foldl_append]

/-- Each grant and charge enters the ledger once. Work after a restart visits
exactly the ranks starting at the saved cursor, in the same order as one scan. -/
theorem cumulative (s : State q) (rs : List Round) :
    resume s rs = {
      granted := s.granted + (rs.map Round.grant).sum
      spent := s.spent + (rs.map Round.charge).sum
      measured := s.measured + (rs.map Round.elapsed).sum
      cursor := s.cursor + (rs.map Round.completed).sum
      best := scan q s.best s.cursor (rs.map Round.completed).sum } := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    change resume (commit s r) rs = _
    rw [ih]
    simp only [commit, List.map_cons, List.sum_cons, Nat.add_assoc, scan_add]

theorem no_double_charge (s : State q) (past future : List Round) :
    (resume s (past ++ future)).spent - (resume s past).spent =
      (future.map Round.charge).sum := by
  rw [resume_append, cumulative (resume s past) future]
  exact Nat.add_sub_cancel_left _ _

/-- No completed rank from the old prefix is revisited in the new suffix. -/
theorem no_replay (s : State q) (past : List Round) (i j : Nat)
    (done : i < (past.map Round.completed).sum) :
    s.cursor + i < (resume s past).cursor + j := by
  rw [cumulative]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left done s.cursor) (Nat.le_add_right _ _)

theorem bounded (s : State q) (rs : List Round) (h : s.spent ≤ s.granted) :
    (resume s rs).spent ≤ (resume s rs).granted := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    exact ih (commit s r) (Nat.add_le_add h (charge_bounded r).1)

theorem retained_best (s : State q) (rs : List Round) (h : q.valid s.best) :
    q.valid (resume s rs).best ∧ q.score (resume s rs).best ≤ q.score s.best ∧
    ∀ j < (rs.map Round.completed).sum, ∀ b, q.candidate (s.cursor + j) = some b →
      q.score (resume s rs).best ≤ q.score b := by
  rw [cumulative]
  exact ⟨scan_valid h _ _, scan_best q _ _ _⟩

/-- A measurement may choose any valid representative at the winning score. -/
theorem measured_tie (s : State q) (rs : List Round) (h : q.valid s.best)
    (winner : q.Artifact) (ok : q.valid winner)
    (tie : q.score winner = q.score (resume s rs).best) :
    q.valid winner ∧ q.score winner ≤ q.score s.best ∧
    ∀ j < (rs.map Round.completed).sum, ∀ b, q.candidate (s.cursor + j) = some b →
      q.score winner ≤ q.score b := by
  obtain ⟨_, cheaper, best⟩ := retained_best s rs h
  rw [tie]
  exact ⟨ok, cheaper, best⟩

/-- The rank 97 rewrite from the polynomial search for all integer inputs. -/
theorem rank97 (a b c d e : Int) :
    a*e + b*e + c*e + d*e = e * (a + (b + (c + d))) := by
  rw [Int.mul_comm e]
  simp only [Int.add_mul, Int.add_assoc]

/-- The rank 102 rewrite uses a different ordering of the summands. -/
theorem rank102 (a b c d e : Int) :
    a*e + b*e + c*e + d*e = e * (a + (d + (c + b))) := by
  rw [rank97, ← Int.add_assoc b c d, Int.add_comm (b+c) d, Int.add_comm b c]

/-- The compulsory path supplies a verified baseline. Loading a compatible
state (or initializing it from the baseline) precedes optional work. -/
def invoke (compiled : Option q.Artifact) (verify : q.Artifact → Bool)
    (load : q.Artifact → State q) (r : Round) : Option (State q) :=
  (compiled.filter verify).map fun a => commit (load a) r

theorem mandatory (compiled : Option q.Artifact) (verify : q.Artifact → Bool)
    (load : q.Artifact → State q) (r : Round) (out : State q) :
    invoke compiled verify load r = some out ↔
      ∃ a, compiled = some a ∧ verify a = true ∧ commit (load a) r = out := by
  cases compiled with
  | none => simp [invoke]
  | some a => cases h : verify a <;> simp [invoke, Option.filter, h]

end Raptor.Cache.Budget
