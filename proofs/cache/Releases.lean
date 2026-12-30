import Init

/-!
Model a single publication stream. A ticket identifies the source and
the destination receipt that a worker started with. Validation is external.
This model assumes serialized publication and a complete identity for both.
-/
namespace Raptor.Releases

structure Output where
  source : Nat
  receipt : Nat
  cost : Nat
  valid : Bool
  deriving DecidableEq

structure Ticket where
  expected : Output
  candidate : Output
  replayed : Bool

def promote (live : Output) (t : Ticket) : Output :=
  if t.expected = live ∧ t.candidate.source = live.source ∧
     t.replayed = true ∧ t.candidate.valid = true ∧ t.candidate.cost ≤ live.cost
  then t.candidate else live

theorem stale (live : Output) (t : Ticket)
    (changed : t.expected ≠ live ∨ t.candidate.source ≠ live.source) :
    promote live t = live := by
  rcases changed with h | h <;> simp [promote, h]

theorem replay_required (live : Output) (t : Ticket)
    (failed : t.replayed = false) : promote live t = live := by
  simp [promote, failed]

theorem preserves (live : Output) (t : Ticket) (h : live.valid = true) :
    (promote live t).valid = true ∧ (promote live t).source = live.source ∧
    (promote live t).cost ≤ live.cost := by
  unfold promote
  split
  · next ok => exact ⟨ok.2.2.2.1, ok.2.1, ok.2.2.2.2⟩
  · exact ⟨h, rfl, Nat.le_refl _⟩

/-- Any prefix of completed publications may be the last one on interruption. -/
theorem usable_prefix (live : Output) (history : List Ticket) (h : live.valid = true) :
    (history.foldl promote live).valid = true ∧
    (history.foldl promote live).source = live.source ∧
    (history.foldl promote live).cost ≤ live.cost := by
  induction history generalizing live with
  | nil => exact ⟨h, rfl, Nat.le_refl _⟩
  | cons step rest ih =>
    obtain ⟨valid, same, cost⟩ := preserves live step h
    obtain ⟨valid', same', cost'⟩ := ih _ valid
    exact ⟨valid', same'.trans same, Nat.le_trans cost' cost⟩

/-- Shift the search clock by the time spent compiling, replaying and publishing. -/
theorem pause_accounting (start before after finish : Nat)
    (ordered : start ≤ before) (pause : before ≤ after) (done : after ≤ finish) :
    finish - (start + (after - before)) = (before - start) + (finish - after) := by
  omega

end Raptor.Releases
