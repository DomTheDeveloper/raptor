import Init

/-!
A concrete math-cache case from tests/exact.rap and tests/cache_store.py.
Model the structural key before hashing. A refusal to divide by zero is
observable. The enclosing function name is irrelevant to this expression.
-/

namespace Raptor.Cache.Math

inductive Body where
  | quotient
  | remainder
  deriving DecidableEq

structure Key where
  compiler : String
  body : Body
  nonzero : Bool
  deriving DecidableEq

structure Input where
  name : String
  key : Key

/-- The caller supplies arguments satisfying the current function's contract. -/
def Admitted (req : Input) (d : Int) := req.key.nonzero = true → d ≠ 0

def original (body : Body) (x d : Int) : Option Int :=
  if d = 0 then none else
    match body with
    | .quotient => some ((x * d).tdiv d)
    | .remainder => some ((x * d).tmod d)

def reduced (body : Body) (x : Int) : Option Int :=
  match body with
  | .quotient => some x
  | .remainder => some 0

/-- A cached cancellation is available only for the guarded version. -/
def reuse (saved req : Input) (x d : Int) : Option Int :=
  if saved.key = req.key ∧ saved.key.nonzero = true then reduced saved.key.body x
  else original req.key.body x d

theorem guarded_hit (saved req : Input) (x d : Int) (ok : Admitted req d) :
    reuse saved req x d = original req.key.body x d := by
  unfold reuse
  split
  · next hit =>
      rw [hit.1]
      have nz := ok (hit.1 ▸ hit.2)
      unfold original
      rw [if_neg nz]
      cases req.key.body with
      | quotient => exact congrArg some (Int.mul_tdiv_cancel x nz).symm
      | remainder => exact congrArg some (Int.mul_tmod_left x d).symm
  · rfl

theorem renamed (saved : Input) (name : String) (x d : Int)
    (guard : saved.key.nonzero = true) :
    reuse saved { saved with name := name } x d = reduced saved.key.body x := by
  simp [reuse, guard]

theorem removed_guard (saved req : Input) (x : Int) (unguarded : req.key.nonzero = false) :
    reuse saved req x 0 = none := by
  rw [guarded_hit]
  · simp [original]
  · simp [Admitted, unguarded]

/-- A key omitting this guard would permit a wrong result even for x = 1. -/
theorem guard_matters : reduced .quotient 1 ≠ original .quotient 1 0 := by
  decide

end Raptor.Cache.Math
