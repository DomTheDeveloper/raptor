import proofs.soundness.Core
import proofs.functional.RangeSums

namespace Raptor.Core

/-- The monadic fold for this exact evaluator body is pure. -/
private theorem square_fold (n : Nat) :
    (List.range n).foldlM (fun a (i : Nat) => some (a + (i : Int) * i)) (0 : Int) =
      some (Raptor.RangeSums.squareHorner n) := by
  rw [← Raptor.RangeSums.square_horner]
  exact List.foldlM_pure (m := Option) (l := List.range n) (b := (0 : Int))
    (f := fun a i => a + Raptor.RangeSums.square i)

theorem square_const (n : Nat) (B : Buffers) (ρ : Env) :
    eval B ρ (.bind (.range (.lit 0) (.lit n) (.lit 0)
        (.bin .add (.slot 1) (.bin .mul (.slot 0) (.slot 0)))) (.slot 0))
      = some (Raptor.RangeSums.squareHorner n) := by
  simp [eval, Op.run, square_fold]

/-- The same formula preserves missing inputs and empty negative ranges. -/
theorem square_dynamic (i : Nat) (B : Buffers) (ρ : Env) :
    eval B ρ (.bind (.range (.lit 0) (.slot i) (.lit 0)
        (.bin .add (.slot 1) (.bin .mul (.slot 0) (.slot 0)))) (.slot 0)) =
    eval B ρ (.bin .quot
      (.bin .mul
        (.bin .add
          (.bin .mul
            (.bin .add (.bin .mul (.lit 2) (.bin .hi (.lit 0) (.slot i))) (.lit (-3)))
            (.bin .hi (.lit 0) (.slot i)))
          (.lit 1))
        (.bin .hi (.lit 0) (.slot i)))
      (.lit 6)) := by
  cases h : ρ[i]? with
  | none => simp [eval, h]
  | some x =>
    simp [eval, h, Op.run, square_fold, Raptor.RangeSums.squareHorner,
      Int.max_comm x 0, Int.sub_eq_add_neg]

end Raptor.Core
