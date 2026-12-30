import Std
namespace Raptor.FirstEvent

/-- Unsigned subtraction isolates precisely the earliest event in lane order. -/
theorem firstBit {w : Nat} (x : BitVec w) (i : Nat) (h : i < w) :
    (x &&& (0#w-x))[i] = true ↔
      x[i] = true ∧ ¬ ∃ j, j < i ∧ x.getLsbD j = true := by
  rw [BitVec.zero_sub, BitVec.getElem_and, BitVec.getElem_neg]
  cases hx : x[i] <;> simp

/-- A nonzero masked close is exactly an earliest close. -/
theorem closeMask {w : Nat} (o c : BitVec w) :
    (((o ||| c) &&& (0#w - (o ||| c))) &&& c) ≠ 0#w ↔
      ∃ i, ∃ hi : i < w, c[i] = true ∧
        ¬ ∃ j, j < i ∧ (o ||| c).getLsbD j = true := by
  constructor
  · intro nz
    apply Classical.byContradiction
    intro no
    apply nz
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_and, BitVec.getElem_zero]
    cases hc : c[i]
    · simp
    · have h : ((o ||| c) &&& (0#w - (o ||| c)))[i] ≠ true := by
        intro hit
        exact no ⟨i,hi,hc,((firstBit _ i hi).mp hit).2⟩
      rw [Bool.and_true]
      exact Bool.eq_false_iff.mpr h
  · rintro ⟨i,hi,hc,earliest⟩ eq
    have hit := (firstBit (o ||| c) i hi).mpr ⟨by simp [hc],earliest⟩
    have test := congrArg (fun v : BitVec w => v[i]) eq
    change (_ &&& c : BitVec w)[i] = (0#w)[i] at test
    rw [BitVec.getElem_and, hit, hc, BitVec.getElem_zero] at test
    contradiction

end Raptor.FirstEvent
#print axioms Raptor.FirstEvent.firstBit
#print axioms Raptor.FirstEvent.closeMask

namespace Raptor.OrderedBlocks

/-- After a negative prefix no subsequent event can restore validity. -/
def step (s : Option Int) (event : Int) : Option Int :=
  match s with
  | none => none
  | some depth => if depth + event < 0 then none else some (depth + event)

theorem terminal (tail : List Int) : tail.foldl step none = none := by
  induction tail <;> simp_all [step]

/-- A summary of one block, assumed exact from valid incoming depths,
    extends to a short-circuiting summary for arbitrary concatenations. -/
def advance (block : Int → List Int → Option Int)
    (s : Option Int) (events : List Int) : Option Int :=
  s.bind (fun depth => block depth events)

theorem ordered (block : Int → List Int → Option Int)
    (exactBlock : ∀ d xs, block d xs = xs.foldl step (some d))
    (s : Option Int) (chunks : List (List Int)) :
    chunks.foldl (advance block) s = chunks.flatten.foldl step s := by
  induction chunks generalizing s with
  | nil => rfl
  | cons xs more ih =>
    rw [List.foldl_cons, ih, List.flatten_cons, List.foldl_append]
    cases s with
    | none => rw [terminal]; rfl
    | some d => simp [advance, exactBlock]

/-- Exact byte coverage of four simultaneous loads under the signed loop guard. -/
theorem lanes (cursor n i j : Int) (start : 0 ≤ cursor)
    (guard : cursor ≤ n - 256) (block : 0 ≤ i ∧ i < 4)
    (lane : 0 ≤ j ∧ j < 64) :
    0 ≤ cursor + i*64 + j ∧ cursor + i*64 + j < n ∧ cursor + 256 ≤ n := by
  omega

theorem uniqueLane (k : Nat) (bound : k < 256) :
    k/64 < 4 ∧ k%64 < 64 ∧ k = k/64 * 64 + k%64 ∧
    ∀ i j : Nat, i < 4 → j < 64 → k = i*64 + j → i = k/64 ∧ j = k%64 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro i j hi hj heq
  omega
#print axioms ordered
#print axioms lanes
#print axioms uniqueLane
end Raptor.OrderedBlocks
