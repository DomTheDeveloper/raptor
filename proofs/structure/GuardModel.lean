import Std

namespace Raptor.CheckedGuard

/-- Exact unsigned subtraction/range guard for a word of modulus M.
    Every word a, including representations of negative signed inputs,
    is considered; interval endpoints must be representable. -/
theorem offsetGuard (a lo hi M : Int)
    (ha0 : 0 ≤ a) (haM : a < M)
    (hl0 : 0 ≤ lo) (hlh : lo ≤ hi) (hhM : hi < M) :
    (a-lo) % M ≤ hi-lo ↔ lo ≤ a ∧ a ≤ hi := by
  by_cases h : lo ≤ a
  · have hr : (a-lo) % M = a-lo := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr]
    omega
  · have hr : (a-lo+M) % M = a-lo+M := Int.emod_eq_of_lt (by omega) (by omega)
    have he : (a-lo+M) % M = (a-lo) % M := by
      rw [Int.add_emod]
      simp
    rw [← he, hr]
    omega

theorem maxCheck (x y cap : Int) :
    max x y ≤ cap ↔ x ≤ cap ∧ y ≤ cap := by
  omega

/-- The experimental max-offset branch is logically identical to the two
    scalar checks, over all words, not just benchmark inputs. -/
theorem pairedOffsetGuard (a b lo hi M : Int)
    (ha0 : 0 ≤ a) (haM : a < M) (hb0 : 0 ≤ b) (hbM : b < M)
    (hl0 : 0 ≤ lo) (hlh : lo ≤ hi) (hhM : hi < M) :
    max ((a-lo)%M) ((b-lo)%M) ≤ hi-lo ↔
      (lo ≤ a ∧ a ≤ hi) ∧ (lo ≤ b ∧ b ≤ hi) := by
  rw [maxCheck, offsetGuard a lo hi M ha0 haM hl0 hlh hhM,
    offsetGuard b lo hi M hb0 hbM hl0 hlh hhM]

#print axioms offsetGuard
#print axioms maxCheck
#print axioms pairedOffsetGuard
end Raptor.CheckedGuard
