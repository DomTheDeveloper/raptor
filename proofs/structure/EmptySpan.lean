import Std

/-! Two intervals start at input residues and have quotient lengths.
Model nonnegative coordinates in Nat, and input guards in UInt64. -/
namespace Raptor.EmptySpan

def reference (a b m : Nat) : Nat :=
  let x := a % m
  let y := b % m
  let l := if y > x then y else x
  let r := if y + b/m < x + a/m then y + b/m else x + a/m
  if r > l then r-l else 0

def span (a b m : Nat) : Nat :=
  min (a%m + a/m) (b%m + b/m) - max (a%m) (b%m)

theorem branch_equivalence (a b m : Nat) : reference a b m = span a b m := by
  unfold reference span
  dsimp
  split <;> split <;> split <;> omega

theorem empty (a b m : Nat) (h : a < m) : reference a b m = 0 := by
  rw [branch_equivalence]
  unfold span
  rw [Nat.div_eq_of_lt h]
  omega

theorem endpoint_bound (a m : Nat) (hm : 0 < m) : a%m + a/m ≤ a := by
  have h := Nat.mod_add_div a m
  have hp := Nat.mul_le_mul_right (a/m) (show 1 ≤ m by omega)
  rw [Nat.one_mul] at hp
  omega

theorem machine_bounds (a b m : Nat) (hm : 0 < m) (ha : a < 2^32) (hb : b < 2^32) :
    a%m + a/m < 2^32 ∧ b%m + b/m < 2^32 ∧ span a b m < 2^32 := by
  have h₁ := endpoint_bound a m hm
  have h₂ := endpoint_bound b m hm
  unfold span
  omega

theorem unsigned_range (x lo hi : UInt64) (h : lo.toNat ≤ hi.toNat) :
    (x-lo).toNat ≤ hi.toNat-lo.toNat ↔ lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat := by
  rw [UInt64.toNat_sub]
  have hx := x.toNat_lt
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  omega

-- The second input must pass its ordinary check first. For any admitted b
-- the split guard on the first input preserves rejection and result.
theorem split_guard (x lo m hi : UInt64) (b : Nat)
    (h₁ : lo.toNat ≤ m.toNat) (h₂ : m.toNat ≤ hi.toNat) :
    (if (x-m).toNat ≤ hi.toNat-m.toNat then some (span x.toNat b m.toNat)
     else if (x-lo).toNat ≤ hi.toNat-lo.toNat then some 0 else none) =
    (if lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat
     then some (reference x.toNat b m.toNat) else none) := by
  simp only [unsigned_range x m hi h₂, unsigned_range x lo hi (Nat.le_trans h₁ h₂)]
  by_cases good : lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat
  · by_cases hx : m.toNat ≤ x.toNat
    · rw [if_pos ⟨hx,good.2⟩, if_pos good, branch_equivalence]
    · rw [if_neg (by omega), if_pos good, if_pos good, empty _ _ _ (by omega)]
  · rw [if_neg (by omega), if_neg good, if_neg good]

end Raptor.EmptySpan
#print axioms Raptor.EmptySpan.split_guard
#print axioms Raptor.EmptySpan.machine_bounds
