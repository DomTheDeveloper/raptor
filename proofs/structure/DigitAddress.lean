import Std

/-! # Addressing packed decimal histograms and mirrored numeral bits

These are arithmetic and indexing theorems. They assume that table slots
are populated as specified by the respective digit loops.
-/
namespace Raptor.DigitAddress

theorem decimal_chunk (x : Nat) (hx : x < 1001000) :
    x * 274877907 < 2^64 ∧
    x * 274877907 / 2^38 = x / 1000 ∧
    x * 274877907 / 2^28 % 1024 = (x % 1000) * 1024 / 1000 := by
  have hq : x * 274877907 / 2^38 = x / 1000 := by omega
  refine ⟨by omega, hq, ?_⟩
  rw [Nat.mod_eq_sub_mul_div, Nat.div_div_eq_div_mul,
    show 2^28 * 1024 = (2 : Nat)^38 by decide, hq]
  omega

theorem decimal_shift (x : Nat) (hx : x < 33554432) :
    x * 429496730 % 2^32 / 2^27 = x % 10 * 32 / 10 := by
  have hq : x * 429496730 / 2^32 = x / 10 := by omega
  rw [Nat.mod_eq_sub_mul_div, hq]
  omega

theorem field_separation (i j : Nat) (h : i < j) (hj : j < 10) :
    i * 32 / 10 + 3 ≤ j * 32 / 10 ∧ j * 32 / 10 + 3 ≤ 32 := by
  omega

theorem bucket_separation (i j : Nat) (h : i < j) (hj : j < 1000) :
    i * 1024 / 1000 < j * 1024 / 1000 ∧ j * 1024 / 1000 < 1024 := by
  omega

theorem mirror_bound {x hi : Nat} (hx : x ≤ hi) (cap : hi < 2^20) :
    x / 64 < hi / 64 + 1 ∧ x % 64 < 64 ∧ 8 * (hi / 64 + 1) ≤ 131072 := by
  omega

#print axioms decimal_chunk
#print axioms decimal_shift
#print axioms field_separation
#print axioms bucket_separation
#print axioms mirror_bound
end Raptor.DigitAddress
