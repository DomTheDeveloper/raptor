import Std

/-! Exact division used in polyjump.js. The optimizer only emits this
operation when the numerator is exactly divisible and the quotient fits.
P models the power-of-two part, W the word modulus, and P * K the modulus
of the widened product before an unsigned right shift. -/
namespace Raptor.ExactWordDivision

theorem remove_power (P K W q d : Int) (hp : 0 < P) (hw : W ∣ K) :
    ((P * (q*d)) % (P*K) / P) % W = (q*d) % W := by
  rw [Int.mul_emod_mul_of_pos _ _ hp, Int.mul_ediv_cancel_left _ (by omega),
      Int.emod_emod_of_dvd _ hw]

theorem low_product (q d inv W : Int) (hi : d * inv % W = 1) :
    (q*d % W * inv) % W = q % W := by
  have h : (q*d % W * inv) % W = (q*d*inv) % W := by
    rw [Int.mul_emod (q*d % W), Int.emod_emod, ← Int.mul_emod]
  rw [h, Int.mul_assoc, Int.mul_emod q, hi, Int.mul_one, Int.emod_emod]

def word : Int := 18446744073709551616
def signed (x : Int) : Int :=
  if x < 9223372036854775808 then x else x - word

theorem signed_word (q : Int) (lo : -9223372036854775808 ≤ q) (hi : q < 9223372036854775808) :
    signed (q % word) = q := by
  unfold signed word
  split <;> omega

theorem generated_quotient (P K d inv q : Int) (hp : 0 < P)
    (hw : word ∣ K) (hinv : d * inv % word = 1)
    (lo : -9223372036854775808 ≤ q) (hi : q < 9223372036854775808) :
    signed (((P * (q*d)) % (P*K) / P % word * inv) % word) = q := by
  rw [remove_power _ _ _ _ _ hp hw, low_product _ _ _ _ hinv,
      signed_word _ lo hi]

/-- Concrete constants for the nested pair-distance program. -/
theorem pair_word (q : Int) (lo : 0 ≤ q) (hi : q < 9223372036854775808) :
    ((q*12) % (2^128) / 4 % word * 12297829382473034411) % word = q := by
  have h : q * 12 = 4 * (q * 3) := by omega
  rw [h]
  change ((4 * (q * 3)) % (4 * 2^126) / 4 % word * 12297829382473034411) % word = q
  rw [remove_power _ _ _ _ _ (by decide) (by decide),
      low_product _ _ _ _ (by decide)]
  exact Int.emod_eq_of_lt lo (by unfold word; omega)

#print axioms generated_quotient
#print axioms pair_word
end Raptor.ExactWordDivision
