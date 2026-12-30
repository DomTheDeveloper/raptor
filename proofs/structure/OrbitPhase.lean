import Init

/-!
A phase table for a period p may have m ≥ p slots. Scale each residue by
m/p, rounding down. Under the stated count bound a low-word product followed
by a logical shift addresses the same slot as this exact calculation.
-/
namespace Raptor.OrbitPhase

def reciprocal (p : Nat) : Nat := (2^64 + p - 1) / p

/-- A ceiling reciprocal can overestimate the scaled product by less
than one unit of the quotient when x*p is below the scale. -/
theorem quotient_exact {x p : Nat} (pos : 0 < p) (small : x*p < 2^64) :
    x * reciprocal p / 2^64 = x / p := by
  have low := Nat.lt_mul_div_succ (2^64 + p - 1) pos
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at low
  have up : 2^64 ≤ reciprocal p * p := by unfold reciprocal; omega
  have down : reciprocal p * p ≤ 2^64 + p :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ 1)
  apply Nat.div_eq_of_lt_le
  · calc
      _ ≤ x / p * (reciprocal p * p) := Nat.mul_le_mul_left _ up
      _ = x / p * p * reciprocal p := by rw [Nat.mul_comm (reciprocal p), Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x p)
  · have next := Nat.lt_mul_div_succ x pos
    rw [Nat.mul_comm] at next
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    calc
      x * reciprocal p * p = x * (reciprocal p * p) := Nat.mul_assoc _ _ _
      _ ≤ x * (2^64 + p) := Nat.mul_le_mul_left _ down
      _ < (x+1) * 2^64 := by rw [Nat.mul_add, Nat.succ_mul]; omega
      _ ≤ (x / p + 1) * p * 2^64 := Nat.mul_le_mul_right _ next
      _ = _ := Nat.mul_right_comm _ _ _

theorem split_scale (x m : Nat) {d : Nat} (pos : 0 < d) :
    (x % d) * m / d + x / d * m = x * m / d := by
  rw [← Nat.add_mul_div_left _ _ pos, ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]

/-- Apply the reciprocal bound twice, to x and to x*m. The equal whole
periods cancel and leave only the desired scaled residue. -/
theorem phase_exact {x p m : Nat} (period : 1 < p) (room : p ≤ m)
    (small : x*m*p < 2^64) :
    (x * reciprocal p % 2^64) * m / 2^64 = (x % p) * m / p := by
  have pos : 0 < p := by omega
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p
    (Nat.le_mul_of_pos_right x (show 0 < m by omega))) small
  apply Nat.add_right_cancel (m := x / p * m)
  rw [split_scale x m pos, ← quotient_exact pos bound, split_scale _ _ (Nat.two_pow_pos 64),
    Nat.mul_right_comm x (reciprocal p), quotient_exact pos small]

theorem slot_lt {p m r : Nat} (pos : 0 < p) (room : p ≤ m) (valid : r < p) :
    r*m/p < m := by
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_comm m p]
  exact Nat.mul_lt_mul_of_pos_right valid (by omega)

theorem slot_strict {p m a b : Nat} (pos : 0 < p) (room : p ≤ m) (lt : a < b) :
    a*m/p < b*m/p := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  have lo := Nat.div_mul_le_self (a*m) p
  have hi := Nat.mul_le_mul_right m (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at hi
  rw [Nat.succ_mul]
  omega

theorem slot_injective {p m a b : Nat} (pos : 0 < p) (room : p ≤ m)
    (same : a*m/p = b*m/p) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim ((Nat.ne_of_lt (slot_strict pos room h)) same)
  · exact h
  · exact False.elim ((Nat.ne_of_lt (slot_strict pos room h)) same.symm)

/-- The runtime multiply wraps to 64 bits. Extracting its high b bits
implements the phase calculation without materializing the quotient. -/
def phase (x p b : Nat) : Nat :=
  ((UInt64.ofNat x * UInt64.ofNat (reciprocal p)) >>> UInt64.ofNat (64-b)).toNat

theorem word_exact {x p b : Nat} (period : 1 < p) (room : p ≤ 2^b)
    (width : b ≤ 64) (small : x * 2^b * p < 2^64) :
    phase x p b = (x % p) * 2^b / p := by
  have pos : 0 < p := by omega
  have bp : 0 < b := by
    by_cases h : b = 0
    · rw [h, Nat.pow_zero] at room
      omega
    · omega
  have hx : x < 2^64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_mul_of_pos_right x (Nat.two_pow_pos b))
      (Nat.le_mul_of_pos_right _ pos)) small
  have hm : reciprocal p < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    omega
  have scale (v : Nat) : v * 2^b / 2^64 = v / 2^(64-b) := by
    have h : 2^64 = 2^(64-b) * 2^b := by rw [← Nat.pow_add, Nat.sub_add_cancel width]
    rw [h, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos b)]
  rw [← phase_exact period room small, scale, phase, UInt64.toNat_shiftRight,
    UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : 64-b < 2^64),
    Nat.mod_eq_of_lt (by omega : 64-b < 64), Nat.shiftRight_eq_div_pow]

/-- Both results come from opposite halves of one widening multiply. -/
theorem split_product {x p b : Nat} (period : 1 < p) (room : p ≤ 2^b)
    (width : b ≤ 64) (small : x * 2^b * p < 2^64) :
    let product := BitVec.ofNat 128 x * BitVec.ofNat 128 (reciprocal p)
    (product >>> 64).toNat = x / p ∧
      ((product.setWidth 64) >>> (64-b)).toNat = (x % p) * 2^b / p := by
  have pos : 0 < p := by omega
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right p
    (Nat.le_mul_of_pos_right x (Nat.two_pow_pos b))) small
  have hx := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x pos) bound
  have hm : reciprocal p < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    omega
  have wide : x * reciprocal p < 2^128 := by
    change x * reciprocal p < 2^64 * 2^64
    exact Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hm) (by decide)
  have full : (BitVec.ofNat 128 x * BitVec.ofNat 128 (reciprocal p)).toNat =
      x * reciprocal p := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : x < 2^128),
      Nat.mod_eq_of_lt (by omega : reciprocal p < 2^128), Nat.mod_eq_of_lt wide]
  have bp : 0 < b := by
    by_cases h : b = 0
    · rw [h, Nat.pow_zero] at room
      omega
    · omega
  constructor
  · rw [BitVec.toNat_ushiftRight, full, Nat.shiftRight_eq_div_pow, quotient_exact pos bound]
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, full,
      ← word_exact period room width small, phase, UInt64.toNat_shiftRight,
      UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : 64-b < 2^64),
      Nat.mod_eq_of_lt (by omega : 64-b < 64)]

theorem remapped_lookup {x p b base : Nat} (period : 1 < p) (room : p ≤ 2^b)
    (width : b ≤ 64) (small : x * 2^b * p < 2^64)
    {table : Array Int} {value : Nat → Int}
    (filled : ∀ r < p, table[base + r * 2^b / p]? = some (value r)) :
    table[base + phase x p b]? = some (value (x % p)) := by
  rw [word_exact period room width small]
  exact filled _ (Nat.mod_lt x (by omega))

#print axioms split_product
#print axioms phase_exact
#print axioms slot_injective
#print axioms word_exact
end Raptor.OrbitPhase
