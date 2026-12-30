import Std

/-!
Bounded reciprocal division for the constant-modulus fold in
certified/src/reductions.js. The interval and accepted guard are hypotheses.
The arithmetic proof works at any scale. The word proof models the widened
unsigned expression with a UInt32 dividend and UInt64 products and shift.
-/
namespace Raptor.Reciprocal

def multiplier (s d : Nat) : Nat := (s + d - 1) / d

theorem roundedUp {s d : Nat} (hd : 0 < d) : s ≤ multiplier s d * d := by
  have h := Nat.lt_mul_div_succ (s + d - 1) hd
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h
  unfold multiplier
  omega

/-- Scaling by d keeps both sides integral. The accepted excess contributes
less than one scale unit, so the product stays below the next quotient. -/
theorem exactQuotient {s d hi x : Nat} (hd : 0 < d) (hx : x ≤ hi)
    (guard : (multiplier s d * d - s) * hi < s) :
    x * multiplier s d / s = x / d := by
  let m := multiplier s d
  have up : s ≤ m * d := roundedUp hd
  have err : (m * d - s) * x < s :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) guard
  have decomp : x * m * d = x * s + (m * d - s) * x := by
    rw [Nat.mul_assoc, Nat.mul_comm _ x, ← Nat.mul_add, Nat.add_sub_of_le up]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_right_comm (x / d)]
    have low := Nat.mul_le_mul_right s (Nat.div_mul_le_self x d)
    change _ ≤ x * m * d
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.mul_right_comm (x / d + 1)]
    have next := Nat.lt_mul_div_succ x hd
    rw [Nat.mul_comm] at next
    have high := Nat.mul_le_mul_right s (Nat.succ_le_of_lt next)
    rw [Nat.succ_mul] at high
    change x * m * d < _
    omega

/-- The optimized branch excludes d = 1. Even the largest allowed shift
therefore gives a multiplier representable in 32 bits. -/
theorem multiplierFits {k d : Nat} (hd : 1 < d) (hk : k ≤ 32) :
    multiplier (2 ^ k) d < 2 ^ 32 := by
  have hs : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
  omega

theorem safeFold {k d hi x : Nat} (hd : 1 < d) (hk : k ≤ 32)
    (hx : x ≤ hi) (hw : x < 2 ^ 32)
    (guard : (multiplier (2 ^ k) d * d - 2 ^ k) * hi < 2 ^ k) :
    let m := multiplier (2 ^ k) d
    let q := (x * m) >>> k
    x * m < 2 ^ 64 ∧ q = x / d ∧ q * d ≤ x ∧ q * d < 2 ^ 64 ∧
      x - q * d = x % d ∧ x - q * d < d := by
  dsimp only
  have hd' : 0 < d := by omega
  have prod := Nat.mul_lt_mul_of_lt_of_le hw
    (Nat.le_of_lt (multiplierFits hd hk)) (by decide)
  have mul := Nat.div_mul_le_self x d
  rw [Nat.shiftRight_eq_div_pow, exactQuotient hd' hx guard, ← Nat.mod_eq_sub_div_mul]
  exact ⟨prod, rfl, mul, by omega, rfl, Nat.mod_lt x hd'⟩

/-- Execute the multiply, logical shift, second multiply and subtraction
in UInt64, including conversion of the constants and the dividend. -/
theorem wordFold (x : UInt32) {k d hi : Nat} (hd : 1 < d) (hdi : d ≤ hi)
    (hk : k ≤ 32) (hx : x.toNat ≤ hi) (hw : hi < 2 ^ 32)
    (guard : (multiplier (2 ^ k) d * d - 2 ^ k) * hi < 2 ^ k) :
    let m := UInt64.ofNat (multiplier (2 ^ k) d)
    let q := (x.toUInt64 * m) >>> UInt64.ofNat k
    q.toNat = x.toNat / d ∧
    (x.toUInt64 - q * UInt64.ofNat d).toNat = x.toNat % d := by
  obtain ⟨prod, quot, sub, bound, rem, _⟩ := safeFold hd hk hx x.toNat_lt guard
  have hm := multiplierFits hd hk
  let q := (x.toUInt64 * UInt64.ofNat (multiplier (2 ^ k) d)) >>> UInt64.ofNat k
  have eq : q.toNat = (x.toNat * multiplier (2 ^ k) d) >>> k := by
    unfold q
    rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt32.toNat_toUInt64,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : multiplier (2 ^ k) d < 2 ^ 64),
        Nat.mod_eq_of_lt prod, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 64)]
  have qp : (q * UInt64.ofNat d).toNat = ((x.toNat * multiplier (2 ^ k) d) >>> k) * d := by
    rw [UInt64.toNat_mul, eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt bound]
  have le : q * UInt64.ofNat d ≤ x.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, qp, UInt32.toNat_toUInt64]
    exact sub
  refine ⟨eq.trans quot, ?_⟩
  rw [UInt64.toNat_sub_of_le _ _ le, UInt32.toNat_toUInt64, qp]
  exact rem

end Raptor.Reciprocal
