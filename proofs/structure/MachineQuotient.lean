import Std

/-!
# Quotient and remainder in the x86-64 phase kernel

Model the unsigned full product returned by MUL or MULX as a natural
number below 2^128. The high half is the quotient of that product by
2^64. The residue path uses actual wrapping UInt32 operations. These
theorems assume the instruction semantics and input bounds, and cover
the arithmetic selected by core/machine.py.
-/

namespace Raptor.MachineQuotient

def reciprocal (p : Nat) := (2^64 + p - 1) / p

def residue (n q p : Nat) : UInt32 :=
  UInt32.ofNat n - UInt32.ofNat q * UInt32.ofNat p

/-- Low-word IMUL and SUB recover the exact residue even when both the
input and the product lost high bits. -/
theorem residue_exact {n p : Nat} (hp : 0 < p) (width : p ≤ 2^32) :
    (residue n (n/p) p).toNat = n%p := by
  have h := Nat.mod_add_div' n p
  have hr := Nat.mod_lt n hp
  rw [residue, ← UInt32.ofNat_mul, ← UInt32.ofNat_sub (by omega),
      show n - n/p*p = n%p by omega, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- The compile-time guard controls every admitted count. Multiply both
sides by the period to expose the scaled remainder and reciprocal error. -/
theorem high_exact {n hi p : Nat} (hp : 2 ≤ p)
    (hn : n ≤ hi) (hhi : hi < 2^64)
    (guard : hi * (reciprocal p * p - 2^64) < 2^64) :
    reciprocal p < 2^64 ∧ n * reciprocal p < 2^128 ∧
    n * reciprocal p / 2^64 = n/p := by
  have positive : 0 < p := by omega
  have fits : reciprocal p < 2^64 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
  have full := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_of_le_of_lt hn hhi)
    (Nat.le_of_lt fits) (by decide)
  refine ⟨fits, full, ?_⟩
  have ceil : 2^64 ≤ reciprocal p * p := by
    have h := Nat.lt_mul_div_succ (2^64 + p - 1) positive
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h
    unfold reciprocal
    omega
  let e := reciprocal p * p - 2^64
  have err : n*e < 2^64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) guard
  have tail : n%p * 2^64 + n*e < 2^64 * p := by
    have h := Nat.mul_le_mul_right (2^64) (Nat.succ_le_of_lt (Nat.mod_lt n positive))
    rw [Nat.succ_mul, Nat.mul_comm p] at h
    omega
  have scaled : n * reciprocal p * p =
      n%p * 2^64 + n*e + n/p * (2^64 * p) := by
    have h := congrArg (· * 2^64) (Nat.mod_add_div' n p)
    rw [Nat.add_mul, Nat.mul_right_comm (n/p), Nat.mul_assoc (n/p)] at h
    rw [Nat.mul_assoc n, show reciprocal p * p = 2^64 + e from
      (Nat.add_sub_of_le ceil).symm, Nat.mul_add]
    rw [← h, Nat.add_right_comm]
  rw [← Nat.mul_div_mul_right (n * reciprocal p) (2^64) positive, scaled,
      Nat.add_mul_div_right _ _ (Nat.mul_pos (by decide) positive),
      Nat.div_eq_of_lt tail, Nat.zero_add]

/-- Multiply two zero-extended unsigned registers and read bits 64–127. -/
def highHalf (x y : UInt64) : BitVec 64 :=
  let full := x.toBitVec.setWidth 128 * y.toBitVec.setWidth 128
  (full >>> 64).setWidth 64

theorem mulx_exact {n : UInt64} {hi p : Nat} (hp : 2 ≤ p) (width : p ≤ 16384)
    (hn : n.toNat ≤ hi) (hhi : hi < 2^64)
    (guard : hi * (reciprocal p * p - 2^64) < 2^64) :
    let q := (highHalf n (UInt64.ofNat (reciprocal p))).toNat
    q = n.toNat/p ∧ (residue n.toNat q p).toNat = n.toNat%p := by
  obtain ⟨fits, full, exactQ⟩ := high_exact hp hn hhi guard
  have hq := Nat.lt_of_le_of_lt (Nat.div_le_self n.toNat p) n.toNat_lt
  dsimp only
  rw [highHalf, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
      UInt64.toNat_toBitVec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt (show n.toNat < 2^128 by omega),
      Nat.mod_eq_of_lt (show reciprocal p < 2^128 by omega),
      Nat.mod_eq_of_lt full, Nat.shiftRight_eq_div_pow, exactQ, Nat.mod_eq_of_lt hq]
  exact ⟨rfl, residue_exact (by omega) (by omega)⟩

/-- SHR and the low-word mask cover all admitted powers of two,
including period one where the shift is omitted. -/
theorem shift_exact (n : UInt64) (k : Nat) (hk : k ≤ 14) :
    (n >>> UInt64.ofNat k).toNat = n.toNat / 2^k ∧
    (n.toUInt32 &&& UInt32.ofNat (2^k - 1)).toNat = n.toNat % 2^k := by
  have small := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 32 by omega)
  constructor
  · rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show k < 2^64 by omega),
        Nat.mod_eq_of_lt (show k < 64 by omega), Nat.shiftRight_eq_div_pow]
  · rw [UInt32.toNat_and, UInt64.toNat_toUInt32, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt (show 2^k-1 < 2^32 by omega),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

/-- DIV with a zero high half when the reciprocal guard fails. -/
theorem div_exact (n : UInt64) (p : Nat) (hp : 0 < p) (width : p ≤ 16384) :
    (n / UInt64.ofNat p).toNat = n.toNat / p ∧
    (n % UInt64.ofNat p).toUInt32.toNat = n.toNat % p := by
  have hr := Nat.mod_lt n.toNat hp
  rw [UInt64.toNat_div, UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show p < 2^64 by omega),
      Nat.mod_eq_of_lt (show n.toNat % p < 2^32 by omega)]
  exact ⟨rfl, rfl⟩

#print axioms high_exact
#print axioms mulx_exact
#print axioms shift_exact
#print axioms div_exact
end Raptor.MachineQuotient
