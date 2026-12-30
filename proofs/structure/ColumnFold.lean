import Std

/-!
Arithmetic in certified/src/columnfold.js. The table premise refers to
the full period, and the guard bounds the error on every admitted input.
-/
namespace Raptor.ColumnFold

def up (n d : Nat) := (n+d-1)/d

/-- The guard admits a rounded product only while its total error is
strictly smaller than the scale. -/
theorem scaled {x hi k W m : Nat} (hm : 0 < m) (hx : x ≤ hi)
    (guard : hi * (up (k*W) m * m - k*W) < W) :
    x * up (k*W) m * m / W = x*k := by
  have rounded : k*W ≤ up (k*W) m * m := by
    have h := Nat.lt_mul_div_succ (k*W + m - 1) hm
    rw [Nat.mul_comm m, Nat.add_mul, Nat.one_mul] at h
    unfold up
    omega
  have err := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) guard
  have eq : x * up (k*W) m * m =
      x * (up (k*W) m * m - k*W) + W*(x*k) := by
    rw [Nat.mul_assoc, Nat.mul_comm W, Nat.mul_assoc x k,
        ← Nat.mul_add, Nat.sub_add_cancel rounded]
  rw [eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt err, Nat.zero_add]

/-- Wrap the first product to one word, then scale the low word. -/
theorem phase {x hi k W m : Nat} (hm : 0 < m) (hx : x ≤ hi)
    (guard : hi * (up (k*W) m * m - k*W) < W) :
    (x * up (k*W) m % W) * m / W = x*k % m := by
  rw [← Nat.mul_mod_mul_right, Nat.mod_mul_right_div_self, scaled hm hx guard]

/-- Same guard for generating a quotient instead of the phase. -/
theorem quotient {x hi W m : Nat} (hm : 0 < m) (hx : x ≤ hi)
    (guard : hi * (up W m * m - W) < W) :
    x * up W m / W = x / m := by
  have h := scaled (k := 1) (W := W) hm hx (by simpa using guard)
  rw [Nat.one_mul, Nat.mul_one] at h
  conv => rhs; lhs; rw [← h]
  rw [Nat.div_div_eq_div_mul, Nat.mul_div_mul_right _ _ hm]

def wordPhase (x : UInt32) (k m : Nat) : UInt32 :=
  let low := x * UInt32.ofNat (up (k*2^32) m)
  ((low.toUInt64 * UInt64.ofNat m) >>> 32).toUInt32

theorem phase32 {x : UInt32} {hi k m : Nat} (hm : 0 < m) (hw : m < 2^32)
    (hx : x.toNat ≤ hi) (guard : hi * (up (k*2^32) m * m - k*2^32) < 2^32) :
    (wordPhase x k m).toNat = x.toNat * k % m := by
  have prod : (x.toNat * up (k*2^32) m % 2^32) * m < 2^32 * 2^32 :=
    Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 2^32)) (Nat.le_of_lt hw)
      (by decide : 0 < 2^32)
  unfold wordPhase
  dsimp only
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul,
      UInt32.toNat_toUInt64, UInt32.toNat_mul, UInt32.toNat_ofNat',
      Nat.mul_mod_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : m < 2^64),
      Nat.mod_eq_of_lt prod, Nat.shiftRight_eq_div_pow]
  change ((x.toNat * up (k*2^32) m % 2^32) * m / 2^32) % 2^32 = _
  rw [phase hm hx guard, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hm) hw)]

def triangle (x k m : Nat) := min (x*k % m) (m - x*k % m)

/-- One finite check suffices for the entire triangular wave. -/
theorem triangle_table {x : UInt32} {hi k m : Nat} (hm : 0 < m) (hw : m < 2^32)
    (hx : x.toNat ≤ hi) (guard : hi * (up (k*2^32) m * m - k*2^32) < 2^32)
    (table : Nat → Nat) (checked : ∀ r < m, table r = triangle r k m) :
    let p := wordPhase x k m
    min p.toNat (UInt32.ofNat m - p).toNat = table (x.toNat % m) := by
  have eq := phase32 hm hw hx guard
  have le : wordPhase x k m ≤ UInt32.ofNat m := by
    rw [UInt32.le_iff_toNat_le, eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw]
    exact Nat.le_of_lt (Nat.mod_lt _ hm)
  dsimp only
  rw [UInt32.toNat_sub_of_le _ _ le, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hw, eq,
      checked _ (Nat.mod_lt _ hm), triangle, Nat.mod_mul_mod]

/-- A divisibility mask may be selected using a third divisor of m. -/
theorem mask_table {x m t i j : Nat} (hm : 0 < m)
    (ht : t ∣ m) (hi : 2^i ∣ m) (hj : 2^j ∣ m)
    (table : Nat → Nat) (checked : ∀ r < m,
      table r = if r % (if r % t = 0 then 2^j else 2^i) = 0 then 1 else 0) :
    (if x &&& (if x % t = 0 then 2^j-1 else 2^i-1) = 0 then 1 else 0)
      = table (x % m) := by
  rw [checked _ (Nat.mod_lt _ hm), Nat.mod_mod_of_dvd _ ht]
  split <;> simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hi,
    Nat.mod_mod_of_dvd _ hj]

def ramp (r slope d e : Nat) := (r*slope)/d - r/e + (r/e)/d

/-- With either division strategy, the ramp product, first subtraction and
last addition all fit in the emitted word. -/
theorem ramp_bounds {m r slope d e : Nat} (hr : r < m)
    (hs : 0 < slope) (hd : 0 < d) (he : d ≤ e) (fits : slope*(m-1) < 2^32) :
    r*slope < 2^32 ∧ r/e ≤ r*slope/d ∧ ramp r slope d e < 2^32 := by
  have prod : r*slope < 2^32 := by
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : r ≤ m-1)) fits
  have sub : r/e ≤ r*slope/d := Nat.le_trans (Nat.div_le_div_left he hd)
    (Nat.div_le_div_right (Nat.le_mul_of_pos_right _ hs))
  have := Nat.div_le_self (r*slope) d
  have := Nat.div_le_self (r/e) d
  unfold ramp
  omega

def residue (x hi m : Nat) :=
  if hi * (up (2^32) m * m - 2^32) < 2^32 then
    x - (x * up (2^32) m / 2^32) * m
  else x % m

def correction (r m e s : Nat) :=
  if (m-1)*(up (2^s) e * e - 2^s) < 2^s ∧ (m-1)*up (2^s) e < 2^32 then
    (r * up (2^s) e) >>> s
  else r/e

/-- Any shift chosen by the bounded search gives the same result.
Both the quotient and the residue have exact division fallbacks. -/
theorem ramp_table {x hi m d e slope : Nat} (hm : 0 < m) (hx : x ≤ hi)
    (he : 0 < e) (s : Nat) (table : Nat → Nat)
    (checked : ∀ r < m, table r = ramp r slope d e) :
    let r := residue x hi m
    let q := correction r m e s
    r*slope/d - q + q/d = table (x % m) := by
  have hr : residue x hi m = x % m := by
    unfold residue
    split
    · rename_i h
      rw [quotient hm hx h, Nat.mod_eq_sub_div_mul]
    · rfl
  have lt := Nat.mod_lt x hm
  have hq : correction (x % m) m e s = x % m / e := by
    unfold correction
    split
    · rename_i h
      rw [Nat.shiftRight_eq_div_pow, quotient he (by omega : x % m ≤ m-1) h.1]
    · rfl
  dsimp only
  rw [hr, hq, checked _ lt, ramp]

#print axioms ramp_bounds
#print axioms ramp_table
#print axioms scaled
#print axioms phase
#print axioms quotient
#print axioms phase32
#print axioms triangle_table
#print axioms mask_table
end Raptor.ColumnFold
