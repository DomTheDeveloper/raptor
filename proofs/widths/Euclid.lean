import Std

/-! Unsigned Euclidean loop and exact LCM lowering on bounded inputs. -/

namespace Raptor.Euclid

-- State before and after the parallel assignment x, y = y, x % y.
def Invariant (a b x y : Nat) :=
  x < 2^32 ∧ y < 2^32 ∧ Nat.gcd x y = Nat.gcd a b

theorem next {a b x y : Nat} (h : Invariant a b x y) (hy : 0 < y) :
    Invariant a b y (x % y) ∧ x % y < y := by
  have hs := Nat.mod_lt x hy
  refine ⟨⟨h.2.1, Nat.lt_trans hs h.2.1, ?_⟩, hs⟩
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, h.2.2]

theorem finish {a b x : Nat} (h : Invariant a b x 0) :
    x ∣ a ∧ x ∣ b ∧ a / x * b = a * b / x := by
  have hx := h.2.2
  rw [Nat.gcd_zero_right] at hx
  rw [hx]
  exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b,
    Nat.div_mul_right_comm (Nat.gcd_dvd_left a b) b⟩

-- Each remainder is an actual unsigned 32-bit operation. The loop only uses
-- it in the positive branch, and a strict decrease proves termination.
def gcd32 (x y : BitVec 32) : BitVec 32 :=
  if 0 < y.toNat then gcd32 y (x % y) else x
termination_by y.toNat
decreasing_by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by assumption)

theorem gcd32_exact (x y : BitVec 32) :
    (gcd32 x y).toNat = Nat.gcd x.toNat y.toNat := by
  rw [gcd32]
  split
  · rename_i hp
    have h := next (a := x.toNat) (b := y.toNat) (x := x.toNat) (y := y.toNat)
      ⟨x.isLt, y.isLt, rfl⟩ hp
    rw [gcd32_exact y (x % y), BitVec.toNat_umod]
    exact h.1.2.2
  · have hz : y.toNat = 0 := by omega
    rw [hz, Nat.gcd_zero_right]
termination_by y.toNat
decreasing_by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ (by assumption)

def lcm64 (a b : BitVec 32) : BitVec 64 :=
  let g := gcd32 a b
  if 0 < g.toNat then (a / g).setWidth 64 * b.setWidth 64 else 0#64

theorem lcm64_exact (a b : BitVec 32) :
    (lcm64 a b).toNat =
      if 0 < Nat.gcd a.toNat b.toNat then a.toNat * b.toNat / Nat.gcd a.toNat b.toNat
      else 0 := by
  have ha := a.isLt
  have hb := b.isLt
  have bound {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) : x*y < 2^64 :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (show x ≤ 4294967295 by omega) (show y ≤ 4294967295 by omega))
      (by decide)
  unfold lcm64
  dsimp only
  rw [gcd32_exact]
  split
  · have hq := Nat.div_le_self a.toNat (Nat.gcd a.toNat b.toNat)
    have hq32 := Nat.lt_of_le_of_lt hq ha
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_udiv,
        gcd32_exact, Nat.mod_eq_of_lt (show a.toNat / Nat.gcd a.toNat b.toNat < 2^64 by omega),
        Nat.mod_eq_of_lt (show b.toNat < 2^64 by omega), Nat.mod_eq_of_lt (bound hq32 hb),
        Nat.div_mul_right_comm (Nat.gcd_dvd_left _ _) b.toNat]
  · rfl

end Raptor.Euclid

#print axioms Raptor.Euclid.lcm64_exact
