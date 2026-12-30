import Std

/-! Low-product reduction for fast.js and the scaled slots in freeze.js.
All quantities are natural numbers. The explicit mod models word wrap.
W is the word modulus, d the divisor, c the rounded reciprocal, e its excess. -/
namespace Raptor.LowProduct

theorem low_identity {x c d e W : Nat} (hd : 0 < d) (hc : c*d = W + e)
    (guard : x*e < W) :
    (x*c % W)*d = x%d * W + x*e := by
  have hw : 0 < W := by omega
  have bound : (x*c % W)*d < W*d := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ hw) hd
  have bound' : x%d*W + x*e < W*d := by
    have h := Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Nat.mod_lt x hd))
    rw [Nat.succ_mul, Nat.mul_comm d W] at h
    omega
  have h : (x*c % W)*d + W*((x*c/W)*d) =
      (x%d*W + x*e) + W*((x/d)*d) := by
    have a := congrArg (· * d) (Nat.mod_add_div (x*c) W)
    have b := congrArg (· * W) (Nat.mod_add_div x d)
    rw [Nat.add_mul, Nat.mul_assoc W, Nat.mul_assoc x c, hc, Nat.mul_add] at a
    rw [Nat.add_mul, Nat.mul_comm d (x/d), Nat.mul_comm (x/d*d) W] at b
    omega
  rw [← Nat.mul_assoc W (x*c/W), Nat.mul_right_comm W (x*c/W), ← Nat.mul_assoc W (x/d), Nat.mul_right_comm W (x/d)] at h
  have hm := congrArg (· % (W*d)) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt bound'] at hm
  exact hm

theorem remainder {x c d e W : Nat} (hd : 0 < d) (hc : c*d = W + e)
    (guard : x*e < W) : (x*c % W)*d / W = x%d := by
  rw [low_identity hd hc guard, Nat.add_comm, Nat.mul_comm (x%d),
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt guard, Nat.zero_add]

theorem scaled_slot {x c d e W n : Nat} (hd : 0 < d) (hc : c*d = W + e)
    (hn : 0 < n) (guard : x*e*n < W) : (x*c % W)*n / W = (x%d)*n / d := by
  have g : x*e < W := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn) guard
  have h : (x*c % W)*n*d = x%d*n*W + x*e*n := by
    rw [Nat.mul_right_comm, low_identity hd hc g, Nat.add_mul, Nat.mul_right_comm (x%d)]
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_right_comm (x%d*n/d), h]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) (Nat.le_add_right _ _)
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.mul_right_comm (x%d*n/d + 1), h]
    have b := Nat.lt_mul_div_succ (x%d*n) hd
    rw [Nat.mul_comm d] at b
    have b' := Nat.mul_le_mul_right W (Nat.succ_le_of_lt b)
    rw [Nat.succ_mul] at b'
    omega

#print axioms remainder
#print axioms scaled_slot
end Raptor.LowProduct
