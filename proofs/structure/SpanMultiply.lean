import Std

/-!
# Two unsigned products for the interval overlap in arithfold.js

Each 64-bit lane carries one input. The two high dwords hold its quotient
and remainder. Only bits 32–47 of each product participate in the endpoint
calculation that reaches the output. We assume the lane layout, the swap of
the two lanes and the unsigned semantics of the emitted vector operations.
-/
namespace Raptor.SpanMultiply

/-- The first product gives the length. Multiplying its low word by the
divisor gives the start, with the entire reciprocal error below the split. -/
theorem dual_product {x c m W e : Nat} (hm : 0 < m) (hc : c*m = W + e)
    (guard : x*e < W) :
    x*c / W = x/m ∧
    (x*c % W)*m = x%m * W + x*e ∧
    (x*c % W)*m / W = x%m := by
  have hw : 0 < W := by omega
  have tail : x%m * W + x*e < W*m := by
    have h := Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Nat.mod_lt x hm))
    rw [Nat.succ_mul, Nat.mul_comm m W] at h
    omega
  have decomp : x*c*m = (x%m * W + x*e) + x/m * (W*m) := by
    have h := congrArg (· * W) (Nat.mod_add_div' x m)
    rw [Nat.add_mul, Nat.mul_right_comm (x/m), Nat.mul_assoc (x/m)] at h
    rw [Nat.mul_assoc x c, hc, Nat.mul_add]
    omega
  have high : x*c / W = x/m := by
    rw [← Nat.mul_div_mul_right (x*c) W hm, decomp,
        Nat.add_mul_div_right _ _ (Nat.mul_pos hw hm), Nat.div_eq_of_lt tail, Nat.zero_add]
  have low : (x*c % W)*m = x%m * W + x*e := by
    have h := congrArg (· * m) (Nat.mod_add_div' (x*c) W)
    rw [Nat.add_mul, high, Nat.mul_assoc (x/m), decomp] at h
    exact Nat.add_right_cancel h
  refine ⟨high, low, ?_⟩
  rw [low, Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt guard, Nat.zero_add]

def reciprocal (m : Nat) := (2^32 + m - 1) / m

/-- The lower bound on m is checked by spanRadix. The other three
conditions are the tests in spanLanes, using the larger input bound. -/
structure Admitted (m hi : Nat) : Prop where
  radix : 2 ≤ m
  scale : m ≤ 32768
  length : hi/m ≤ 32767
  error : hi * (reciprocal m * m - 2^32) < 2^32

theorem products {m hi x : Nat} (ok : Admitted m hi) (hx : x ≤ hi) :
    let c := reciprocal m
    let p := x*c
    let t := (p % 2^32)*m
    x < 2^30 ∧ c < 2^32 ∧ p < 2^64 ∧ t < 2^64 ∧
    p / 2^32 = x/m ∧ t / 2^32 = x%m ∧
    x/m ≤ 32767 ∧ x%m ≤ 32767 ∧ x%m + x/m ≤ 65534 := by
  obtain ⟨radix, scale, len, err⟩ := ok
  have hm : 0 < m := by omega
  have hq : x/m ≤ 32767 := Nat.le_trans (Nat.div_le_div_right hx) len
  have hr := Nat.mod_lt x hm
  have width := (Nat.div_lt_iff_lt_mul hm).mp (show x/m < 32768 by omega)
  have hw : x < 2^32 := by omega
  have hc : reciprocal m < 2^32 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have up : 2^32 ≤ reciprocal m * m := by
    have h := Nat.lt_mul_div_succ (2^32 + m - 1) hm
    rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at h
    unfold reciprocal
    omega
  have guard := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) err
  obtain ⟨q, _, r⟩ := dual_product hm (Nat.add_sub_of_le up).symm guard
  have hp := Nat.mul_lt_mul_of_lt_of_le hw (Nat.le_of_lt hc) (by decide)
  have ht := Nat.mul_lt_mul_of_lt_of_le (Nat.mod_lt (x*reciprocal m) (by decide : 0 < 2^32))
    (show m ≤ 2^32 by omega) (by decide)
  exact ⟨by omega, hc, hp, ht, q, r, hq, by omega, by omega⟩

def half (p : UInt64) := (p >>> 32).toUInt16

/-- Model the two selected halfwords as the start and exclusive end. -/
def lane (x m : Nat) : UInt16 × UInt16 :=
  let p := (UInt32.ofNat x).toUInt64 * UInt64.ofNat (reciprocal m)
  let t := p.toUInt32.toUInt64 * (UInt32.ofNat m).toUInt64
  (half t, half t + half p)

private theorem half_exact (p : UInt64) :
    (half p).toNat = p.toNat / 2^32 % 2^16 := by
  rw [half, UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem endpoints {m hi x : Nat} (ok : Admitted m hi) (hx : x ≤ hi) :
    (lane x m).1.toNat = x%m ∧ (lane x m).2.toNat = x%m + x/m := by
  obtain ⟨hw, hc, hp, ht, hq, hr, hlen, hstart, hend⟩ := products ok hx
  have hm := ok.scale
  simp only [lane, UInt16.toNat_add, half_exact, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt32.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show x < 2^32 by omega), Nat.mod_eq_of_lt (show m < 2^32 by omega),
    Nat.mod_eq_of_lt (show reciprocal m < 2^64 by omega), Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt ht, hq, hr, Nat.mod_eq_of_lt (show x/m < 2^16 by omega),
    Nat.mod_eq_of_lt (show x%m < 2^16 by omega),
    Nat.mod_eq_of_lt (show x%m + x/m < 2^16 by omega), and_self]

def overlap (a b m : Nat) : UInt16 :=
  let u := lane a m
  let v := lane b m
  let left := max u.1 v.1
  let right := min u.2 v.2
  if left ≤ right then right - left else 0

private theorem saturated (left right : UInt16) :
    (if left ≤ right then right - left else 0 : UInt16).toNat =
      right.toNat - left.toNat := by
  split
  · exact UInt16.toNat_sub_of_le _ _ ‹_›
  · rename_i h
    rw [UInt16.le_iff_toNat_le] at h
    rw [UInt16.toNat_zero]
    omega

/-- The selected output is the same natural subtraction used in EmptySpan.span. -/
theorem overlap_exact {m hi a b : Nat} (ok : Admitted m hi) (ha : a ≤ hi) (hb : b ≤ hi) :
    (overlap a b m).toNat = min (a%m + a/m) (b%m + b/m) - max (a%m) (b%m) := by
  obtain ⟨al, ar⟩ := endpoints ok ha
  obtain ⟨bl, br⟩ := endpoints ok hb
  simp only [overlap, saturated]
  simp only [min, max, apply_ite UInt16.toNat,
    UInt16.le_iff_toNat_le, al, ar, bl, br]

#print axioms dual_product
#print axioms products
#print axioms endpoints
#print axioms overlap_exact

end Raptor.SpanMultiply
