import Std
namespace Raptor.Residue
/-- The compile-time endpoint checks cover all admitted members of a class. -/
theorem bucket (x hi m c W B : Nat) (hx : x ≤ hi)
    (nowrap : (x%m*c)%W + (hi/m)*((m*c)%W) < W)
    (stable : ((x%m*c)%W + (hi/m)*((m*c)%W))/B = ((x%m*c)%W)/B) :
    ((x*c)%W)/B = ((x%m*c)%W)/B := by
  have low : (x*c)%W = ((x%m*c)%W + (x/m)*((m*c)%W))%W := by
    calc
      _ = ((x%m + m*(x/m))*c)%W := by rw [Nat.mod_add_div]
      _ = (x%m*c + (x/m)*(m*c))%W := by
        rw [Nat.add_mul, Nat.mul_comm m (x/m), Nat.mul_assoc]
      _ = _ := by rw [Nat.mod_add_mod, Nat.add_mod, Nat.add_mod (x%m*c) ((x/m)*((m*c)%W)), Nat.mul_mod_mod]
  have up : (x%m*c)%W + (x/m)*((m*c)%W) ≤ (x%m*c)%W + (hi/m)*((m*c)%W) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_div_right hx)) _
  rw [low, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt up nowrap)]
  apply Nat.le_antisymm
  · rw [← stable]
    exact Nat.div_le_div_right up
  · exact Nat.div_le_div_right (Nat.le_add_right _ _)
#print axioms bucket

/-- The masked, shifted high digit occupies bits l through l+h-1. -/
theorem packedHigh (x l h : Nat) (fit : l + h ≤ 32) (size : x < 2 ^ 32) :
    ((x >>> (32 - l - h)) &&& ((2 ^ h - 1) * 2 ^ l)) =
    (x >>> (32 - h)) * 2 ^ l := by
  have bound : x >>> (32 - h) < 2 ^ h := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2)),
        ← Nat.pow_add, show h + (32 - h) = 32 by omega]
    exact size
  conv => rhs; rw [← Nat.mod_eq_of_lt bound]
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
  by_cases hi : i ≥ l
  · rw [show 32-l-h+i = 32-h+(i-l) by omega]
    simp [hi, Bool.and_comm]
  · simp [hi]
#print axioms packedHigh

/-- Both runtime digits address the compile-time row, with the first axis fastest. -/
theorem packedIndex (x y cx cy mx my lx ly hx hy : Nat) (fit : lx + ly ≤ 32)
    (ax : x ≤ hx) (ay : y ≤ hy)
    (nx : (x%mx*cx)%2^32 + (hx/mx)*((mx*cx)%2^32) < 2^32)
    (sx : ((x%mx*cx)%2^32 + (hx/mx)*((mx*cx)%2^32))/2^(32-lx) =
        ((x%mx*cx)%2^32)/2^(32-lx))
    (ny : (y%my*cy)%2^32 + (hy/my)*((my*cy)%2^32) < 2^32)
    (sy : ((y%my*cy)%2^32 + (hy/my)*((my*cy)%2^32))/2^(32-ly) =
        ((y%my*cy)%2^32)/2^(32-ly)) :
    (((x*cx)%2^32) >>> (32-lx)) +
      ((((y*cy)%2^32) >>> (32-lx-ly)) &&& ((2^ly-1)*2^lx)) =
    (((y%my*cy)%2^32)/2^(32-ly))*2^lx + ((x%mx*cx)%2^32)/2^(32-lx) := by
  rw [packedHigh _ lx ly fit (Nat.mod_lt _ (by decide)),
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    bucket _ _ _ _ _ _ ax nx sx, bucket _ _ _ _ _ _ ay ny sy, Nat.add_comm]
#print axioms packedIndex
end Raptor.Residue
