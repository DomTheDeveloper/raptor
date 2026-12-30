import Std

/-! Block arithmetic for byte windows, sum-of-squares and position-weighted
reductions. Lists represent the admitted lanes after peeling the history. -/
namespace Raptor.StreamBlocks

-- The final load ends at n. Every lagged address is valid, including the
-- masked overlap, because at least one full block has already been read.
theorem overlapBounds {n width cursor lag size lane : Nat}
    (full : width+size ≤ cursor) (tail : cursor < n) (leftover : n-cursor < size)
    (history : lag ≤ width) (index : lane < size) :
    lag ≤ n-size ∧ n-size+lane-lag < n ∧
    (size-(n-cursor) ≤ lane ↔ cursor ≤ n-size+lane) := by omega

theorem overlapSum (terms : List Nat) (cursor size : Nat)
    (full : size ≤ cursor) (tail : cursor ≤ terms.length)
    (leftover : terms.length-cursor ≤ size) :
    (terms.take cursor).sum +
      (((terms.drop (terms.length-size)).drop (size-(terms.length-cursor))).sum) =
    terms.sum := by
  rw [List.drop_drop, show terms.length-size+(size-(terms.length-cursor)) = cursor by omega,
      ← List.sum_append, List.take_append_drop]

-- Include the masked tail in the count of additions to a 16-bit subtotal.
theorem subtotalFits {count bound : Nat} (full : count < 65535 / bound) :
    (count + 1) * bound < 2^16 := by
  have h := Nat.mul_le_mul_right bound (show count+1 ≤ 65535 / bound by omega)
  have := Nat.div_mul_le_self 65535 bound
  omega

abbrev Byte := Fin 256

-- A checked seed may fail the guard. Once peeled, comparing against any
-- sentinel at least 256 always admits the previous byte.
theorem absDifference (prev curr : Byte) (sentinel : Nat) (hs : 256 ≤ sentinel) :
    (if prev.val < sentinel then
      if curr.val ≥ prev.val then curr.val-prev.val else prev.val-curr.val
     else 0) = max curr.val prev.val - min curr.val prev.val := by
  have := prev.isLt
  rw [if_pos (show prev.val < sentinel by omega)]
  split <;> omega

def weighted (origin : Nat) : List Byte → Nat
  | [] => 0
  | b::bs => (origin+1)*b.val + weighted (origin+1) bs

-- Only local weights 1..4096 need to be represented in short lanes.
theorem shift (origin offset : Nat) (bs : List Byte) :
    weighted (origin+offset) bs = origin * (bs.map Fin.val).sum + weighted offset bs := by
  induction bs generalizing offset with
  | nil => simp [weighted]
  | cons b bs ih =>
    simp only [weighted, Nat.add_assoc origin offset, ih, List.map_cons, List.sum_cons]
    grind

theorem splitChunk (origin : Nat) (bs tail : List Byte) :
    weighted origin (bs ++ tail) =
    origin * (bs.map Fin.val).sum + weighted 0 bs + weighted (origin+bs.length) tail := by
  rw [← shift, Nat.add_zero]
  induction bs generalizing origin with
  | nil => simp [weighted]
  | cons b bs ih =>
    simp only [List.cons_append, weighted, List.length_cons, ih]
    rw [show origin + (bs.length + 1) = origin + 1 + bs.length by omega]
    exact (Nat.add_assoc _ _ _).symm

private theorem weightedBound (origin : Nat) (bs : List Byte) :
    2 * weighted origin bs ≤ 255 * bs.length * (2*origin + bs.length + 1) := by
  induction bs generalizing origin with
  | nil => simp [weighted]
  | cons b bs ih =>
    have hb := Nat.mul_le_mul_left (origin+1) (show b.val ≤ 255 by omega)
    have rest := ih (origin+1)
    simp only [weighted, List.length_cons]
    grind

theorem positionFits (bs : List Byte) (h : bs.length ≤ 4096) :
    weighted 0 bs < 2^31 := by
  have := weightedBound 0 bs
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 255 h)
    (show 2*0 + bs.length + 1 ≤ 4097 by omega)
  omega

-- The callable entry limits n explicitly. The standalone entry admits
-- signed-32-bit lengths and accumulates chunks into an unsigned 128-bit sum.
private theorem globalBound (bs : List Byte) (n : Nat) (h : bs.length ≤ n) :
    2 * weighted 0 bs ≤ 255 * n * (n + 1) := by
  apply Nat.le_trans (weightedBound 0 bs)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 255 h) (by omega)

theorem positionWord (bs : List Byte) (h : bs.length ≤ 268435455) :
    weighted 0 bs < 2^63 := by
  have := globalBound bs _ h
  omega

theorem positionWide (bs : List Byte) (h : bs.length < 2^31) :
    weighted 0 bs < 2^128 := by
  have := globalBound bs (2^31) (by omega)
  omega

theorem chunkTermFits (bs : List Byte) (origin : Nat) (h : bs.length ≤ 4096)
    (small : origin < 2^31) :
    origin * (bs.map Fin.val).sum + weighted 0 bs < 2^63 := by
  rw [← shift, Nat.add_zero]
  have := weightedBound origin bs
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 255 h)
    (show 2*origin + bs.length + 1 ≤ 2^32+4097 by omega)
  omega

-- In the short dot kernel a running vector starts at 1..16. Even the
-- increment after the last complete group is representable in a short.
theorem shortWeights (group lane : Nat) (fits : 16*(group+1) ≤ 128) (index : lane < 16) :
    lane+1 + 16*group + 16 = 16*(group+1) + lane+1 ∧
    lane+1 + 16*group + 16 < 2^15 := by omega

-- Eight independent groups each consume sixteen consecutive bytes.
theorem groupIndex (i : Nat) (inside : i < 128) :
    i / 16 < 8 ∧ i % 16 < 16 ∧ 16*(i/16) + i%16 = i := by omega

def energy (bs : List Byte) := (bs.map fun b => b.val * b.val).sum

theorem energyFits (bs : List Byte) (h : bs.length ≤ 32768) :
    energy bs < 2^31 := by
  suffices energy bs ≤ bs.length * 65025 by omega
  clear h
  induction bs with
  | nil => simp [energy]
  | cons b bs ih =>
    have bound : b.val ≤ 255 := by omega
    have := Nat.mul_le_mul bound bound
    simp only [energy, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

end Raptor.StreamBlocks
