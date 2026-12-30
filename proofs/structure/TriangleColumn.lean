import Std

/-! Column arithmetic in certified/src/arithfold.js. The two guards concern
the offset before widening and the full numerator before division. -/
namespace Raptor.TriangleColumn

theorem fold (s t : Nat) :
    s * (s + 1) / 2 + t = (s * s + (s + 2 * t)) / 2 := by
  rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_mul_div_left _ _ (by decide)]

def lane (x y t : UInt32) : UInt64 :=
  let s := x + y
  (s.toUInt64 * s.toUInt64 + (s + 2 * t).toUInt64) / 2

theorem exact_lane (x y t : UInt32)
    (small : x.toNat + y.toNat + 2 * t.toNat < 2^32)
    (large : (x.toNat + y.toNat) * (x.toNat + y.toNat + 1) + 2 * t.toNat < 2^63) :
    let s := x.toNat + y.toNat
    (lane x y t).toNat = s * (s + 1) / 2 + t.toNat ∧ (lane x y t).toNat < 2^63 := by
  let s := x.toNat + y.toNat
  have hs : (x+y).toNat = s := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (b := 2^32) (by omega)]
  have ht : (2*t).toNat = 2*t.toNat := by
    rw [UInt32.toNat_mul]
    change 2 * t.toNat % 2^32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have off : (x+y+2*t).toNat = s+2*t.toNat := by
    rw [UInt32.toNat_add, hs, ht, Nat.mod_eq_of_lt small]
  change s * (s+1) + 2*t.toNat < 2^63 at large
  rw [Nat.mul_succ] at large
  have eq : (lane x y t).toNat = (s*s + (s + 2*t.toNat)) / 2 := by
    unfold lane
    dsimp only
    rw [UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64,
        UInt32.toNat_toUInt64, hs, off, Nat.mod_eq_of_lt (by omega : s*s < 2^64),
        Nat.mod_eq_of_lt (by omega : s*s+(s+2*t.toNat) < 2^64)]
    rfl
  change (lane x y t).toNat = s * (s+1) / 2 + t.toNat ∧ _
  rw [fold, eq]
  exact ⟨rfl, by omega⟩

/-- Upper endpoints suffice for every row, including when the offset is
one of the two arguments. Conversion to the signed result is exact. -/
theorem guarded (x y t : UInt32) (X Y T : Nat)
    (hx : x.toNat ≤ X) (hy : y.toNat ≤ Y) (ht : t.toNat ≤ T)
    (small : X + Y + 2*T ≤ 4294967295)
    (large : (X+Y)*(X+Y+1) + 2*T ≤ 9223372036854775807) :
    let s := x.toNat + y.toNat
    (lane x y t).toInt64.toInt = Int.ofNat (s*(s+1)/2 + t.toNat) := by
  have mono := Nat.mul_le_mul (Nat.add_le_add hx hy)
    (Nat.add_le_add_right (Nat.add_le_add hx hy) 1)
  obtain ⟨eq, fits⟩ := exact_lane x y t (by omega) (by omega)
  have cast (z : UInt64) (hz : z.toNat < 2^63) : z.toInt64.toInt = Int.ofNat z.toNat := by
    have h := Int64.toInt_ofNat_of_lt hz
    rw [← UInt64.toInt64_ofNat', UInt64.ofNat_toNat] at h
    exact h
  rw [cast _ fits, eq]

#print axioms fold
#print axioms exact_lane
#print axioms guarded
end Raptor.TriangleColumn
