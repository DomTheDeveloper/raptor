import Std
namespace Raptor.RangeCover

/-- One residue may use several buckets. Equal-valued rows can share
    an index without assuming injectivity. -/
theorem covered {A : Type} (x hi m c W bucket : Nat)
    (hm : 0 < m) (hc : W ≤ m*c) (hx : x ≤ hi)
    (noWrap : ∀ r < m, r*c + (hi/m)*(m*c-W) < W)
    (table answer : Nat → A)
    (entries : ∀ r < m, ∀ j, r*c/bucket ≤ j →
       j ≤ (r*c+(hi/m)*(m*c-W))/bucket → table j = answer r) :
    table ((x*c % W)/bucket) = answer (x%m) := by
  have hr := Nat.mod_lt x hm
  have up : x%m*c + (x/m)*(m*c-W) ≤ x%m*c + (hi/m)*(m*c-W) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.div_le_div_right hx)) _
  have bound := Nat.lt_of_le_of_lt up (noWrap (x%m) hr)
  have ident : x*c = x%m*c + (x/m)*(m*c-W) + W*(x/m) := by
    calc
      x*c = (x%m+m*(x/m))*c := by rw [Nat.mod_add_div]
      _ = x%m*c + (x/m)*(m*c) := by
        rw [Nat.add_mul, Nat.mul_comm m (x/m), Nat.mul_assoc]
      _ = _ := by
        rw [Nat.add_assoc, Nat.mul_comm W (x/m), ← Nat.mul_add, Nat.sub_add_cancel hc]
  have low : x*c%W = x%m*c+(x/m)*(m*c-W) := by
    conv => lhs; rw [ident, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]
  rw [low]
  exact entries _ hr _ (Nat.div_le_div_right (Nat.le_add_right _ _)) (Nat.div_le_div_right up)

theorem index32 (x c : UInt32) (s : Nat) (hs : s < 32) :
    ((x * c) >>> UInt32.ofNat s).toNat = (x.toNat * c.toNat % 2^32) / 2^s := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_mul, UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (show s < 2^32 by omega), Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

/-- The unsigned distance check is exact at both domain endpoints. -/
theorem domain (x lo hi : UInt32) (h : lo ≤ hi) :
    (x - lo ≤ hi - lo) ↔ (lo ≤ x ∧ x ≤ hi) := by
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_sub, UInt32.toNat_sub_of_le _ _ h,
      UInt32.le_iff_toNat_le, UInt32.le_iff_toNat_le]
  have := x.toNat_lt
  have := lo.toNat_lt
  have := hi.toNat_lt
  have hlo := UInt32.le_iff_toNat_le.mp h
  by_cases hlt : x.toNat < lo.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2^32 - lo.toNat + x.toNat = 2^32 + (x.toNat - lo.toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

def valid (l h : UInt32 × UInt32) (x : UInt32 × UInt32) : Prop :=
  l.1 ≤ x.1 ∧ x.1 ≤ h.1 ∧ l.2 ≤ x.2 ∧ x.2 ≤ h.2

def bad (l h : UInt32 × UInt32) (x : UInt32 × UInt32) : Bool :=
  decide (x.1 - l.1 > h.1 - l.1) || decide (x.2 - l.2 > h.2 - l.2)

def peak (l : UInt32 × UInt32) : List (UInt32 × UInt32) → UInt32
  | [] => 0
  | x::xs => max (max (x.1-l.1) (x.2-l.2)) (peak l xs)

/-- Equal widths permit one maximum, including for different lower bounds. -/
theorem peak_valid (l h : UInt32 × UInt32) (a : l.1 ≤ h.1) (b : l.2 ≤ h.2)
    (same : h.1 - l.1 = h.2 - l.2) (rows : List (UInt32 × UInt32)) :
    peak l rows ≤ h.1 - l.1 ↔ ∀ x ∈ rows, valid l h x := by
  have m (u v z : UInt32) : max u v ≤ z ↔ u ≤ z ∧ v ≤ z := by
    change (if u ≤ v then v else u) ≤ z ↔ _
    split <;> simp only [UInt32.le_iff_toNat_le] at * <;> omega
  have second (v : UInt32) : v - l.2 ≤ h.1 - l.1 ↔ l.2 ≤ v ∧ v ≤ h.2 := by
    rw [same, domain _ _ _ b]
  induction rows with
  | nil => simp [peak]
  | cons x xs ih =>
    simp only [peak, m, ih, List.forall_mem_cons, domain _ _ _ a, second]
    simp [valid, and_assoc]

theorem validate (l h : UInt32 × UInt32) (a : l.1 ≤ h.1) (b : l.2 ≤ h.2)
    (rows : List (UInt32 × UInt32)) :
    rows.any (bad l h) = false ↔ ∀ x ∈ rows, valid l h x := by
  simp [List.any_eq_false, bad, valid, domain _ _ _ a, domain _ _ _ b, and_assoc]

/-- A prepass can reject before storing any output. On success it is
    enough for the inner kernel to agree on in-domain rows. -/
theorem checked_map {A : Type} (l h : UInt32 × UInt32) (a : l.1 ≤ h.1) (b : l.2 ≤ h.2)
    (rows : List (UInt32 × UInt32)) (prior : List A)
    (kernel spec : UInt32 × UInt32 → A)
    (ok : ∀ x, valid l h x → kernel x = spec x) :
    (if rows.any (bad l h) then prior else rows.map kernel) =
      (if rows.any (bad l h) then prior else rows.map spec) := by
  cases eqn : rows.any (bad l h) with
  | true => rfl
  | false =>
    have hv := (validate l h a b rows).mp eqn
    exact List.map_congr_left (fun x hx => ok x (hv x hx))

#print axioms covered
#print axioms index32
#print axioms domain
#print axioms peak_valid
#print axioms validate
#print axioms checked_map
end Raptor.RangeCover
