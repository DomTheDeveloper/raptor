import Std
/-! Integer-ring semantics for widened FPGA lowering. Parser, graph extraction,
and Verilog translation remain separate trust boundaries. -/
namespace Raptor.RingPolynomial

inductive Expr where
  | literal (value : Int)
  | input (index : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

def Expr.eval (env : Nat → Int) : Expr → Int
  | .literal x => x
  | .input i => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

def Expr.bits (env : Nat → Int) (w : Nat) : Expr → BitVec w
  | .literal x => BitVec.ofInt w x
  | .input i => BitVec.ofInt w (env i)
  | .add a b => a.bits env w + b.bits env w
  | .sub a b => a.bits env w - b.bits env w
  | .mul a b => a.bits env w * b.bits env w

theorem modular_correct (env : Nat → Int) (e : Expr) (w : Nat) :
    e.bits env w = BitVec.ofInt w (e.eval env) := by
  induction e with
  | literal => rfl
  | input => rfl
  | add a b ha hb => simp [Expr.bits, Expr.eval, ha, hb, BitVec.ofInt_add]
  | sub a b ha hb =>
    simp only [Expr.bits, Expr.eval, ha, hb]
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.sub_eq_add_neg]
    congr 1
    exact BitVec.ofInt_neg.symm
  | mul a b ha hb => simp [Expr.bits, Expr.eval, ha, hb, BitVec.ofInt_mul]

theorem signed_exact (env : Nat → Int) (e : Expr) (w : Nat) (hw : 0 < w)
    (lo : -2^(w-1) ≤ e.eval env) (hi : e.eval env < 2^(w-1)) :
    (e.bits env w).toInt = e.eval env := by
  rw [modular_correct]
  exact BitVec.toInt_ofInt_eq_self hw lo hi

theorem modulo_exact (env : Nat → Int) (e : Expr) (w : Nat) :
    ((e.bits env w).toNat : Int) = e.eval env % (2^(w : Nat) : Int) := by
  rw [modular_correct, BitVec.toNat_ofInt]
  have hd : (2 : Int)^w ≠ 0 := by exact Int.pow_ne_zero (by decide : (2:Int) ≠ 0)
  have hr : 0 ≤ e.eval env % (2 : Int)^w := Int.emod_nonneg _ hd
  rw [Int.natCast_pow]; exact Int.toNat_of_nonneg hr

-- Multiplication of arbitrary signed intervals uses all four corners.
theorem multiply_interval (a b alo ahi blo bhi : Int)
    (ha : alo ≤ a ∧ a ≤ ahi) (hb : blo ≤ b ∧ b ≤ bhi) :
    min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi)) ≤ a*b ∧
    a*b ≤ max (max (alo*blo) (alo*bhi)) (max (ahi*blo) (ahi*bhi)) := by
  by_cases ha' : 0 ≤ a <;> by_cases hbl : 0 ≤ blo <;> by_cases hbh : 0 ≤ bhi
  all_goals
    constructor
    · have h₁ : min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi)) ≤ alo*blo := by omega
      have h₂ : min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi)) ≤ alo*bhi := by omega
      have h₃ : min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi)) ≤ ahi*blo := by omega
      have h₄ : min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi)) ≤ ahi*bhi := by omega
      first
      | exact Int.le_trans h₁ (Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.1 hbl) (Int.mul_le_mul_of_nonneg_left hb.1 ha'))
      | exact Int.le_trans h₃ (Int.le_trans (Int.mul_le_mul_of_nonpos_right ha.2 (by omega)) (Int.mul_le_mul_of_nonneg_left hb.1 ha'))
      | exact Int.le_trans h₂ (Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.1 hbh) (Int.mul_le_mul_of_nonpos_left (by omega) hb.2))
      | exact Int.le_trans h₄ (Int.le_trans (Int.mul_le_mul_of_nonpos_right ha.2 (by omega)) (Int.mul_le_mul_of_nonpos_left (by omega) hb.2))
    · have h₁ : alo*blo ≤ max (max (alo*blo) (alo*bhi)) (max (ahi*blo) (ahi*bhi)) := by omega
      have h₂ : alo*bhi ≤ max (max (alo*blo) (alo*bhi)) (max (ahi*blo) (ahi*bhi)) := by omega
      have h₃ : ahi*blo ≤ max (max (alo*blo) (alo*bhi)) (max (ahi*blo) (ahi*bhi)) := by omega
      have h₄ : ahi*bhi ≤ max (max (alo*blo) (alo*bhi)) (max (ahi*blo) (ahi*bhi)) := by omega
      first
      | exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb.2 ha') (Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.2 hbh) h₄)
      | exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb.2 ha') (Int.le_trans (Int.mul_le_mul_of_nonpos_right ha.1 (by omega)) h₂)
      | exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hb.1) (Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.2 hbl) h₃)
      | exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hb.1) (Int.le_trans (Int.mul_le_mul_of_nonpos_right ha.1 (by omega)) h₁)

-- Truncating remainder (Raptor's signed semantics) is NOT simply the low
-- bits for negative dividends. Preserve the signed correction.
theorem truncating_remainder (x d : Int) (hd : 0 < d) :
    x.tmod d = if x < 0 ∧ x % d ≠ 0 then x % d - d else x % d := by
  rw [Int.tmod_eq_emod]
  have hdiv : d ∣ x ↔ x % d = 0 := Int.dvd_iff_emod_eq_zero
  by_cases h : x < 0
  · have hn : ¬0 ≤ x := by omega
    by_cases hm : x % d = 0
    · rw [if_pos (Or.inr (hdiv.mpr hm)), if_neg (by omega : ¬(x < 0 ∧ x % d ≠ 0))]
      omega
    · have hnd : ¬ d ∣ x := fun hh => hm (hdiv.mp hh)
      rw [if_neg (fun hh => hh.elim hn hnd), if_pos ⟨h, hm⟩]
      rw [Int.natAbs_of_nonneg (show 0 ≤ d by omega)]
  · have hn : 0 ≤ x := by omega
    rw [if_pos (Or.inl hn), if_neg (by omega : ¬(x < 0 ∧ x % d ≠ 0))]
    omega

theorem truncating_bits (env : Nat → Int) (e : Expr) (w : Nat) :
    let x := e.eval env
    let r := ((e.bits env w).toNat : Int)
    x.tmod ((2:Int)^w) = if x < 0 ∧ r ≠ 0 then r - (2:Int)^w else r := by
  dsimp
  rw [modulo_exact]
  exact truncating_remainder _ _ (Int.pow_pos (by decide))

-- Truncating a child wire before lowering its parent never changes its
-- residue at a still narrower width. This addresses the mixed-width DAG.
theorem narrow_wire (x : Int) (v w : Nat) (h : v ≤ w) :
    (BitVec.ofInt w x).setWidth v = BitVec.ofInt v x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hw : (↑((2:Nat)^w) : Int) ≠ 0 := by
    rw [Int.natCast_pow]
    exact Int.pow_ne_zero (by decide)
  have congruence : (↑((2:Nat)^v) : Int) ∣ (↑((2:Nat)^w) : Int) :=
    Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 h)
  rw [← Int.emod_emod_of_dvd x congruence]
  have h' := Int.toNat_emod (Int.emod_nonneg x hw) (Int.natCast_nonneg ((2:Nat)^v))
  rw [h']
  rfl

-- A signed child narrower than the parent is extended only if the child's
-- signed interval certificate proves that its own encoding was exact.
theorem extend_signed (x : Int) (w v : Nat) (hw : 0 < w) (h : w ≤ v)
    (lo : -2^(w-1) ≤ x) (hi : x < 2^(w-1)) :
    (BitVec.ofInt w x).signExtend v = BitVec.ofInt v x := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le h, BitVec.toInt_ofInt_eq_self hw lo hi]
  have p := Nat.pow_le_pow_right (n:=2) (by decide) (show w-1 ≤ v-1 by omega)
  have hp : (↑((2:Nat)^(w-1)) : Int) ≤ (↑((2:Nat)^(v-1)) : Int) := by omega
  rw [Int.natCast_pow, Int.natCast_pow] at hp
  change (2:Int)^(w-1) ≤ (2:Int)^(v-1) at hp
  symm
  exact BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)

theorem extend_unsigned (x : Int) (w v : Nat) (h : w ≤ v)
    (lo : 0 ≤ x) (hi : x < (2:Int)^w) :
    (BitVec.ofInt w x).setWidth v = BitVec.ofInt v x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have p := Nat.pow_le_pow_right (n:=2) (by decide) h
  have hp : (↑((2:Nat)^w) : Int) ≤ (↑((2:Nat)^v) : Int) := by omega
  have hhi : x < (↑((2:Nat)^w) : Int) := by
    rw [Int.natCast_pow]
    exact hi
  have hv : x < (↑((2:Nat)^v) : Int) := by omega
  rw [Int.emod_eq_of_lt lo hhi, Int.emod_eq_of_lt lo hv]
  have ht : x.toNat < 2^v := by have hx := Int.toNat_of_nonneg lo; omega
  exact Nat.mod_eq_of_lt ht

-- Bit-level strength reduction: shift is exactly multiplication by a
-- positive power of two at the destination width, including overflow.
theorem shift_mul {w s : Nat} (x : BitVec w) :
    x <<< s = x * BitVec.ofNat w (2^s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.mul_mod_mod]

-- The constant optimizer's independently checked modular coefficient
-- equality is sufficient for replacing the multiplication.
theorem constant_plan (x c replacement : Int) (w : Nat)
    (certificate : c % (2:Int)^w = replacement % (2:Int)^w) :
    BitVec.ofInt w x * BitVec.ofInt w c =
      BitVec.ofInt w x * BitVec.ofInt w replacement := by
  have he : BitVec.ofInt w c = BitVec.ofInt w replacement := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.natCast_pow]
    exact congrArg Int.toNat certificate
  rw [he]

-- Local normalized literal factors and CSE require no domain assumptions.
theorem factor_add (c d x : Int) : c*x + d*x = (c+d)*x := by grind
theorem factor_sub (c d x : Int) : c*x - d*x = (c-d)*x := by grind
theorem factor_nested (c d x : Int) : c*(d*x) = (c*d)*x := by grind

-- The other special interval rule is x*x: if the interval crosses zero,
-- its lower bound is precisely zero. Otherwise use the nearer endpoint.
private theorem squareMono (a b : Int) (h₀ : 0 ≤ a) (h : a ≤ b) :
    a*a ≤ b*b := by
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h h₀)
    (Int.mul_le_mul_of_nonneg_left h (by omega))

private theorem squareNonnegative (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hh := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rwa [Int.neg_mul_neg] at hh

theorem square_interval (x lo hi : Int) (h : lo ≤ x ∧ x ≤ hi) :
    (if lo ≤ 0 ∧ 0 ≤ hi then 0 else min (lo*lo) (hi*hi)) ≤ x*x ∧
      x*x ≤ max (lo*lo) (hi*hi) := by
  constructor
  · split
    · exact squareNonnegative x
    · next hh =>
      by_cases hlo : 0 ≤ lo
      · have hm := squareMono lo x hlo h.1
        omega
      · have hh' : hi ≤ 0 := by omega
        have hm := squareMono (-hi) (-x) (by omega) (by omega)
        rw [Int.neg_mul_neg, Int.neg_mul_neg] at hm
        omega
  · by_cases hx : 0 ≤ x
    · have hm := squareMono x hi hx h.2
      omega
    · have hm := squareMono (-x) (-lo) (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at hm
      omega

structure Wire where
  width : Nat
  signed : Bool

def Wire.resize (info : Wire) (x : BitVec info.width) (w : Nat) : BitVec w :=
  if w ≤ info.width || !info.signed then x.setWidth w else x.signExtend w

def Wire.valid (info : Wire) (cap : Nat) (value : Int) : Prop :=
  cap ≤ info.width ∨
  (if info.signed then 0 < info.width ∧ -2^(info.width-1) ≤ value ∧ value < 2^(info.width-1)
    else 0 ≤ value ∧ value < 2^info.width)

theorem resize_correct (info : Wire) (x : Int) (w cap : Nat)
    (h : w ≤ cap) (cert : info.valid cap x) :
    info.resize (BitVec.ofInt info.width x) w = BitVec.ofInt w x := by
  unfold Wire.resize
  by_cases hn : w ≤ info.width
  · simp [hn, narrow_wire x w info.width hn]
  · have hx : info.width ≤ w := by omega
    have hc : ¬cap ≤ info.width := by omega
    have he : if info.signed then 0 < info.width ∧ -2^(info.width-1) ≤ x ∧ x < 2^(info.width-1)
      else 0 ≤ x ∧ x < 2^info.width := cert.resolve_left hc
    cases hs : info.signed
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
      simp [hn, extend_unsigned x info.width w hx he.1 he.2]
    · simp only [hs, ↓reduceIte] at he
      simp [hn, extend_signed x info.width w he.1 hx he.2.1 he.2.2]

-- Mixed-width DAGs may share arbitrary pure nodes. The tree unfolding below
-- gives the same arithmetic semantics; sharing changes storage, not values.
inductive Net where
  | leaf (info : Wire) (x : Int)
  | add (info : Wire) (a b : Net)
  | sub (info : Wire) (a b : Net)
  | mul (info : Wire) (a b : Net)

def Net.info : Net → Wire
  | .leaf i _ | .add i _ _ | .sub i _ _ | .mul i _ _ => i

def Net.value : Net → Int
  | .leaf _ x => x
  | .add _ a b => a.value + b.value
  | .sub _ a b => a.value - b.value
  | .mul _ a b => a.value * b.value

def Net.execute : (e : Net) → BitVec e.info.width
  | .leaf i x => BitVec.ofInt i.width x
  | .add i a b => a.info.resize a.execute i.width + b.info.resize b.execute i.width
  | .sub i a b => a.info.resize a.execute i.width - b.info.resize b.execute i.width
  | .mul i a b => a.info.resize a.execute i.width * b.info.resize b.execute i.width

def Net.checked (cap : Nat) : Net → Prop
  | .leaf i x => i.valid cap x
  | .add i a b => i.width ≤ cap ∧ i.valid cap (a.value+b.value) ∧ a.checked cap ∧ b.checked cap
  | .sub i a b => i.width ≤ cap ∧ i.valid cap (a.value-b.value) ∧ a.checked cap ∧ b.checked cap
  | .mul i a b => i.width ≤ cap ∧ i.valid cap (a.value*b.value) ∧ a.checked cap ∧ b.checked cap

theorem Net.checkedW (e : Net) (cap : Nat) (h : e.checked cap) :
    e.info.valid cap e.value := by
  cases e <;> simp_all only [Net.checked, Net.info, Net.value]

-- Every internal node is exact in its own residue ring, even when a
-- different width is used at its operands. The cap is the root width.
theorem mixed_net_correct (cap : Nat) (e : Net) (h : e.checked cap) :
    e.execute = BitVec.ofInt e.info.width e.value := by
  induction e with
  | leaf => rfl
  | add i a b ha hb =>
    rcases h with ⟨hw, _, hca, hcb⟩
    change a.info.resize a.execute i.width + b.info.resize b.execute i.width = BitVec.ofInt i.width (a.value + b.value)
    rw [ha hca, hb hcb]
    rw [resize_correct a.info a.value i.width cap hw (a.checkedW cap hca),
        resize_correct b.info b.value i.width cap hw (b.checkedW cap hcb), BitVec.ofInt_add]
  | sub i a b ha hb =>
    rcases h with ⟨hw, _, hca, hcb⟩
    change a.info.resize a.execute i.width - b.info.resize b.execute i.width = BitVec.ofInt i.width (a.value - b.value)
    rw [ha hca, hb hcb]
    rw [resize_correct a.info a.value i.width cap hw (a.checkedW cap hca),
        resize_correct b.info b.value i.width cap hw (b.checkedW cap hcb),
        Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  | mul i a b ha hb =>
    rcases h with ⟨hw, _, hca, hcb⟩
    change a.info.resize a.execute i.width * b.info.resize b.execute i.width = BitVec.ofInt i.width (a.value * b.value)
    rw [ha hca, hb hcb]
    rw [resize_correct a.info a.value i.width cap hw (a.checkedW cap hca),
        resize_correct b.info b.value i.width cap hw (b.checkedW cap hcb), BitVec.ofInt_mul]

end Raptor.RingPolynomial

#print axioms Raptor.RingPolynomial.modular_correct
#print axioms Raptor.RingPolynomial.signed_exact
#print axioms Raptor.RingPolynomial.modulo_exact
#print axioms Raptor.RingPolynomial.multiply_interval

#print axioms Raptor.RingPolynomial.truncating_bits

#print axioms Raptor.RingPolynomial.narrow_wire
#print axioms Raptor.RingPolynomial.extend_signed
#print axioms Raptor.RingPolynomial.extend_unsigned
#print axioms Raptor.RingPolynomial.shift_mul
#print axioms Raptor.RingPolynomial.constant_plan

#print axioms Raptor.RingPolynomial.square_interval
#print axioms Raptor.RingPolynomial.resize_correct
#print axioms Raptor.RingPolynomial.mixed_net_correct
