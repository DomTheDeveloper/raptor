import Std

/-! Word operations selected by arithfold.js and bitloops.js after the
input checks. The scan lemmas cover either operand width, including
the full unsigned 32-bit range. -/
namespace Raptor.ChipLowering

theorem positive_ceil (x d : Nat) (hx : 0 < x) (hd : 0 < d) :
    1 + (x - 1) / d = (x + d - 1) / d ∧ 1 + (x - 1) / d ≤ x := by
  rw [show x + d - 1 = x - 1 + d by omega, Nat.add_div_right _ hd]
  have := Nat.div_le_self (x - 1) d
  omega

/-- Exact operations of the direct branch, including unsigned widening,
the nonzero divisor and narrowing the quotient before return. The table
path's additional reciprocal accuracy bound is unnecessary here. -/
theorem direct_division (x p m : UInt32) (hx : 0 < x.toNat)
    (hm : 2 ≤ m.toNat) (cap : m.toNat ≤ 256) :
    let d := p.toNat % m.toNat + 1
    let divisor := p % m + 1
    let q : UInt64 := 1 + (x.toUInt64 - 1) / divisor.toUInt64
    divisor.toNat = d ∧ 0 < divisor.toNat ∧ q.toNat ≤ x.toNat ∧
      q.toUInt32.toNat = (x.toNat + d - 1) / d := by
  dsimp only
  have hindex := Nat.mod_lt p.toNat (by omega : 0 < m.toNat)
  have hdiv : (p % m + 1).toNat = p.toNat % m.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_mod, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hsub : (1 : UInt64) ≤ x.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_one, UInt32.toNat_toUInt64]
    exact hx
  obtain ⟨eq, le⟩ := positive_ceil x.toNat (p.toNat % m.toNat + 1) hx (by omega)
  have hword := x.toNat_lt
  refine ⟨hdiv, by omega, ?_⟩
  rw [UInt64.toNat_toUInt32, UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_div,
    UInt64.toNat_sub_of_le _ _ hsub, UInt64.toNat_one, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64, hdiv,
    Nat.mod_eq_of_lt (b := 2^64) (by omega), Nat.mod_eq_of_lt (b := 2^32) (by omega)]
  exact ⟨le, eq⟩

private theorem scan_input (w x : Nat) (pos : 0 < x) (fits : x < 2^w) :
    (BitVec.ofNat w x).toNat = x ∧ BitVec.ofNat w x ≠ 0#w := by
  have hv : (BitVec.ofNat w x).toNat = x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  refine ⟨hv, ?_⟩
  intro h
  rw [h, BitVec.toNat_zero] at hv
  omega

/-- The positive-domain CLZ count produces the same bit length used
in RadixWidth.digits, without forming the potentially wider odd word. -/
theorem leading_scan (w x : Nat) (hw : 0 < w) (pos : 0 < x) (fits : x < 2^w) :
    BitVec.ofNat w x ≠ 0#w ∧
      w - (BitVec.ofNat w x).clz.toNat = (2*x+1).log2 := by
  obtain ⟨hv, hn⟩ := scan_input w x pos fits
  refine ⟨hn, ?_⟩
  have lower := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero hw hn
  have upper := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat w x)
  rw [hv] at lower upper
  have hclz : (BitVec.ofNat w x).clz.toNat < w := by
    apply Nat.lt_of_not_ge
    intro h
    rw [Nat.sub_eq_zero_of_le h, Nat.pow_zero] at upper
    omega
  symm
  rw [Nat.log2_eq_iff (by omega)]
  constructor
  · rw [show w - (BitVec.ofNat w x).clz.toNat =
        (w - 1 - (BitVec.ofNat w x).clz.toNat) + 1 by omega, Nat.pow_succ]
    omega
  · rw [Nat.pow_succ]
    omega

/-- After i halvings the loop tests the low bit of x / 2^i. CTZ returns
the first odd value's index. Every preceding iteration is live and even. -/
theorem trailing_scan (w x : Nat) (pos : 0 < x) (fits : x < 2^w) :
    let word := BitVec.ofNat w x
    let n := word.ctz.toNat
    word ≠ 0#w ∧ n < (2*x+1).log2 ∧ x / 2^n % 2 = 1 ∧
      ∀ i < n, 0 < x / 2^i ∧ x / 2^i % 2 = 0 := by
  obtain ⟨hv, hn⟩ := scan_input w x pos fits
  let word := BitVec.ofNat w x
  let n := word.ctz.toNat
  have bound : 2^n ≤ x := by
    rw [← hv]
    exact BitVec.two_pow_ctz_le_toNat_of_ne_zero hn
  have bit (i : Nat) : word.getLsbD i = decide (x / 2^i % 2 = 1) := by
    change word.toNat.testBit i = _
    rw [show word.toNat = x from hv, Nat.testBit_eq_decide_div_mod_eq]
  refine ⟨hn, ?_, ?_, ?_⟩
  · change n + 1 ≤ _
    rw [Nat.le_log2 (by omega), Nat.pow_succ]
    omega
  · have h : word.getLsbD n = true := BitVec.getLsbD_true_ctz_of_ne_zero hn
    rw [bit, decide_eq_true_eq] at h
    exact h
  · intro i hi
    have le : 2^i ≤ x := Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi)) bound
    have h : word.getLsbD i = false := BitVec.getLsbD_false_of_lt_ctz hi
    rw [bit, decide_eq_false_iff_not] at h
    exact ⟨Nat.div_pos le (Nat.pow_pos (by decide)), by omega⟩

/-- The guarded narrow scan agrees with the wide scan on the entire
unsigned 32-bit domain. Zero exits before evaluating either intrinsic. -/
theorem guarded_ctz (x : Nat) (fits : x < 2^32) :
    (if x = 0 then 0 else (BitVec.ofNat 32 x).ctz.toNat) =
    (if x = 0 then 0 else (BitVec.ofNat 64 x).ctz.toNat) := by
  by_cases zero : x = 0
  · simp [zero]
  rw [if_neg zero, if_neg zero]
  obtain ⟨_, _, hit32, earlier32⟩ := trailing_scan 32 x (by omega) fits
  obtain ⟨_, _, hit64, earlier64⟩ := trailing_scan 64 x (by omega) (by omega)
  rcases Nat.lt_trichotomy (BitVec.ofNat 32 x).ctz.toNat
      (BitVec.ofNat 64 x).ctz.toNat with h | h | h
  · exact absurd hit32 (by rw [(earlier64 _ h).2]; decide)
  · exact h
  · exact absurd hit64 (by rw [(earlier32 _ h).2]; decide)

#print axioms positive_ceil
#print axioms direct_division
#print axioms leading_scan
#print axioms trailing_scan
#print axioms guarded_ctz
end Raptor.ChipLowering
