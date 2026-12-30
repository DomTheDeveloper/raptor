import Std

/-! Centered Euclidean remainders, exact suffix tables, and scalar digit layouts.
Theorems use arbitrary inputs and radices. Word-size and table bounds are explicit. -/
namespace Raptor.WordSelect

-- Row d of the suffix table uses only earlier rows. It is read with
-- r < d and is never read at d = 0.
def entry (d r : Nat) : Nat :=
  if r = 0 then d else entry r (d % r)
termination_by r
decreasing_by exact Nat.mod_lt _ (by omega)

theorem entry_exact (d r : Nat) : entry d r = Nat.gcd d r := by
  rw [entry]
  split
  · subst r; simp
  · rw [entry_exact r (d % r), Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
termination_by r
decreasing_by exact Nat.mod_lt _ (by omega)

theorem suffix_safe (x y : Nat) (hp : 0 < y) (hy : y < 128) :
    y * 128 + x % y < 128 * 128 ∧ entry y (x % y) < 256 := by
  have := Nat.mod_lt x hp
  rw [entry_exact]
  have := Nat.gcd_le_left (x % y) hp
  omega

def centered (x y : Nat) := min (x % y) (y - x % y)

theorem centered_lt (x y : Nat) (hy : 0 < y) :
    centered x y < y ∧ 2 * centered x y ≤ y := by
  have := Nat.mod_lt x hy
  unfold centered
  omega

theorem centered_exact (x y : Nat) (hy : 0 < y) :
    Nat.gcd y (centered x y) = Nat.gcd x y := by
  have step : Nat.gcd y (x % y) = Nat.gcd x y := by
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  unfold centered
  rcases Nat.le_total (x % y) (y - x % y) with h|h
  · rw [Nat.min_eq_left h, step]
  · rw [Nat.min_eq_right h, Nat.gcd_comm,
      ← Nat.gcd_sub_self_right (Nat.sub_le y (x % y)),
      Nat.sub_sub_self (Nat.le_of_lt (Nat.mod_lt x hy)), Nat.gcd_comm,
      Nat.gcd_sub_self_right (Nat.le_of_lt (Nat.mod_lt x hy)), Nat.gcd_comm, step]

def scan (x y : Nat) : Nat :=
  if y ≥ 128 then scan y (centered x y)
  else if y = 0 then x else entry y (x % y)
termination_by y
decreasing_by exact (centered_lt _ _ (by omega)).1

theorem scan_exact (x y : Nat) : scan x y = Nat.gcd x y := by
  rw [scan]
  split
  · rw [scan_exact y (centered x y), centered_exact _ _ (by omega)]
  · split
    · subst y; simp
    · rw [entry_exact, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
termination_by y
decreasing_by exact (centered_lt _ _ (by omega)).1

def divisor (a b : Nat) :=
  if max a b = min a b then max a b else scan (max a b) (min a b)

theorem divisor_exact (a b : Nat) : divisor a b = Nat.gcd a b := by
  unfold divisor
  split
  · have : a = b := by omega
    subst a; simp
  · rw [scan_exact]
    rcases Nat.le_total a b with h|h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Nat.gcd_comm]
    · rw [Nat.max_eq_left h, Nat.min_eq_right h]

theorem quotient_exact (a b : Nat) (safe : a*b < 2^63) :
    let g := divisor a b
    (if g = 0 then 0 else a/g*b) = a*b / Nat.gcd a b ∧ a/g*b < 2^63 := by
  rw [divisor_exact]
  dsimp only
  rw [Nat.div_mul_right_comm (Nat.gcd_dvd_left a b)]
  have := Nat.div_le_self (a*b) (Nat.gcd a b)
  split <;> simp_all <;> omega

-- A table row is a histogram, stored as a sum of digit weights.
def packed (B : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => B^d + packed B ds

theorem packed_append (B : Nat) (low high : List Nat) :
    packed B (low ++ high) = packed B low + packed B high := by
  induction low with
  | nil => simp [packed]
  | cons d ds ih => simp [packed, ih, Nat.add_assoc]

-- Digits below k contribute to l, which is bounded even if all the
-- source digits lie in the field immediately below k.
private theorem decompose (B k : Nat) (ds : List Nat) (hb : 0 < B) :
    ∃ l h : Nat, packed B ds = l + B^k * (ds.count k + B*h) ∧
      l * B ≤ ds.length * B^k := by
  induction ds with
  | nil => exact ⟨0, 0, by simp [packed]⟩
  | cons d ds ih =>
    obtain ⟨l,h,form,bound⟩ := ih
    simp only [packed, form, List.count_cons, List.length_cons, Nat.succ_mul]
    rcases Nat.lt_trichotomy d k with lt|eq|gt
    · have a := Nat.pow_le_pow_right hb (show d+1 ≤ k by omega)
      rw [Nat.pow_succ] at a
      refine ⟨B^d+l, h, ?_, ?_⟩
      · simp [Nat.ne_of_lt lt, Nat.add_assoc]
      · rw [Nat.add_mul]; omega
    · subst d
      refine ⟨l, h, ?_, by omega⟩
      simp only [beq_self_eq_true, if_true]; grind
    · obtain ⟨w, hw⟩ := Nat.pow_dvd_pow B (show k+1 ≤ d by omega)
      rw [Nat.pow_succ] at hw
      refine ⟨l, w+h, ?_, by omega⟩
      simp [Nat.ne_of_gt gt, hw]; grind

theorem field_exact (B k : Nat) (ds : List Nat) (room : ds.length < B) :
    packed B ds / B^k % B = ds.count k := by
  have hb : B > 0 := by omega
  have hp : B^k > 0 := Nat.pow_pos hb
  obtain ⟨l,h,form,bound⟩ := decompose B k ds hb
  have small : l < B^k := by
    apply (Nat.mul_lt_mul_right hb).mp
    rw [Nat.mul_comm (B^k)]
    exact Nat.lt_of_le_of_lt bound ((Nat.mul_lt_mul_right hp).mpr room)
  rw [form, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt small, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt List.count_le_length room)]

theorem packed_fits (B m : Nat) (ds : List Nat)
    (valid : ∀ d ∈ ds, d < m) (room : ds.length < B) : packed B ds < B^m := by
  have hb : B > 0 := by omega
  have aux (xs : List Nat) (h : ∀ d ∈ xs, d < m) :
      packed B xs * B ≤ xs.length * B^m := by
    induction xs with
    | nil => simp [packed]
    | cons d xs ih =>
      have hd := Nat.pow_le_pow_right hb (show d+1 ≤ m from h d (by simp))
      rw [Nat.pow_succ] at hd
      have := ih (by intros; apply h; simp_all)
      rw [packed, Nat.add_mul, List.length_cons, Nat.succ_mul]
      omega
  apply (Nat.mul_lt_mul_right hb).mp
  rw [Nat.mul_comm (B^m)]
  exact Nat.lt_of_le_of_lt (aux _ valid) ((Nat.mul_lt_mul_right (Nat.pow_pos hb)).mpr room)

theorem select_exact (bits m k : Nat) (low high : List Nat)
    (valid : ∀ d ∈ low ++ high, d < m)
    (room : low.length + high.length < 2^bits) (word : bits*m ≤ 32) (key : k < m) :
    let sum := packed (2^bits) low + packed (2^bits) high
    sum < 2^32 ∧ bits*k < 32 ∧
      (sum >>> (bits*k)) &&& (2^bits - 1) = (low ++ high).count k := by
  have space : (low ++ high).length < 2^bits := by simpa using room
  have h := packed_fits _ _ _ valid space
  rw [← Nat.pow_mul] at h
  have fit := Nat.pow_le_pow_right (by decide : 0 < 2) word
  intro sum
  unfold sum
  rw [← packed_append, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul]
  refine ⟨by omega, ?_, field_exact _ _ _ space⟩
  by_cases hz : bits = 0
  · simp [hz]
  · have := Nat.mul_lt_mul_of_pos_left key (show bits > 0 by omega)
    omega

-- Lists are little-endian. The high group stops as soon as its quotient
-- is zero, whereas the low group must sometimes include zero padding.
def digits (m : Nat) (hm : 1 < m) (n : Nat) : List Nat :=
  if n = 0 then [] else n%m :: digits m hm (n/m)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hm

def padded (m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, n => n%m :: padded m w (n/m)

theorem padded_length (m w n : Nat) : (padded m w n).length = w := by
  induction w generalizing n with
  | zero => simp [padded]
  | succ w ih => simp [padded, ih]

theorem digits_length (m : Nat) (hm : 1 < m) (w n : Nat) (small : n < m^w) :
    (digits m hm n).length ≤ w := by
  induction w generalizing n with
  | zero =>
    simp at small
    rw [digits]
    simp [small]
  | succ w ih =>
    rw [Nat.pow_succ] at small
    have h := ih (n/m) ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr small)
    rw [digits]
    split <;> simp <;> omega

theorem digits_valid (m : Nat) (hm : 1 < m) (n : Nat) :
    ∀ d ∈ digits m hm n, d < m := by
  rw [digits]
  split
  · simp
  · intro d hd
    rcases List.mem_cons.mp hd with h|h
    · exact h ▸ Nat.mod_lt n (by omega)
    · exact digits_valid m hm (n/m) d h
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hm

private theorem split_nonempty (m : Nat) (hm : 1 < m) (w n : Nat)
    (nonempty : n/m^w ≠ 0) :
    digits m hm n = padded m w (n%m^w) ++ digits m hm (n/m^w) := by
  induction w generalizing n with
  | zero => simp [padded]
  | succ w ih =>
    have hn : n ≠ 0 := by intro e; simp [e] at nonempty
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at nonempty
    rw [digits, if_neg hn, ih _ nonempty, Nat.pow_succ', padded,
        Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
    rfl

def lower (m : Nat) (hm : 1 < m) (w n : Nat) :=
  if n/m^w = 0 then digits m hm (n%m^w) else padded m w (n%m^w)

theorem split_exact (m : Nat) (hm : 1 < m) (w n : Nat) :
    lower m hm w n ++ digits m hm (n/m^w) = digits m hm n := by
  unfold lower
  split
  · rename_i h
    have small := Nat.lt_of_div_eq_zero (Nat.pow_pos (by omega : 0 < m)) h
    have zero : digits m hm 0 = [] := by rw [digits]; simp
    rw [Nat.mod_eq_of_lt small, h, zero]
    simp
  · exact (split_nonempty _ hm _ _ (by assumption)).symm

theorem layout_bounds (m : Nat) (hm : 1 < m) (w n : Nat)
    (safe : n < (m^w+1)*m^w) :
    n%m^w < m^w ∧ n/m^w ≤ m^w ∧ (lower m hm w n).length ≤ w ∧
    (digits m hm (n/m^w)).length ≤ w+1 := by
  have pos : 0 < m^w := Nat.pow_pos (by omega)
  have h := (Nat.div_lt_iff_lt_mul pos).mpr safe
  refine ⟨Nat.mod_lt _ pos, by omega, ?_, ?_⟩
  · unfold lower
    split
    · exact digits_length _ hm _ _ (Nat.mod_lt _ pos)
    · simp only [padded_length, Nat.le_refl]
  · exact digits_length _ hm _ _ (Nat.lt_of_le_of_lt (by omega : n/m^w ≤ m^w)
        (Nat.pow_lt_pow_right hm (by omega)))

def reverseFrom (m : Nat) (xs : List Nat) (start : Nat) :=
  xs.foldl (fun v d => v*m+d) start

theorem reverse_shift (m : Nat) (xs : List Nat) (a : Nat) :
    reverseFrom m xs a = a*m^xs.length + reverseFrom m xs 0 := by
  induction xs generalizing a with
  | nil => simp [reverseFrom]
  | cons d ds ih =>
    simp only [reverseFrom, List.foldl_cons, List.length_cons, Nat.pow_succ]
    change reverseFrom m ds (a*m+d) = _ + reverseFrom m ds (0*m+d)
    rw [ih (a*m+d), ih (0*m+d)]
    grind

theorem reverse_exact (m : Nat) (hm : 1 < m) (w n : Nat) :
    let low := lower m hm w n
    let high := digits m hm (n/m^w)
    reverseFrom m low 0 * m^high.length + reverseFrom m high 0 =
      reverseFrom m (digits m hm n) 0 := by
  intro low high
  rw [← reverse_shift, ← split_exact m hm w n]
  simp only [reverseFrom, List.foldl_append, low, high]


theorem histogram_exact (m : Nat) (hm : 1 < m) (w n bits key : Nat)
    (safe : n < (m^w+1)*m^w) (room : 2*w+1 < 2^bits) (word : bits*m ≤ 32)
    (valid : key < m) :
    let sum := packed (2^bits) (lower m hm w n) + packed (2^bits) (digits m hm (n/m^w))
    sum < 2^32 ∧ bits*key < 32 ∧
      (sum >>> (bits*key)) &&& (2^bits - 1) = (digits m hm n).count key := by
  obtain ⟨_,_,hl,hh⟩ := layout_bounds _ hm _ _ safe
  have h := select_exact bits m key (lower m hm w n) (digits m hm (n/m^w))
    (by rw [split_exact]; apply digits_valid) (by omega) word valid
  rw [split_exact] at h
  exact h

theorem reverse_bound (m : Nat) (_hm : 1 < m) (xs : List Nat)
    (valid : ∀ d ∈ xs, d < m) : reverseFrom m xs 0 < m^xs.length := by
  induction xs with
  | nil => simp [reverseFrom]
  | cons d ds ih =>
    have hd := valid d (by simp)
    have hs := ih (by intros; apply valid; simp_all)
    have h := Nat.mul_le_mul_right (m^ds.length) (show d+1 ≤ m by omega)
    rw [Nat.succ_mul] at h
    rw [List.length_cons, Nat.pow_succ']
    change reverseFrom m ds (0*m+d) < _
    rw [reverse_shift]
    simp only [Nat.zero_mul,Nat.zero_add]; omega

theorem reverse_fits (m : Nat) (hm : 1 < m) (w n : Nat)
    (safe : n < (m^w+1)*m^w) (radix : m ≤ 32) (table : m^w ≤ 1024) :
    let low := lower m hm w n
    let high := digits m hm (n/m^w)
    reverseFrom m low 0 < 2^16 ∧ reverseFrom m high 0 < 2^16 ∧
      m^high.length < 2^16 ∧
      reverseFrom m low 0 * m^high.length + reverseFrom m high 0 < 2^32 := by
  intro low high
  obtain ⟨_,_,hl,hh⟩ := layout_bounds _ hm _ _ safe
  have a : m^low.length ≤ 1024 :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) hl) table
  have b : m^high.length ≤ 32768 := by
    have h := Nat.pow_le_pow_right (show m > 0 by omega) hh
    rw [Nat.pow_succ] at h
    exact Nat.le_trans h (Nat.mul_le_mul table radix)
  have l : reverseFrom m low 0 < m^low.length := by
    apply reverse_bound m hm
    intro d hd
    apply digits_valid m hm n
    rw [← split_exact m hm w n]
    exact List.mem_append_left _ hd
  have h : reverseFrom m high 0 < m^high.length := reverse_bound m hm _ (digits_valid _ hm _)
  have := Nat.mul_le_mul (show reverseFrom m low 0 ≤ 1024 by omega) b
  omega

-- Capped affine sums. The intercept is advanced by loss*cut at each
-- transition. The same update bounds every intermediate unsigned sum.
theorem cap_transition (x cut loss intercept next : Nat)
    (continuous : next = intercept + loss*cut)
    (prior : Nat) (bound : prior ≤ intercept) :
    loss * min x cut ≤ next ∧ prior + loss * min x cut ≤ next := by
  have := Nat.mul_le_mul_left loss (Nat.min_le_right x cut)
  omega

theorem cap_finish (x top slope intercept prior : Nat) (hx : x ≤ top)
    (bound : prior ≤ intercept) (fit : intercept + slope*top < 2^32) :
    slope*x < 2^32 ∧ prior + slope*x < 2^32 := by
  have := Nat.mul_le_mul_left slope hx
  omega

end Raptor.WordSelect

#print axioms Raptor.WordSelect.divisor_exact
#print axioms Raptor.WordSelect.quotient_exact
#print axioms Raptor.WordSelect.histogram_exact
#print axioms Raptor.WordSelect.reverse_exact
#print axioms Raptor.WordSelect.reverse_fits

#print axioms Raptor.WordSelect.cap_transition
#print axioms Raptor.WordSelect.cap_finish
