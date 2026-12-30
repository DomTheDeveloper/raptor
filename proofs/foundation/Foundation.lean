import Std

/-!
Correctness of finite integer object layouts. Fields occur in declaration
order, most significant first. Natural numbers model unsigned bit strings.
The hypotheses require a valid inclusive range for every stored value
and sufficient space for the entire range, including both endpoints.
-/
namespace Raptor.Foundation

structure Field where
  lo : Int
  hi : Int
  bits : Nat

def Field.span (f : Field) : Nat := (f.hi - f.lo).toNat

/-- Least number of bits for all offsets in [0, span]. -/
def minBits (span : Nat) : Nat :=
  if span = 0 then 0 else span.log2 + 1

theorem minBits_iff (span k : Nat) : minBits span ≤ k ↔ span < 2 ^ k := by
  by_cases h : span = 0
  · subst span
    exact iff_of_true (Nat.zero_le _) (Nat.pow_pos (by decide))
  · unfold minBits
    rw [if_neg h]
    exact Nat.log2_lt h

theorem minBits_sufficient (span : Nat) : span < 2 ^ minBits span :=
  (minBits_iff _ _).mp (Nat.le_refl _)

theorem singleton (a : Int) : minBits (a - a).toNat = 0 := by
  simp [minBits]

theorem minBits_mask (n : Nat) : minBits (2 ^ n - 1) = n := by
  apply Nat.le_antisymm
  · exact (minBits_iff _ _).mpr (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have := minBits_sufficient (2 ^ n - 1)
    omega

/-- The standard UInt(n) declaration uses precisely n bits. -/
theorem unsigned_width (n : Nat) :
    minBits (((2 : Int) ^ n - 1) - 0).toNat = n := by
  have cast : (2 : Int) ^ n = ((2 ^ n : Nat) : Int) := by
    rw [Int.natCast_pow]
    rfl
  rw [cast]
  have span : (((2 ^ n : Nat) : Int) - 1 - 0).toNat = 2 ^ n - 1 := by omega
  rw [span, minBits_mask]

/-- The standard SInt(k+1) declaration uses precisely k+1 bits. -/
theorem signed_width (k : Nat) :
    minBits (((2 : Int) ^ k - 1) - (-((2 : Int) ^ k))).toNat = k + 1 := by
  have span : ((2 : Int) ^ k - 1) - (-((2 : Int) ^ k)) = (2 : Int) ^ (k + 1) - 1 - 0 := by
    rw [Int.pow_succ]
    omega
  rw [span, unsigned_width]

def Field.accepts (f : Field) (x : Int) : Prop :=
  f.lo ≤ x ∧ x ≤ f.hi ∧ minBits f.span ≤ f.bits

def Field.encode (f : Field) (x : Int) : Nat := (x - f.lo).toNat

def Field.decode (f : Field) (n : Nat) : Int := f.lo + (n : Int)

theorem encode_lt {f : Field} {x : Int} (h : f.accepts x) :
    f.encode x < 2 ^ f.bits := by
  obtain ⟨_, hi, enough⟩ := h
  apply Nat.lt_of_le_of_lt _ ((minBits_iff _ _).mp enough)
  unfold Field.encode Field.span
  omega

theorem decode_encode {f : Field} {x : Int} (h : f.accepts x) :
    f.decode (f.encode x) = x := by
  have := h.1
  unfold Field.decode Field.encode
  omega

/-- Append a k-bit low part. -/
def join (high low k : Nat) : Nat := high * 2 ^ k + low

theorem join_bits {low k : Nat} (h : low < 2 ^ k) (high : Nat) :
    join high low k = (high <<< k) ||| low := by
  rw [join, Nat.shiftLeft_eq, Nat.mul_comm high, Nat.two_pow_add_eq_or_of_lt h]

theorem join_lt {high low i k : Nat} (hh : high < 2 ^ i) (hl : low < 2 ^ k) :
    join high low k < 2 ^ (i + k) := by
  rw [Nat.pow_add]
  calc
    join high low k < high * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hl _
    _ = (high + 1) * 2 ^ k := (Nat.succ_mul _ _).symm
    _ ≤ 2 ^ i * 2 ^ k := Nat.mul_le_mul_right _ hh

theorem join_high {low k : Nat} (h : low < 2 ^ k) (high : Nat) :
    (join high low k >>> k) = high := by
  rw [Nat.shiftRight_eq_div_pow, join, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt h, Nat.zero_add]

theorem join_low {low k : Nat} (h : low < 2 ^ k) (high : Nat) :
    (join high low k &&& (2 ^ k - 1)) = low := by
  rw [Nat.and_two_pow_sub_one_eq_mod, join, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

def width : List Field → Nat
  | [] => 0
  | f :: fs => f.bits + width fs

/-- A valid object has exactly one in-range value per field. -/
def Valid : List Field → List Int → Prop
  | [], [] => True
  | f :: fs, x :: xs => f.accepts x ∧ Valid fs xs
  | _, _ => False

def pack : List Field → List Int → Nat
  | f :: fs, x :: xs => join (f.encode x) (pack fs xs) (width fs)
  | _, _ => 0

def unpack : List Field → Nat → List Int
  | [], _ => []
  | f :: fs, word =>
    f.decode (word >>> width fs) :: unpack fs (word &&& (2 ^ width fs - 1))

theorem pack_lt {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    pack fs xs < 2 ^ width fs := by
  induction fs generalizing xs with
  | nil => cases xs with
    | nil => decide
    | cons => contradiction
  | cons f fs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hx, hxs⟩ := h
      exact join_lt (encode_lt hx) (ih hxs)

theorem roundtrip {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    unpack fs (pack fs xs) = xs := by
  induction fs generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons => contradiction
  | cons f fs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hx, hxs⟩ := h
      rw [pack, unpack, join_high (pack_lt hxs), join_low (pack_lt hxs),
          decode_encode hx, ih hxs]

theorem pack_injective {fs : List Field} {xs ys : List Int}
    (hx : Valid fs xs) (hy : Valid fs ys) (eq : pack fs xs = pack fs ys) : xs = ys := by
  rw [← roundtrip hx, eq, roundtrip hy]

/-- Every unused high bit is zero, regardless of the storage unit. -/
theorem zero_padding {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    (pack fs xs >>> width fs) = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (pack_lt h)]

/-- Rounding the total bit width to bytes needs at most seven extra bits. -/
def bytes (fs : List Field) : Nat := (width fs + 7) / 8

theorem bytes_bound (fs : List Field) :
    width fs ≤ 8 * bytes fs ∧ 8 * bytes fs < width fs + 8 := by
  unfold bytes
  omega

theorem pack_fits_bytes {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    pack fs xs < 2 ^ (8 * bytes fs) :=
  Nat.lt_of_lt_of_le (pack_lt h) (Nat.pow_le_pow_right (by decide) (bytes_bound fs).1)

/-- Reject high padding bits and unassigned offsets in non-power-of-two ranges. -/
def Canonical (fs : List Field) (word : Nat) : Prop :=
  word < 2 ^ width fs ∧ Valid fs (unpack fs word)

theorem encode_decode (f : Field) (n : Nat) : f.encode (f.decode n) = n := by
  unfold Field.encode Field.decode
  omega

theorem pack_unpack {fs : List Field} {word : Nat} (h : word < 2 ^ width fs) :
    pack fs (unpack fs word) = word := by
  induction fs generalizing word with
  | nil =>
    simp [width] at h
    simp [unpack, pack, h]
  | cons f fs ih =>
    rw [unpack, pack, encode_decode, Nat.and_two_pow_sub_one_eq_mod,
        ih (Nat.mod_lt _ (Nat.pow_pos (by decide))), Nat.shiftRight_eq_div_pow,
        join, Nat.mul_comm, Nat.div_add_mod]

/-- The canonicality check accepts exactly encodings of valid objects. -/
theorem canonical_iff (fs : List Field) (word : Nat) :
    Canonical fs word ↔ ∃ xs, Valid fs xs ∧ pack fs xs = word := by
  constructor
  · intro h
    exact ⟨unpack fs word, h.2, pack_unpack h.1⟩
  · rintro ⟨xs, hx, rfl⟩
    refine ⟨pack_lt hx, ?_⟩
    rw [roundtrip hx]
    exact hx

/-- Each field is shifted by the sum of the widths after it. -/
def packOr : List Field → List Int → Nat
  | f :: fs, x :: xs => (f.encode x <<< width fs) ||| packOr fs xs
  | _, _ => 0

theorem pack_eq_packOr {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    pack fs xs = packOr fs xs := by
  induction fs generalizing xs with
  | nil => cases xs <;> rfl
  | cons f fs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨_, hxs⟩ := h
      rw [pack, packOr, join_bits (pack_lt hxs), ih hxs]

/-- Read each field independently from the original word, as in layout.js. -/
def readFields : List Field → Nat → List Int
  | [], _ => []
  | f :: fs, word =>
    f.decode ((word >>> width fs) &&& (2 ^ f.bits - 1)) :: readFields fs word

theorem unpack_mask (fs : List Field) (word : Nat) :
    unpack fs (word % 2 ^ width fs) = readFields fs word := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have sub : width fs ≤ width (f :: fs) := Nat.le_add_left _ _
    rw [unpack, readFields, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 sub), ih,
        width, Nat.pow_add, Nat.shiftRight_eq_div_pow, Nat.mod_mul_left_div_self,
        Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem readFields_packOr {fs : List Field} {xs : List Int} (h : Valid fs xs) :
    readFields fs (packOr fs xs) = xs := by
  rw [← pack_eq_packOr h, ← unpack_mask, Nat.mod_eq_of_lt (pack_lt h), roundtrip h]

/-- Exact criterion for accepting a candidate word using independent reads. -/
theorem check_iff (fs : List Field) (word : Nat) :
    (word < 2 ^ width fs ∧ Valid fs (readFields fs word)) ↔
    ∃ xs, Valid fs xs ∧ packOr fs xs = word := by
  constructor
  · rintro ⟨bound, valid⟩
    refine ⟨_, valid, ?_⟩
    rw [← pack_eq_packOr valid, ← unpack_mask, Nat.mod_eq_of_lt bound, pack_unpack bound]
  · rintro ⟨xs, hx, rfl⟩
    rw [readFields_packOr hx, ← pack_eq_packOr hx]
    exact ⟨pack_lt hx, hx⟩

end Raptor.Foundation
