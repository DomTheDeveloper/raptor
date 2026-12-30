import Init

/-!
The classifier's input is an offset into a finite domain. Its labels may
have arbitrary values. The only semantic assumption concerns the finite
enumeration that assigned each input its label index.
-/
namespace Raptor.PackedClasses

def Width (b : Nat) : Prop := b = 1 ∨ b = 2 ∨ b = 4
def per (b : Nat) : Nat := 64 / b
def blocks (b size : Nat) : Nat := (size + per b - 1) / per b

theorem layout {b : Nat} (h : Width b) :
    0 < b ∧ 0 < per b ∧ b * per b = 64 ∧ 2^b - 1 < 2^64 := by
  rcases h with rfl | rfl | rfl <;> decide

/-- The low field never overlaps the high fields, so OR agrees with
the corresponding base-2^b digit construction. -/
theorem insert {d b : Nat} (fits : d < 2^b) (high : Nat) :
    d ||| (high <<< b) = d + 2^b * high := by
  have h := Nat.mod_add_div (d ||| (high <<< b)) (2^b)
  rw [Nat.or_mod_two_pow, Nat.or_div_two_pow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt fits, Nat.div_eq_of_lt fits, Nat.mul_mod_left,
    Nat.mul_div_cancel _ (Nat.two_pow_pos b), Nat.zero_or, Nat.or_zero] at h
  rw [Nat.shiftLeft_eq]
  exact h.symm

/-- Construct n fields from consecutive class indices starting at off. -/
def pack (b : Nat) (code : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | off, n+1 => code off ||| (pack b code (off+1) n <<< b)

variable {b size : Nat} {code : Nat → Nat}

theorem pack_lt (fits : ∀ i, code i < 2^b) (off n : Nat) :
    pack b code off n < 2^(b*n) := by
  induction n generalizing off with
  | zero => simp [pack]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (2^b) (Nat.succ_le_of_lt (ih (off+1)))
    rw [Nat.mul_succ] at h
    rw [pack, insert (fits off), Nat.mul_succ, Nat.add_comm (b*n), Nat.pow_add]
    have low := fits off
    omega

theorem digit (fits : ∀ i, code i < 2^b) (off n j : Nat) (inside : j < n) :
    pack b code off n / 2^(b*j) % 2^b = code (off+j) := by
  induction n generalizing off j with
  | zero => omega
  | succ n ih =>
    rw [pack, insert (fits off)]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (fits off), Nat.add_zero]
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm (b*j), Nat.pow_add,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),
        Nat.div_eq_of_lt (fits off), Nat.zero_add, ih _ _ (by omega)]
      congr 1
      omega

/-- The unused fields of the last block are zero. -/
def pad (size : Nat) (code : Nat → Nat) (i : Nat) := if i < size then code i else 0

theorem padded (fits : ∀ i < size, code i < 2^b) : ∀ i, pad size code i < 2^b := by
  intro i
  unfold pad
  split
  · exact fits i (by assumption)
  · exact Nat.two_pow_pos b

def word (b size : Nat) (code : Nat → Nat) (k : Nat) : UInt64 :=
  UInt64.ofNat (pack b (pad size code) (per b*k) (per b))

theorem word_exact (h : Width b) (fits : ∀ i < size, code i < 2^b) (k : Nat) :
    (word b size code k).toNat = pack b (pad size code) (per b*k) (per b) := by
  have bound := pack_lt (padded fits) (per b*k) (per b)
  rw [(layout h).2.2.1] at bound
  rw [word, UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound]

def extract (b i : Nat) (w : UInt64) : Nat :=
  ((w >>> UInt64.ofNat (b * (i % per b))) &&& UInt64.ofNat (2^b - 1)).toNat

theorem extract_exact (h : Width b) (fits : ∀ i < size, code i < 2^b)
    {i : Nat} (inside : i < size) :
    extract b i (word b size code (i / per b)) = code i := by
  obtain ⟨pos, count, total, mask⟩ := layout h
  have slot := Nat.mod_lt i count
  have shift := Nat.mul_lt_mul_of_pos_left slot pos
  rw [total] at shift
  rw [extract, UInt64.toNat_and, UInt64.toNat_shiftRight, word_exact h fits,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt mask,
    Nat.mod_eq_of_lt (by omega : b * (i % per b) < 2^64), Nat.mod_eq_of_lt shift,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    digit (padded fits) _ _ _ slot, Nat.div_add_mod, pad, if_pos inside]

def words (b size : Nat) (code : Nat → Nat) : Array UInt64 :=
  ((List.range (blocks b size)).map (word b size code)).toArray

theorem block_lt (h : Width b) {i : Nat} (inside : i < size) :
    i / per b < blocks b size := by
  have count := (layout h).2.1
  have high := Nat.lt_mul_div_succ (size + per b - 1) count
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at high
  apply (Nat.div_lt_iff_lt_mul count).mpr
  unfold blocks
  omega

variable {Label : Type} {labels : Array Label} {eval : Nat → Label}

def lookup (b : Nat) (data : Array UInt64) (labels : Array Label) (i : Nat) : Option Label :=
  data[i / per b]?.bind fun w => labels[extract b i w]?

/-- Success certifies both array bounds as well as the returned label. -/
theorem lookup_exact (h : Width b) (fits : ∀ i < size, code i < 2^b)
    (matchLabels : ∀ i < size, labels[code i]? = some (eval i))
    {i : Nat} (inside : i < size) :
    lookup b (words b size code) labels i = some (eval i) := by
  rw [lookup, words, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range (block_lt h inside), Option.map_some, Option.bind_some,
    extract_exact h fits inside, matchLabels i inside]

theorem reuse_exact (h : Width b) (fits : ∀ i < size, code i < 2^b)
    (matchLabels : ∀ i < size, labels[code i]? = some (eval i))
    {i old : Nat} {v : Label} (cached : v = eval old) (inside : i < size) :
    (if i = old then some v else lookup b (words b size code) labels i) =
      some (eval i) := by
  split
  · next eq => rw [eq, cached]
  · exact lookup_exact h fits matchLabels inside

/-- Casting both endpoints to unsigned before subtracting also works for
a domain crossing zero. The valid offset must fit in one word. -/
theorem offset_exact {lo x : Int} (lower : lo ≤ x) (span : x - lo < 2^64) :
    ((Int64.ofInt x).toUInt64 - (Int64.ofInt lo).toUInt64).toNat = (x - lo).toNat := by
  change (BitVec.ofInt 64 x - BitVec.ofInt 64 lo).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

/-- A conditional can replace the label array when it has two entries. -/
theorem two_labels (a c : Label) {i : Nat} (valid : i < 2) :
    #[a,c][i]? = some (if i = 0 then a else c) := by
  have choices : i = 0 ∨ i = 1 := by omega
  rcases choices with rfl | rfl <;> rfl

#print axioms offset_exact
#print axioms word_exact
#print axioms lookup_exact
#print axioms reuse_exact
end Raptor.PackedClasses
