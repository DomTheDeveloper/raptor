import Std

/-!
Masked reads and writes in certified/src/storage.js. A storage unit has
`u` bits. The emitted operations run on unsigned 64-bit words, with a
narrowing cast back to the storage unit after each write. Offsets start
at the least significant bit. Zero-width fields require no storage.
-/
namespace Raptor.Storage

def mask (bits : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (2 ^ bits - 1)

def read {u : Nat} (word : BitVec u) (shift bits : Nat) : BitVec 64 :=
  (word.setWidth 64 >>> shift) &&& mask bits

def write {u : Nat} (word : BitVec u) (shift bits : Nat) (x : BitVec 64) : BitVec u :=
  let keep := word.setWidth 64 &&& ~~~(mask bits <<< shift)
  (keep ||| ((x &&& mask bits) <<< shift)).setWidth u

theorem mask_bit (bits i : Nat) (hi : i < 64) :
    (mask bits).getLsbD i = decide (i < bits) := by
  unfold mask
  rw [← BitVec.toNat_allOnes]
  rw [BitVec.ofNat_toNat, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp [hi]

theorem write_inside {u shift bits i : Nat} (word : BitVec u) (x : BitVec 64)
    (hu : u ≤ 64) (fit : shift + bits ≤ u) (hi : i < bits) :
    (write word shift bits x).getLsbD (shift + i) = x.getLsbD i := by
  have h : shift + i < u := by omega
  have h' : shift + i < 64 := by omega
  have m := mask_bit bits i (by omega)
  have nn : ¬ shift + i < shift := by omega
  simp only [write, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel_left, m]
  simp [h, h', nn, hi]

/-- Even a bit immediately adjacent to the stored interval is unchanged. -/
theorem write_outside {u shift bits i : Nat} (word : BitVec u) (x : BitVec 64)
    (hu : u ≤ 64) (outside : i < shift ∨ shift + bits ≤ i) :
    (write word shift bits x).getLsbD i = word.getLsbD i := by
  by_cases hi : i < u
  · have h : i < 64 := by omega
    by_cases lt : i < shift
    · simp [write, hi, h, lt]
    · have ge : ¬ i - shift < bits := by omega
      have m := mask_bit bits (i - shift) (by omega)
      simp only [write, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
          BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, m]
      simp [hi, h, ge]
  · simp [BitVec.getLsbD_ge _ _ (Nat.le_of_not_lt hi)]

theorem write_empty {u : Nat} (word : BitVec u) (x : BitVec 64)
    (hu : u ≤ 64) (shift : Nat) : write word shift 0 x = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  exact write_outside word x hu (by omega)

theorem read_write {u shift bits : Nat} (word : BitVec u) (x : BitVec 64)
    (hu : u ≤ 64) (fit : shift + bits ≤ u) :
    read (write word shift bits x) shift bits = x &&& mask bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < bits
  · have h' : shift + i < 64 := by omega
    simp [read, h', write_inside word x hu fit h]
  · simp [read, mask_bit bits i hi, h]

theorem read_write_disjoint {u a b k m : Nat} (word : BitVec u) (x : BitVec 64)
    (hu : u ≤ 64) (sep : a + k ≤ b ∨ b + m ≤ a) :
    read (write word a k x) b m = read word b m := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < m
  · have outside : b + i < a ∨ a + k ≤ b + i := by omega
    simp [read, write_outside word x hu outside]
  · simp [read, mask_bit m i hi, h]

/-- Unsigned subtraction of converted endpoints recovers the mathematical
distance, even when the interval crosses zero. Decode adds back the low
endpoint in a signed type wide enough for the result. -/
theorem signed_roundtrip {u shift bits : Nat} (word : BitVec u) (lo x : Int)
    (hu : u ≤ 64) (fit : shift + bits ≤ u)
    (low : lo ≤ x) (bound : (x - lo).toNat < 2 ^ bits) :
    lo + ((read (write word shift bits (BitVec.ofInt 64 x - BitVec.ofInt 64 lo))
      shift bits).toNat : Int) = x := by
  have h : bits ≤ 64 := by omega
  have pw := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have hm : 2 ^ bits - 1 < 2 ^ 64 := by omega
  have hx : x - lo < ((2 ^ 64 : Nat) : Int) := by omega
  rw [read_write word _ hu fit, ← BitVec.add_neg_eq_sub, ← BitVec.ofInt_neg,
      ← BitVec.ofInt_add, ← Int.sub_eq_add_neg, BitVec.toNat_and, BitVec.toNat_ofInt,
      Int.emod_eq_of_lt (by omega) hx, mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bound]
  omega

/-- The planner rounds each nonempty row up to one of these widths. -/
def Width (w : Nat) : Prop :=
  w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64

def lanes (w : Nat) : Nat := if w < 8 then 8 / w else 1
def unitBits (w : Nat) : Nat := max 8 w
def count (w n : Nat) : Nat := (n + (lanes w - 1)) / lanes w
def place (w i : Nat) : Nat := i / lanes w
def shiftAt (w i a : Nat) : Nat := (i % lanes w) * w + a

theorem layout {w : Nat} (hw : Width w) :
    0 < lanes w ∧ lanes w * w = unitBits w ∧ unitBits w ≤ 64 := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every valid index lands inside the ceiling allocation, including a
partially filled final byte. -/
theorem place_lt {w n i : Nat} (hw : Width w) (hi : i < n) :
    place w i < count w n := by
  unfold place count
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lanes] <;> omega

theorem shift_fit {w a k : Nat} (hw : Width w) (i : Nat) (fit : a + k ≤ w) :
    shiftAt w i a + k ≤ unitBits w := by
  obtain ⟨pos, size, _⟩ := layout hw
  have h := Nat.mul_le_mul_right w (Nat.mod_lt i pos)
  rw [Nat.succ_mul, size] at h
  unfold shiftAt
  omega

theorem shift_lt_64 {w a k : Nat} (hw : Width w) (i : Nat)
    (fit : a + k ≤ w) (nonempty : 0 < k) : shiftAt w i a < 64 := by
  have := shift_fit hw i fit
  have := (layout hw).2.2
  omega

/-- Rows sharing a unit have disjoint intervals. Either field may end
exactly where the other starts. -/
theorem separate_rows {w i j a k b m : Nat} (distinct : i ≠ j)
    (same : place w i = place w j) (fit : a + k ≤ w) (other : b + m ≤ w) :
    shiftAt w i a + k ≤ shiftAt w j b ∨ shiftAt w j b + m ≤ shiftAt w i a := by
  unfold place at same
  have rem : i % lanes w ≠ j % lanes w := by
    intro eq
    apply distinct
    conv => lhs; rw [← Nat.div_add_mod i (lanes w), same, eq, Nat.div_add_mod]
  unfold shiftAt
  rcases Nat.lt_or_gt_of_ne rem with lt | gt
  · have h := Nat.mul_le_mul_right w lt
    rw [Nat.succ_mul] at h
    omega
  · have h := Nat.mul_le_mul_right w gt
    rw [Nat.succ_mul] at h
    omega

/-- Functional model of updating one physical array entry. The bound on
that entry for a finite allocation is given by `place_lt`. -/
def store {w : Nat} (mem : Nat → BitVec (unitBits w)) (i a k : Nat) (x : BitVec 64)
    (p : Nat) : BitVec (unitBits w) :=
  if p = place w i then write (mem p) (shiftAt w i a) k x else mem p

theorem stored_value {w i a k : Nat} (hw : Width w) (mem : Nat → BitVec (unitBits w))
    (lo x : Int) (fit : a + k ≤ w) (low : lo ≤ x) (bound : (x - lo).toNat < 2 ^ k) :
    lo + ((read (store mem i a k (BitVec.ofInt 64 x - BitVec.ofInt 64 lo) (place w i))
      (shiftAt w i a) k).toNat : Int) = x := by
  rw [store, if_pos rfl]
  exact signed_roundtrip _ _ _ (layout hw).2.2 (shift_fit hw i fit) low bound

theorem other_field {w i a k b m : Nat} (hw : Width w) (mem : Nat → BitVec (unitBits w))
    (x : BitVec 64) (sep : a + k ≤ b ∨ b + m ≤ a) :
    read (store mem i a k x (place w i)) (shiftAt w i b) m =
      read (mem (place w i)) (shiftAt w i b) m := by
  rw [store, if_pos rfl]
  apply read_write_disjoint _ _ (layout hw).2.2
  unfold shiftAt
  omega

theorem other_row {w i j a k b m : Nat} (hw : Width w) (mem : Nat → BitVec (unitBits w))
    (x : BitVec 64) (distinct : i ≠ j) (fit : a + k ≤ w) (other : b + m ≤ w) :
    read (store mem i a k x (place w j)) (shiftAt w j b) m =
      read (mem (place w j)) (shiftAt w j b) m := by
  unfold store
  split
  · next same =>
      exact read_write_disjoint _ _ (layout hw).2.2 (separate_rows distinct same.symm fit other)
  · rfl

/-- The byte initialization multiplier replicates every possible sub-byte
row in every lane. Both quantifiers are finite in these three cases. -/
theorem broadcast {w : Nat} (hw : w = 1 ∨ w = 2 ∨ w = 4) :
    ∀ (row : Fin (2 ^ w)) (lane : Fin (lanes w)),
      read (BitVec.ofNat 8 (row.val * (255 / (2 ^ w - 1)))) (lane.val * w) w =
        BitVec.ofNat 64 row.val := by
  rcases hw with rfl | rfl | rfl <;> decide

end Raptor.Storage

/-!
Arithmetic of the bounded reduction in certified/src/storagefold.js.
The terms are natural numbers in iteration order. The emitter checks
their upper bounds before constructing the unsigned accumulation.
-/
namespace Raptor.Storage.Fold

theorem term_sum_bound {terms : List Nat} {hi : Nat} (h : ∀ x ∈ terms, x ≤ hi) :
    terms.sum ≤ terms.length * hi := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem prefix_le (terms : List Nat) (i : Nat) : (terms.take i).sum ≤ terms.sum := by
  induction terms generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa using Nat.add_le_add_left (ih i) x

def signed64 (x : Int) : Prop := -(2 ^ 63) ≤ x ∧ x < 2 ^ 63

/-- With a representable initial accumulator, a single final range check
is equivalent to checking every prefix of the original additions. -/
theorem final_iff_prefixes {start : Int} (initial : signed64 start) (terms : List Nat) :
    signed64 (start + (terms.sum : Int)) ↔
    ∀ i : Nat, signed64 (start + ((terms.take i).sum : Int)) := by
  constructor
  · intro final i
    have := prefix_le terms i
    unfold signed64 at *
    omega
  · intro h
    simpa using h terms.length

def addTerm (acc : UInt32) (x : Nat) : UInt32 := acc + UInt32.ofNat x

theorem fold_exact (terms : List Nat) (acc : UInt32)
    (fit : acc.toNat + terms.sum < 2 ^ 32) :
    (terms.foldl addTerm acc).toNat = acc.toNat + terms.sum := by
  induction terms generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons] at fit
    have step : (addTerm acc x).toNat = acc.toNat + x := by
      rw [addTerm, UInt32.toNat_add, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [List.foldl_cons, ih _ (by rw [step]; omega), step, List.sum_cons, Nat.add_assoc]

/-- No unsigned wrap at any step, including the final sum at i = length. -/
theorem bounded_sum {terms : List Nat} {hi : Nat} (h : ∀ x ∈ terms, x ≤ hi)
    (fit : terms.length * hi < 2 ^ 32) (i : Nat) :
    ((terms.take i).foldl addTerm 0).toNat = (terms.take i).sum ∧
      (terms.take i).sum < 2 ^ 32 := by
  have bound := Nat.lt_of_le_of_lt (prefix_le terms i) (Nat.lt_of_le_of_lt (term_sum_bound h) fit)
  exact ⟨by simpa using fold_exact (terms.take i) 0 (by simpa using bound), bound⟩

theorem checked_sum {terms : List Nat} {hi : Nat} {start : Int}
    (initial : signed64 start) (h : ∀ x ∈ terms, x ≤ hi) (fit : terms.length * hi < 2 ^ 32) :
    signed64 (start + ((terms.foldl addTerm 0).toNat : Int)) ↔
      ∀ i : Nat, signed64 (start + ((terms.take i).sum : Int)) := by
  have exactSum := (bounded_sum h fit terms.length).1
  rw [List.take_length] at exactSum
  rw [exactSum, final_iff_prefixes initial]

/-- Local checks on the two permitted polynomial operations. -/
theorem term_add {x y : UInt32} {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (fit : a + b < 2 ^ 32) :
    (x + y).toNat = x.toNat + y.toNat ∧ (x + y).toNat ≤ a + b := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem term_mul {x y : UInt32} {a b : Nat} (hx : x.toNat ≤ a) (hy : y.toNat ≤ b)
    (fit : a * b < 2 ^ 32) :
    (x * y).toNat = x.toNat * y.toNat ∧ (x * y).toNat ≤ a * b := by
  have bound := Nat.mul_le_mul hx hy
  rw [UInt32.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound fit)]
  exact ⟨rfl, bound⟩

/-- A whole group of rows advances by an integral number of bytes.
Thus the bit shift within each byte depends only on the lane index. -/
theorem grouped_address {group size : Nat} (pos : 0 < size) (divides : size ∣ group)
    (i j : Nat) :
    (i * group + j) / size = i * (group / size) + j / size ∧
    (i * group + j) % size = j % size := by
  have h : i * group + j = j + i * (group / size) * size := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel divides, Nat.add_comm]
  rw [h, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, Nat.add_comm (j / size)]
  exact ⟨rfl, rfl⟩

end Raptor.Storage.Fold
