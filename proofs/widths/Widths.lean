import Std

/-!
Integer width selection for straight-line Raptor expressions. The reference
semantics uses unbounded Int with tdiv and tmod (truncation towards zero).
A native cell is a BitVec, interpreted as signed two's complement or unsigned.
-/

namespace Raptor.Widths

structure Span where
  lo : Int
  hi : Int
  deriving DecidableEq

def Span.has (s : Span) (x : Int) := s.lo ≤ x ∧ x ≤ s.hi
def Span.covers (outer inner : Span) := outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

instance (s : Span) (x : Int) : Decidable (s.has x) := by unfold Span.has; infer_instance
instance (s t : Span) : Decidable (s.covers t) := by unfold Span.covers; infer_instance

def join (a b : Span) : Span := ⟨min a.lo b.lo, max a.hi b.hi⟩
def between (x y : Int) : Span := ⟨min x y, max x y⟩

variable {a b r : Span} {x y : Int}

theorem Span.lift (h : a.covers b) (hx : b.has x) : a.has x := by
  unfold Span.covers at h
  unfold Span.has at *
  omega

theorem left (h : a.has x) (b : Span) : (join a b).has x := by
  unfold Span.has at *
  unfold join
  dsimp
  omega

theorem right (a : Span) (h : b.has x) : (join a b).has x := by
  unfold Span.has at *
  unfold join
  dsimp
  omega

structure Word where
  bits : Nat
  signed : Bool
  deriving DecidableEq

def Word.range (w : Word) : Span :=
  let m : Int := ↑(2 ^ w.bits : Nat)
  if w.signed then ⟨-(m / 2), (m + 1) / 2 - 1⟩ else ⟨0, m - 1⟩

def Word.read (w : Word) (v : BitVec w.bits) : Int :=
  if w.signed then v.toInt else ↑v.toNat

def Word.write (w : Word) (x : Int) := BitVec.ofInt w.bits x

theorem Word.roundtrip (w : Word) (hx : w.range.has x) :
    w.read (w.write x) = x := by
  unfold Word.read Word.write
  simp only [Span.has, Word.range] at hx
  split <;> rename_i h
  · rw [BitVec.toInt_ofInt]
    simp only [h, if_true] at hx
    exact Int.bmod_eq_of_le hx.1 (by omega)
  · simp only [h, Bool.false_eq_true, if_false] at hx
    rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hx.1 (by omega), Int.toNat_of_nonneg hx.1]

def widths : List Nat := [8, 16, 32, 64, 128]
def candidate (a : Span) (n : Nat) : Word := ⟨n, decide (a.lo < 0)⟩
def eligible (a : Span) (least n : Nat) : Bool :=
  decide (least ≤ n ∧ (candidate a n).range.covers a)

def select (a : Span) (least : Nat := 8) : Option Word :=
  (widths.find? (eligible a least)).map (candidate a)

theorem selection {least : Nat} {w : Word} (h : select a least = some w) :
    w.bits ∈ widths ∧ least ≤ w.bits ∧ w.range.covers a ∧
    ∀ n ∈ widths, eligible a least n = true → w.bits ≤ n := by
  unfold select at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have ok := List.find?_some hk
  simp only [eligible, decide_eq_true_eq] at ok
  refine ⟨List.mem_of_find?_eq_some hk, ok.1, ok.2, ?_⟩
  have sorted : widths.Pairwise (· ≤ ·) := by decide
  obtain ⟨_, pre, post, he, hn⟩ := List.find?_eq_some_iff_append.mp hk
  intro n hm hn'
  rw [he] at sorted hm
  rcases List.mem_append.mp hm with hm | hm
  · have := hn n hm
    simp [hn'] at this
  rcases List.mem_cons.mp hm with rfl | hm
  · exact Nat.le_refl _
  exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 n hm

theorem fallback {least : Nat} (h : select a least = none) :
    ∀ n ∈ widths, eligible a least n = false := by
  have hn : widths.find? (eligible a least) = none := by
    simpa only [select, Option.map_eq_none_iff] using h
  intro n hm
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hn n hm)

theorem storage {least : Nat} {w : Word} (h : select a least = some w) (hx : a.has x) :
    w.read (w.write x) = x :=
  w.roundtrip (Span.lift (selection h).2.2.1 hx)

-- A function whose image over either coordinate lies between the endpoint
-- values attains its rectangle bounds at one of the four corners.
def corners (f : Int → Int → Int) (a b : Span) : Span :=
  join (between (f a.lo b.lo) (f a.lo b.hi)) (between (f a.hi b.lo) (f a.hi b.hi))

theorem corners_ok {f : Int → Int → Int} (_hx : a.has x) (_hy : b.has y)
    (h₁ : (between (f a.lo y) (f a.hi y)).has (f x y))
    (h₂ : ∀ z, (between (f z b.lo) (f z b.hi)).has (f z y)) :
    (corners f a b).has (f x y) := by
  have lo := h₂ a.lo
  have hi := h₂ a.hi
  simp only [corners, join, between, Span.has] at *
  omega

theorem mul_right (hx : a.has x) (z : Int) :
    (between (a.lo*z) (a.hi*z)).has (x*z) := by
  simp only [Span.has, between] at *
  by_cases h : 0 ≤ z
  · have := Int.mul_le_mul_of_nonneg_right hx.1 h
    have := Int.mul_le_mul_of_nonneg_right hx.2 h
    omega
  · have h' : z ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonpos_right hx.1 h'
    have := Int.mul_le_mul_of_nonpos_right hx.2 h'
    omega

theorem product (hx : a.has x) (hy : b.has y) :
    (corners (· * ·) a b).has (x*y) := by
  apply corners_ok hx hy (mul_right hx y)
  intro z
  simpa only [Int.mul_comm z] using mul_right hy z

def square (a : Span) : Span :=
  let ends := between (a.lo*a.lo) (a.hi*a.hi)
  if a.lo ≤ 0 ∧ 0 ≤ a.hi then ⟨0, ends.hi⟩ else ends

theorem square_ok (hx : a.has x) : (square a).has (x*x) := by
  have h := product hx hx
  simp only [corners, join, between, Span.has] at h hx
  have hs : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [square, between, Span.has]
  rw [Int.mul_comm a.hi a.lo] at h
  split <;> dsimp only
  · rename_i h0
    have pos := Int.mul_nonneg h0.2 h0.2
    have := Int.mul_le_mul_of_nonneg_right h0.1 h0.2
    simp only [Int.zero_mul] at this
    omega
  · by_cases h0 : 0 ≤ a.lo
    · have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_trans hx.1 hx.2) h0
      have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_trans hx.1 hx.2)
        (show 0 ≤ a.hi by omega)
      omega
    · have h1 := Int.mul_le_mul_of_nonpos_left (show a.lo ≤ 0 by omega) (Int.le_trans hx.1 hx.2)
      have h2 := Int.mul_le_mul_of_nonpos_right (Int.le_trans hx.1 hx.2) (show a.hi ≤ 0 by omega)
      omega

-- Vary the denominator only on one side of zero. Negative inputs use the
-- symmetry of truncation, which does not hold for floor division.
theorem div_antitone {u v z : Int} (hz : 0 ≤ z) (hu : 0 < u) (h : u ≤ v) :
    z.tdiv v ≤ z.tdiv u := by
  have hv : 0 < v := by omega
  have hm := Int.mul_le_mul_of_nonneg_left h (Int.tdiv_nonneg hz (Int.le_of_lt hv))
  have hs := Int.tdiv_mul_le z (show v ≠ 0 by omega)
  simp only [hz, if_true, Int.natCast_zero, Int.add_zero] at hs
  exact Int.le_tdiv_of_mul_le hu (Int.le_trans hm hs)

theorem div_right_pos (z : Int) (hy : b.has y) (hb : 0 < b.lo) :
    (between (z.tdiv b.lo) (z.tdiv b.hi)).has (z.tdiv y) := by
  simp only [Span.has, between] at *
  have hp : 0 < y := by omega
  by_cases hz : 0 ≤ z
  · have := div_antitone hz hb hy.1
    have := div_antitone hz hp hy.2
    omega
  · have hn : 0 ≤ -z := by omega
    have h₁ := div_antitone hn hb hy.1
    have h₂ := div_antitone hn hp hy.2
    simp only [Int.neg_tdiv] at h₁ h₂
    omega

theorem div_corners (hx : a.has x) (hy : b.has y) (hb : 0 < b.lo ∨ b.hi < 0) :
    (corners Int.tdiv a b).has (x.tdiv y) := by
  apply corners_ok hx hy
  · simp only [Span.has, between] at *
    rcases hb with hb | hb
    · have hp : 0 < y := by omega
      have := Int.tdiv_le_tdiv hp hx.1
      have := Int.tdiv_le_tdiv hp hx.2
      omega
    · have hp : 0 < -y := by omega
      have h₁ := Int.tdiv_le_tdiv hp hx.1
      have h₂ := Int.tdiv_le_tdiv hp hx.2
      simp only [Int.tdiv_neg] at h₁ h₂
      omega
  intro z
  rcases hb with hb | hb
  · exact div_right_pos z hy hb
  · have hn : (Span.mk (-b.hi) (-b.lo)).has (-y) := by
      simp only [Span.has] at *
      omega
    have h := div_right_pos z hn (by dsimp; omega)
    simp only [Span.has, between, Int.tdiv_neg] at *
    omega

def quotient (a b : Span) : Span :=
  let neg := corners Int.tdiv a ⟨b.lo, min (-1) b.hi⟩
  let pos := corners Int.tdiv a ⟨max 1 b.lo, b.hi⟩
  if b.lo ≥ 0 then pos else if b.hi ≤ 0 then neg else join neg pos

theorem quotient_ok (hx : a.has x) (hy : b.has y) (hn : y ≠ 0) :
    (quotient a b).has (x.tdiv y) := by
  have hp (h : 0 < y) : (corners Int.tdiv a ⟨max 1 b.lo, b.hi⟩).has (x.tdiv y) :=
    div_corners hx (by simp only [Span.has] at *; omega) (by dsimp; omega)
  have hm (h : y < 0) : (corners Int.tdiv a ⟨b.lo, min (-1) b.hi⟩).has (x.tdiv y) :=
    div_corners hx (by simp only [Span.has] at *; omega) (by dsimp; omega)
  unfold quotient
  unfold Span.has at hy
  dsimp only
  split
  · exact hp (by omega)
  split
  · exact hm (by omega)
  by_cases h : 0 < y
  · exact right _ (hp h)
  exact left (hm (by omega)) _

def remainder (a b : Span) : Span :=
  let m := max (-b.lo) b.hi - 1
  ⟨max (min 0 a.lo) (-m), min (max 0 a.hi) m⟩

theorem remainder_ok (hx : a.has x) (hy : b.has y) (hn : y ≠ 0) :
    (remainder a b).has (x.tmod y) := by
  have h₁ := Nat.mod_lt x.natAbs (Int.natAbs_pos.mpr hn)
  have h₂ := Nat.mod_le x.natAbs y.natAbs
  rw [← Int.natAbs_tmod] at h₁ h₂
  simp only [Span.has, remainder] at *
  by_cases h : 0 ≤ x
  · have := Int.tmod_nonneg y h
    omega
  · have hn := Int.tmod_nonneg y (show 0 ≤ -x by omega)
    rw [Int.neg_tmod] at hn
    omega

-- Two one-operand rules are used only for identical references.
inductive Op where
  | add | sub | mul | div | rem | minimum | maximum | cancel | sq
  deriving DecidableEq

def Op.eval (op : Op) (x y : Int) : Int :=
  match op with
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x.tdiv y
  | .rem => x.tmod y
  | .minimum => min x y
  | .maximum => max x y
  | .cancel => x-x
  | .sq => x*x

def Op.bounds (op : Op) (a b : Span) : Span :=
  match op with
  | .add => ⟨a.lo+b.lo, a.hi+b.hi⟩
  | .sub => ⟨a.lo-b.hi, a.hi-b.lo⟩
  | .mul => corners (· * ·) a b
  | .div => quotient a b
  | .rem => remainder a b
  | .minimum => ⟨min a.lo b.lo, min a.hi b.hi⟩
  | .maximum => ⟨max a.lo b.lo, max a.hi b.hi⟩
  | .cancel => ⟨0,0⟩
  | .sq => square a

def Op.valid (op : Op) (y : Int) : Prop := (op = .div ∨ op = .rem) → y ≠ 0

theorem Op.sound (op : Op) (hx : a.has x) (hy : b.has y) (hv : op.valid y) :
    (op.bounds a b).has (op.eval x y) := by
  cases op
  case mul => exact product hx hy
  case div => exact quotient_ok hx hy (hv (by simp))
  case rem => exact remainder_ok hx hy (hv (by simp))
  case sq => exact square_ok hx
  all_goals simp only [Op.eval, Op.bounds, Span.has] at * <;> omega

-- An instruction has to represent the inputs too. C++ remainder additionally
-- requires a representable implicit quotient even when the remainder is zero.
def Op.demand (op : Op) (a b : Span) : Span :=
  let r := op.bounds a b
  join (join a b) (if op = .rem then join r (quotient a b) else r)

def Op.exec (op : Op) (w : Word) (u v : BitVec w.bits) : BitVec w.bits :=
  match op with
  | .add => u+v
  | .sub => u-v
  | .mul => u*v
  | .div => if w.signed then u.sdiv v else u/v
  | .rem => if w.signed then u.srem v else u%v
  | .minimum => if w.read u < w.read v then u else v
  | .maximum => if w.read u > w.read v then u else v
  | .cancel => u-u
  | .sq => u*u

theorem Word.divOk (w : Word) (hx : w.range.has x) (hy : w.range.has y)
    (hq : w.range.has (x.tdiv y)) :
    w.read (Op.div.exec w (w.write x) (w.write y)) = x.tdiv y := by
  have h₁ := w.roundtrip hx
  have h₂ := w.roundtrip hy
  have h₃ := w.roundtrip hq
  cases hs : w.signed
  · simp only [Word.read, Op.exec, hs, Bool.false_eq_true, if_false] at *
    rw [BitVec.toNat_udiv, Int.natCast_ediv, h₁, h₂, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  · simp only [Word.read, Op.exec, hs, if_true] at *
    rw [BitVec.toInt_sdiv, h₁, h₂]
    simpa only [Word.write, BitVec.toInt_ofInt] using h₃

theorem Word.modOk (w : Word) (hx : w.range.has x) (hy : w.range.has y) :
    w.read (Op.rem.exec w (w.write x) (w.write y)) = x.tmod y := by
  have h₁ := w.roundtrip hx
  have h₂ := w.roundtrip hy
  cases hs : w.signed
  · simp only [Word.read, Op.exec, hs, Bool.false_eq_true, if_false] at *
    rw [BitVec.toNat_umod, Int.natCast_emod, h₁, h₂, Int.tmod_eq_emod_of_nonneg (by omega)]
  · simp only [Word.read, Op.exec, hs, if_true] at *
    rw [BitVec.toInt_srem, h₁, h₂]

theorem Op.machine (op : Op) (w : Word) (hx : w.range.has x) (hy : w.range.has y)
    (hr : w.range.has (op.eval x y)) :
    w.read (op.exec w (w.write x) (w.write y)) = op.eval x y := by
  have h := w.roundtrip hr
  have h₁ := w.roundtrip hx
  have h₂ := w.roundtrip hy
  cases op
  case div => exact w.divOk hx hy hr
  case rem => exact w.modOk hx hy
  case minimum =>
    simp only [Op.exec, Op.eval, h₁, h₂]
    split <;> omega
  case maximum =>
    simp only [Op.exec, Op.eval, h₁, h₂]
    split <;> omega
  all_goals
    simpa only [Op.eval, Op.exec, Word.write, Int.sub_eq_add_neg, BitVec.ofInt_add,
        BitVec.ofInt_mul, BitVec.ofInt_neg, BitVec.sub_eq_add_neg] using h

def Op.exactAt (op : Op) (w : Word) (x y : Int) : Prop :=
  w.range.has x ∧ w.range.has y ∧ w.range.has (op.eval x y) ∧
  (op = .rem → w.range.has (x.tdiv y)) ∧
  w.read (op.exec w (w.write x) (w.write y)) = op.eval x y

theorem Op.execution {op : Op} {w : Word} {least : Nat}
    (h : select (op.demand a b) least = some w)
    (hx : a.has x) (hy : b.has y) (hv : op.valid y) : op.exactAt w x y := by
  have cover := (selection h).2.2.1
  have hw₁ := Span.lift cover (left (left hx b) _)
  have hw₂ := Span.lift cover (left (right a hy) _)
  have hwr : w.range.has (op.eval x y) := by
    have hr := op.sound hx hy hv
    apply Span.lift cover
    unfold demand
    apply right
    split
    · exact left hr _
    · exact hr
  refine ⟨hw₁, hw₂, hwr, ?_, op.machine w hw₁ hw₂ hwr⟩
  intro hop
  apply Span.lift cover
  simp only [demand, hop, if_true]
  exact right _ (right _ (quotient_ok hx hy (hv (Or.inr hop))))

-- A certificate checks three independent choices for every operation.
def Op.checked (op : Op) (a b r : Span) (stored compute scalar : Word) : Prop :=
  op.bounds a b = r ∧ select r = some stored ∧
  select (op.demand a b) = some compute ∧ select (op.demand a b) 32 = some scalar

instance (op : Op) (a b r : Span) (s c e : Word) : Decidable (op.checked a b r s c e) := by
  unfold Op.checked
  infer_instance

def Op.saved (op : Op) (s e : Word) (x y : Int) : Int :=
  s.read (s.write (e.read (op.exec e (e.write x) (e.write y))))

theorem verified {op : Op} {s c e : Word} (h : op.checked a b r s c e)
    (hx : a.has x) (hy : b.has y) (hv : op.valid y) :
    r.has (op.eval x y) ∧ op.exactAt c x y ∧ op.exactAt e x y ∧
    op.saved s e x y = op.eval x y := by
  obtain ⟨rfl, hs, hc, he⟩ := h
  have hr := op.sound hx hy hv
  have hex := Op.execution he hx hy hv
  refine ⟨hr, Op.execution hc hx hy hv, hex, ?_⟩
  unfold Op.saved
  rw [hex.2.2.2.2]
  exact storage hs hr

-- A clamp returns the value itself when that value already fits.
def clamp (a : Span) (x : Int) := min a.hi (max a.lo x)

theorem clamp_exact (ha : a.lo ≤ a.hi) (x : Int) :
    a.has (clamp a x) ∧ (a.has x → clamp a x = x) := by
  unfold Span.has clamp
  omega

-- Wrapping in an arbitrary signed or unsigned interval uses a Euclidean
-- residue. Two truncating remainders also implement it for negative inputs.
def wrap (a : Span) (x : Int) := (x - a.lo) % (a.hi - a.lo + 1) + a.lo

theorem wrap_exact (ha : a.lo ≤ a.hi) (x : Int) :
    a.has (wrap a x) ∧ (a.has x → wrap a x = x) := by
  let m := a.hi - a.lo + 1
  have h₁ := Int.emod_nonneg (x-a.lo) (show m ≠ 0 by unfold m; omega)
  have h₂ := Int.emod_lt_of_pos (x-a.lo) (show 0 < m by unfold m; omega)
  unfold m at h₁ h₂
  unfold Span.has wrap
  constructor
  · omega
  intro h
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem wrap_trunc (ha : a.lo ≤ a.hi) (x : Int) :
    let m := a.hi - a.lo + 1
    ((x-a.lo).tmod m + m).tmod m + a.lo = wrap a x := by
  intro m
  let z := x-a.lo
  have hm : 0 < m := by unfold m; omega
  have hp := Int.emod_nonneg z (show m ≠ 0 by omega)
  change (z.tmod m + m).tmod m + a.lo = z % m + a.lo
  rw [Int.tmod_eq_emod (a := z)]
  split
  · simp only [Int.natCast_zero, Int.sub_zero]
    rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right, Int.emod_emod]
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt hm), Int.sub_add_cancel,
        Int.tmod_eq_emod_of_nonneg hp, Int.emod_emod]

-- If a lower bound is available, the lowering may add a known multiple
-- of the modulus to make the dividend nonnegative before using tmod.
theorem wrap_shifted (a : Span) (x k : Int)
    (h : 0 ≤ x - a.lo + k * (a.hi - a.lo + 1)) :
    (x - a.lo + k * (a.hi - a.lo + 1)).tmod (a.hi - a.lo + 1) + a.lo = wrap a x := by
  rw [Int.tmod_eq_emod_of_nonneg h, Int.add_mul_emod_self_right]
  rfl

-- The replay driver composes these values in the order of the plan, so a
-- result read from one word can feed a different word in a later operation.
structure Value where
  range : Span
  math : Int
  native : Int

def Value.good (v : Value) : Prop := v.range.has v.math ∧ v.native = v.math

def input (a : Span) (w : Word) (x : Int) : Value := ⟨a, x, w.read (w.write x)⟩
def constant (x : Int) : Value := ⟨⟨x,x⟩, x, x⟩
def step (op : Op) (r : Span) (s e : Word) (u v : Value) : Value :=
  ⟨r, op.eval u.math v.math, op.saved s e u.native v.native⟩
def output (s : Word) (v : Value) : Value := ⟨v.range, v.math, s.read (s.write v.native)⟩

theorem input_ok {w : Word} (hx : a.has x) (h : select a = some w) :
    (input a w x).good := ⟨hx, storage h hx⟩

theorem constant_ok (x : Int) : (constant x).good :=
  ⟨⟨Int.le_refl _, Int.le_refl _⟩, rfl⟩

theorem away {v : Value} (h : v.good) (h0 : v.range.hi < 0 ∨ 0 < v.range.lo) :
    v.math ≠ 0 := by
  have hv := h.1
  unfold Span.has at hv
  omega

theorem step_ok {op : Op} {s c e : Word} {u v : Value} (hu : u.good) (hv : v.good)
    (h : op.checked u.range v.range r s c e) (hn : op.valid v.math) :
    (step op r s e u v).good := by
  have result := verified h hu.1 hv.1 hn
  refine ⟨result.1, ?_⟩
  dsimp only [step]
  rw [hu.2, hv.2]
  exact result.2.2.2

theorem output_ok {s : Word} {v : Value} (hv : v.good) (h : select v.range = some s) :
    (output s v).good := by
  refine ⟨hv.1, ?_⟩
  dsimp only [output]
  rw [hv.2]
  exact storage h hv.1

end Raptor.Widths

#print axioms Raptor.Widths.verified
#print axioms Raptor.Widths.step_ok
#print axioms Raptor.Widths.wrap_trunc
