import Std

/-!
Unsigned independent lanes in the Raptor AVX2 kernels. The inputs are words, the
reference values are mathematical integers. Each machine operation below is a
fixed-width BitVec operation except for the specifications of the two primitive
instructions for rounded average and saturating add.
-/

namespace Raptor.Lanes

variable {w : Nat}

-- Widen each operand before adding. Even the largest pair must survive intact.
def wide (x y : BitVec w) : BitVec (2*w) :=
  x.setWidth (2*w) + y.setWidth (2*w)

theorem wide_exact (x y : BitVec w) :
    (wide x y).toNat = x.toNat + y.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  have hs : x.toNat + y.toNat < 2 ^ (2*w) := by
    cases w with
    | zero => simp_all
    | succ n =>
      have h := Nat.pow_le_pow_right (n := 2) (by decide)
        (show (n + 1) + 1 ≤ 2 * (n + 1) by omega)
      rw [Nat.pow_succ] at h
      omega
  unfold wide
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show x.toNat < 2^(2*w) by omega),
      Nat.mod_eq_of_lt (show y.toNat < 2^(2*w) by omega), Nat.mod_eq_of_lt hs]

-- Column-wise addition without carry propagation.
theorem split_bits (a b : Nat) :
    (a ^^^ b) + 2 * (a &&& b) = a + b := by
  by_cases h : a + b = 0
  · have : a = 0 := by omega
    have : b = 0 := by omega
    simp_all
  have half := split_bits (a/2) (b/2)
  rw [← Nat.xor_div_two, ← Nat.and_div_two] at half
  have hx := Nat.xor_mod_two_eq_one (a := a) (b := b)
  have ha := Nat.and_mod_two_eq_one (a := a) (b := b)
  omega
termination_by a + b
decreasing_by omega

-- VPAVGB/W computes ceil((x+y)/2). Subtract the odd-sum bit to get truncation.
def avgUp (x y : BitVec w) : BitVec w :=
  BitVec.ofNat w ((x.toNat + y.toNat + 1) / 2)

def correctedAvg (x y : BitVec w) : BitVec w :=
  avgUp x y - ((x ^^^ y) &&& BitVec.ofNat w 1)

theorem correctedAvg_exact (hw : 0 < w) (x y : BitVec w) :
    (correctedAvg x y).toNat = (x.toNat + y.toNat) / 2 := by
  have hx := x.isLt
  have hy := y.isLt
  have hp := split_bits x.toNat y.toNat
  have hm := Nat.pow_le_pow_right (n := 2) (by decide) hw
  have h1 : 1 < 2^w := by omega
  have hc : (x.toNat + y.toNat + 1) / 2 < 2^w := by omega
  have hf : (x.toNat + y.toNat) / 2 < 2^w := by omega
  unfold correctedAvg avgUp
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_xor,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.and_one_is_mod,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [show 2^w - (x.toNat ^^^ y.toNat) % 2 + (x.toNat + y.toNat + 1) / 2 =
      2^w + (x.toNat + y.toNat) / 2 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hf]

-- Dwords have no VPAVGD. Use the common bits and half the differing bits.
def splitAvg (x y : BitVec w) : BitVec w :=
  (x &&& y) + ((x ^^^ y) >>> 1)

theorem splitAvg_exact (x y : BitVec w) :
    (splitAvg x y).toNat = (x.toNat + y.toNat) / 2 := by
  have hx := x.isLt
  have hy := y.isLt
  have hp := split_bits x.toNat y.toNat
  unfold splitAvg
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_xor, Nat.shiftRight_eq_div_pow, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega)]
  omega

-- Connect the unsigned reference quotient to truncation toward zero.
theorem avg_trunc (a b : Nat) :
    (↑((a+b)/2) : Int) = (↑a + ↑b : Int).tdiv 2 := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv, Int.natCast_add]
  rfl

theorem wrap_exact (x y : BitVec w) :
    (x+y).toNat = (x.toNat + y.toNat) % 2^w := BitVec.toNat_add x y

-- VPADDUSB/W saturates within each unsigned lane.
def satAdd (x y : BitVec w) : BitVec w :=
  BitVec.ofNat w (min (2^w - 1) (x.toNat + y.toNat))

theorem satAdd_exact (x y : BitVec w) :
    (satAdd x y).toNat = min (2^w - 1) (x.toNat + y.toNat) := by
  have hx := x.isLt
  unfold satAdd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

-- The dword implementation compares the unsigned maximum to the wrapped sum.
def carrySat (x y : BitVec w) : BitVec w :=
  let s := x+y
  let fits := if max x.toNat s.toNat = s.toNat then BitVec.allOnes w else 0#w
  s ||| (fits ^^^ BitVec.allOnes w)

theorem carrySat_exact (x y : BitVec w) :
    (carrySat x y).toNat = min (2^w - 1) (x.toNat + y.toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  unfold carrySat
  dsimp only
  rw [BitVec.xor_allOnes]
  by_cases hs : x.toNat+y.toNat < 2^w
  · have hr := (BitVec.toNat_add x y).trans (Nat.mod_eq_of_lt hs)
    rw [if_pos (by omega), BitVec.not_allOnes, BitVec.or_zero, hr]
    omega
  · have hr : (x+y).toNat = x.toNat+y.toNat-2^w := by
      rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by omega), BitVec.not_zero, BitVec.or_allOnes, BitVec.toNat_allOnes]
    omega

section Stream

-- Accumulating a group of bounded contributions into one unsigned word.
theorem sum_bound {B : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x ≤ B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

def accumulate (s : BitVec w) (x : Nat) := s + BitVec.ofNat w x

theorem accumulate_exact (xs : List Nat) (s : BitVec w) (h : s.toNat + xs.sum < 2^w) :
    (xs.foldl accumulate s).toNat = s.toNat + xs.sum := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons] at h
    have hs : (accumulate s x).toNat = s.toNat + x := by
      unfold accumulate
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2^w by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [List.foldl_cons, List.sum_cons, ih _ (by omega), hs, Nat.add_assoc]

theorem grouped_u16 {B : Nat} (hb : 0 < B) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ B) (len : xs.length ≤ 65535 / B) :
    xs.sum ≤ 65535 ∧ (xs.foldl accumulate 0#16).toNat = xs.sum := by
  have bound := Nat.le_trans (sum_bound xs h) ((Nat.le_div_iff_mul_le hb).mp len)
  refine ⟨bound, ?_⟩
  have hs : (0#16).toNat + xs.sum < 2^16 := by simp; omega
  simpa using accumulate_exact xs 0#16 hs

theorem byte_group (xs : List Nat) (h : ∀ x ∈ xs, x ≤ 255) (len : xs.length ≤ 257) :
    (xs.foldl accumulate 0#16).toNat = xs.sum :=
  (grouped_u16 (by decide : 0 < 255) xs h len).2

-- The window emitter adds sixteen lane subtotals horizontally into a u32.
def subtotal (xs : List Nat) := (xs.foldl accumulate 0#16).toNat

theorem horizontal {B : Nat} (hb : 0 < B) (groups : List (List Nat))
    (n : groups.length = 16)
    (bounds : ∀ xs ∈ groups, (∀ x ∈ xs, x ≤ B) ∧ xs.length ≤ 65535 / B) :
    ((groups.map subtotal).foldl accumulate 0#32).toNat = (groups.map List.sum).sum := by
  have he : groups.map subtotal = groups.map List.sum :=
    List.map_congr_left fun xs hx =>
      (grouped_u16 hb xs (bounds xs hx).1 (bounds xs hx).2).2
  have h : ∀ v ∈ groups.map subtotal, v ≤ 65535 := by
    intro v hv
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hv
    have hlt := (xs.foldl accumulate 0#16).isLt
    unfold subtotal
    omega
  have hsum := sum_bound _ h
  rw [List.length_map, n] at hsum
  have cap : (0#32).toNat + (groups.map subtotal).sum < 2^32 := by simp; omega
  rw [accumulate_exact _ _ cap, he]
  simp

end Stream

section Vector

variable {α β : Type}

-- Process full groups in order, followed by the remaining scalar elements.
def chunks (n : Nat) (hn : 0 < n) (lane scalar : α → β) (xs : List α) : List β :=
  if n ≤ xs.length then
    (xs.take n).map lane ++ chunks n hn lane scalar (xs.drop n)
  else xs.map scalar
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem chunks_exact (n : Nat) (hn : 0 < n) (lane scalar : α → β)
    (h : ∀ x, lane x = scalar x) (xs : List α) :
    chunks n hn lane scalar xs = xs.map scalar := by
  rw [chunks]
  split
  · rw [chunks_exact n hn lane scalar h (xs.drop n), funext h,
      ← List.map_append, List.take_append_drop]
  · rfl
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

-- A pair is one position of the two input arrays. Freeze both inputs during a run.
inductive Kernel where
  | add | average | wrapAdd | clampAdd

def reference (k : Kernel) (p : BitVec w × BitVec w) : Nat :=
  let s := p.1.toNat + p.2.toNat
  match k with
  | .add => s
  | .average => s / 2
  | .wrapAdd => s % 2^w
  | .clampAdd => min (2^w - 1) s

def avx (k : Kernel) (p : BitVec w × BitVec w) : Nat :=
  let (x,y) := p
  match k with
  | .add => (wide x y).toNat
  | .average => (if w = 32 then splitAvg x y else correctedAvg x y).toNat
  | .wrapAdd => (x+y).toNat
  | .clampAdd => (if w = 32 then carrySat x y else satAdd x y).toNat

def lanes (k : Kernel) (bits : Nat) : Nat :=
  match k with
  | .add => 128 / bits
  | _ => 256 / bits

theorem lanes_pos (k : Kernel) (hw : w = 8 ∨ w = 16 ∨ w = 32) : 0 < lanes k w := by
  rcases hw with rfl | rfl | rfl <;> cases k <;> decide

theorem avx_exact (k : Kernel) (hw : w = 8 ∨ w = 16 ∨ w = 32) :
    ∀ p : BitVec w × BitVec w, avx k p = reference k p := by
  rintro ⟨x,y⟩
  have hp : 0 < w := by omega
  cases k <;> simp only [avx, reference]
  · exact wide_exact x y
  · split
    · exact splitAvg_exact x y
    · exact correctedAvg_exact hp x y
  · exact wrap_exact x y
  · split
    · exact carrySat_exact x y
    · exact satAdd_exact x y

theorem batch_exact (k : Kernel) (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (xs : List (BitVec w × BitVec w)) :
    chunks (lanes k w) (lanes_pos k hw) (avx k) (reference k) xs =
      xs.map (reference k) := by
  apply chunks_exact
  exact avx_exact k hw

-- The generated certificate instantiates f with the actual scalar plan,
-- including every cast in its dataflow, and n with the emitted lane count.
def pairwise (f : Int → Int → Int) (p : BitVec w × BitVec w) : Int :=
  f p.1.toNat p.2.toNat

theorem batch_scalar (k : Kernel) (hw : w = 8 ∨ w = 16 ∨ w = 32)
    (n : Nat) (hn : 0 < n) (_count : n = lanes k w)
    (f : Int → Int → Int)
    (h : ∀ x y : BitVec w, f x.toNat y.toNat = ↑(reference k (x,y)))
    (xs : List (BitVec w × BitVec w)) :
    chunks n hn (fun p => ↑(avx k p)) (pairwise f) xs = xs.map (pairwise f) := by
  apply chunks_exact
  rintro ⟨x,y⟩
  rw [avx_exact k hw]
  exact (h x y).symm

end Vector
end Raptor.Lanes

#print axioms Raptor.Lanes.batch_exact
#print axioms Raptor.Lanes.grouped_u16
#print axioms Raptor.Lanes.horizontal
