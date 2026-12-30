import Std

/-! A candidate denotes a function on raw byte pairs. Code generation, measurement
and encoders are outside the model. Preconditions on semantics are explicit. -/
namespace Raptor.Selection

abbrev Cell := Fin 256 × Fin 256
abbrev Kernel := Cell → Int

theorem address (x : Cell) : 256 * x.1.val + x.2.val < 65536 := by omega

theorem uniqueAddress (x y : Cell)
    (h : 256 * x.1.val + x.2.val = 256 * y.1.val + y.2.val) : x = y := by
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem maps (ref impl : Kernel) (checked : ∀ x, impl x = ref x) (xs : List Cell) :
    xs.map impl = xs.map ref := by rw [funext checked]

def reduce (k : Kernel) (xs : List Cell) := (xs.map k).sum

theorem chunked (ref impl : Kernel) (checked : ∀ x, impl x = ref x)
    (blocks : List (List Cell)) :
    (blocks.map (reduce impl)).sum = reduce ref blocks.flatten := by
  rw [funext checked]
  induction blocks with
  | nil => simp [reduce]
  | cons b bs ih => simp [ih, reduce, List.sum_append]

theorem rangeSum (f : Kernel) (xs : List Cell) (lo hi : Int)
    (h : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    xs.length * lo ≤ reduce f xs ∧ reduce f xs ≤ xs.length * hi := by
  induction xs with
  | nil => simp [reduce]
  | cons a t ih =>
    have ha := h a
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    change _ ≤ f a + reduce f t ∧ f a + reduce f t ≤ _
    omega

theorem dotBlock (f : Kernel) (h : ∀ x, -32640 ≤ f x ∧ f x ≤ 32385)
    (xs : List Cell) (sz : xs.length ≤ 65536) :
    -(2^31) ≤ reduce f xs ∧ reduce f xs < 2^31 := by
  have := rangeSum f xs _ _ h
  omega

theorem sumGuard (f : Kernel) (xs : List Cell) (limit : Int)
    (h : ∀ x, -limit ≤ f x ∧ f x ≤ limit)
    (safe : xs.length * limit < 2^63) :
    -(2^63) ≤ reduce f xs ∧ reduce f xs < 2^63 := by
  have := rangeSum f xs _ _ h
  rw [Int.mul_neg] at this
  omega

theorem cyclic (a b m k : Int) (hm : 0 < m) :
    (k*m + b - a) % m =
    if b%m < a%m then m + b%m - a%m else b%m - a%m := by
  have := Int.emod_nonneg a (by omega : m ≠ 0)
  have := Int.emod_nonneg b (by omega : m ≠ 0)
  have := Int.emod_lt_of_pos a hm
  have := Int.emod_lt_of_pos b hm
  rw [Int.sub_emod, Int.add_comm (k*m), Int.add_mul_emod_self_right]
  split
  · have eq : m + b%m - a%m = b%m - a%m + 1*m := by omega
    have ht : (m + b%m - a%m) % m = m + b%m - a%m :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [eq, Int.add_mul_emod_self_right] at ht
    omega
  · exact Int.emod_eq_of_lt (by omega) (by omega)

theorem cyclicBound (a b bias : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (enough : a ≤ bias) (fits : bias + b < 2^32) :
    0 ≤ bias + b - a ∧ bias + b - a < 2^32 := by omega

theorem guard (x l h : Int) (hx : -(2^63) ≤ x ∧ x < 2^63)
    (hl : 0 ≤ l) (hh : l ≤ h ∧ h < 2^63) :
    (x - l) % (2^64) ≤ h - l ↔ l ≤ x ∧ x ≤ h := by omega

theorem phasePair (x y m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    (y % n) * m + x % m < n*m := by
  have a := Nat.mod_lt x hm
  have b := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Nat.mod_lt y hn))
  rw [Nat.succ_mul] at b
  omega

theorem reconstruct (actual first slope index : Int) (shift : Nat) :
    let p := (index * slope) / (2^shift)
    let delta := actual - first - p
    first + p + delta = actual := by dsimp; omega

theorem pairedGuard (x y l h : Int)
    (hx : -(2^63) ≤ x ∧ x < 2^63) (hy : -(2^63) ≤ y ∧ y < 2^63)
    (hl : 0 ≤ l) (hh : l ≤ h ∧ h < 2^63) :
    max ((x-l) % (2^64)) ((y-l) % (2^64)) ≤ h-l ↔
    (l ≤ x ∧ x ≤ h) ∧ (l ≤ y ∧ y ≤ h) := by
  omega

theorem suffix (width : Nat) (bits : BitVec width) (n k : Nat) (count : 0 < n ∧ n < width) :
    (bits >>> (width-n)).getLsbD k =
    if k < n then bits.getLsbD (width-n+k) else false := by
  by_cases h : k < n
  · simp [h, BitVec.getLsbD_ushiftRight]
  · simp [h, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge bits (width-n+k) (by omega)]

theorem tailInputs (width size pos : Nat) (prev : width+1 ≤ size)
    (left : pos < size) (done : size < pos+width) (k : Nat) (hk : k < size-pos) :
    0 < width-(size-pos) ∧ width-(size-pos) < width ∧
    size-width + (width-(size-pos)+k) = pos+k ∧
    size-(width+1) + (width-(size-pos)+k) = pos+k-1 := by omega

theorem atMostOneSplit (limit tail preCount : Nat) (ok : 32 ≤ limit)
    (carry : tail ≤ limit) (short : preCount < 32) :
    (if tail+preCount > limit then tail+preCount-limit else tail+preCount) ≤ limit := by
  split <;> omega
end Raptor.Selection

namespace Raptor.Selection

-- An event is either an open (true) or a close (false). Bytes with no
-- effect are removed. Failure at an unmatched close is absorbing.
def scan : Nat → List Bool → Option Nat
  | d, [] => some d
  | d, true :: t => scan (d+1) t
  | 0, false :: _ => none
  | d+1, false :: t => scan d t

theorem safeBlock (events : List Bool) (depth : Nat)
    (covers : events.count false ≤ depth) :
    scan depth events = some (depth + events.count true - events.count false) := by
  induction events generalizing depth with
  | nil => simp [scan]
  | cons x rest ih =>
    cases x
    · cases depth with
      | zero => simp at covers
      | succ d =>
        simp at covers
        rw [scan, ih d covers]
        congr 1
        simp only [List.count_cons]
        simp
        <;> omega
    · simp at covers
      rw [scan, ih (depth+1) (by omega)]
      congr 1
      simp
      <;> omega
end Raptor.Selection

namespace Raptor.Selection

-- The first 32 bytes and the retained suffix of a final 32-byte
-- load partition every short input, including both endpoints.
theorem shortSquares (n i : Nat) (size : 32 ≤ n ∧ n ≤ 64) (inside : i < n) :
    (i < 32 ∧ ¬(n-32 ≤ i ∧ 32 < i+1)) ∨
    (¬i < 32 ∧ n-32 ≤ i ∧ i-(n-32) < 32 ∧ 32 < i+1) := by omega

def need : List Bool → Nat
  | [] => 0
  | true :: t => need t - 1
  | false :: t => need t + 1

theorem entryDepth (events : List Bool) (d : Nat) :
    (scan d events).isSome = true ↔ need events ≤ d := by
  induction events generalizing d with
  | nil => simp [need, scan]
  | cons a t ih =>
    cases a
    · cases d with
      | zero => simp [scan, need]
      | succ d => simp only [scan, need, ih]; omega
    · simp only [scan, need, ih]; omega

-- Excess is closes minus opens. With initial excess x, the largest
-- excess among all prefixes is x plus the minimum incoming depth.
def peak (x : Int) : List Bool → Int
  | [] => x
  | a :: t => max x (peak (if a then x-1 else x+1) t)

theorem peakDepth (events : List Bool) (x : Int) :
    peak x events = x + need events := by
  induction events generalizing x with
  | nil => simp [peak, need]
  | cons a t ih =>
    cases a <;> simp [peak,need,ih] <;> omega

theorem padOpens (events : List Bool) (n : Nat) :
    need (events ++ List.replicate n true) = need events := by
  induction events with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,need] at ih ⊢; omega
  | cons a t ih => cases a <;> simp [need,ih]

theorem compactBlock (events : List Bool) (d : Nat) (fits : events.length ≤ 8) :
    (scan d events).isSome = true ↔
    peak 0 (events ++ List.replicate (8-events.length) true) ≤ d ∧
    (events ++ List.replicate (8-events.length) true).length = 8 := by
  rw [entryDepth,peakDepth,padOpens,List.length_append,List.length_replicate]
  omega

theorem netDepth (events : List Bool) (d out : Nat) (ok : scan d events = some out) :
    out + events.count false = d + events.count true := by
  induction events generalizing d with
  | nil => simp [scan] at ok; simp [ok]
  | cons x t ih =>
    cases x
    · cases d with
      | zero => simp [scan] at ok
      | succ d => have := ih d ok; simp; omega
    · have := ih (d+1) ok; simp; omega
end Raptor.Selection

namespace Raptor.Selection
-- The zeroed tail of a masked load contributes no energy. Separate each
-- pair of bytes in a little-endian word before applying signed pair sums.
theorem lowHigh (a b : Fin 256) :
    let w := a.val + 256*b.val
    w%256 = a.val ∧ w/256 = b.val ∧ w < 65536 := by dsimp; omega

theorem bytePairEnergy (a b c d : Nat) :
    (a*a+c*c)+(b*b+d*d) = a*a+b*b+c*c+d*d := by omega

theorem zeroTail (xs : List Nat) (k : Nat) :
    ((xs ++ List.replicate k 0).map (fun x => x*x)).sum =
    (xs.map (fun x => x*x)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.map_append, List.sum_append] at ih ⊢
    simp [List.replicate_succ]
end Raptor.Selection
