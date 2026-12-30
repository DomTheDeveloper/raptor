import Init

/- Arithmetic and semantic obligations for streamfold.js. Inputs here are
   mathematical bytes, events and lengths. The IR matcher, lane extraction,
   code generator and machine execution are outside this model. -/
namespace Raptor.StreamFold

-- The two extrema can be reduced independently on every vector lane.
def extrema : List Nat → Nat × Nat
  | [] => (255, 0)
  | x :: xs => (min x (extrema xs).1, max x (extrema xs).2)

theorem extrema_append (xs ys : List Nat)
    (bytes : ∀ x ∈ ys, x ≤ 255) :
    extrema (xs ++ ys) =
    (min (extrema xs).1 (extrema ys).1, max (extrema xs).2 (extrema ys).2) := by
  induction xs with
  | nil =>
    have bound : (extrema ys).1 ≤ 255 := by
      cases ys with
      | nil => simp [extrema]
      | cons y ys =>
        have h := bytes y (by simp)
        simp only [extrema]
        omega
    simp [extrema, Nat.min_eq_right bound]
  | cons x xs ih =>
    simp [extrema, ih, Nat.min_assoc, Nat.max_assoc]

-- Count new packets and the outgoing tail when the next n bytes
-- are equal to the preceding byte.
def extend (limit tail : Nat) : Nat → Nat × Nat
  | 0 => (0, tail)
  | n+1 =>
    let p := extend limit tail n
    if p.2 = limit then (p.1+1,1) else (p.1,p.2+1)

theorem one_split (limit tail n : Nat) (valid : 1 ≤ tail ∧ tail ≤ limit)
    (width : n ≤ 32) (room : 32 ≤ limit) :
    extend limit tail n =
      if tail+n > limit then (1,tail+n-limit) else (0,tail+n) := by
  induction n with
  | zero => simp [extend, Nat.not_lt.mpr valid.2]
  | succ n ih =>
    rw [extend, ih (by omega)]
    by_cases h : tail+n > limit
    · have ne : tail+n-limit ≠ limit := by omega
      have gt : tail+(n+1) > limit := by omega
      simp [h, ne, gt] <;> omega
    · by_cases eq : tail+n = limit
      · have gt : tail+(n+1) > limit := by omega
        simp [h, eq, gt] <;> omega
      · have le : ¬tail+(n+1) > limit := by omega
        simp [h, eq, le, Nat.add_assoc] <;> omega

-- Prefix parity calculated with zero carry can be inverted for a true carry.
def parity (state : Bool) : List Bool → Bool
  | [] => state
  | b :: bs => parity (xor state b) bs

theorem toggle_carry (bs : List Bool) (state : Bool) :
    parity state bs = xor state (parity false bs) := by
  induction bs generalizing state with
  | nil => cases state <;> rfl
  | cons b bs ih =>
    rw [parity, parity, ih (xor state b), ih (xor false b)]
    cases state <;> cases b <;> cases parity false bs <;> rfl

-- Every digit before the final four has weight divisible by 10000.
theorem last_four (prior a b c d : Nat) (ha : a < 10) (hb : b < 10)
    (hc : c < 10) (hd : d < 10) :
    ((((prior*10+a)*10+b)*10+c)*10+d) % 10000 =
      a*1000+b*100+c*10+d := by
  omega

-- True means open. Forgetting non-delimiter bytes preserves this event list.
def closes : List Bool → Nat
  | [] => 0
  | true :: xs => closes xs
  | false :: xs => closes xs + 1

def checked : Nat → List Bool → Option Nat
  | n, [] => some n
  | n, true :: xs => checked (n+1) xs
  | 0, false :: _ => none
  | n+1, false :: xs => checked n xs

theorem bulk_depth (events : List Bool) (n : Nat) (safe : closes events ≤ n) :
    checked n events = some (n + events.length - 2 * closes events) := by
  induction events generalizing n with
  | nil => simp [checked, closes]
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [closes] at safe
      cases n with
      | zero => omega
      | succ n =>
        rw [checked, ih n (by omega)]
        simp only [List.length_cons, closes]
        congr 1
        omega
    | true =>
      simp only [closes] at safe
      rw [checked, ih (n+1) (by omega)]
      simp only [List.length_cons, closes]
      congr 1
      omega

theorem output_limit (n cost : Nat) (size : n ≤ 9223372036854775807 / 9999)
    (bound : cost ≤ n * 9999) : cost ≤ 9223372036854775807 := by omega

end Raptor.StreamFold
