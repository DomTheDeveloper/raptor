import Init

/-!
Compile-time compression of deterministic loops with an additive result.
A state contains all inputs to the transition and the signed increment.
The increment can include the effects of computing the new state. Neither
operation can depend on the running sum or the number of iterations left.

A row is justified by finite observations of the scalar loop. The period
can be shared among many seeds, each entering it at a different phase.
The proof is independent of the algorithm used to discover these rows.
-/
namespace Raptor.OrbitFold

variable {S : Type} (step : S → S) (weight : S → Int)

/-- Scalar loop semantics, with the accumulator updated before the next call. -/
def run : S → Nat → Int → Int
  | _, 0, a => a
  | s, n+1, a => run (step s) n (a + weight s)

def state : S → Nat → S
  | s, 0 => s
  | s, n+1 => state (step s) n

def gain : S → Nat → Int
  | _, 0 => 0
  | s, n+1 => weight s + gain (step s) n

theorem run_eq (s : S) (n : Nat) (a : Int) :
    run step weight s n a = a + gain step weight s n := by
  induction n generalizing s a with
  | zero => simp [run, gain]
  | succ n ih => rw [run, ih, gain, Int.add_assoc]

/-- A class may replace several states when its weight and successor
class agree with every member. Identity classes are always admissible. -/
structure Stable {C : Type} (key : S → C) (next : C → C) (w : C → Int) : Prop where
  moves : ∀ s, next (key s) = key (step s)
  emits : ∀ s, w (key s) = weight s

theorem merge_exact {C : Type} {key : S → C} {next : C → C} {w : C → Int}
    (stable : Stable step weight key next w) (seed : S) (n : Nat) (a : Int) :
    run next w (key seed) n a = run step weight seed n a := by
  induction n generalizing seed a with
  | zero => rfl
  | succ n ih => rw [run, run, stable.moves, stable.emits, ih]

theorem state_add (s : S) (m n : Nat) :
    state step s (m+n) = state step (state step s m) n := by
  induction m generalizing s with
  | zero => simp [state]
  | succ m ih => rw [Nat.succ_add, state, ih, state]

theorem gain_add (s : S) (m n : Nat) :
    gain step weight s (m+n) =
      gain step weight s m + gain step weight (state step s m) n := by
  induction m generalizing s with
  | zero => simp [gain, state]
  | succ m ih => rw [Nat.succ_add, gain, ih, gain, state, Int.add_assoc]

/-- Every complete turn starts at the same state. -/
theorem turns {c : S} {p : Nat} (closed : state step c p = c) (q r : Nat) :
    gain step weight c (q*p+r) =
      (q : Int) * gain step weight c p + gain step weight c r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm (q*p), Nat.add_assoc, gain_add, closed,
      ih, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Moving the entry point along a cycle changes only the prefix difference.
The remainder can wrap past the original period boundary. -/
theorem shifted {c : S} {p : Nat} (closed : state step c p = c) (phase x : Nat) :
    gain step weight (state step c phase) x =
      (x / p : Nat) * gain step weight c p +
        gain step weight c (phase + x % p) - gain step weight c phase := by
  have h := turns step weight closed (x/p) (phase + x%p)
  rw [← Nat.add_assoc, Nat.add_comm _ phase, Nat.add_assoc, Nat.div_add_mod',
    gain_add step weight c phase x] at h
  omega

/-- Integer ceiling of one word of scale divided by the period. -/
def reciprocal (p : Nat) : Nat := (2^64 + p - 1) / p

theorem reciprocal_exact {x p : Nat} (pos : 0 < p) (small : x*p < 2^64) :
    x * reciprocal p / 2^64 = x / p := by
  have low := Nat.lt_mul_div_succ (2^64 + p - 1) pos
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at low
  have up : 2^64 ≤ reciprocal p * p := by unfold reciprocal; omega
  have down : reciprocal p * p ≤ 2^64 + p :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ 1)
  apply Nat.div_eq_of_lt_le
  · calc
      _ ≤ x / p * (reciprocal p * p) := Nat.mul_le_mul_left _ up
      _ = x / p * p * reciprocal p := by rw [Nat.mul_comm (reciprocal p), Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self x p)
  · have next := Nat.lt_mul_div_succ x pos
    rw [Nat.mul_comm] at next
    apply Nat.lt_of_mul_lt_mul_right (a := p)
    calc
      x * reciprocal p * p = x * (reciprocal p * p) := Nat.mul_assoc _ _ _
      _ ≤ x * (2^64 + p) := Nat.mul_le_mul_left _ down
      _ < (x+1) * 2^64 := by rw [Nat.mul_add, Nat.succ_mul]; omega
      _ ≤ (x / p + 1) * p * 2^64 := Nat.mul_le_mul_right _ next
      _ = _ := Nat.mul_right_comm _ _ _

/-- Unsigned high word of a widened product of two unsigned 64-bit values. -/
def mulhi (x y : Nat) : Nat :=
  let a := (BitVec.ofNat 64 x).setWidth 128
  let b := (BitVec.ofNat 64 y).setWidth 128
  (((a * b) >>> 64).setWidth 64).toNat

theorem mulhi_exact {x p : Nat} (large : 1 < p) (small : x*p < 2^64) :
    mulhi x (reciprocal p) = x / p := by
  have pos : 0 < p := by omega
  have hx := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right x pos) small
  have hm : reciprocal p < 2^64 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    omega
  have prod : x * reciprocal p < 2^128 := by
    change x * reciprocal p < 2^64 * 2^64
    exact Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hm) (by decide)
  have hq := Nat.div_le_self x p
  unfold mulhi
  dsimp only
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega : x < 2^128),
    Nat.mod_eq_of_lt (by omega : reciprocal p < 2^128), Nat.mod_eq_of_lt prod,
    Nat.shiftRight_eq_div_pow, reciprocal_exact pos small, Nat.mod_eq_of_lt (by omega)]

/-- Period one needs no multiplication. The budget guard can be tested at
compile time. Ordinary division remains exact for larger budgets. -/
def quotient (useMulhi : Bool) (budget x p : Nat) : Nat :=
  if p = 1 then x
  else if useMulhi ∧ budget * p < 2^64 then mulhi x (reciprocal p)
  else x / p

theorem quotient_exact {useMulhi : Bool} {budget x p : Nat} (fits : x ≤ budget) (pos : 0 < p) :
    quotient useMulhi budget x p = x / p := by
  unfold quotient
  split
  · next h => simp [h]
  · split
    · next h => exact mulhi_exact (by omega) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ fits) h.2)
    · rfl

/-- Decoded row and its shared period data. The cycle prefix table begins
at start. The emitter may store start + phase as a single index. -/
structure Row where
  offset : Nat
  depth : Nat
  start : Nat
  phase : Nat
  period : Nat
  bias : Int
  cycleSum : Int

/-- Only prefixes from the finite transient and at most two copies of the
period are inspected. Successful array reads also certify the indices. -/
structure Valid (seed c : S) (initial : Int) (t : Row) (early cycles : Array Int) : Prop where
  phase : t.phase < t.period
  closed : state step c t.period = c
  enter : state step seed t.depth = state step c t.phase
  bias : t.bias = initial + gain step weight seed t.depth - gain step weight c t.phase
  cycleSum : t.cycleSum = gain step weight c t.period
  short : ∀ k < t.depth, early[t.offset + k]? = some (initial + gain step weight seed k)
  shared : ∀ k < 2 * t.period, cycles[t.start + k]? = some (gain step weight c k)

/-- An orbit contained in N states must repeat among its first N+1 observations.
A cover of the reachable states suffices. No injectivity of step is needed. -/
theorem repetition [DecidableEq S] (seed : S) (states : List S)
    (covered : ∀ k, state step seed k ∈ states) :
    ∃ d p, 0 < p ∧ d + p ≤ states.length ∧
      state step (state step seed d) p = state step seed d := by
  let visits := (List.range (states.length + 1)).map (state step seed)
  have subset : visits ⊆ states := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
    exact covered k
  if hit : ∃ i j : Fin (states.length + 1), i.val < j.val ∧
      state step seed i.val = state step seed j.val then
    obtain ⟨i, j, lt, eq⟩ := hit
    refine ⟨i.val, j.val-i.val, by omega, by omega, ?_⟩
    rw [← state_add, Nat.add_sub_of_le (by omega)]
    exact eq.symm
  else
    have unique : visits.Nodup := by
      apply List.pairwise_map.mpr
      refine List.pairwise_lt_range.imp_of_mem ?_
      intro i j hi hj lt eq
      exact hit ⟨⟨i,List.mem_range.mp hi⟩, ⟨j,List.mem_range.mp hj⟩, lt, eq⟩
    have tooMany := unique.length_le_of_subset subset
    simp only [visits, List.length_map, List.length_range] at tooMany
    omega

/-- A concrete unshared row always exists. Sharing is optional and can
rotate the chosen cycle, as allowed by Valid and justified by shifted. -/
theorem exists_row [DecidableEq S] (seed : S) (initial : Int) (states : List S)
    (covered : ∀ k, state step seed k ∈ states) :
    ∃ (t : Row) (c : S) (early cycles : Array Int),
      t.depth + t.period ≤ states.length ∧
      Valid step weight seed c initial t early cycles := by
  obtain ⟨d, p, hp, bound, closed⟩ := repetition step seed states covered
  let c := state step seed d
  let transient := fun k => initial + gain step weight seed k
  let t : Row := ⟨0, d, 0, 0, p, transient d, gain step weight c p⟩
  refine ⟨t, c, ((List.range d).map transient).toArray,
    ((List.range (2*p)).map (gain step weight c)).toArray, bound,
    hp, closed, rfl, ?_, rfl, ?_, ?_⟩
  · simp [t, transient, gain]
  · intro k hk
    simp only [t, transient, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hk, Option.map_some]
  · intro k hk
    simp only [t, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range hk, Option.map_some]

/-- An invalid table index would return none. The theorem excludes this
case for every admitted count, including zero and the transient boundary. -/
def lookup (useMulhi : Bool) (t : Row) (early cycles : Array Int) (budget n : Nat) : Option Int :=
  if n < t.depth then early[t.offset + n]?
  else
    let x := n - t.depth
    let q := quotient useMulhi budget x t.period
    let r := x - q*t.period
    (cycles[t.start + t.phase + r]?).map fun v => t.bias + (q : Int) * t.cycleSum + v

theorem lookup_exact {seed c : S} {initial : Int} {t : Row} {early cycles : Array Int}
    (ok : Valid step weight seed c initial t early cycles)
    (useMulhi : Bool) {budget n : Nat} (fits : n ≤ budget) :
    lookup useMulhi t early cycles budget n = some (run step weight seed n initial) := by
  rw [run_eq, lookup]
  split
  · next h => exact ok.short n h
  · have phase := ok.phase
    have pos : 0 < t.period := by omega
    have rem := Nat.mod_lt (n-t.depth) pos
    dsimp only
    rw [quotient_exact (by omega) pos, ← Nat.mod_eq_sub_div_mul, Nat.add_assoc,
      ok.shared _ (by omega), Option.map_some, ok.bias, ok.cycleSum]
    have h := gain_add step weight seed t.depth (n-t.depth)
    rw [Nat.add_sub_of_le (by omega), ok.enter, shifted step weight ok.closed] at h
    congr 1
    omega

/-- A separate one-step table can bypass all row and period arithmetic. -/
theorem single_step (seed : S) (initial : Int) :
    initial + weight seed = run step weight seed 1 initial := rfl

/-- A state result is an additive loop with a difference as its weight.
The weight may be negative, including a jump back to state zero. -/
def delta (value : S → Int) (s : S) : Int := value (step s) - value s

theorem telescopes (value : S → Int) (seed : S) (n : Nat) :
    value seed + gain step (delta step value) seed n = value (state step seed n) := by
  induction n generalizing seed with
  | zero => simp [gain, state]
  | succ n ih =>
    rw [gain, state, delta]
    have h := ih (step seed)
    omega

/-- The native lowering has a separate table for a single iteration.
Only the other paths add the original seed when returning a state. -/
def dispatch (useMulhi : Bool) (t : Row) (early cycles : Array Int)
    (first extra : Int) (budget n : Nat) : Option Int :=
  if n = 1 then some first
  else (lookup useMulhi t early cycles budget n).map (fun v => v + extra)

theorem compiled_sum {C : Type} {key : S → C} {next : C → C} {w : C → Int}
    {seed : S} {c : C} {t : Row} {early cycles : Array Int}
    (stable : Stable step weight key next w)
    (ok : Valid next w (key seed) c 0 t early cycles)
    (useMulhi : Bool) {budget n : Nat} (fits : n ≤ budget) :
    dispatch useMulhi t early cycles (weight seed) 0 budget n =
      some (run step weight seed n 0) := by
  unfold dispatch
  split
  · next h => rw [h, ← single_step, Int.zero_add]
  · rw [lookup_exact next w ok useMulhi fits, Option.map_some, Int.add_zero,
      merge_exact step weight stable]

theorem compiled_state (value : S → Int) {C : Type}
    {key : S → C} {next : C → C} {w : C → Int}
    {seed : S} {c : C} {t : Row} {early cycles : Array Int}
    (stable : Stable step (delta step value) key next w)
    (ok : Valid next w (key seed) c 0 t early cycles)
    (useMulhi : Bool) {budget n : Nat} (fits : n ≤ budget) :
    dispatch useMulhi t early cycles (value (step seed)) (value seed) budget n =
      some (value (state step seed n)) := by
  unfold dispatch
  split
  · next h => rw [h]; rfl
  · rw [lookup_exact next w ok useMulhi fits, Option.map_some,
      merge_exact step _ stable, run_eq, Int.zero_add, Int.add_comm, telescopes]

/-- Quotient, product and residual are nonnegative signed-word values. -/
theorem counters_exact (useMulhi : Bool) {budget x p : Nat} (limit : budget < 2^63)
    (fits : x ≤ budget) (pos : 0 < p) :
    let q := quotient useMulhi budget x p
    q < 2^63 ∧ q*p ≤ x ∧ q*p < 2^63 ∧
      x - q*p = x % p ∧ x - q*p < p ∧ x - q*p < 2^63 := by
  dsimp only
  rw [quotient_exact fits pos, ← Nat.mod_eq_sub_div_mul]
  have h := Nat.div_mul_le_self x p
  have q := Nat.div_le_self x p
  have r := Nat.mod_le x p
  exact ⟨by omega, h, by omega, rfl, Nat.mod_lt x pos, by omega⟩

def fits64 (v : Int) : Prop := -2^63 ≤ v ∧ v < 2^63

theorem short_exact {v extra : Int} {maxExtra : Nat}
    (extraBound : extra.natAbs ≤ maxExtra)
    (guard : v.natAbs + maxExtra < 2^63) :
    fits64 v ∧ fits64 (v + extra) ∧ (Int64.ofInt (v + extra)).toInt = v + extra := by
  unfold fits64
  refine ⟨by omega, by omega, Int64.toInt_ofInt_of_le ?_ ?_⟩ <;> omega

/-- The emitter's absolute-value check covers every signed intermediate.
Use zero for extra on sum loops, and the original seed for state loops. -/
theorem signed_exact (useMulhi : Bool) {budget x p maxPrefix maxExtra : Nat}
    {bias cycleSum v extra : Int} (fits : x ≤ budget) (pos : 0 < p)
    (prefixBound : v.natAbs ≤ maxPrefix) (extraBound : extra.natAbs ≤ maxExtra)
    (guard : bias.natAbs + (budget / p) * cycleSum.natAbs +
      maxPrefix + maxExtra < 2^63) :
    let term := (quotient useMulhi budget x p : Int) * cycleSum
    fits64 term ∧ fits64 (bias + term) ∧ fits64 (bias + term + v) ∧
      fits64 (bias + term + v + extra) ∧
      (Int64.ofInt (bias + term + v + extra)).toInt = bias + term + v + extra := by
  dsimp only
  rw [quotient_exact fits pos]
  have absBound : ((x / p : Nat) * cycleSum).natAbs ≤ budget / p * cycleSum.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right fits)
  unfold fits64
  refine ⟨by omega, by omega, by omega, by omega, Int64.toInt_ofInt_of_le ?_ ?_⟩ <;> omega

/-! Arithmetic used by the RV64 implementation. These lemmas concern
table semantics and word operations, independent of handshake timing. -/
namespace RV64

/-- Read successive jump levels from low to high bits of the count.
Padding with zero high bits performs no further reads. -/
def advance (jump : Nat → S → S) : Nat → Nat → S → Nat → S
  | 0, _, s, _ => s
  | levels + 1, k, s, n =>
    advance jump levels (k+1) (if n%2 = 1 then jump k s else s) (n/2)

theorem advance_exact {jump : Nat → S → S}
    (levels k : Nat) (seed : S) (n : Nat) (fits : n < 2^levels)
    (powers : ∀ j, k ≤ j → j < k + levels → ∀ s, jump j s = state step s (2^j)) :
    advance jump levels k seed n = state step seed (2^k * n) := by
  induction levels generalizing k seed n with
  | zero =>
    have h : n = 0 := by simp at fits; exact fits
    simp [advance, h, state]
  | succ levels ih =>
    rw [Nat.pow_succ] at fits
    rw [advance, ih _ _ _ (by omega) (fun j _ _ => powers j (by omega) (by omega)),
      Nat.pow_succ, Nat.mul_assoc]
    split
    · rw [powers k (by omega) (by omega), ← state_add]
      have h : 2^k + 2^k * (2 * (n/2)) = 2^k * n := by
        rw [Nat.add_comm, ← Nat.mul_succ, show (2*(n/2)).succ = n by omega]
      rw [h]
    · rw [show 2 * (n/2) = n by omega]

/-- At every transient vertex the bias is its outgoing weight plus the
successor's bias. Subtracting the final bias cancels all unvisited edges.
The arithmetic here wraps modulo 2^64, including the stored potentials. -/
theorem potential_exact (depth : S → Nat) (bias : S → BitVec 64)
    (edge : ∀ s, 0 < depth s → depth (step s) + 1 = depth s ∧
      bias s = BitVec.ofInt 64 (weight s) + bias (step s))
    (seed : S) (n : Nat) (initial : Int) (short : n ≤ depth seed) :
    BitVec.ofInt 64 initial + bias seed - bias (state step seed n) =
      BitVec.ofInt 64 (run step weight seed n initial) := by
  induction n generalizing seed initial with
  | zero => rw [state, run, BitVec.add_sub_cancel]
  | succ n ih =>
    obtain ⟨hd, hb⟩ := edge seed (by omega)
    rw [state, run, hb, ← BitVec.add_assoc, ← BitVec.ofInt_add]
    exact ih _ _ (by omega)

theorem short_path {jump : Nat → S → S} {levels : Nat}
    (powers : ∀ j < levels, ∀ s, jump j s = state step s (2^j))
    (depth : S → Nat) (bias : S → BitVec 64)
    (edge : ∀ s, 0 < depth s → depth (step s) + 1 = depth s ∧
      bias s = BitVec.ofInt 64 (weight s) + bias (step s))
    (seed : S) (n : Nat) (initial : Int) (short : n < depth seed)
    (fits : n < 2^levels) :
    BitVec.ofInt 64 initial + bias seed - bias (advance jump levels 0 seed n) =
      BitVec.ofInt 64 (run step weight seed n initial) := by
  rw [advance_exact step levels 0 seed n fits (fun j _ h => powers j (by omega)),
    Nat.pow_zero, Nat.one_mul]
  exact potential_exact step weight depth bias edge seed n initial (by omega)

/-- Select a quotient digit using three comparisons, with no division. -/
def selectDigit (u p : Nat) : Nat :=
  if 3*p ≤ u then 3 else if 2*p ≤ u then 2 else if p ≤ u then 1 else 0

theorem digit_exact {u p : Nat} (small : u < 4*p) : selectDigit u p = u / p := by
  unfold selectDigit
  symm
  apply Nat.div_eq_of_lt_le <;> split <;> try split <;> try split
  all_goals omega

def digitStep (p d : Nat) (g : BitVec 64) (r : Nat) (total : BitVec 64) :
    Nat × BitVec 64 :=
  let trial := 4*r + d
  let q := selectDigit trial p
  (trial - q*p, (total <<< 2) + BitVec.ofNat 64 q * g)

/-- If the digits already consumed encode x, the next digit d changes
the remainder and the weighted quotient to those of 4*x+d. -/
theorem digit_step_exact {p d : Nat} (pos : 0 < p) (digit : d < 4)
    (g : BitVec 64) (x : Nat) :
    digitStep p d g (x%p) (BitVec.ofNat 64 (x/p) * g) =
      ((4*x+d)%p, BitVec.ofNat 64 ((4*x+d)/p) * g) := by
  have rem := Nat.mod_lt x pos
  have eq : 4*x + d = 4*(x%p) + d + (4*(x/p))*p := by
    rw [Nat.mul_assoc]
    have h := Nat.div_add_mod' x p
    omega
  rw [digitStep]
  rw [digit_exact (by omega), ← Nat.mod_eq_sub_div_mul, eq,
    Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ pos,
    Nat.add_comm _ (4*(x/p)), BitVec.ofNat_add, BitVec.add_mul,
    BitVec.ofNat_mul, BitVec.mul_assoc, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.mul_comm _ (BitVec.twoPow 64 2)]
  rfl

/-- Consume the residual count most significant digit first. -/
def decode (ds : List Nat) : Nat := ds.foldl (fun x d => 4*x+d) 0

def divide (p : Nat) (g : BitVec 64) (ds : List Nat) : Nat × BitVec 64 :=
  ds.foldl (fun qr d => digitStep p d g qr.1 qr.2) (0, 0)

theorem divide_exact {p : Nat} (pos : 0 < p) (g : BitVec 64)
    (ds : List Nat) (digits : ∀ d ∈ ds, d < 4) :
    divide p g ds = (decode ds % p, BitVec.ofNat 64 (decode ds / p) * g) := by
  have loop (ys : List Nat) (valid : ∀ d ∈ ys, d < 4) (x : Nat) :
      ys.foldl (fun qr d => digitStep p d g qr.1 qr.2)
        (x%p, BitVec.ofNat 64 (x/p) * g) =
      let z := ys.foldl (fun y d => 4*y+d) x
      (z%p, BitVec.ofNat 64 (z/p) * g) := by
    induction ys generalizing x with
    | nil => rfl
    | cons d ys ih =>
      obtain ⟨good, rest⟩ := List.forall_mem_cons.mp valid
      rw [List.foldl_cons, digit_step_exact pos good, List.foldl_cons]
      exact ih rest _
  have h := loop ds digits 0
  rw [Nat.zero_mod, Nat.zero_div, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.zero_mul] at h
  exact h

/-- Long walks use a wrapped bias and wrapped prefix sums. The decoded
digits start after the transient. No bound on the exact sum is needed
for equality of the low 64 bits. -/
theorem cycle_path {p depth phase : Nat} {seed c : S} (initial : Int)
    (offset : phase < p) (closed : state step c p = c)
    (enter : state step seed depth = state step c phase)
    (table : Nat → BitVec 64)
    (shared : ∀ k < 2*p, table k = BitVec.ofInt 64 (gain step weight c k))
    (ds : List Nat) (digits : ∀ d ∈ ds, d < 4) :
    let bias := BitVec.ofInt 64 (gain step weight seed depth - gain step weight c phase)
    let qr := divide p (table p) ds
    BitVec.ofInt 64 initial + bias + qr.2 + table (phase + qr.1) =
      BitVec.ofInt 64 (run step weight seed (depth + decode ds) initial) := by
  have pos : 0 < p := by omega
  have rem := Nat.mod_lt (decode ds) pos
  dsimp only
  rw [divide_exact pos _ ds digits]
  dsimp only
  rw [shared p (by omega), shared _ (by omega), ← BitVec.ofInt_natCast,
    ← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add,
    run_eq, gain_add step weight seed depth, enter, shifted step weight closed]
  congr 1
  omega

end RV64

#print axioms exists_row
#print axioms shifted
#print axioms mulhi_exact
#print axioms lookup_exact
#print axioms compiled_sum
#print axioms compiled_state
#print axioms signed_exact
#print axioms RV64.short_path
#print axioms RV64.cycle_path
end Raptor.OrbitFold
