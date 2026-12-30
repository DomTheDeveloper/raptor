import Std

/-!
The projected finite-difference test in certified/src/recjump.js.
All arithmetic here is mathematical integer arithmetic. A state is its first
d coordinates, including the invariant 1 used to express affine offsets.
-/
namespace Raptor.RecJump

abbrev Row := Nat → Int
abbrev Matrix := Nat → Row

def sum (f : Row) : Nat → Int
  | 0 => 0
  | n+1 => sum f n + f n

private theorem congrSum (f g : Row) (n : Nat) (h : ∀ i < n, f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem split (f g : Row) (n : Nat) :
    sum (fun k => f k + g k) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

private theorem scale (a : Int) (f : Row) (n : Nat) :
    sum (fun k => a * f k) n = a * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.mul_add]

private theorem exchange (f : Matrix) (m n : Nat) :
    sum (fun i => sum (f i) n) m = sum (fun j => sum (fun i => f i j) m) n := by
  induction m with
  | zero =>
    change 0 = sum (fun _ => 0) n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum, ← ih, Int.add_zero]
  | succ m ih =>
    change sum (fun i => sum (f i) n) m + sum (f m) n =
      sum (fun j => sum (fun i => f i j) m + f m j) n
    rw [split, ih]

def dot (d : Nat) (r x : Row) : Int := sum (fun i => r i * x i) d
def mv (d : Nat) (A : Matrix) (x : Row) : Row := fun i => dot d (A i) x
def rm (d : Nat) (r : Row) (A : Matrix) : Row := fun j => dot d r (fun i => A i j)
def diff (A : Matrix) : Matrix := fun i j => A i j - if i = j then 1 else 0

theorem assoc (d : Nat) (r : Row) (A : Matrix) (x : Row) :
    dot d r (mv d A x) = dot d (rm d r A) x := by
  unfold dot mv rm dot
  simp only [← scale]
  rw [exchange (fun i j => r i * (A i j * x j))]
  apply congrSum
  intro j _
  rw [Int.mul_comm _ (x j), ← scale]
  apply congrSum
  intro i _
  simp only [Int.mul_comm, Int.mul_left_comm]

private theorem diagonal (d i : Nat) (x : Row) :
    sum (fun j => (if i = j then (1 : Int) else 0) * x j) d =
      if i < d then x i else 0 := by
  induction d with
  | zero => simp [sum]
  | succ d ih =>
    rw [sum, ih]
    split <;> split <;> split <;> first | omega | simp_all

theorem projection (d : Nat) (r : Row) (A : Matrix) (x : Row) :
    dot d r (mv d A x) = dot d r x + dot d (rm d r (diff A)) x := by
  rw [← assoc d r (diff A)]
  change _ = sum _ _ + sum _ _
  rw [← split]
  apply congrSum
  intro i hi
  rw [← Int.mul_add]
  unfold mv dot diff
  rw [← diagonal d i x |>.trans (if_pos hi)]
  rw [← split]
  congr 1
  apply congrSum
  intro j _
  rw [Int.sub_mul]
  omega

def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

@[simp] theorem chooseZero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

/-- The product used to compute the next binomial coefficient divides
    exactly, including indices past the number of steps. -/
theorem chooseStep (n k : Nat) :
    choose n (k+1) * ((k : Int)+1) = choose n k * ((n : Int)-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp at h
      simp [choose,h]
      omega
    | succ k =>
      have h := ih k
      have h' := ih (k+1)
      simp only [Int.natCast_succ] at h' ⊢
      simp only [choose]
      grind

theorem chooseDiv (n k : Nat) :
    choose n k * ((n : Int)-k) / ((k : Int)+1) = choose n (k+1) := by
  rw [← chooseStep, Int.mul_ediv_cancel _ (by omega)]

def row (d : Nat) (A : Matrix) (r : Row) : Nat → Row
  | 0 => r
  | k+1 => rm d (row d A r k) (diff A)

def run (d : Nat) (A : Matrix) : Nat → Row → Row
  | 0, x => x
  | n+1, x => run d A n (mv d A x)

def jump (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row) : Int :=
  sum (fun i => choose t i * dot d (row d A r i) x) h

private theorem shift (f : Row) (n : Nat) :
    sum f (n+1) = f 0 + sum (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    change sum f (n+1) + f (n+1) = f 0 + (sum (fun k => f (k+1)) n + f (n+1))
    omega

private theorem pascal (u : Row) (t h : Nat) (hu : u h = 0) :
    sum (fun k => choose (t+1) k * u k) h =
      sum (fun k => choose t k * (u k + u (k+1))) h := by
  have left := shift (fun k => choose (t+1) k * u k) h
  have right := shift (fun k => choose t k * u k) h
  simp only [sum, hu, Int.mul_zero, Int.add_zero, chooseZero, Int.one_mul] at left right
  simp only [choose, Int.add_mul, Int.mul_add, split] at left ⊢
  omega

/-- Projected nilpotence suffices even when unobserved coordinates grow.
    There is no hypothesis that A − I itself is nilpotent. -/
theorem jumpExact (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row)
    (vanish : ∀ j < d, row d A r h j = 0) :
    dot d r (run d A t x) = jump d A r h t x := by
  have last (v : Row) : dot d (row d A r h) v = 0 := by
    have eq := congrSum (fun j => row d A r h j * v j) (fun _ => 0) d
      (fun j hj => by rw [vanish j hj, Int.zero_mul])
    unfold dot
    rw [eq]
    clear eq vanish
    induction d with
    | zero => rfl
    | succ d ih => rw [sum, ih, Int.add_zero]
  induction t generalizing x with
  | zero =>
    cases h with
    | zero =>
      change dot d r x = 0
      exact last x
    | succ h =>
      unfold jump
      rw [shift]
      simp only [run, choose, row, Int.zero_mul, Int.one_mul]
      suffices sum (fun _ => 0) h = 0 by rw [this, Int.add_zero]
      clear vanish last
      induction h with
      | zero => rfl
      | succ h ih => rw [sum, ih, Int.add_zero]
  | succ t ih =>
    rw [run, ih]
    unfold jump
    rw [pascal (fun k => dot d (row d A r k) x) t h (last x)]
    apply congrSum
    intro i _
    rw [projection, row]

def count (n : Int) (s : Nat) := if 0 < n then (n.toNat-1) / s + 1 else 0

theorem countExact (n : Int) (s j : Nat) (hs : 0 < s) :
    j < count n s ↔ 0 < n - (j : Int) * s := by
  unfold count
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hs]
    have e : (↑(j*s) : Int) = (j : Int) * s := by simp
    omega
  · have nonneg : 0 ≤ (j : Int) * s := Int.mul_nonneg (by omega) (by omega)
    omega

/-- The generated schedule starts with 1 and computes each next factor
    by multiplying and then truncating toward zero. -/
def factors (t : Nat) : Nat → Int
  | 0 => 1
  | k+1 => (factors t k * ((t : Int) - k)).tdiv ((k : Int)+1)

theorem factorsExact (t k : Nat) : factors t k = choose t k := by
  induction k with
  | zero => rw [factors, chooseZero]
  | succ k ih => rw [factors, ih, ← chooseStep, Int.mul_tdiv_cancel _ (by omega)]

theorem iterateNext (d : Nat) (A : Matrix) (t : Nat) (x : Row) :
    run d A (t+1) x = mv d A (run d A t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [run, ih, run]

/-- Observable semantics of the countdown. Execute each step while the
    guard holds, then read the return expression at the first failed guard. -/
def Returns (d : Nat) (A : Matrix) (r x : Row) (counter : Nat) (answer : Int) : Prop :=
  ∃ t, (∀ j < t, 0 < run d A j x counter) ∧ run d A t x counter ≤ 0 ∧
    dot d r (run d A t x) = answer

/-- The affine map is augmented with a coordinate that remains one.
    Stating the decrement on this slice permits offsets in the matrix.
    The result holds for arbitrary dimensions, orders and positive decrements. -/
theorem countdownJump (d : Nat) (A : Matrix) (r x : Row) (h counter one s : Nat)
    (hs : 0 < s) (init : x one = 1)
    (transition : ∀ y : Row, y one = 1 →
      mv d A y one = 1 ∧ mv d A y counter = y counter - s)
    (vanish : ∀ j < d, row d A r h j = 0) :
    Returns d A r x counter
      (sum (fun k => factors (count (x counter) s) k * dot d (row d A r k) x) h) := by
  have state (j : Nat) :
      run d A j x one = 1 ∧ run d A j x counter = x counter - (j : Int) * s := by
    induction j with
    | zero => simp [run, init]
    | succ j ih =>
      rw [iterateNext]
      obtain ⟨a,b⟩ := transition _ ih.1
      refine ⟨a, ?_⟩
      rw [b, ih.2, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  let t := count (x counter) s
  refine ⟨t, ?_, ?_, ?_⟩
  · intro j hj
    rw [(state j).2]
    exact (countExact _ _ j hs).mp hj
  · rw [(state t).2]
    exact Int.not_lt.mp (fun hn => Nat.lt_irrefl t ((countExact _ _ t hs).mpr hn))
  · rw [jumpExact d A r h t x vanish]
    simp only [factorsExact]
    rfl

/-- Match the backend's signed division and bound the count before any
    narrowing. For a nonpositive input, the subtraction is never evaluated. -/
theorem machineCount (n : Int) (s : Nat) (_hs : 0 < s) :
    (count n s : Int) = (if 0 < n then (n-1).tdiv s + 1 else 0) ∧
    (count n s : Int) ≤ max 0 n := by
  by_cases hn : 0 < n
  · rw [if_pos hn, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    simp only [count, if_pos hn, Int.natCast_succ, Int.natCast_ediv]
    have eq : ((n.toNat - 1 : Nat) : Int) = n-1 := by omega
    have le : (↑((n.toNat-1)/s) : Int) ≤ n-1 := by
      have := Nat.div_le_self (n.toNat-1) s
      omega
    rw [Int.natCast_ediv, eq] at le
    rw [eq]
    omega
  · simp [count, hn, Int.max_eq_left (Int.not_lt.mp hn)]

/-- A positive counter enters its permitted final interval even when
    the decrement skips over zero. -/
theorem boundedStep (n lo hi : Int) (s : Nat) (hs : 0 < s)
    (lower : lo ≤ 1-(s : Int)) (running : 0 < n) (upper : n ≤ hi) :
    lo ≤ n - s ∧ n - s ≤ hi := by omega

#print axioms jumpExact
#print axioms countExact
#print axioms factorsExact
#print axioms countdownJump
#print axioms machineCount

/-! Short-count dispatch. These are value and control-flow statements.
The model assumes the admitted affine transition and the semantics of checked
integer operations. It makes no prediction about the time taken by a branch,
by an exact retry, or by the generated code on a particular machine. -/

/-- The two forms of the one-step guard in the emitter. -/
def once (n : Int) (s : Nat) : Prop := if s = 1 then n = 1 else 0 < n ∧ n ≤ s

instance (n : Int) (s : Nat) : Decidable (once n s) := by
  unfold once
  split <;> infer_instance

theorem countCases (n : Int) (s : Nat) (hs : 0 < s) :
    (count n s = 0 ↔ n ≤ 0) ∧ (count n s = 1 ↔ once n s) ∧
    (2 ≤ count n s ↔ (s : Int) < n) := by
  have hz := countExact n s 0 hs
  have ho := countExact n s 1 hs
  simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.one_mul] at hz ho
  unfold once
  split <;> omega

private theorem pastCount (t k : Nat) (hk : t < k) : choose t k = 0 := by
  induction t generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ t ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega), Int.add_zero]

/-- A specialized schedule for any short count t can stop after term t.
    No extra nilpotence assumption on the prefix is needed. -/
theorem shortPrefix (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row) :
    jump d A r (min h (t+1)) t x = jump d A r h t x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    by_cases ht : t < h
    · rw [Nat.min_eq_right (by omega : t+1 ≤ h+1)]
      rw [Nat.min_eq_right (by omega : t+1 ≤ h)] at ih
      rw [ih]
      unfold jump
      conv => rhs; rw [sum]
      rw [pastCount t h ht, Int.zero_mul, Int.add_zero]
    · rw [Nat.min_eq_left (by omega : h+1 ≤ t+1)]

def schedule (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row) : Int :=
  sum (fun k => factors t k * dot d (row d A r k) x) h

theorem scheduleExact (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row) :
    schedule d A r h t x = jump d A r h t x := by
  simp only [schedule, jump, factorsExact]

def dispatch (d : Nat) (A : Matrix) (r : Row) (h s : Nat) (x : Row) (n : Int) : Int :=
  if once n s then dot d (row d A r 1) x + dot d r x
  else if n ≤ 0 then dot d r x
  else schedule d A r h (count n s) x

/-- The one-step arm uses two projections of the same, unmodified input.
    The old schedule is selected exactly when at least two steps remain. -/
theorem dispatchExact (d : Nat) (A : Matrix) (r : Row) (h s : Nat) (x : Row) (n : Int)
    (hs : 0 < s) (vanish : ∀ j < d, row d A r h j = 0) :
    dispatch d A r h s x n = schedule d A r h (count n s) x := by
  obtain ⟨hz, ho, _⟩ := countCases n s hs
  unfold dispatch
  split
  · next hu =>
    rw [ho.mpr hu, scheduleExact, ← jumpExact d A r h 1 x vanish, run, run,
        projection, row, row, Int.add_comm]
  · split
    · next hn => rw [hz.mpr hn, scheduleExact, ← jumpExact d A r h 0 x vanish, run]
    · rfl

theorem countdownDispatch (d : Nat) (A : Matrix) (r x : Row) (h counter one s : Nat)
    (hs : 0 < s) (init : x one = 1)
    (transition : ∀ y : Row, y one = 1 →
      mv d A y one = 1 ∧ mv d A y counter = y counter - s)
    (vanish : ∀ j < d, row d A r h j = 0) :
    Returns d A r x counter (dispatch d A r h s x (x counter)) := by
  rw [dispatchExact d A r h s x _ hs vanish]
  exact countdownJump d A r x h counter one s hs init transition vanish


/-- Signed range with b magnitude bits and one sign bit. -/
def fits (b : Nat) (v : Int) : Prop := -(2^b) ≤ v ∧ v < 2^b

/-- With argument and coefficient widths admitted by the recognizer, each
    product fits a signed 128-bit lane. Check all partial dot sums. -/
def projectOK (d : Nat) (r x : Row) : Prop :=
  ∀ i ≤ d, fits 127 (dot i r x)

/-- Multiplication precedes division in each coefficient update. Test the
    undivided product as well as each term and each partial series sum. -/
def scheduleOK (d : Nat) (A : Matrix) (r : Row) (h t : Nat) (x : Row) : Prop :=
  ∀ k < h, projectOK d (row d A r k) x ∧
    (2 ≤ k → fits 127 (factors t (k-1) * ((t : Int) - ↑(k-1)))) ∧
    fits 127 (factors t k * dot d (row d A r k) x) ∧
    fits 127 (schedule d A r (k+1) t x)

/-- Logical model of checked narrowing. A failed check invokes the exact path. -/
noncomputable def commit (ok : Prop) (v : Int) : Option Int := by
  classical
  exact if ok ∧ fits 63 v then some v else none

noncomputable def attempt (d : Nat) (A : Matrix) (r : Row) (h s : Nat)
    (x : Row) (n : Int) : Option Int :=
  if once n s then
    commit (projectOK d (row d A r 1) x ∧ projectOK d r x)
      (dot d (row d A r 1) x + dot d r x)
  else if n ≤ 0 then commit (projectOK d r x) (dot d r x)
  else commit (scheduleOK d A r h (count n s) x) (schedule d A r h (count n s) x)

/-- In the one-step branch only the sum must fit 64 bits. Either projection
    may exceed 64 bits before cancellation. No narrowing of either operand. -/
theorem onceAccepted (d : Nat) (A : Matrix) (r : Row) (h s : Nat)
    (x : Row) (n : Int) (ho : once n s) :
    attempt d A r h s x n = some (dot d r (mv d A x)) ↔
      projectOK d (row d A r 1) x ∧ projectOK d r x ∧ fits 63 (dot d r (mv d A x)) := by
  have eq : dot d (row d A r 1) x + dot d r x = dot d r (mv d A x) := by
    rw [projection, row, row, Int.add_comm]
  rw [attempt, if_pos ho, eq]
  simp [commit, and_assoc]

theorem retryOnOverflow (ok : Prop) (v : Int) :
    commit ok v = none ↔ ¬ok ∨ ¬fits 63 v := by
  classical
  unfold commit
  by_cases ho : ok <;> by_cases hv : fits 63 v <;> simp [ho, hv]

private theorem commitSound (ok : Prop) (v : Int) :
    (commit ok v).getD v = v := by
  unfold commit
  split <;> rfl

/-- Model the original exact execution on retry, with no bound on its result. -/
theorem retryExact (d : Nat) (A : Matrix) (r : Row) (h s : Nat)
    (x : Row) (n : Int) (hs : 0 < s) (vanish : ∀ j < d, row d A r h j = 0) :
    (attempt d A r h s x n).getD (dot d r (run d A (count n s) x)) =
      dot d r (run d A (count n s) x) := by
  rw [jumpExact d A r h _ x vanish, ← scheduleExact, ← dispatchExact d A r h s x n hs vanish]
  unfold attempt dispatch
  split
  · exact commitSound _ _
  · split <;> exact commitSound _ _

/-- The same semantic guarantee for a short arm specialized to any fixed
    number of steps k. The signed interval is valid even for k = 0. -/
theorem countdownShort (d : Nat) (A : Matrix) (r x : Row) (h counter one s k : Nat)
    (hs : 0 < s) (init : x one = 1)
    (transition : ∀ y : Row, y one = 1 →
      mv d A y one = 1 ∧ mv d A y counter = y counter - s)
    (vanish : ∀ j < d, row d A r h j = 0)
    (lower : k = 0 ∨ ((k-1 : Nat) : Int) * s < x counter)
    (upper : x counter ≤ (k : Int) * s) :
    Returns d A r x counter (schedule d A r (min h (k+1)) k x) := by
  have a := countExact (x counter) s (k-1) hs
  have b := countExact (x counter) s k hs
  have eq : k = count (x counter) s := by omega
  rw [scheduleExact, shortPrefix, eq, ← scheduleExact]
  exact countdownJump d A r x h counter one s hs init transition vanish

theorem countdownRetry (d : Nat) (A : Matrix) (r x : Row) (h counter one s : Nat)
    (hs : 0 < s) (init : x one = 1)
    (transition : ∀ y : Row, y one = 1 →
      mv d A y one = 1 ∧ mv d A y counter = y counter - s)
    (vanish : ∀ j < d, row d A r h j = 0) :
    Returns d A r x counter ((attempt d A r h s x (x counter)).getD
      (dot d r (run d A (count (x counter) s) x))) := by
  rw [retryExact d A r h s x _ hs vanish, jumpExact d A r h _ x vanish, ← scheduleExact]
  exact countdownJump d A r x h counter one s hs init transition vanish

#print axioms countCases
#print axioms shortPrefix
#print axioms countdownDispatch
#print axioms onceAccepted
#print axioms retryOnOverflow
#print axioms retryExact
#print axioms countdownShort
#print axioms countdownRetry
end Raptor.RecJump
