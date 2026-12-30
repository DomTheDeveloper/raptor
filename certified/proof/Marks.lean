/-
The rules behind the counting of marks in src/relations.js, and behind the parts of arrays in
src/fast.js. An array is a list of integers, `a.set i v` puts v at place i, and `a.countP p` is
the number of elements that pass the test p.
-/
namespace Marks

/-- One for true and zero for false. -/
def one (b : Bool) : Nat := if b then 1 else 0

theorem one_le (b : Bool) : one b ≤ 1 := by cases b <;> simp [one]

/-! What a put does to the number of elements that pass. -/

theorem count_put (p : Int → Bool) (a : List Int) (i : Nat) (v : Int) (h : i < a.length) :
    (a.set i v).countP p + one (p a[i]) = a.countP p + one (p v) := by
  induction a generalizing i with
  | nil => simp at h
  | cons x a ih =>
    cases i with
    | zero => simp [List.countP_cons, one]; omega
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]; omega

/-- A new array: every element is the first value. -/
theorem count_new (p : Int → Bool) (n : Nat) (v : Int) : (List.replicate n v).countP p = if p v then n else 0 := by
  simp [List.countP_replicate]

/-- After a call that may change everything, this is all that is known. -/
theorem count_any (p : Int → Bool) (a : List Int) : a.countP p ≤ a.length := List.countP_le_length

theorem count_passed (p : Int → Bool) (a : List Int) (i : Nat) (h : i < a.length) (t : p a[i] = true) : 1 ≤ a.countP p :=
  List.countP_pos_iff.mpr ⟨a[i], List.getElem_mem h, t⟩

theorem count_failed (p : Int → Bool) (a : List Int) (i : Nat) (h : i < a.length) (t : p a[i] = false) : a.countP p + 1 ≤ a.length := by
  have e := count_put (fun x => !p x) a i a[i] h
  have pos := count_passed (fun x => !p x) a i h (by simp [t])
  have := List.length_eq_countP_add_countP p (l := a)
  have same : a.countP (fun x => !p x) = a.countP (fun x => decide ¬p x = true) := by congr 1; funext x; cases p x <;> simp
  omega

/-- When all elements pass, the one that is overwritten passed too. -/
theorem all_pass (p : Int → Bool) (a : List Int) (i : Nat) (h : i < a.length) (n : a.length ≤ a.countP p) : p a[i] = true := by
  cases t : p a[i] with
  | true => rfl
  | false => have := count_failed p a i h t; omega

/-- A mark takes one away. -/
theorem count_mark (p : Int → Bool) (a : List Int) (i : Nat) (v : Int) (h : i < a.length) (t : p a[i] = true) (f : p v = false) :
    (a.set i v).countP p + 1 = a.countP p := by have := count_put p a i v h; simp [one, t, f] at this; omega

/-- A put that surely leaves an element that fails adds none, and one of any kind changes the number by one at most. -/
theorem count_fails (p : Int → Bool) (a : List Int) (i : Nat) (v : Int) (h : i < a.length) (f : p v = false) :
    (a.set i v).countP p ≤ a.countP p ∧ a.countP p ≤ (a.set i v).countP p + 1 := by
  have := count_put p a i v h; have := one_le (p a[i]); simp [one, f] at *; omega

theorem count_passes (p : Int → Bool) (a : List Int) (i : Nat) (v : Int) (h : i < a.length) (t : p v = true) :
    a.countP p ≤ (a.set i v).countP p ∧ (a.set i v).countP p ≤ a.countP p + 1 := by
  have := count_put p a i v h; have := one_le (p a[i]); simp [one, t] at *; omega

theorem count_unknown (p : Int → Bool) (a : List Int) (i : Nat) (v : Int) (h : i < a.length) :
    (a.set i v).countP p ≤ a.countP p + 1 ∧ a.countP p ≤ (a.set i v).countP p + 1 := by
  have := count_put p a i v h; have := one_le (p a[i]); have := one_le (p v); omega

/-! A whole run. The state is the marked array and the list. -/

structure State where
  marks : List Int
  list : List Int

/-- What one step may do: mark an element that passes and append to the list, change an element
    without a new one that passes, or take something from the list. -/
inductive Step (p : Int → Bool) : State → State → Prop
  | mark (s : State) (i : Nat) (v x : Int) (h : i < s.marks.length) (t : p s.marks[i] = true) (f : p v = false) :
      Step p s ⟨s.marks.set i v, s.list ++ [x]⟩
  | change (s : State) (i : Nat) (v : Int) (h : i < s.marks.length) (f : p v = true → p s.marks[i] = true) :
      Step p s ⟨s.marks.set i v, s.list⟩
  | pop (s : State) : Step p s ⟨s.marks, s.list.dropLast⟩

inductive Run (p : Int → Bool) : State → State → Prop
  | stop (s : State) : Run p s s
  | more {s t u : State} : Step p s t → Run p t u → Run p s u

/-- The length of the list plus the number of elements that still pass never grows. -/
theorem step_sum {p : Int → Bool} {s t : State} (h : Step p s t) :
    t.list.length + t.marks.countP p ≤ s.list.length + s.marks.countP p := by
  cases h with
  | mark i v x h t f => have := count_mark p s.marks i v h t f; simp; omega
  | change i v h f =>
    have := count_put p s.marks i v h
    cases e : p v with
    | false => simp [one, e] at this; simp; omega
    | true => simp [one, e, f e] at this; simp; omega
  | pop => simp

theorem run_sum {p : Int → Bool} {s t : State} (h : Run p s t) :
    t.list.length + t.marks.countP p ≤ s.list.length + s.marks.countP p := by
  induction h with
  | stop => exact Nat.le_refl _
  | more a _ ih => exact Nat.le_trans ih (step_sum a)

/-- So a list with that much room is never full where the program marks an element. -/
theorem never_full {p : Int → Bool} {s t : State} {room : Nat} (h : Run p s t) (r : s.list.length + s.marks.countP p ≤ room)
    (i : Nat) (j : i < t.marks.length) (q : p t.marks[i] = true) : t.list.length < room := by
  have := run_sum h; have := count_passed p t.marks i j q; omega

/-- A search that starts with one marked element of n puts at most n of them into its list. -/
theorem search_fits {p : Int → Bool} {n : Nat} {start : Nat} {empty seen x : Int} {t : State} (b : start < n) (e : p empty = true) (f : p seen = false)
    (h : Run p ⟨(List.replicate n empty).set start seen, [x]⟩ t) : t.list.length ≤ n := by
  have m := count_mark p (List.replicate n empty) start seen (by simpa using b) (by simpa using e) f
  have := run_sum h; simp [List.countP_replicate, e] at *; omega

/-! The lower limit of the elements. Each new value is proved to respect it, where the proof may
    assume that all elements so far do. No circle: the first value respects it too. -/

theorem floor_holds (low : Int) (next : List Int → Nat × Int) (ok : ∀ a : List Int, (∀ x ∈ a, low ≤ x) → low ≤ (next a).2)
    (a : List Int) (start : ∀ x ∈ a, low ≤ x) (n : Nat) :
    ∀ x ∈ (Nat.repeat (fun a => a.set (next a).1 (next a).2) n a), low ≤ x := by
  induction n with
  | zero => simpa [Nat.repeat] using start
  | succ n ih =>
    intro x m; simp only [Nat.repeat] at m
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact ih x m
    · exact ok _ ih

/-! A part of an array as a place in it. -/

/-- The elements from lo on, n of them. -/
def part (a : List Int) (lo n : Nat) : List Int := (a.drop lo).take n

theorem part_reads (a : List Int) (lo n k : Nat) (h : k < n) : (part a lo n)[k]? = a[lo + k]? := by
  simp [part, h, List.getElem?_drop]

theorem part_of_part (a : List Int) (lo n l m : Nat) (h : l + m ≤ n) : part (part a lo n) l m = part a (lo + l) m := by
  simp only [part, List.drop_take, List.take_take, List.drop_drop]; rw [show min m (n - l) = m by omega]

/-- Changes elsewhere in the array do not reach it. -/
theorem part_apart (a : List Int) (lo n j : Nat) (v : Int) (h : j < lo ∨ lo + n ≤ j) : part (a.set j v) lo n = part a lo n := by
  apply List.ext_getElem?; intro k
  by_cases b : k < n
  · rw [part_reads _ _ _ _ b, part_reads _ _ _ _ b, List.getElem?_set_ne (by omega)]
  · have e : ∀ c : List Int, (part c lo n)[k]? = none := fun c => List.getElem?_eq_none (by simp [part]; omega)
    rw [e, e]

/-! Numbers for the unknowns that fit all facts but not the claim: no proof of it exists. -/

theorem example_refutes {World : Type} (facts : List (World → Prop)) (claim : World → Prop) (w : World)
    (fits : ∀ f ∈ facts, f w) (fails : ¬claim w) : ¬∀ u, (∀ f ∈ facts, f u) → claim u := fun h => fails (h w fits)

/-! A function that calls itself and marks what it has seen. A run ends early, without a call, or
    it goes on: it marks an element that had no mark, and calls itself. No run takes a mark
    away. The calls of a run stand one after the other. -/

inductive Calls
  | none
  | early (rest : Calls)
  | goes (inside rest : Calls)

namespace Calls
/-- How many calls there are at this level. -/
def length : Calls → Nat | none => 0 | early r => 1 + r.length | goes _ r => 1 + r.length
/-- All runs. -/
def runs : Calls → Nat | none => 0 | early r => 1 + r.runs | goes k r => 1 + k.runs + r.runs
/-- The runs that go on. -/
def going : Calls → Nat | none => 0 | early r => r.going | goes k r => 1 + k.going + r.going
/-- How many runs are open at the same time. -/
def depth : Calls → Nat | none => 0 | early r => max 1 r.depth | goes k r => max (1 + k.depth) r.depth
/-- No run makes more than w calls. -/
def Narrow (w : Nat) : Calls → Prop | none => True | early r => r.Narrow w | goes k r => k.length ≤ w ∧ k.Narrow w ∧ r.Narrow w
end Calls

/-- From so many elements without a mark to so many. -/
inductive Marking : Nat → Calls → Nat → Prop
  | none (n : Nat) : Marking n .none n
  | early {n m : Nat} {r : Calls} : Marking n r m → Marking n (.early r) m
  | goes {n a b m : Nat} {k r : Calls} : a < n → Marking a k b → Marking b r m → Marking n (.goes k r) m
  | more {n a m : Nat} {c : Calls} : a ≤ n → Marking a c m → Marking n c m

/-- What the checker supposes of the calls inside, and then proves of the function: no fewer are marked after it. -/
theorem marks_stay {n m : Nat} {c : Calls} (h : Marking n c m) : m ≤ n := by induction h <;> omega

/-- Each run that goes on has an element of its own. -/
theorem going_few {n m : Nat} {c : Calls} (h : Marking n c m) : c.going + m ≤ n := by
  induction h <;> (try simp only [Calls.going]) <;> omega

/-- The calls run out: no more runs are open at once than there are elements, and one. -/
theorem depth_few {n m : Nat} {c : Calls} (h : Marking n c m) : c.depth ≤ n + 1 := by
  induction h with
  | none => simp [Calls.depth]
  | early _ ih => simp only [Calls.depth]; omega
  | goes a k _ ih jh => have := marks_stay k; simp only [Calls.depth]; omega
  | more a _ ih => omega

theorem runs_called (w : Nat) (c : Calls) (h : c.Narrow w) : c.runs ≤ c.length + c.going * w := by
  induction c with
  | none => simp [Calls.runs]
  | early r ih => have := ih h; simp only [Calls.runs, Calls.length, Calls.going]; omega
  | goes k r ih jh =>
    have ⟨a, b, c⟩ := h; have := ih b; have := jh c
    simp only [Calls.runs, Calls.length, Calls.going, Nat.add_mul, Nat.one_mul]; omega

/-- One call from outside, n elements without a mark, and at most w calls in a run: at most 1 + n * w runs. -/
theorem few_runs {n m w : Nat} {c : Calls} (h : Marking n c m) (one : c.length = 1) (k : c.Narrow w) : c.runs ≤ 1 + n * w := by
  have := runs_called w c k; have := going_few h
  have : c.going * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
  omega

/-- Each run that goes on appends one element at most. Whoever calls the function with a free place for
    each element without a mark finds that its list has room, and that this holds again afterwards. -/
theorem appends_fit {n m len added room : Nat} {c : Calls} (h : Marking n c m) (a : added ≤ c.going) (r : len + n ≤ room) :
    (len + added) + m ≤ len + n ∧ len + added ≤ room := by
  have := going_few h; omega

/-- Inside too: with one mark made and all calls so far behind it, a run that goes on still has a free place. -/
theorem append_after {n k m len added room : Nat} {c : Calls} (first : k < n) (h : Marking k c m) (a : added ≤ c.going) (r : len + n ≤ room) :
    len + added < room := by
  have := going_few h; omega

/-- A path: a run at step i of n needs n - i places, and the next one, after an append, one fewer. -/
theorem path_fits {len i n room : Nat} (h : i < n) (r : len + (n - i) ≤ room) : len < room ∧ (len + 1) + (n - (i + 1)) ≤ room := by omega

/-- A run that goes on costs at most a, and one that ends early at most b. -/
theorem runs_cost {n m w a b : Nat} {c : Calls} (h : Marking n c m) (one : c.length = 1) (k : c.Narrow w) :
    c.going * a + (c.runs - c.going) * b ≤ n * a + (1 + n * w) * b := by
  have := few_runs h one k; have := going_few h
  exact Nat.add_le_add (Nat.mul_le_mul_right a (by omega)) (Nat.mul_le_mul_right b (by omega))

#print axioms count_put
#print axioms count_new
#print axioms count_any
#print axioms count_passed
#print axioms count_failed
#print axioms all_pass
#print axioms count_mark
#print axioms count_fails
#print axioms count_passes
#print axioms count_unknown
#print axioms step_sum
#print axioms run_sum
#print axioms never_full
#print axioms search_fits
#print axioms floor_holds
#print axioms part_reads
#print axioms part_of_part
#print axioms part_apart
#print axioms example_refutes
#print axioms marks_stay
#print axioms going_few
#print axioms depth_few
#print axioms runs_called
#print axioms few_runs
#print axioms appends_fit
#print axioms append_after
#print axioms path_fits
#print axioms runs_cost
end Marks
