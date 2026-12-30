import Init

/-!
Ownership and value semantics for Raptor containers. Each entry of the
owner list represents one live handle. The same address may occur many
times. All statements quantify over arbitrary payloads and owner lists.
-/
namespace Raptor

/-- Largest element of a finite sequence, with zero for the empty case. -/
def peak : List Nat → Nat
  | [] => 0
  | x :: xs => max x (peak xs)

theorem peak_le (xs : List Nat) (n : Nat) :
    peak xs ≤ n ↔ ∀ x, x ∈ xs → x ≤ n := by
  induction xs with
  | nil => simp [peak]
  | cons y ys ih =>
    rw [peak, Nat.max_le, ih]
    constructor
    · intro h x hx
      cases List.mem_cons.mp hx with
      | inl e => exact e ▸ h.1
      | inr m => exact h.2 x m
    · intro h
      exact ⟨h y (by simp), fun x hx => h x (List.mem_cons.mpr (.inr hx))⟩

theorem le_peak {xs : List Nat} {n : Nat} (m : n ∈ xs) : n ≤ peak xs :=
  (peak_le xs _).mp (Nat.le_refl _) n m

/-- A missing annotation chooses the least capacity covering the supplied
    length bounds. A supplied annotation must cover those same bounds. -/
def capacity (annotation : Option Nat) (bounds : List Nat) : Option Nat :=
  match annotation with
  | none => some (peak bounds)
  | some c => if peak bounds ≤ c then some c else none

theorem capacity_sound {a : Option Nat} {bounds : List Nat} {c : Nat}
    (ok : capacity a bounds = some c) : ∀ n, n ∈ bounds → n ≤ c := by
  apply (peak_le bounds c).mp
  cases a with
  | none =>
    have e : peak bounds = c := Option.some.inj ok
    exact Nat.le_of_eq e
  | some k =>
    change (if peak bounds ≤ k then some k else none) = some c at ok
    split at ok
    · rename_i h
      exact (Option.some.inj ok) ▸ h
    · contradiction

theorem explicit_capacity_iff (c : Nat) (bounds : List Nat) :
    capacity (some c) bounds = some c ↔ ∀ n, n ∈ bounds → n ≤ c := by
  rw [← peak_le]
  by_cases h : peak bounds ≤ c <;> simp [capacity, h]

structure Heap (α : Type) where
  refs : Nat → Nat
  cell : Nat → Option α

variable {α : Type} {h : Heap α} {rs : List Nat} {p q : Nat}

def count : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rest, a => if a = r then count rest a + 1 else count rest a

/-- Exact multiplicity and reclamation are both part of the invariant. -/
structure Valid (h : Heap α) (rs : List Nat) : Prop where
  exactCount : ∀ a, h.refs a = count rs a
  empty : ∀ a, h.cell a = none ↔ h.refs a = 0

theorem counted {a : Nat} (m : a ∈ rs) : 0 < count rs a := by
  induction rs with
  | nil => cases m
  | cons r rest ih =>
    by_cases e : a = r
    · simp [count, e]
    · rw [count, if_neg e]
      exact ih ((List.mem_cons.mp m).resolve_left e)

theorem Valid.live (v : Valid h rs) {a : Nat} (m : a ∈ rs) : 0 < h.refs a := by
  rw [v.exactCount]
  exact counted m

theorem Valid.head (v : Valid h (p :: rs)) : h.refs p = count rs p + 1 := by
  simp [v.exactCount, count]

theorem Valid.fresh (v : Valid h rs) : ∃ a, h.refs a = 0 := by
  refine ⟨peak rs + 1, ?_⟩
  have absent : peak rs + 1 ∉ rs := fun m => Nat.not_succ_le_self _ (le_peak m)
  rw [v.exactCount]
  clear v
  generalize peak rs + 1 = n at *
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    have ne : n ≠ p := fun e => absent (List.mem_cons.mpr (.inl e))
    rw [count, if_neg ne]
    exact ih (fun m => absent (List.mem_cons.mpr (.inr m)))

def vacant : Heap α := ⟨fun _ => 0, fun _ => none⟩

theorem vacant_valid : Valid (vacant : Heap α) [] :=
  ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

def put {ι β : Type} [DecidableEq ι] (f : ι → β) (key : ι) (v : β) :=
  fun i => if i = key then v else f i

/-- Allocate one new owner at a free address. -/
def alloc (h : Heap α) (q : Nat) (x : α) : Heap α :=
  ⟨put h.refs q 1, put h.cell q (some x)⟩

theorem alloc_valid (v : Valid h rs) (free : h.refs q = 0) (x : α) :
    Valid (alloc h q x) (q :: rs) := by
  constructor
  · intro a
    by_cases e : a = q
    · subst a
      simp [alloc, put, count, ← v.exactCount, free]
    · simp [alloc, put, count, e, v.exactCount]
  · intro a
    by_cases e : a = q <;> simp [alloc, put, e, v.empty]

def retain (h : Heap α) (p : Nat) : Heap α :=
  ⟨put h.refs p (h.refs p + 1), h.cell⟩

theorem retain_valid (v : Valid h rs) (m : p ∈ rs) :
    Valid (retain h p) (p :: rs) := by
  constructor
  · intro a
    by_cases e : a = p <;> simp [retain, put, count, e, v.exactCount]
  · intro a
    by_cases e : a = p <;> simp [retain, put, e, v.empty, Nat.ne_of_gt (v.live m)]

/-- Moving one handle between positions requires no change to the heap. -/
theorem move_valid (before after : List Nat)
    (v : Valid h (p :: (before ++ after))) :
    Valid h (before ++ (p :: after)) := by
  refine ⟨fun a => ?_, v.empty⟩
  rw [v.exactCount]
  clear v
  induction before with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.cons_append] at *
    rw [count] at ih
    rw [count, count, count, ← ih]
    split <;> split <;> rfl

def release (h : Heap α) (p : Nat) : Heap α :=
  let n := h.refs p - 1
  ⟨put h.refs p n, if n = 0 then put h.cell p none else h.cell⟩

theorem release_valid (v : Valid h (p :: rs)) : Valid (release h p) rs := by
  constructor
  · intro a
    by_cases e : a = p
    · simp [release, put, e, v.head]
    · simp [release, put, e, v.exactCount, count]
  · intro a
    by_cases e : a = p
    · subst a
      have pos := Nat.ne_of_gt (v.live (a := p) (by simp))
      by_cases z : h.refs p - 1 = 0 <;> simp [release, put, z, v.empty, pos]
    · by_cases z : h.refs p - 1 = 0 <;> simp [release, put, z, e, v.empty]

theorem release_last_iff (v : Valid h (p :: rs)) :
    (release h p).cell p = none ↔ h.refs p = 1 := by
  rw [(release_valid v).empty, (release_valid v).exactCount, v.head]
  omega

theorem release_frame (v : Valid h (p :: rs)) (a : Nat) (m : a ∈ rs) :
    (release h p).cell a = h.cell a := by
  by_cases e : a = p
  · subst a
    have nz : h.refs p - 1 ≠ 0 := by
      have := counted m
      rw [v.head]
      omega
    simp [release, nz]
  · by_cases z : h.refs p - 1 = 0 <;> simp [release, put, z, e]

def releaseAll (h : Heap α) : List Nat → Heap α
  | [] => h
  | r :: rest => releaseAll (release h r) rest

theorem releaseAll_empty (v : Valid h rs) (a : Nat) :
    (releaseAll h rs).refs a = 0 ∧ (releaseAll h rs).cell a = none := by
  induction rs generalizing h with
  | nil =>
    have z : h.refs a = 0 := v.exactCount a
    exact ⟨z, (v.empty a).mpr z⟩
  | cons r rest ih => exact ih (release_valid v)

/-- Commit an already computed value. The unique branch reuses the
    current address. The shared branch transfers just one owner. -/
def commit (h : Heap α) (p q : Nat) (x : α) : Nat × Heap α :=
  if h.refs p = 1 then (p, ⟨h.refs, put h.cell p (some x)⟩)
  else (q, alloc (release h p) q x)

/-- The written handle has one owner, reads back the pure result, and
    every other handle still observes its previous value. -/
structure Written (h : Heap α) (rs : List Nat) (x : α) (out : Nat × Heap α) : Prop where
  valid : Valid out.2 (out.1 :: rs)
  unique : out.2.refs out.1 = 1
  result : out.2.cell out.1 = some x
  frame : ∀ a, a ∈ rs → out.2.cell a = h.cell a

theorem commit_unique (v : Valid h (p :: rs)) (one : h.refs p = 1) (q : Nat) (x : α) :
    Written h rs x (commit h p q x) ∧ (commit h p q x).1 = p ∧
    (commit h p q x).2.refs = h.refs := by
  rw [commit, if_pos one]
  refine ⟨⟨⟨v.exactCount, ?_⟩, one, ?_, ?_⟩, rfl, rfl⟩
  · intro a
    by_cases e : a = p <;> simp [put, e, v.empty, one]
  · simp [put]
  · intro a m
    have ne : a ≠ p := by
      intro e
      subst a
      have := counted m
      rw [v.head] at one
      omega
    simp [put, ne]

theorem commit_shared (v : Valid h (p :: rs)) (shared : 1 < h.refs p)
    (free : h.refs q = 0) (x : α) :
    Written h rs x (commit h p q x) ∧ (commit h p q x).1 = q ∧
    (commit h p q x).2.refs p = h.refs p - 1 ∧
    (commit h p q x).2.cell p = h.cell p := by
  rw [commit, if_neg (Nat.ne_of_gt shared)]
  have ne : p ≠ q := by intro e; rw [e, free] at shared; contradiction
  have stillFree : (release h p).refs q = 0 := by
    simp [release, put, Ne.symm ne, free]
  have stays : h.refs p - 1 ≠ 0 := by omega
  refine ⟨⟨alloc_valid (release_valid v) stillFree x, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · simp [alloc, put]
  · simp [alloc, put]
  · intro a m
    have neq : a ≠ q := by
      intro e
      subst a
      have := (release_valid v).live m
      omega
    simp [alloc, put, neq, release_frame v a m]
  · simp [alloc, put, ne, release]
  · simp [alloc, put, ne, release, stays]

theorem commit_correct (v : Valid h (p :: rs)) (free : h.refs q = 0) (x : α) :
    Written h rs x (commit h p q x) := by
  by_cases one : h.refs p = 1
  · exact (commit_unique v one q x).1
  · have shared : 1 < h.refs p := by have := v.head; omega
    exact (commit_shared v shared free x).1

/-- Rejected edits return no new state. No release or allocation occurs
    until the old value and the pure operation have both succeeded. -/
def edit (h : Heap α) (p q : Nat) (op : α → Option α) : Option (Nat × Heap α) :=
  (h.cell p).bind fun x => (op x).map (commit h p q)

theorem edit_correct {x y : α} {op : α → Option α}
    (v : Valid h (p :: rs)) (free : h.refs q = 0) (old : h.cell p = some x)
    (step : op x = some y) :
    ∃ out, edit h p q op = some out ∧ Written h rs y out :=
  ⟨commit h p q y, by simp [edit, old, step], commit_correct v free y⟩

theorem edit_rejected {x : α} {op : α → Option α} (old : h.cell p = some x)
    (bad : op x = none) : edit h p q op = none := by
  simp [edit, old, bad]

/-- Observe all owners as a sequence of values, independent of addresses. -/
def observe (h : Heap α) (rs : List Nat) := rs.map h.cell

theorem observe_frame {h' : Heap α} (frame : ∀ a, a ∈ rs → h'.cell a = h.cell a) :
    observe h' rs = observe h rs := by
  unfold observe
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, frame a (by simp),
      ih (fun t m => frame t (List.mem_cons.mpr (.inr m)))]

theorem Written.observe_eq {x : α} {out : Nat × Heap α} (w : Written h rs x out) :
    observe out.2 (out.1 :: rs) = some x :: observe h rs := by
  change out.2.cell out.1 :: observe out.2 rs = _
  rw [w.result, observe_frame w.frame]

/-- A copy followed by an edit never overwrites the source, even if it
    was unique before the copy. Fresh space exists in the model. -/
theorem copy_then_edit {x y : α} {op : α → Option α}
    (v : Valid h rs) (m : p ∈ rs) (old : h.cell p = some x) (step : op x = some y) :
    ∃ q out, h.refs q = 0 ∧ edit (retain h p) p q op = some out ∧
      out.1 = q ∧ out.1 ≠ p ∧ Valid out.2 (out.1 :: rs) ∧
      out.2.refs p = h.refs p ∧ out.2.cell p = some x ∧
      observe out.2 (out.1 :: rs) = some y :: observe h rs := by
  have live := v.live m
  obtain ⟨q, free⟩ := v.fresh
  have ne : q ≠ p := by intro e; subst q; omega
  have dup := retain_valid v m
  have nz : (retain h p).refs p = h.refs p + 1 := by simp [retain, put]
  have shared : 1 < (retain h p).refs p := by omega
  have unused : (retain h p).refs q = 0 := by simp [retain, put, ne, free]
  obtain ⟨w, eq, cnt, same⟩ := commit_shared dup shared unused y
  refine ⟨q, commit (retain h p) p q y, free, ?_, eq, ?_, w.valid, ?_, ?_, w.observe_eq⟩
  · simp [edit, retain, old, step]
  · rw [eq]
    exact ne
  · rw [cnt, nz, Nat.add_sub_cancel]
  · exact same.trans old

namespace Dynamic

/-- Logical length is exactly the number of initialized elements. -/
def read : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => read xs i

def write (i : Nat) (x : α) (xs : List α) : Option (List α) :=
  if i < xs.length then some (xs.set i x) else none

def push (c : Nat) (x : α) (xs : List α) : Option (List α) :=
  if xs.length < c then some (xs ++ [x]) else none

theorem read_none_iff (xs : List α) (i : Nat) : read xs i = none ↔ xs.length ≤ i := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons x xs ih =>
    cases i with
    | zero => simp [read]
    | succ j => simp [read, ih]

theorem read_write {xs : List α} {i : Nat} (ok : i < xs.length) (x : α) :
    read (xs.set i x) i = some x := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ ok)
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ ok)

theorem read_other (xs : List α) {i j : Nat} (ne : j ≠ i) (x : α) :
    read (xs.set i x) j = read xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons y ys ih =>
    cases i <;> cases j
    · exact False.elim (ne rfl)
    · rfl
    · rfl
    · exact ih (fun e => ne (congrArg Nat.succ e))

theorem read_push (xs : List α) (x : α) : read (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem read_prefix {xs : List α} {j : Nat} (ok : j < xs.length) (x : α) :
    read (xs ++ [x]) j = read xs j := by
  induction xs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ ok)
  | cons y ys ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ ok)

variable {heap : Heap (List α)} {xs : List α} {i c : Nat}

theorem write_correct (v : Valid heap (p :: rs)) (free : heap.refs q = 0)
    (old : heap.cell p = some xs) (ok : i < xs.length) (x : α) :
    ∃ out ys, edit heap p q (write i x) = some out ∧ Written heap rs ys out ∧
      ys.length = xs.length ∧ read ys i = some x ∧
      ∀ j, j ≠ i → read ys j = read xs j := by
  have step : write i x xs = some (xs.set i x) := by simp [write, ok]
  obtain ⟨out, e, w⟩ := edit_correct v free old step
  exact ⟨out, _, e, w, by simp, read_write ok x, fun _ ne => read_other xs ne x⟩

theorem push_correct (v : Valid heap (p :: rs)) (free : heap.refs q = 0)
    (old : heap.cell p = some xs) (room : xs.length < c) (x : α) :
    ∃ out ys, edit heap p q (push c x) = some out ∧ Written heap rs ys out ∧
      ys.length = xs.length + 1 ∧ ys.length ≤ c ∧ read ys xs.length = some x ∧
      ∀ j, j < xs.length → read ys j = read xs j := by
  have step : push c x xs = some (xs ++ [x]) := by simp [push, room]
  obtain ⟨out, e, w⟩ := edit_correct v free old step
  have fits : (xs ++ [x]).length ≤ c := by
    rw [List.length_append]
    exact room
  exact ⟨out, _, e, w, by simp, fits, read_push xs x, fun _ ok => read_prefix ok x⟩

theorem write_outside (old : heap.cell p = some xs) (bad : xs.length ≤ i) (x : α) :
    edit heap p q (write i x) = none :=
  edit_rejected old (by simp [write, Nat.not_lt.mpr bad])

theorem push_full (old : heap.cell p = some xs) (bad : c ≤ xs.length) (x : α) :
    edit heap p q (push c x) = none :=
  edit_rejected old (by simp [push, Nat.not_lt.mpr bad])

/-- If the computed bounds cover the post-append length, the capacity
    check cannot reject that append. -/
theorem push_fits {ann : Option Nat} {bounds : List Nat}
    (accepted : capacity ann bounds = some c) {n : Nat} (covered : n ∈ bounds)
    (safe : xs.length + 1 ≤ n) (x : α) : push c x xs = some (xs ++ [x]) := by
  have room : xs.length < c := Nat.le_trans safe (capacity_sound accepted n covered)
  simp [push, room]

end Dynamic

namespace Object

/-- Field resolution has already mapped each field to a slot. -/
abbrev Slots (n : Nat) (α : Type) := Fin n → α

variable {n : Nat} {heap : Heap (Slots n α)} {obj : Slots n α}

def write (i : Fin n) (x : α) (o : Slots n α) : Option (Slots n α) :=
  some (put o i x)

theorem write_correct (v : Valid heap (p :: rs)) (free : heap.refs q = 0)
    (old : heap.cell p = some obj) (i : Fin n) (x : α) :
    ∃ out obj', edit heap p q (write i x) = some out ∧ Written heap rs obj' out ∧
      obj' i = x ∧ ∀ j, j ≠ i → obj' j = obj j := by
  have step : write i x obj = some (put obj i x) := rfl
  obtain ⟨out, e, w⟩ := edit_correct v free old step
  exact ⟨out, _, e, w, by simp [put], fun _ ne => by simp [put, ne]⟩

end Object

namespace Growth

/-- A one-vector language. Loop counts are upper bounds and either arm
    of a conditional may run. -/
inductive Cmd where
  | push
  | clear
  | pop
  | seq (first second : Cmd)
  | branch (yes no : Cmd)
  | loop (limit : Nat) (body : Cmd)

/-- Maximum number of pushes. Ignoring decreases gives a conservative
    bound on the additional space needed at any point. -/
def budget : Cmd → Nat
  | .push => 1
  | .clear | .pop => 0
  | .seq a b => budget a + budget b
  | .branch a b => max (budget a) (budget b)
  | .loop k body => k * budget body

/-- Run command initial final high records the largest length visited,
    including the initial length. Push has no capacity precondition. -/
inductive Run : Cmd → Nat → Nat → Nat → Prop where
  | push (n) : Run .push n (n + 1) (n + 1)
  | clear (n) : Run .clear n 0 n
  | pop (n) : Run .pop n (n - 1) n
  | seq {a b n m f u v} : Run a n m u → Run b m f v →
      Run (.seq a b) n f (max u v)
  | yes {a b n f u} : Run a n f u → Run (.branch a b) n f u
  | no {a b n f u} : Run b n f u → Run (.branch a b) n f u
  | stop (k body n) : Run (.loop k body) n n n
  | more {k body n m f u v} : Run body n m u → Run (.loop k body) m f v →
      Run (.loop (k + 1) body) n f (max u v)

theorem run_bound {cmd : Cmd} {n f high : Nat} (run : Run cmd n f high) :
    f ≤ high ∧ high ≤ n + budget cmd := by
  induction run with
  | push | clear => simp [budget]
  | pop => exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩
  | seq _ _ ih₁ ih₂ =>
    rw [budget]
    omega
  | yes _ ih | no _ ih =>
    rw [budget]
    omega
  | stop => exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  | more _ _ ih₁ ih₂ =>
    rw [budget, Nat.succ_mul]
    rw [budget] at ih₂
    exact ⟨Nat.le_trans ih₂.1 (Nat.le_max_right _ _), Nat.max_le.mpr
      ⟨Nat.le_trans ih₁.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _), by omega⟩⟩

def infer (initial : Option Nat) (cmd : Cmd) : Nat :=
  initial.getD 0 + budget cmd

theorem infer_sound {initial : Option Nat} {cmd : Cmd} {f high : Nat}
    (run : Run cmd (initial.getD 0) f high) : high ≤ infer initial cmd :=
  (run_bound run).2

/-- Two iterations of three pushes each, then clear. The final length is
    zero but the vector needs six elements of storage along this path. -/
def nested : Cmd := .seq (.loop 2 (.loop 3 .push)) .clear

theorem nested_example : Run nested 0 0 6 ∧ infer none nested = 6 := by
  have three (n : Nat) : Run (.loop 3 .push) n (n + 3) (n + 3) := by
    have path := Run.more (Run.push n) (Run.more (Run.push (n+1))
      (Run.more (Run.push (n+2)) (Run.stop 0 .push (n+3))))
    simpa [Nat.max_eq_right (show n + 2 ≤ n + 3 by omega),
      Nat.max_eq_right (show n + 1 ≤ n + 3 by omega)] using path
  exact ⟨Run.seq (Run.more (three 0) (Run.more (three 3)
    (Run.stop 0 (.loop 3 .push) 6))) (Run.clear 6), rfl⟩

end Growth
end Raptor
