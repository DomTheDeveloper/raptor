import Pairs
/- Inputs without a limit: any number of arguments, and a stream that never ends.

   `one_rank` is the halting rule of `raptor halt` for any number of inputs. The floor is
   needed only where the quantity falls. `sum_exact` is a complete answer for every
   number of inputs at once.

   For a loop that reads one answer per trip there are four rules, one for each claim:
     every_stream   every stream halts        some_forever   some stream runs forever
     some_stream    some stream halts         no_stream      no stream halts
   `lines_every` and `lines_some` give the complete answer for one program that reads.
   No outside library is used. -/

namespace Raptor

/-! ## Any number of inputs -/

/-- **Halts.** One quantity that falls. It must be at or above the floor where it falls,
    and may be anything where the run simply returns. -/
theorem one_rank {c b} {I : Type} (S : I → Store) (rank : I → Int) (lo : Int)
    (h : ∀ i, Halts free (.while c b) (S i) ∨ ∃ j, lo ≤ rank i ∧ rank j < rank i ∧ Leads c b (S i) (S j)) :
    ∀ i, Halts free (.while c b) (S i) := by
  refine ranked_halts Nat.lt_wfRel.wf S (fun i => (rank i - lo + 1).toNat) fun i => (h i).imp id ?_
  rintro ⟨j, f, l, g⟩
  exact ⟨j, show (rank j - lo + 1).toNat < (rank i - lo + 1).toNat by omega, g⟩

/-- The sum of the first `n` variables. -/
def total : Nat → Expr
  | 0 => .num 0
  | n + 1 => .bin .add (total n) (.var n)

/-- `s = x0 + ... + x(n-1)`, then `while s != 0: s = s - 1`. -/
def sumLoop (n : Nat) : Stmt :=
  .seq (.set n (total n)) (.while (.not (.eq (.var n) (.num 0))) (.set n (.bin .sub (.var n) (.num 1))))

def sumOf (s : Store) : Nat → Int
  | 0 => 0
  | n + 1 => sumOf s n + s n

theorem total_eval (s : Store) (n : Nat) : (total n).eval s = some (sumOf s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, Expr.eval, ih, Op.eval, sumOf]; rfl

theorem countdown (n : Nat) (s : Store) :
    Halts free (.while (.not (.eq (.var n) (.num 0))) (.set n (.bin .sub (.var n) (.num 1)))) s ↔ 0 ≤ s n := by
  have test (s : Store) : (Test.not (.eq (.var n) (.num 0))).eval s = some (!decide (s n = 0)) := rfl
  have step (s : Store) (h : s n ≠ 0) : Leads (.not (.eq (.var n) (.num 0))) (.set n (.bin .sub (.var n) (.num 1)))
      s (s.put n (s n - 1)) := .one (by rw [test, decide_eq_false h]; rfl) (set_next rfl)
  have at_n (s : Store) (v : Int) : s.put n v n = v := by simp [Store.put]
  constructor
  · intro h
    by_cases g : 0 ≤ s n
    · exact g
    · refine absurd h (closed_never (I := {s : Store // s n < 0}) (·.1) ?_ ⟨s, by omega⟩)
      rintro ⟨s, h⟩
      exact ⟨⟨s.put n (s n - 1), by rw [at_n]; omega⟩, step s (by omega)⟩
  · intro h
    refine one_rank (I := {s : Store // 0 ≤ s n}) (·.1) (fun s => s.1 n) 0 ?_ ⟨s, h⟩
    rintro ⟨s, h⟩
    by_cases e : s n = 0
    · exact .inl ⟨_, .whileExit (by rw [test, decide_eq_true e]; rfl)⟩
    · refine .inr ⟨⟨s.put n (s n - 1), by rw [at_n]; omega⟩, h, ?_, step s e⟩
      show s.put n (s n - 1) n < s n
      rw [at_n]; omega

/-- **Every number of inputs at once.** Whatever `n` is, the loop halts exactly when the
    sum of the `n` inputs is not negative. -/
theorem sum_exact (n : Nat) (s : Store) : Halts free (sumLoop n) s ↔ 0 ≤ sumOf s n := by
  have first : Run free (.set n (total n)) s (.next (s.put n (sumOf s n))) := set_next (total_eval s n)
  have value : s.put n (sumOf s n) n = sumOf s n := by simp [Store.put]
  rw [← value, ← countdown n]
  constructor
  · rintro ⟨o, r⟩
    cases r with
    | seq r₁ r₂ => cases first.unique r₁; exact ⟨o, r₂⟩
    | seqStop r₁ => cases first.unique r₁
  · rintro ⟨o, r⟩
    exact ⟨o, .seq first r⟩

/-! ## A stream that never ends

   Each trip of the loop first reads. The answer is a byte, 0 to 255, or 256 for the end of
   the file, or 257 for an error. There is no last answer. -/

abbrev Stream := Nat → Int
def Answered (v : Int) : Prop := 0 ≤ v ∧ v ≤ 257
def Stream.Valid (w : Stream) : Prop := ∀ n, Answered (w n)
def Stream.rest (w : Stream) : Stream := fun n => w (n + 1)
def Stream.after (v : Int) (w : Stream) : Stream
  | 0 => v
  | n + 1 => w n

/-- `while c: r = read(); b` returns, or leaves the loop, when it reads `w`. -/
inductive Ends (c : Test) (r : Var) (b : Stmt) : Stream → Store → Prop
  | leave {w s} : c.eval s ≠ some true → Ends c r b w s
  | stop {w s v} : c.eval s = some true → Run free b (s.put r (w 0)) (.stop v) → Ends c r b w s
  | more {w s t} : c.eval s = some true → Run free b (s.put r (w 0)) (.next t) → Ends c r b w.rest t → Ends c r b w s

variable {c : Test} {r : Var} {b : Stmt}

/-- Whatever is read, the run ends or reaches `T` after some trips. -/
inductive Surely (c : Test) (r : Var) (b : Stmt) (T : Store → Prop) : Store → Prop
  | here {s} : T s → Surely c r b T s
  | leave {s} : c.eval s ≠ some true → Surely c r b T s
  | trip {s} : c.eval s = some true → (∀ v, Answered v → ∃ o, Run free b (s.put r v) o) →
      (∀ v t, Answered v → Run free b (s.put r v) (.next t) → Surely c r b T t) → Surely c r b T s

/-- For some answers, the run ends or reaches `T` after some trips. -/
inductive Perhaps (c : Test) (r : Var) (b : Stmt) (T : Store → Prop) : Store → Prop
  | here {s} : T s → Perhaps c r b T s
  | leave {s} : c.eval s ≠ some true → Perhaps c r b T s
  | stop {s v x} : c.eval s = some true → Answered v → Run free b (s.put r v) (.stop x) → Perhaps c r b T s
  | trip {s v t} : c.eval s = some true → Answered v → Run free b (s.put r v) (.next t) → Perhaps c r b T t → Perhaps c r b T s

/-- One trip, with every answer. -/
def Trip (c : Test) (r : Var) (b : Stmt) (T : Store → Prop) (s : Store) : Prop :=
  c.eval s = some true ∧ (∀ v, Answered v → ∃ o, Run free b (s.put r v) o) ∧
    ∀ v t, Answered v → Run free b (s.put r v) (.next t) → Surely c r b T t

/-- **Every stream halts**, if a rank that cannot fall forever falls again and again,
    whatever is read. -/
theorem every_stream {α : Type} {lower : α → α → Prop} (wf : WellFounded lower) (P : Store → Prop) (rank : Store → α)
    (h : ∀ s, P s → c.eval s ≠ some true ∨ Trip c r b (fun t => P t ∧ lower (rank t) (rank s)) s) :
    ∀ s, P s → ∀ w : Stream, w.Valid → Ends c r b w s := by
  have : ∀ a s, rank s = a → P s → ∀ w : Stream, w.Valid → Ends c r b w s := by
    intro a
    induction a using wf.induction with
    | _ a ih =>
      intro s e p w ok
      have walk : ∀ t, Surely c r b (fun t => P t ∧ lower (rank t) (rank s)) t →
          ∀ w : Stream, w.Valid → Ends c r b w t := by
        intro t g
        induction g with
        | here g => exact ih _ (e ▸ g.2) _ rfl g.1
        | leave g => exact fun _ _ => .leave g
        | trip g all _ ih =>
          intro w ok
          obtain ⟨o, run⟩ := all _ (ok 0)
          cases o with
          | stop v => exact .stop g run
          | next t => exact .more g run (ih _ _ (ok 0) run _ fun n => ok (n + 1))
      rcases h s p with g | ⟨g, all, on⟩
      · exact .leave g
      · exact walk s (.trip g all on) w ok
  exact fun s p => this _ s rfl p

/-- **Some stream halts**, if some answers make the rank fall, again and again. -/
theorem some_stream {α : Type} {lower : α → α → Prop} (wf : WellFounded lower) (P : Store → Prop) (rank : Store → α)
    (h : ∀ s, P s → c.eval s ≠ some true ∨ ∃ v, c.eval s = some true ∧ Answered v ∧
      ((∃ x, Run free b (s.put r v) (.stop x)) ∨ ∃ t, Run free b (s.put r v) (.next t) ∧
        Perhaps c r b (fun t => P t ∧ lower (rank t) (rank s)) t)) :
    ∀ s, P s → ∃ w : Stream, w.Valid ∧ Ends c r b w s := by
  have zero : Stream.Valid fun _ => 0 := fun _ => (by decide : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 257)
  have join {v : Int} {w : Stream} (a : Answered v) (ok : w.Valid) : (Stream.after v w).Valid := by
    intro n; cases n with
    | zero => exact a
    | succ n => exact ok n
  have : ∀ a s, rank s = a → P s → ∃ w : Stream, w.Valid ∧ Ends c r b w s := by
    intro a
    induction a using wf.induction with
    | _ a ih =>
      intro s e p
      have walk : ∀ t, Perhaps c r b (fun t => P t ∧ lower (rank t) (rank s)) t → ∃ w : Stream, w.Valid ∧ Ends c r b w t := by
        intro t g
        induction g with
        | here g => exact ih _ (e ▸ g.2) _ rfl g.1
        | leave g => exact ⟨_, zero, .leave g⟩
        | stop g a run => exact ⟨Stream.after _ _, join a zero, .stop g run⟩
        | trip g a run _ ih =>
          obtain ⟨w, ok, l⟩ := ih
          exact ⟨Stream.after _ w, join a ok, .more g run l⟩
      rcases h s p with g | ⟨v, g, a, ⟨_, run⟩ | ⟨t, run, l⟩⟩
      · exact ⟨_, zero, .leave g⟩
      · exact ⟨Stream.after v _, join a zero, .stop g run⟩
      · obtain ⟨w, ok, l⟩ := walk t l
        exact ⟨Stream.after v w, join a ok, .more g run l⟩
  exact fun s p => this _ s rfl p

/-- **Some stream runs forever**, if in each state of a set some answer leads back into it. -/
theorem some_forever (P : Store → Prop)
    (h : ∀ s, P s → c.eval s = some true ∧ ∃ v t, Answered v ∧ Run free b (s.put r v) (.next t) ∧ P t) :
    ∀ s, P s → ∃ w : Stream, w.Valid ∧ ¬ Ends c r b w s := by
  intro s p
  have pick : ∀ x : {s // P s}, ∃ y : Int × {s // P s}, Answered y.1 ∧ Run free b (x.1.put r y.1) (.next y.2.1) := by
    rintro ⟨s, p⟩
    obtain ⟨_, v, t, a, run, q⟩ := h s p
    exact ⟨(v, ⟨t, q⟩), a, run⟩
  let next x := Classical.choose (pick x)
  have good x := Classical.choose_spec (pick x)
  -- The states of the run, and the answers that lead along it.
  let state (x : {s // P s}) : Nat → {s // P s} := fun n => Nat.rec x (fun _ y => (next y).2) n
  let stream (x : {s // P s}) : Stream := fun n => (next (state x n)).1
  have shift x n : state (next x).2 n = state x (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => show (next (state (next x).2 n)).2 = _; rw [ih]
  have rest x : (stream x).rest = stream (next x).2 := by
    funext n; show (next (state x (n + 1))).1 = (next (state (next x).2 n)).1; rw [shift]
  refine ⟨stream ⟨s, p⟩, fun n => (good _).1, fun e => ?_⟩
  have : ∀ w s, Ends c r b w s → ∀ x : {s // P s}, w = stream x → s = x.1 → False := by
    intro w s e
    induction e with
    | leave g => rintro x rfl rfl; exact g (h _ x.2).1
    | stop _ run => rintro x rfl rfl; cases run.unique (good x).2
    | more _ run _ ih =>
      rintro x rfl rfl
      have := run.unique (good x).2
      injection this with this
      exact ih _ (rest x) this
  exact this _ _ e ⟨s, p⟩ rfl rfl

/-- **No stream halts**, if every answer leads back into the set. -/
theorem no_stream (P : Store → Prop)
    (h : ∀ s, P s → c.eval s = some true ∧ ∀ v o, Answered v → Run free b (s.put r v) o → ∃ t, o = .next t ∧ P t) :
    ∀ s, P s → ∀ w : Stream, w.Valid → ¬ Ends c r b w s := by
  intro s p w ok e
  induction e with
  | leave g => exact g (h _ p).1
  | stop _ run => obtain ⟨_, e, _⟩ := (h _ p).2 _ _ (ok 0) run; cases e
  | more _ run _ ih =>
    obtain ⟨t, e, q⟩ := (h _ p).2 _ _ (ok 0) run
    injection e with e
    exact ih (e ▸ q) fun n => ok (n + 1)

/-- For each input, exactly one of the three printed answers is true. -/
theorem stream_kinds (s : Store) :
    (∀ w : Stream, w.Valid → Ends c r b w s) ∨ (∀ w : Stream, w.Valid → ¬ Ends c r b w s) ∨
    (∃ w : Stream, w.Valid ∧ Ends c r b w s) ∧ ∃ w : Stream, w.Valid ∧ ¬ Ends c r b w s := by
  by_cases h : ∀ w : Stream, w.Valid → Ends c r b w s
  · exact .inl h
  · by_cases g : ∀ w : Stream, w.Valid → ¬ Ends c r b w s
    · exact .inr (.inl g)
    · refine .inr (.inr ⟨?_, ?_⟩)
      · exact Classical.byContradiction fun n => g fun w ok e => n ⟨w, ok, e⟩
      · exact Classical.byContradiction fun n => h fun w ok => Classical.byContradiction fun e => n ⟨w, ok, e⟩

/-! ## Reading lines

      while left > 0:
          read a byte:  if it is 10, left = left - 1
          end of file or error:  return                                              -/

def more : Test := .lt (.num 0) (.var 0)
def readLine : Stmt :=
  .ite (.lt (.num 255) (.var 1)) (.ret (.var 0))
    (.ite (.eq (.var 1) (.num 10)) (.set 0 (.bin .sub (.var 0) (.num 1))) .skip)

theorem more_eval (s : Store) : more.eval s = some (decide (0 < s 0)) := rfl

/-- The end of the file always ends the run. -/
theorem lines_some (s : Store) : ∃ w : Stream, w.Valid ∧ Ends more 1 readLine w s := by
  refine ⟨fun _ => 256, fun _ => (by decide : (0 : Int) ≤ 256 ∧ (256 : Int) ≤ 257), ?_⟩
  by_cases h : 0 < s 0
  · exact .stop (v := some (s 0)) (by rw [more_eval, decide_eq_true h]) (.iteTrue rfl .ret)
  · exact .leave (by rw [more_eval, decide_eq_false h]; decide)

/-- **Every stream ends the run exactly when no line is wanted.** Otherwise a stream of
    zeros never does. -/
theorem lines_every (s : Store) : (∀ w : Stream, w.Valid → Ends more 1 readLine w s) ↔ s 0 ≤ 0 := by
  constructor
  · intro h
    by_cases g : s 0 ≤ 0
    · exact g
    · obtain ⟨w, ok, no⟩ := some_forever (c := more) (r := 1) (b := readLine) (fun s => 0 < s 0) (by
        intro s p
        refine ⟨by rw [more_eval, decide_eq_true p], 0, s.put 1 0, by constructor <;> decide, ?_, p⟩
        exact .iteFalse rfl (.iteFalse rfl .skip)) s (show 0 < s 0 by omega)
      exact absurd (h w ok) no
  · intro h w _
    exact .leave (by rw [more_eval, decide_eq_false (show ¬ 0 < s 0 by omega)]; decide)

end Raptor

#print axioms Raptor.one_rank
#print axioms Raptor.sum_exact
#print axioms Raptor.every_stream
#print axioms Raptor.some_stream
#print axioms Raptor.some_forever
#print axioms Raptor.no_stream
#print axioms Raptor.stream_kinds
#print axioms Raptor.lines_some
#print axioms Raptor.lines_every
