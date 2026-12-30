import Limits
import Mathlib.Computability.Halting
/- Raptor with unlimited integers can compute everything that any computer can.
   So the limits in Limits.lean hold for every algorithm, in any language.

   Mathlib defines the partial recursive functions, which are the functions that
   Turing machines compute. `turing_complete` turns each of them into a core
   Raptor program that halts exactly where the function has a value. -/

namespace Raptor

/-! ## A way to describe what a program piece computes -/

/-- From `s`, the piece `p` halts exactly when `m` has a value `v`, and then `Q v` holds. -/
def Spec {α : Type} (p : Stmt) (s : Store) (m : Part α) (Q : α → Store → Prop) : Prop :=
  (∀ v ∈ m, ∃ t, Run free p s (.next t) ∧ Q v t) ∧ (∀ o, Run free p s o → m.Dom)

theorem Spec.weaken {α p s} {m : Part α} {Q Q' : α → Store → Prop} (h : Spec p s m Q)
    (w : ∀ v ∈ m, ∀ t, Q v t → Q' v t) : Spec p s m Q' :=
  ⟨fun v hv => let ⟨t, r, q⟩ := h.1 v hv; ⟨t, r, w v hv t q⟩, h.2⟩

theorem Spec.seq {α β p q s} {m : Part α} {k : α → Part β} {Q : α → Store → Prop} {Q' : β → Store → Prop}
    (h : Spec p s m Q) (g : ∀ v ∈ m, ∀ t, Q v t → Spec q t (k v) Q') : Spec (.seq p q) s (m.bind k) Q' := by
  constructor
  · intro w hw
    obtain ⟨v, hv, hw⟩ := Part.mem_bind_iff.1 hw
    obtain ⟨t, r, a⟩ := h.1 v hv
    obtain ⟨u, r', b⟩ := (g v hv t a).1 w hw
    exact ⟨u, .seq r r', b⟩
  · intro o r
    have fin : ∀ o', Run free p s o' → ∃ v ∈ m, ∃ t, Run free p s (.next t) ∧ Q v t := fun o' r =>
      ⟨_, Part.get_mem (h.2 o' r), h.1 _ (Part.get_mem (h.2 o' r))⟩
    cases r with
    | seq a b =>
      obtain ⟨v, hv, t, r, q⟩ := fin _ a
      cases a.unique r
      have e := Part.mem_unique hv (Part.get_mem (h.2 _ a))
      exact Part.bind_dom.2 ⟨h.2 _ a, e ▸ (g v hv _ q).2 _ b⟩
    | seqStop a =>
      obtain ⟨v, hv, t, r, q⟩ := fin _ a
      cases a.unique r

/-- A piece that always goes on to a known store. -/
theorem Spec.sure {α p s t} {v : α} {Q : α → Store → Prop} (r : Run free p s (.next t)) (q : Q v t) :
    Spec p s (Part.some v) Q :=
  ⟨fun w hw => by rw [Part.mem_some_iff.1 hw]; exact ⟨t, r, q⟩, fun _ _ => trivial⟩

/-- Put a piece that always goes on before another one. -/
theorem Spec.first {α p q s t} {m : Part α} {Q : α → Store → Prop} (r : Run free p s (.next t))
    (g : Spec q t m Q) : Spec (.seq p q) s m Q := by
  have := (Spec.sure (v := ()) (Q := fun _ u => u = t) r rfl).seq (q := q) (k := fun _ => m) (Q' := Q)
    (fun _ _ u e => e ▸ g)
  simpa using this

/-- `p` replaces the number in variable `b` by its value under `f`. It keeps all variables below `b`. -/
def Computes (p : Stmt) (b : Var) (f : ℕ →. ℕ) : Prop :=
  ∀ (s : Store) (n : ℕ), s b = n → Spec p s (f n) fun v t => t b = v ∧ ∀ x < b, t x = s x

/-! ## Small pieces -/

def v (x : Var) : Expr := .var x
def plus (a b : Expr) : Expr := .bin .add a b
def minus (a b : Expr) : Expr := .bin .sub a b
def times (a b : Expr) : Expr := .bin .mul a b

@[simp] theorem put_same (s : Store) (x w) : s.put x w x = w := by simp [Store.put]
theorem put_ne (s : Store) {x y : Var} (w) (h : y ≠ x) : s.put x w y = s y := by simp [Store.put, h]

/-- Set `y` to the number of the pair in `e₁`, `e₂`. -/
def setPair (y : Var) (a b : Expr) : Stmt :=
  .ite (.lt a b) (.set y (plus (times b b) a)) (.set y (plus (plus (times a a) a) b))

theorem run_setPair {s : Store} {y a b} {m n : ℕ} (ha : a.eval s = some (m : ℤ)) (hb : b.eval s = some (n : ℤ)) :
    Run free (setPair y a b) s (.next (s.put y (Nat.pair m n))) := by
  unfold setPair Nat.pair
  by_cases h : m < n
  · rw [if_pos h]
    refine .iteTrue (by simp [Test.eval, ha, hb, h]) (set_free _ _ _ _ ?_)
    simp [plus, times, Expr.eval, Op.eval, ha, hb]
  · rw [if_neg h]
    refine .iteFalse (by simp [Test.eval, ha, hb]; omega) (set_free _ _ _ _ ?_)
    simp [plus, times, Expr.eval, Op.eval, ha, hb]

/-- Raise `r` until its next square passes `b`. -/
def rootLoop (b r : Var) : Stmt :=
  .while (.le (times (plus (v r) (.num 1)) (plus (v r) (.num 1))) (v b)) (.set r (plus (v r) (.num 1)))

theorem run_rootLoop {b r : Var} (ne : b ≠ r) (n : ℕ) : ∀ k i : ℕ, i + k = Nat.sqrt n → ∀ s : Store,
    s b = n → s r = i → Run free (rootLoop b r) s (.next (s.put r (Nat.sqrt n))) := by
  intro k
  induction k with
  | zero =>
    intro i e s hb hr
    have : s.put r (Nat.sqrt n) = s := by
      funext x; by_cases h : x = r
      · subst h; rw [put_same, hr]; norm_cast; omega
      · exact put_ne _ _ h
    rw [this]
    refine .whileExit ?_
    have lt := Nat.lt_succ_sqrt n
    rw [← e, Nat.succ_eq_add_one, Nat.add_zero] at lt
    simp only [Test.eval, times, plus, v, Expr.eval, Op.eval, hb, hr, bind, Option.bind, pure]
    simp only [Option.some.injEq, decide_eq_false_iff_not, not_le]
    exact_mod_cast lt
  | succ k ih =>
    intro i e s hb hr
    have le : (i + 1) * (i + 1) ≤ n :=
      le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.sqrt_le n)
    refine .whileMore (t := s.put r (i + 1)) ?_ (set_free _ _ _ _ ?_) ?_
    · simp only [Test.eval, times, plus, v, Expr.eval, Op.eval, hb, hr, bind, Option.bind, pure]
      simp only [Option.some.injEq, decide_eq_true_eq]
      exact_mod_cast le
    · simp [plus, v, Expr.eval, Op.eval, hr]
    · have := ih (i + 1) (by omega) (s.put r (i + 1)) (by rw [put_ne _ _ ne, hb]) (by simp)
      have e : (s.put r (i + 1)).put r (Nat.sqrt n) = s.put r (Nat.sqrt n) := by
        funext x; by_cases h : x = r <;> simp [Store.put, h]
      rwa [e] at this

/-- Split the pair in `b`: the left part goes to `l`, the right part to `m`. `r` is scratch. -/
def split (b l m r : Var) : Stmt :=
  .seq (.set r (.num 0)) (.seq (rootLoop b r)
    (.ite (.lt (minus (v b) (times (v r) (v r))) (v r))
      (.seq (.set l (minus (v b) (times (v r) (v r)))) (.set m (v r)))
      (.seq (.set l (v r)) (.set m (minus (minus (v b) (times (v r) (v r))) (v r))))))

/-- `split` writes the two parts and keeps every variable other than `l`, `m` and `r`. -/
theorem run_split {b l m r : Var} (h₁ : b ≠ r) (h₂ : b ≠ l) (h₃ : r ≠ l) (h₄ : l ≠ m) {s : Store} {n : ℕ} (hb : s b = n) :
    ∃ t, Run free (split b l m r) s (.next t) ∧ t l = (n.unpair.1 : ℕ) ∧ t m = (n.unpair.2 : ℕ) ∧
      ∀ x, x ≠ l → x ≠ m → x ≠ r → t x = s x := by
  have a := set_free s r (.num 0) 0 rfl
  have b' := run_rootLoop h₁ n (Nat.sqrt n) 0 (by omega) (s.put r 0) (by rw [put_ne _ _ h₁, hb]) (by simp)
  generalize hu : (s.put r 0).put r (Nat.sqrt n) = u at b'
  have ub : u b = n := by rw [← hu, put_ne _ _ h₁, put_ne _ _ h₁, hb]
  have ur : u r = (Nat.sqrt n : ℕ) := by rw [← hu]; simp
  have ux : ∀ x, x ≠ r → u x = s x := fun x h => by rw [← hu, put_ne _ _ h, put_ne _ _ h]
  have sq := Nat.sqrt_le n
  have sub : ((n - Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ) = n - Nat.sqrt n * Nat.sqrt n := by
    rw [Int.natCast_sub sq, Int.natCast_mul]
  by_cases c : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
  · refine ⟨(u.put l ((n - Nat.sqrt n * Nat.sqrt n : ℕ) : ℤ)).put m (Nat.sqrt n : ℕ), .seq a (.seq b' (.iteTrue ?_ (.seq
      (set_free _ _ _ _ ?_) (set_free _ _ _ _ ?_)))), ?_, ?_, ?_⟩
    · simp only [Test.eval, minus, times, v, Expr.eval, Op.eval, ub, ur, bind, Option.bind, pure]
      simp only [Option.some.injEq, decide_eq_true_eq]; rw [← sub]; exact_mod_cast c
    · simp only [minus, times, v, Expr.eval, Op.eval, ub, ur, bind, Option.bind]; rw [sub]
    · simp only [v, Expr.eval]; rw [put_ne _ _ h₃, ur]
    · rw [put_ne _ _ h₄, put_same]; simp [Nat.unpair, c]
    · rw [put_same]; simp [Nat.unpair, c]
    · intro x p q w; rw [put_ne _ _ q, put_ne _ _ p, ux x w]
  · refine ⟨(u.put l (Nat.sqrt n : ℕ)).put m ((n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n : ℕ) : ℤ), .seq a (.seq b' (.iteFalse ?_ (.seq
      (set_free _ _ _ _ ?_) (set_free _ _ _ _ ?_)))), ?_, ?_, ?_⟩
    · simp only [Test.eval, minus, times, v, Expr.eval, Op.eval, ub, ur, bind, Option.bind, pure]
      simp only [Option.some.injEq, decide_eq_false_iff_not]; rw [← sub]; exact_mod_cast c
    · simp only [v, Expr.eval]; rw [ur]
    · simp only [minus, times, v, Expr.eval, Op.eval, put_ne _ _ h₃, put_ne _ _ h₂, ub, ur, bind, Option.bind]
      rw [Int.natCast_sub (by omega), sub]
    · rw [put_ne _ _ h₄, put_same]; simp [Nat.unpair, c]
    · rw [put_same]; simp [Nat.unpair, c]
    · intro x p q w; rw [put_ne _ _ q, put_ne _ _ p, ux x w]

/-! ## Loops -/

theorem Spec.whileStep {α β c b s} {m : Part α} {k : α → Part β} {Q : α → Store → Prop} {Q' : β → Store → Prop}
    (e : c.eval s = some true) (h : Spec b s m Q) (g : ∀ v ∈ m, ∀ t, Q v t → Spec (.while c b) t (k v) Q') :
    Spec (.while c b) s (m.bind k) Q' := by
  have := h.seq g
  constructor
  · intro w hw
    obtain ⟨t, r, q⟩ := this.1 w hw
    cases r with | seq a b => exact ⟨t, .whileMore e a b, q⟩
  · intro o r
    cases r with
    | whileExit g => rw [e] at g; cases g
    | whileError g => rw [e] at g; cases g
    | whileStop _ a => exact this.2 _ (.seqStop a)
    | whileMore _ a b => exact this.2 _ (.seq a b)

theorem Spec.congr {α p s} {m m' : Part α} {Q : α → Store → Prop} (h : Spec p s m Q) (e : m = m') : Spec p s m' Q := e ▸ h

/-! ## Every partial recursive function -/

/-- The value of primitive recursion after `y` rounds. -/
def rounds (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | y + 1 => (rounds f g a y).bind fun i => g (Nat.pair a (Nat.pair y i))

theorem rounds_dom {f g a n} (h : (rounds f g a n).Dom) : ∀ i ≤ n, (rounds f g a i).Dom := by
  induction n with
  | zero => intro i hi; rwa [Nat.le_zero.1 hi]
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with l | rfl
    · exact ih (Part.bind_dom.1 h).1 i (by omega)
    · exact h

theorem absorb {α β : Type} (m : Part α) (m' : Part β) (h : m'.Dom → m.Dom) : (m.bind fun _ => m') = m' := by
  ext w
  constructor
  · intro hw; obtain ⟨_, _, h⟩ := Part.mem_bind_iff.1 hw; exact h
  · intro hw; exact Part.mem_bind_iff.2 ⟨_, Part.get_mem (h (Part.dom_iff_mem.2 ⟨w, hw⟩)), hw⟩

/-- **Raptor computes every partial recursive function.** -/
theorem turing_complete {f : ℕ →. ℕ} (h : Nat.Partrec f) : ∀ b, ∃ p, Computes p b f := by
  induction h with
  | zero =>
    exact fun b => ⟨.set b (.num 0), fun s n _ => .sure (set_free _ _ _ 0 rfl) ⟨by simp, fun x hx => put_ne _ _ (by omega)⟩⟩
  | succ =>
    exact fun b => ⟨.set b (plus (v b) (.num 1)), fun s n hn =>
      .sure (set_free _ _ _ (n + 1) (by simp [plus, v, Expr.eval, Op.eval, hn])) ⟨by simp, fun x hx => put_ne _ _ (by omega)⟩⟩
  | left =>
    intro b
    refine ⟨.seq (split b (b+1) (b+2) (b+3)) (.set b (v (b+1))), fun s n hn => ?_⟩
    obtain ⟨t, r, l, m, k⟩ := run_split (b := b) (l := b+1) (m := b+2) (r := b+3) (by omega) (by omega) (by omega) (by omega) hn
    refine .sure (.seq r (set_free _ _ _ _ rfl)) ⟨by rw [put_same, l], fun x hx => ?_⟩
    rw [put_ne _ _ (by omega), k x (by omega) (by omega) (by omega)]
  | right =>
    intro b
    refine ⟨.seq (split b (b+1) (b+2) (b+3)) (.set b (v (b+2))), fun s n hn => ?_⟩
    obtain ⟨t, r, l, m, k⟩ := run_split (b := b) (l := b+1) (m := b+2) (r := b+3) (by omega) (by omega) (by omega) (by omega) hn
    refine .sure (.seq r (set_free _ _ _ _ rfl)) ⟨by rw [put_same, m], fun x hx => ?_⟩
    rw [put_ne _ _ (by omega), k x (by omega) (by omega) (by omega)]
  | @pair f g _ _ ihf ihg =>
    intro b
    obtain ⟨p, hp⟩ := ihf (b+1)
    obtain ⟨q, hq⟩ := ihg (b+2)
    refine ⟨.seq (.set (b+1) (v b)) (.seq p (.seq (.set (b+2) (v b)) (.seq q (setPair b (v (b+1)) (v (b+2)))))), fun s n hn => ?_⟩
    refine .first (set_free _ _ _ n (by simp [v, Expr.eval, hn])) ?_
    refine Spec.congr (m := (f n).bind fun i => (g n).bind fun j => Part.some (Nat.pair i j)) ?_ ?_
    · refine (hp _ n (by simp)).seq fun i _ t ⟨h₁, k₁⟩ => ?_
      have tb : t b = n := by rw [k₁ b (by omega), put_ne _ _ (by omega), hn]
      refine .first (set_free _ _ _ n (by simp [v, Expr.eval, tb])) ?_
      refine (hq _ n (by simp)).seq fun j _ u ⟨h₂, k₂⟩ => ?_
      have ui : u (b+1) = i := by rw [k₂ _ (by omega), put_ne _ _ (by omega), h₁]
      refine .sure (run_setPair (m := i) (n := j) (by simp [v, Expr.eval, ui]) (by simp [v, Expr.eval, h₂])) ⟨by simp, fun x hx => ?_⟩
      rw [put_ne _ _ (by omega), k₂ x (by omega), put_ne _ _ (by omega), k₁ x (by omega), put_ne _ _ (by omega)]
    · simp [Seq.seq, Part.bind_some_eq_map, Part.bind_map]
  | @comp f g _ _ ihf ihg =>
    intro b
    obtain ⟨p, hp⟩ := ihf b
    obtain ⟨q, hq⟩ := ihg b
    refine ⟨.seq q p, fun s n hn => ?_⟩
    exact (hq s n hn).seq fun i _ t ⟨h₁, k₁⟩ => (hp t i h₁).weaken fun w _ u ⟨h₂, k₂⟩ => ⟨h₂, fun x hx => by rw [k₂ x hx, k₁ x hx]⟩
  | @prec f g _ _ ihf ihg =>
    intro b
    obtain ⟨p, hp⟩ := ihf (b+4)
    obtain ⟨q, hq⟩ := ihg (b+4)
    -- b+1 = a, b+2 = n, b+3 = the round, b+4 = the value so far
    let body : Stmt := .seq (setPair (b+5) (v (b+3)) (v (b+4))) (.seq (setPair (b+4) (v (b+1)) (v (b+5)))
      (.seq q (.set (b+3) (plus (v (b+3)) (.num 1)))))
    let test : Test := .lt (v (b+3)) (v (b+2))
    refine ⟨.seq (split b (b+1) (b+2) (b+3)) (.seq (.set (b+3) (.num 0)) (.seq (.set (b+4) (v (b+1))) (.seq p
      (.seq (.while test body) (.set b (v (b+4))))))), fun s z hz => ?_⟩
    obtain ⟨t, r, l, m, k⟩ := run_split (b := b) (l := b+1) (m := b+2) (r := b+3) (by omega) (by omega) (by omega) (by omega) hz
    have shape : ∀ a n, (Nat.rec (f a) (fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) n : Part ℕ) = rounds f g a n := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ih => simp only [rounds, ← ih]; rfl
    show Spec _ _ (Nat.rec (f z.unpair.1) (fun y IH => do let i ← IH; g (Nat.pair z.unpair.1 (Nat.pair y i))) z.unpair.2 : Part ℕ) _
    rw [shape]
    generalize z.unpair.1 = a at l
    generalize z.unpair.2 = n at m
    have loop : ∀ j i, i + j = n → ∀ w ∈ rounds f g a i, ∀ u : Store,
        u (b+1) = a → u (b+2) = n → u (b+3) = i → u (b+4) = w → (∀ x < b, u x = s x) →
        Spec (.while test body) u (rounds f g a n) fun w t => t (b+4) = w ∧ ∀ x < b, t x = s x := by
      intro j
      induction j with
      | zero =>
        intro i e w hw u h₁ h₂ h₃ h₄ hx
        obtain rfl : i = n := by omega
        rw [Part.eq_some_iff.2 hw]
        exact .sure (.whileExit (by simp [test, Test.eval, v, Expr.eval, h₂, h₃])) ⟨h₄, hx⟩
      | succ j ih =>
        intro i e w hw u h₁ h₂ h₃ h₄ hx
        have once : Spec body u (rounds f g a (i+1)) fun w t => t (b+1) = a ∧ t (b+2) = n ∧ t (b+3) = (i+1 : ℕ) ∧
            t (b+4) = w ∧ ∀ x < b, t x = s x := by
          refine .first (run_setPair (m := i) (n := w) (by simp [v, Expr.eval, h₃]) (by simp [v, Expr.eval, h₄])) ?_
          refine .first (run_setPair (m := a) (n := Nat.pair i w) (by simp [v, Expr.eval, put_ne _ _ (show b+1 ≠ b+5 by omega), h₁])
            (by simp [v, Expr.eval])) ?_
          refine Spec.congr (m := (g (Nat.pair a (Nat.pair i w))).bind fun y => .some y) ?_
            (by simp [rounds, Part.eq_some_iff.2 hw])
          refine (hq _ _ (by simp)).seq fun y _ t ⟨c₁, c₂⟩ => ?_
          have old : ∀ x < b + 4, t x = u x := fun x hx => by
            rw [c₂ x hx, put_ne _ _ (by omega), put_ne _ _ (by omega)]
          refine .sure (set_free _ _ _ (i+1 : ℕ) (by simp [plus, v, Expr.eval, Op.eval, old, h₃])) ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [put_ne _ _ (by omega), old _ (by omega), h₁]
          · rw [put_ne _ _ (by omega), old _ (by omega), h₂]
          · simp
          · rw [put_ne _ _ (by omega), c₁]
          · intro x l; rw [put_ne _ _ (by omega), old _ (by omega), hx x l]
        refine Spec.congr (Spec.whileStep ?_ once fun w' hw' t ⟨h₁, h₂, h₃, h₄, hx⟩ =>
          ih (i+1) (by omega) w' hw' t h₁ h₂ h₃ h₄ hx) (absorb _ _ fun d => rounds_dom d _ (by omega))
        simp only [test, Test.eval, v, Expr.eval, h₂, h₃, bind, Option.bind, pure, Option.some.injEq, decide_eq_true_eq]
        omega
    refine .first r (.first (set_free _ _ _ 0 rfl) (.first (set_free _ _ _ a (by
      simp only [v, Expr.eval]; rw [put_ne _ _ (by omega), l])) ?_))
    refine Spec.congr (m := (f a).bind fun _ => (rounds f g a n).bind fun w => .some w) ?_
      (by rw [Part.bind_some_right]; exact absorb _ _ fun d => rounds_dom d 0 (by omega))
    refine (hp _ a (by simp)).seq fun w hw u ⟨c₁, c₂⟩ => ?_
    have old : ∀ x < b + 4, x ≠ b + 3 → u x = t x := fun x hx hy => by
      rw [c₂ x hx, put_ne _ _ (by omega), put_ne _ _ hy]
    refine (loop n 0 (by omega) w hw u (by rw [old _ (by omega) (by omega), l]) (by rw [old _ (by omega) (by omega), m])
      (by rw [c₂ _ (by omega), put_ne _ _ (by omega)]; simp) c₁
      (fun x hx => by rw [old _ (by omega) (by omega), k x (by omega) (by omega) (by omega)])).seq fun w _ t' ⟨d₁, d₂⟩ => ?_
    exact .sure (set_free _ _ _ _ rfl) ⟨by rw [put_same, d₁], fun x hx => by rw [put_ne _ _ (by omega), d₂ x hx]⟩
  | @rfind f _ ihf =>
    intro b
    obtain ⟨p, hp⟩ := ihf (b+2)
    -- b = a, b+1 = the number to try, b+2 = the last value
    let body : Stmt := .seq (setPair (b+2) (v b) (v (b+1))) (.seq p (.set (b+1) (plus (v (b+1)) (.num 1))))
    let test : Test := .not (.eq (v (b+2)) (.num 0))
    refine ⟨.seq (.set (b+1) (.num 0)) (.seq (.set (b+2) (.num 1)) (.seq (.while test body)
      (.set b (minus (v (b+1)) (.num 1))))), fun s a ha => ?_⟩
    have go : ∀ u : Store, u (b+2) ≠ 0 → test.eval u = some true := fun u h => by
      simp [test, Test.eval, v, Expr.eval, h]
    have once : ∀ (i : ℕ) (u : Store), u b = a → u (b+1) = i → (∀ x < b, u x = s x) →
        Spec body u (f (Nat.pair a i)) fun w t => t b = a ∧ t (b+1) = (i+1 : ℕ) ∧ t (b+2) = w ∧ ∀ x < b, t x = s x := by
      intro i u h₁ h₂ hx
      refine .first (run_setPair (m := a) (n := i) (by simp [v, Expr.eval, h₁]) (by simp [v, Expr.eval, h₂])) ?_
      refine Spec.congr (m := (f (Nat.pair a i)).bind fun y => .some y) ?_ (Part.bind_some_right _)
      refine (hp _ _ (by simp)).seq fun y _ t ⟨c₁, c₂⟩ => ?_
      have old : ∀ x < b + 2, t x = u x := fun x hx => by rw [c₂ x hx, put_ne _ _ (by omega)]
      refine .sure (set_free _ _ _ (i+1 : ℕ) (by simp [plus, v, Expr.eval, Op.eval, old, h₂])) ⟨?_, ?_, ?_, ?_⟩
      · rw [put_ne _ _ (by omega), old _ (by omega), h₁]
      · simp
      · rw [put_ne _ _ (by omega), c₁]
      · intro x l; rw [put_ne _ _ (by omega), old _ (by omega), hx x l]
    -- If the search has an answer, the loop finds it.
    have finds : ∀ N, 0 ∈ f (Nat.pair a N) → (∀ m < N, ∃ w ∈ f (Nat.pair a m), w ≠ 0) → ∀ j i, i + j = N → ∀ u : Store,
        u b = a → u (b+1) = i → u (b+2) ≠ 0 → (∀ x < b, u x = s x) →
        ∃ t, Run free (.while test body) u (.next t) ∧ t (b+1) = (N+1 : ℕ) ∧ ∀ x < b, t x = s x := by
      intro N zero before j
      induction j with
      | zero =>
        intro i e u h₁ h₂ h₃ hx
        obtain rfl : i = N := by omega
        obtain ⟨t, r, _, c₂, c₃, cx⟩ := (once i u h₁ h₂ hx).1 0 zero
        exact ⟨t, .whileMore (go u h₃) r (.whileExit (by simp [test, Test.eval, v, Expr.eval, c₃])), c₂, cx⟩
      | succ j ih =>
        intro i e u h₁ h₂ h₃ hx
        obtain ⟨w, hw, nz⟩ := before i (by omega)
        obtain ⟨t, r, c₁, c₂, c₃, cx⟩ := (once i u h₁ h₂ hx).1 w hw
        obtain ⟨t', r', d⟩ := ih (i+1) (by omega) t c₁ c₂ (by rw [c₃]; exact_mod_cast nz) cx
        exact ⟨t', .whileMore (go u h₃) r r', d⟩
    -- If the loop ends, the search has an answer.
    have ends : ∀ j u o, Trips free test body j u o → ∀ i : ℕ, u b = a → u (b+1) = i → u (b+2) ≠ 0 → (∀ x < b, u x = s x) →
        (∀ m < i, (f (Nat.pair a m)).Dom) → ∃ N, 0 ∈ f (Nat.pair a N) ∧ ∀ m < N, (f (Nat.pair a m)).Dom := by
      intro j u o h
      induction h with
      | exit e => intro i _ _ h₃; rw [go _ h₃] at e; cases e
      | error e => intro i _ _ h₃; rw [go _ h₃] at e; cases e
      | stop _ r =>
        intro i h₁ h₂ _ hx
        have S := once i _ h₁ h₂ hx
        obtain ⟨t, r', _⟩ := S.1 _ (Part.get_mem (S.2 _ r))
        cases r.unique r'
      | more _ r _ ih =>
        intro i h₁ h₂ _ hx dom
        have S := once i _ h₁ h₂ hx
        have d := S.2 _ r
        obtain ⟨t, r', c₁, c₂, c₃, cx⟩ := S.1 _ (Part.get_mem d)
        cases r.unique r'
        by_cases z : (f (Nat.pair a i)).get d = 0
        · exact ⟨i, z ▸ Part.get_mem d, dom⟩
        · refine ih (i+1) c₁ c₂ (by rw [c₃]; exact_mod_cast z) cx fun m hm => ?_
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with l | rfl
          · exact dom m l
          · exact d
    refine .first (set_free _ _ _ 0 rfl) (.first (set_free _ _ _ 1 rfl) ?_)
    generalize hu : (s.put (b+1) 0).put (b+2) 1 = u
    have u₁ : u b = a := by rw [← hu, put_ne _ _ (by omega), put_ne _ _ (by omega), ha]
    have u₂ : u (b+1) = (0 : ℕ) := by rw [← hu, put_ne _ _ (by omega)]; simp
    have u₃ : u (b+2) ≠ 0 := by rw [← hu]; simp
    have ux : ∀ x < b, u x = s x := fun x hx => by rw [← hu, put_ne _ _ (by omega), put_ne _ _ (by omega)]
    refine Spec.congr (m := (Nat.rfind fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)).bind fun n => .some n) ?_ (Part.bind_some_right _)
    refine Spec.seq (Q := fun N t => t (b+1) = (N+1 : ℕ) ∧ ∀ x < b, t x = s x) ⟨fun N hN => ?_, fun o r => ?_⟩ fun N _ t ⟨c₁, c₂⟩ => ?_
    · obtain ⟨h, g⟩ := Nat.mem_rfind.1 hN
      refine finds N (by simpa using h) (fun m hm => ?_) N 0 (by omega) u u₁ u₂ u₃ ux
      simpa using g hm
    · obtain ⟨j, t⟩ := trips_of_run r
      obtain ⟨N, z, d⟩ := ends j u o t 0 u₁ u₂ u₃ ux (by omega)
      exact Nat.rfind_dom.2 ⟨N, by simpa using z, fun {m} hm => d m hm⟩
    · refine .sure (set_free _ _ _ N (by simp [minus, v, Expr.eval, Op.eval, c₁])) ⟨by simp, fun x hx => ?_⟩
      rw [put_ne _ _ (by omega), c₂ x hx]

/-! ## No algorithm at all -/

/-- Any computable yes-or-no question about numbers can be asked by a Raptor program. -/
theorem raptor_asks {f : ℕ → Bool} (h : Computable f) : ∃ D, ∀ n : ℕ,
    Run free D (start [(n : ℤ)]) (.stop (some (if f n then 1 else 0))) := by
  have : Nat.Partrec (fun n => Part.some (if f n then 1 else 0) : ℕ →. ℕ) :=
    Partrec.nat_iff.1 ((Computable.cond h (Computable.const 1) (Computable.const 0)).partrec.of_eq fun n => by
      show Part.some (bif f n then 1 else 0) = _
      cases f n <;> rfl)
  obtain ⟨p, hp⟩ := turing_complete this 0
  refine ⟨.seq p (.ret (.var 0)), fun n => ?_⟩
  obtain ⟨t, r, e, _⟩ := (hp (start [(n : ℤ)]) n rfl).1 _ (Part.mem_some _)
  refine .seq r ?_
  have : Expr.eval t (.var 0) = some (if f n then 1 else 0) := by simp only [Expr.eval, e]; split <;> rfl
  exact this ▸ .ret

/-- **Limit 1, for every algorithm.** No computable function tells, for every program
    without inputs, whether it halts. -/
theorem no_algorithm1 : ¬ ∃ f : ℕ → Bool, Computable f ∧ ∀ p : Stmt, f p.code = true ↔ Halts free p blank := by
  rintro ⟨f, c, h⟩
  obtain ⟨D, hD⟩ := raptor_asks c
  refine limit1 ⟨D, fun p => ⟨fun y => ?_, fun n => ?_⟩⟩
  · have := hD p.code; rwa [if_pos ((h p).2 y)] at this
  · have := hD p.code; rwa [if_neg (mt (h p).1 n)] at this

/-- **Limit 2, for every algorithm.** The same with a known input. -/
theorem no_algorithm2 : ¬ ∃ f : ℕ × ℕ → Bool, Computable f ∧
    ∀ (p : Stmt) (n : ℕ), f (p.code, n) = true ↔ Halts free p (start [(n : ℤ)]) := by
  rintro ⟨f, c, h⟩
  refine no_algorithm1 ⟨fun k => f (k, 0), c.comp (Computable.id.pair (Computable.const 0)), fun p => ?_⟩
  have b : start [((0 : ℕ) : ℤ)] = blank := by funext x; cases x <;> rfl
  rw [h p 0, b]

/-- **Limit 3, for every algorithm.** No computable function tells programs that halt on every
    input from programs that halt on none, whatever it says about the rest. So none can
    find the range of halting inputs of every program. -/
theorem no_algorithm3 : ¬ ∃ f : ℕ → Bool, Computable f ∧ ∀ p : Stmt,
    ((∀ n, Halts free p (start [n])) → f p.code = true) ∧
    ((∀ n, ¬ Halts free p (start [n])) → f p.code = false) := by
  rintro ⟨f, c, h⟩
  obtain ⟨D, hD⟩ := raptor_asks c
  refine limit3 ⟨D, fun p => ⟨fun y => ?_, fun n => ?_⟩⟩
  · have := hD p.code; rwa [(h p).1 y] at this
  · have := hD p.code; rwa [(h p).2 n] at this

/-! ## Ranges cannot always be predicted -/

/-- Ask the predictor `D` about the program that is running, and return one more than it says. -/
def surprise (D : Stmt) : Stmt := .seq (.set 0 selfCode) (.seq D (.ret (.bin .add (.var 0) (.num 1))))

/-- **No predictor works, even for programs that are certain to halt.** For every computable
    way to predict how large the answer of a program can get, there is a program without
    inputs that halts and returns more than was predicted for it. -/
theorem no_predictor {f : ℕ → ℕ} (h : Computable f) :
    ∃ p : Stmt, ∃ v : ℤ, Run free p blank (.stop (some v)) ∧ (f p.code : ℤ) < v := by
  obtain ⟨D, hD⟩ := turing_complete (Partrec.nat_iff.1 h.partrec) 0
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = surprise D := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = bake Q.code Q := ⟨_, rfl⟩
  have first : Run free (.set 0 (.num (Q.code : ℤ))) blank (.next (start [(Q.code : ℤ)])) := by
    have := set_free blank 0 (.num (Q.code : ℤ)) _ rfl
    rwa [show blank.put 0 (Q.code : ℤ) = start [(Q.code : ℤ)] by funext x; cases x <;> rfl] at this
  have second : Run free (.set 0 selfCode) (start [(Q.code : ℤ)]) (.next (start [(p.code : ℤ)])) := by
    have := set_free _ 0 _ _ (selfCode_eval Q)
    rwa [start_put, ← hp] at this
  obtain ⟨t, r, e, _⟩ := (hD (start [(p.code : ℤ)]) p.code rfl).1 _ (Part.mem_some _)
  have last : Expr.eval t (.bin .add (.var 0) (.num 1)) = some ((f p.code : ℤ) + 1) := by
    simp [Expr.eval, Op.eval, e]
  refine ⟨p, f p.code + 1, ?_, by omega⟩
  generalize f p.code = m at *
  have rest : Run free (surprise D) (start [(Q.code : ℤ)]) (.stop (some ((m : ℤ) + 1))) :=
    .seq second (.seq r (last ▸ .ret))
  rw [← hQ] at rest
  rw [hp]
  exact .seq first rest

end Raptor

#print axioms Raptor.turing_complete
#print axioms Raptor.no_algorithm1
#print axioms Raptor.no_algorithm2
#print axioms Raptor.no_algorithm3
#print axioms Raptor.no_predictor
