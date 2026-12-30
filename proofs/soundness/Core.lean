import Std

/-!
A checked integer expression language for Raptor. The evaluator is partial:
unbound variables, invalid reads and zero divisors return none. Neither
the evaluation rules nor the safety theorem assume compiler success.
-/
namespace Raptor.Core

inductive Op where
  | add | sub | mul | quot | rem | lo | hi

inductive Test where
  | eq | ne | lt | le | gt | ge

inductive Term where
  | lit (n : Int)
  | slot (i : Nat)
  | size (j : Nat)
  | read (j i : Nat)
  | bin (op : Op) (a b : Term)
  | bind (value body : Term)
  | branch (op : Test) (a b yes no : Term)
  | splitZero (value zero nonzero : Term)
  | ifLong (j n : Nat) (yes no : Term)
  | fold (j : Nat) (seed body : Term)
  | range (start stop seed body : Term)

abbrev Env := List Int
abbrev Buffers := List (List Int)
abbrev Ctx := List Bool
abbrev Bounds := List Nat

-- false means any integer, true means a nonzero integer.
def HasType (nz : Bool) (v : Int) : Prop := nz = true → v ≠ 0

def Matches (Γ : Ctx) (ρ : Env) : Prop :=
  ∀ (i : Nat) (b : Bool), Γ[i]? = some b → ∃ v, ρ[i]? = some v ∧ HasType b v

def Covers (L : Bounds) (B : Buffers) : Prop :=
  ∀ (j n : Nat), L[j]? = some n → ∃ xs : List Int, B[j]? = some xs ∧ n ≤ xs.length

def Op.run : Op → Int → Int → Option Int
  | .add, x, y => some (x+y)
  | .sub, x, y => some (x-y)
  | .mul, x, y => some (x*y)
  | .quot, x, y => if y = 0 then none else some (x.tdiv y)
  | .rem, x, y => if y = 0 then none else some (x.tmod y)
  | .lo, x, y => some (min x y)
  | .hi, x, y => some (max x y)

def Test.run : Test → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)

def eval (B : Buffers) (ρ : Env) : Term → Option Int
  | .lit n => some n
  | .slot i => ρ[i]?
  | .size j => do return Int.ofNat (← B[j]?).length
  | .read j i => do (← B[j]?)[i]?
  | .bin op a b => do op.run (← eval B ρ a) (← eval B ρ b)
  | .bind v body => do eval B ((← eval B ρ v)::ρ) body
  | .branch op a b yes no => do
      if op.run (← eval B ρ a) (← eval B ρ b) then eval B ρ yes else eval B ρ no
  | .splitZero v z nz => do
      let x ← eval B ρ v
      if x = 0 then eval B ρ z else eval B (x::ρ) nz
  | .ifLong j n yes no => do
      let xs ← B[j]?
      if n ≤ xs.length then eval B ρ yes else eval B ρ no
  | .fold j seed body => do
      let xs ← B[j]?
      xs.foldlM (fun acc x => eval B (x::acc::ρ) body) (← eval B ρ seed)
  | .range start stop seed body => do
      let lo ← eval B ρ start
      let hi ← eval B ρ stop
      (List.range (hi-lo).toNat).foldlM
        (fun acc (i : Nat) => eval B ((lo+i)::acc::ρ) body) (← eval B ρ seed)

def knownNZ (Γ : Ctx) : Term → Bool
  | .lit n => n != 0
  | .slot i => Γ[i]?.getD false
  | .bin .mul a b => knownNZ Γ a && knownNZ Γ b
  | _ => false

def Op.partialOp : Op → Bool
  | .quot | .rem => true
  | _ => false

def check (L : Bounds) (Γ : Ctx) : Term → Bool
  | .lit _ => true
  | .slot i => Γ[i]?.isSome
  | .size j => L[j]?.isSome
  | .read j i => decide (i < L[j]?.getD 0)
  | .bin op a b => check L Γ a && check L Γ b && (!op.partialOp || knownNZ Γ b)
  | .bind v body => check L Γ v && check L (knownNZ Γ v::Γ) body
  | .branch _ a b yes no => check L Γ a && check L Γ b && check L Γ yes && check L Γ no
  | .splitZero v z nz => check L Γ v && check L Γ z && check L (true::Γ) nz
  | .ifLong j n yes no =>
      L[j]?.isSome && check (L.set j (max (L[j]?.getD 0) n)) Γ yes && check L Γ no
  | .fold j seed body => L[j]?.isSome && check L Γ seed && check L (false::false::Γ) body
  | .range start stop seed body =>
      check L Γ start && check L Γ stop && check L Γ seed && check L (false::false::Γ) body

theorem Matches.push {Γ ρ b v} (h : Matches Γ ρ) (hv : HasType b v) :
    Matches (b::Γ) (v::ρ) := by
  intro i t ht
  cases i with
  | zero =>
    simp at ht
    subst t
    exact ⟨v,rfl,hv⟩
  | succ i => exact h i t (by simpa using ht)

theorem Matches.pushInt {Γ ρ} (h : Matches Γ ρ) (v : Int) :
    Matches (false::Γ) (v::ρ) := h.push (by simp [HasType])

/-- A successful length guard strengthens only the tested buffer's bound. -/
theorem Covers.refine {L B j m n xs} (buf : Covers L B) (hj : L[j]? = some m)
    (hx : B[j]? = some xs) (hm : m ≤ xs.length) (hn : n ≤ xs.length) :
    Covers (L.set j (max (L[j]?.getD 0) n)) B := by
  intro i k hk
  by_cases he : j = i
  · subst i
    obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hj
    simp [List.getElem?_set_self hi,hj] at hk
    exact ⟨xs,hx,hk ▸ Nat.max_le_of_le_of_le hm hn⟩
  · exact buf i k (by simpa [List.getElem?_set_ne he] using hk)

theorem preservation {Γ ρ B e v} (h : Matches Γ ρ) (hv : eval B ρ e = some v) :
    HasType (knownNZ Γ e) v := by
  intro nz
  induction e generalizing v with
  | lit n =>
    simp [eval] at hv
    simpa [knownNZ,hv] using nz
  | slot i =>
    cases e : Γ[i]? with
    | none => simp [knownNZ,e] at nz
    | some b =>
      obtain ⟨w,hw,ht⟩ := h i b e
      simp [eval,hw] at hv
      exact hv ▸ ht (by simpa [knownNZ,e] using nz)
  | bin op a b ia ib =>
    cases op <;> try simp [knownNZ] at nz
    cases ha : eval B ρ a <;> cases hb : eval B ρ b <;> simp [eval,ha,hb,Op.run] at hv
    subst v
    exact Int.mul_ne_zero (ia ha nz.1) (ib hb nz.2)
  | _ => simp [knownNZ] at nz

theorem fold_total {α : Type} (xs : List α) (step : Int → α → Option Int)
    (total : ∀ a x, ∃ v, step a x = some v) (a : Int) :
    ∃ v, xs.foldlM step a = some v := by
  induction xs generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons x xs ih =>
    obtain ⟨v,hv⟩ := total a x
    simpa [List.foldlM,hv] using ih v

/-- Progress in big-step form. Every accepted expression produces a result.
    The quantifiers range over all matching integer and array inputs. -/
theorem progress {L Γ ρ B e} (typed : check L Γ e = true)
    (env : Matches Γ ρ) (buf : Covers L B) : ∃ v, eval B ρ e = some v := by
  induction e generalizing L Γ ρ with
  | lit n => exact ⟨n,rfl⟩
  | slot i =>
    cases h : Γ[i]? with
    | none => simp [check,h] at typed
    | some b =>
      obtain ⟨v,hv,_⟩ := env i b h
      exact ⟨v,hv⟩
  | size j =>
    cases h : L[j]? with
    | none => simp [check,h] at typed
    | some n =>
      obtain ⟨xs,hx,_⟩ := buf j n h
      simp [eval,hx]
  | read j i =>
    cases h : L[j]? with
    | none => simp [check,h] at typed
    | some n =>
      obtain ⟨xs,hx,hn⟩ := buf j n h
      have hi : i < xs.length := Nat.lt_of_lt_of_le (by simpa [check,h] using typed) hn
      exact ⟨xs[i], by simp [eval,hx,List.getElem?_eq_getElem hi]⟩
  | bin op a b ia ib =>
    simp only [check,Bool.and_eq_true] at typed
    obtain ⟨x,hx⟩ := ia typed.1.1 env buf
    obtain ⟨y,hy⟩ := ib typed.1.2 env buf
    have hn : op.partialOp = true → y ≠ 0 := by
      intro h
      exact preservation env hy (by simpa [h] using typed.2)
    cases op <;> simp [eval,hx,hy,Op.run,Op.partialOp] at hn ⊢ <;> exact hn
  | bind value body iv ib =>
    simp only [check,Bool.and_eq_true] at typed
    obtain ⟨x,hx⟩ := iv typed.1 env buf
    simpa [eval,hx] using ib typed.2 (env.push (preservation env hx)) buf
  | branch op a b yes no ia ib iy ino =>
    simp only [check,Bool.and_eq_true] at typed
    obtain ⟨x,hx⟩ := ia typed.1.1.1 env buf
    obtain ⟨y,hy⟩ := ib typed.1.1.2 env buf
    cases h : op.run x y
    · simpa [eval,hx,hy,h] using ino typed.2 env buf
    · simpa [eval,hx,hy,h] using iy typed.1.2 env buf
  | splitZero a z nz ia iz inz =>
    simp only [check,Bool.and_eq_true] at typed
    obtain ⟨x,hx⟩ := ia typed.1.1 env buf
    by_cases h : x = 0
    · simpa [eval,hx,h] using iz typed.1.2 env buf
    · simpa [eval,hx,h] using inz typed.2 (env.push (v := x) (fun _ => h)) buf
  | ifLong j n yes no iy ino =>
    simp only [check,Bool.and_eq_true] at typed
    cases h : L[j]? with
    | none => simp [h] at typed
    | some m =>
      obtain ⟨xs,hx,hm⟩ := buf j m h
      by_cases hn : n ≤ xs.length
      · simpa [eval,hx,hn] using iy typed.1.2 env (buf.refine h hx hm hn)
      · simpa [eval,hx,hn] using ino typed.2 env buf
  | fold j seed body iseed ib =>
    simp only [check,Bool.and_eq_true] at typed
    cases h : L[j]? with
    | none => simp [h] at typed
    | some n =>
      obtain ⟨xs,hx,_⟩ := buf j n h
      obtain ⟨v,hv⟩ := iseed typed.1.2 env buf
      simpa [eval,hx,hv] using
        fold_total xs (fun acc x => eval B (x::acc::ρ) body)
          (fun acc x => ib typed.2 ((env.pushInt acc).pushInt x) buf) v
  | range start stop seed body ia ib iseed istep =>
    simp only [check,Bool.and_eq_true] at typed
    obtain ⟨lo,hlo⟩ := ia typed.1.1.1 env buf
    obtain ⟨hi,hhi⟩ := ib typed.1.1.2 env buf
    obtain ⟨v,hv⟩ := iseed typed.1.2 env buf
    simpa [eval,hlo,hhi,hv] using
      fold_total (List.range (hi-lo).toNat) (fun acc (i : Nat) => eval B ((lo+i)::acc::ρ) body)
        (fun acc i => istep typed.2 ((env.pushInt acc).pushInt (lo+i)) buf) v

def Sound (L : Bounds) (Γ : Ctx) (e : Term) : Prop :=
  ∀ B ρ, Matches Γ ρ → Covers L B →
    ∃ v, eval B ρ e = some v ∧ HasType (knownNZ Γ e) v

theorem sound {L Γ e} (h : check L Γ e = true) : Sound L Γ e := by
  intro B ρ env buf
  obtain ⟨v,hv⟩ := progress h env buf
  exact ⟨v,hv,preservation env hv⟩

/-- An optimization may change what the syntactic checker recognizes.
    Transfer totality using evaluation equality and re-establish the
    nonzero invariant for the actual output term. -/
theorem optimized_sound {L Γ e out} (safe : Sound L Γ e)
    (same : ∀ B ρ, eval B ρ e = eval B ρ out) : Sound L Γ out := by
  intro B ρ env buf
  obtain ⟨v,hv,_⟩ := safe B ρ env buf
  have hout := (same B ρ).symm.trans hv
  exact ⟨v,hout,preservation env hout⟩

/-- A conservative check that each possible result represents a Boolean. -/
def boolean : Term → Bool
  | .lit n => n == 0 || n == 1
  | .bind _ body => boolean body
  | .branch _ _ _ yes no => boolean yes && boolean no
  | .splitZero _ z nz => boolean z && boolean nz
  | .ifLong _ _ yes no => boolean yes && boolean no
  | _ => false

theorem boolean_result {e : Term} (h : boolean e = true) (B : Buffers) (ρ : Env)
    (v : Int) (hv : eval B ρ e = some v) : v = 0 ∨ v = 1 := by
  induction e generalizing ρ with
  | lit n =>
    simp [eval] at hv
    simpa [boolean,hv] using h
  | bind a body _ ib =>
    cases ha : eval B ρ a with
    | none => simp [eval,ha] at hv
    | some x => exact ib h (x::ρ) (by simpa [eval,ha] using hv)
  | branch op a b yes no _ _ iy ino =>
    simp only [boolean,Bool.and_eq_true] at h
    cases ha : eval B ρ a with
    | none => simp [eval,ha] at hv
    | some x =>
      cases hb : eval B ρ b with
      | none => simp [eval,ha,hb] at hv
      | some y =>
        cases ht : op.run x y
        · exact ino h.2 ρ (by simpa [eval,ha,hb,ht] using hv)
        · exact iy h.1 ρ (by simpa [eval,ha,hb,ht] using hv)
  | splitZero a z nz _ iz inz =>
    simp only [boolean,Bool.and_eq_true] at h
    cases ha : eval B ρ a with
    | none => simp [eval,ha] at hv
    | some x =>
      by_cases hx : x = 0
      · exact iz h.1 ρ (by simpa [eval,ha,hx] using hv)
      · exact inz h.2 (x::ρ) (by simpa [eval,ha,hx] using hv)
  | ifLong j n yes no iy ino =>
    simp only [boolean,Bool.and_eq_true] at h
    cases hx : B[j]? with
    | none => simp [eval,hx] at hv
    | some xs =>
      by_cases hn : n ≤ xs.length
      · exact iy h.1 ρ (by simpa [eval,hx,hn] using hv)
      · exact ino h.2 ρ (by simpa [eval,hx,hn] using hv)
  | _ => simp [boolean] at h

/-- Every context and set of lower bounds has concrete matching inputs. -/
theorem inputs_exist (L : Bounds) (Γ : Ctx) : ∃ B ρ, Matches Γ ρ ∧ Covers L B := by
  refine ⟨L.map (fun n => List.replicate n (0 : Int)), Γ.map (fun _ => (1 : Int)), ?_, ?_⟩
  · intro i b hi
    exact ⟨1, by simp [List.getElem?_map,hi], by simp [HasType]⟩
  · intro j n hj
    exact ⟨List.replicate n 0, by simp [List.getElem?_map,hj], by simp⟩

end Raptor.Core
