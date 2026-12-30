import Std

/-!
# Joint phase tables for deterministic weighted graphs

This models core/phase.py after resolving call references into expressions.
All graph calls use the same nonnegative clock. Integer arithmetic is exact.
The finite check compares states, never a fitted sequence of sum samples.
The result is independent of how the compiler discovers a candidate period.
-/
namespace Raptor.JointPhase

structure Grid where
  base : Nat
  period : Nat
  positive : 0 < period
  aligned : period ∣ base

def roundedGrid (depth p : Nat) (hp : 0 < p) : Grid :=
  ⟨(depth+p-1)/p*p, p, hp, by rw [Nat.mul_comm]; exact Nat.dvd_mul_right _ _⟩

def key (c : Grid) (n : Nat) := min n (c.base + n % c.period)

theorem key_bound (c : Grid) (n : Nat) : key c n < c.base + c.period := by
  have := Nat.mod_lt n c.positive
  unfold key
  omega

theorem transient {c : Grid} {n : Nat} (h : n < c.base) : key c n = n :=
  Nat.min_eq_left (by omega)

/-- The runtime minimum is the same address as the RTL conditional.
The quotient used for evaluation includes the laps already in the stored row. -/
theorem mature {c : Grid} {n : Nat} (h : c.base ≤ n) :
    key c n = c.base + n % c.period ∧
    ∃ t, n = key c n + t*c.period ∧ n/c.period = key c n/c.period + t := by
  obtain ⟨k,hk⟩ := c.aligned
  have le : k ≤ n/c.period := (Nat.le_div_iff_mul_le c.positive).mpr (by
    rw [Nat.mul_comm, ← hk]; exact h)
  have eq : n = c.base + n % c.period + (n/c.period-k)*c.period := by
    rw [Nat.sub_mul, Nat.mul_comm k c.period, ← hk]
    have bound := Nat.mul_le_mul_right c.period le
    rw [Nat.mul_comm k c.period, ← hk] at bound
    have := Nat.mod_add_div' n c.period
    omega
  have addr : key c n = c.base + n % c.period := Nat.min_eq_right (by omega)
  refine ⟨addr, n/c.period-k, by rw [addr]; exact eq, ?_⟩
  exact (congrArg (· / c.period) eq).trans (by rw [Nat.add_mul_div_right _ _ c.positive, addr])

theorem key_conditional (c : Grid) (n : Nat) :
    key c n = if n < c.base then n else c.base + n % c.period := by
  split
  · exact transient (by assumption)
  · exact (mature (by omega)).1

structure Graph where
  size : Nat
  next : Nat → Nat
  weight : Nat → Int

def pos (g : Graph) (j : Nat) : Nat → Nat
  | 0 => j
  | n+1 => g.next (pos g j n)

def total (g : Graph) (j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => total g j n + g.weight (pos g j n)

theorem pos_add (g : Graph) (j i t : Nat) :
    pos g j (i+t) = pos g (pos g j i) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, pos, ih, pos]

theorem total_add (g : Graph) (j i t : Nat) :
    total g j (i+t) = total g j i + total g (pos g j i) t := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [Nat.add_succ, total, ih, pos_add, Int.add_assoc, total]

/-- All columns of the second mature period equal the corresponding positions
in the first. These are precisely the bounded comparisons of the generator. -/
def Returns (g : Graph) (c : Grid) : Prop :=
  ∀ i, c.base ≤ i → i < c.base + c.period → ∀ j, j < g.size →
    pos g j (i+c.period) = pos g j i

/-- Even one full row of state comparisons suffices, by determinism. -/
theorem returns_of_first {g : Graph} {c : Grid}
    (h : ∀ j, j < g.size → pos g j (c.base+c.period) = pos g j c.base) :
    Returns g c := by
  intro i hi _ j hj
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_right_comm, pos_add g j (c.base+c.period), h j hj, ← pos_add]

def gain (g : Graph) (j i p : Nat) := total g j (i+p) - total g j i

/-- A lap restores its starting state and contributes the same signed weight
every time, including when the initial path has a nonzero total. -/
theorem laps (g : Graph) (j i p : Nat) (back : pos g j (i+p) = pos g j i) (t : Nat) :
    pos g j (i+t*p) = pos g j i ∧
    total g j (i+t*p) = total g j i + gain g j i p * (t : Int) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pos_add, total_add, ih.1, ih.2,
        ← pos_add, back, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    unfold gain
    rw [total_add g j i p]
    exact ⟨rfl, by omega⟩

abbrev Coeff := Int × Int

def value (x : Coeff) (q : Nat) : Int := x.1 + x.2 * (q : Int)

def clock (c : Grid) (i : Nat) : Coeff :=
  if c.base ≤ i then ((i % c.period : Nat), c.period) else (i, 0)

theorem clock_exact (c : Grid) (n : Nat) :
    value (clock c (key c n)) (n/c.period) = (n : Int) := by
  by_cases h : n < c.base
  · simp [transient h, clock, Nat.not_le.mpr h, value]
  · have addr := (mature (c := c) (n := n) (by omega)).1
    have ge : c.base ≤ key c n := by omega
    obtain ⟨k,hk⟩ := c.aligned
    have rem : key c n % c.period = n % c.period := by
      rw [addr, hk, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [clock, if_pos ge, value]
    simp only [rem, ← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]

def sumCell (g : Graph) (c : Grid) (i j : Nat) : Coeff :=
  let b := if c.base ≤ i then gain g j i c.period else 0
  (total g j i - (i/c.period : Nat) * b, b)

theorem graph_exact {g : Graph} {c : Grid} (cert : Returns g c)
    (n j : Nat) (hj : j < g.size) :
    pos g j (key c n) = pos g j n ∧
    value (sumCell g c (key c n) j) (n/c.period) = total g j n := by
  by_cases h : n < c.base
  · simp [transient h, sumCell, Nat.not_le.mpr h, value]
  · obtain ⟨addr,t,ht,hq⟩ := mature (c := c) (n := n) (by omega)
    have ge : c.base ≤ key c n := by omega
    obtain ⟨state,weight⟩ := laps g j _ _ (cert _ ge (key_bound c n) j hj) t
    rw [← ht] at state weight
    refine ⟨state.symm, ?_⟩
    simp only [sumCell, if_pos ge, value, hq, weight, Int.natCast_add, Int.mul_add]
    rw [Int.mul_comm (↑(key c n / c.period)) (gain g j (key c n) c.period)]
    omega

inductive Op where
  | add | sub | min | max | diff | lt | eq

def integer (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .min => min a b
  | .max => max a b
  | .diff => max a b - min a b
  | .lt => if a < b then 1 else 0
  | .eq => if a = b then 1 else 0

def linear (op : Op) (x y : Coeff) : Option Coeff :=
  match op with
  | .add => some (x.1+y.1, x.2+y.2)
  | .sub => some (x.1-y.1, x.2-y.2)
  | .min | .max =>
    if x.2 = y.2 then some (integer op x.1 y.1, x.2) else none
  | .diff | .lt | .eq =>
    if x.2 = y.2 then some (integer op x.1 y.1, 0) else none

theorem linear_exact (op : Op) (x y z : Coeff) (q : Nat)
    (ok : linear op x y = some z) :
    value z q = integer op (value x q) (value y q) := by
  cases op <;> simp [linear] at ok
  case add =>
    subst z
    simp only [value, integer, Int.add_mul]
    omega
  case sub =>
    subst z
    simp only [value, integer, Int.sub_mul]
    omega
  all_goals
    obtain ⟨same,rfl⟩ := ok
    simp only [value, integer, same, Int.zero_mul, Int.add_zero]
    try split <;> split
    all_goals omega

/-- References expanded from the call plan. Each graph carries its finite
return certificate. Its seed can itself be an arbitrary compiled expression. -/
inductive Expr (c : Grid) where
  | count | seed
  | imm (a : Int)
  | bin (op : Op) (x y : Expr c)
  | graph (g : Graph) (cert : Returns g c) (sum : Bool) (seedExpr : Expr c)

def run {c : Grid} (n : Nat) (s : Int) : Expr c → Int
  | .count => n
  | .seed => s
  | .imm a => a
  | .bin op x y => integer op (run n s x) (run n s y)
  | .graph g _ sum x =>
    let j := (run n s x).toNat
    if sum then total g j n else pos g j n

def cell {c : Grid} (i : Nat) (s : Int) : Expr c → Option Coeff
  | .count => some (clock c i)
  | .seed => some (s,0)
  | .imm a => some (a,0)
  | .bin op x y =>
    (cell i s x).bind fun a => (cell i s y).bind fun b => linear op a b
  | .graph g _ sum x =>
    (cell i s x).bind fun a =>
    if a.2 = 0 ∧ 0 ≤ a.1 ∧ a.1.toNat < g.size then
      some (if sum then sumCell g c i a.1.toNat else (pos g a.1.toNat i,0))
    else none

theorem cell_exact {c : Grid} (e : Expr c) (n : Nat) (s : Int) (z : Coeff)
    (ok : cell (key c n) s e = some z) :
    value z (n/c.period) = run n s e := by
  induction e generalizing z with
  | count =>
    simp only [cell, Option.some.injEq] at ok
    exact ok ▸ clock_exact c n
  | seed | imm =>
    simp only [cell, Option.some.injEq] at ok
    subst z
    simp [run, value]
  | bin op x y ix iy =>
    simp only [cell, Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,b,hb,eq⟩ := ok
    rw [linear_exact op a b z _ eq, ix a ha, iy b hb, run]
  | graph g cert sum x ih =>
    simp only [cell, Option.bind_eq_some_iff] at ok
    obtain ⟨a,ha,eq⟩ := ok
    split at eq
    · rename_i valid
      have seed := ih a ha
      simp only [value, valid.1, Int.zero_mul, Int.add_zero] at seed
      have correct := graph_exact cert n a.1.toNat valid.2.2
      rw [run, ← seed]
      cases sum <;> simp at eq <;> subst z
      · simp [value, correct.1]
      · exact correct.2
    · contradiction

/-- Flattening the seed axis cannot select padding for an admitted seed. -/
theorem address_bound {c : Grid} (n stride col : Nat) (hc : col < stride) :
    key c n * stride + col < (c.base+c.period) * stride := by
  have upper := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (key_bound c n))
  rw [Nat.succ_mul] at upper
  omega

/-- The table need only be checked on the finite set of used rows and
columns. Every clock, with no bound on its quotient, then evaluates exactly. -/
theorem evaluate_exact {c : Grid} (e : Expr c) (table : Array Coeff)
    (lo hi : Int) (stride : Nat) (wide : (hi-lo).toNat < stride)
    (filled : ∀ i, i < c.base+c.period → ∀ j : Nat, j ≤ (hi-lo).toNat →
      ∃ z, table[i*stride+j]? = some z ∧ cell i (lo+j) e = some z)
    (n : Nat) (s : Int) (hs : lo ≤ s ∧ s ≤ hi) :
    let row := key c n * stride + (s-lo).toNat
    row < (c.base+c.period)*stride ∧
    table[row]?.map (fun z => value z (n/c.period)) = some (run n s e) := by
  have hcol : (s-lo).toNat ≤ (hi-lo).toNat := by omega
  obtain ⟨z,read,compiled⟩ := filled _ (key_bound c n) _ hcol
  rw [show lo + ((s-lo).toNat : Int) = s by omega] at compiled
  refine ⟨address_bound n stride _ (by omega), ?_⟩
  exact Option.map_eq_some_iff.mpr ⟨z,read,cell_exact e n s z compiled⟩

namespace Scout

/- examples/chip/scout.rap. The rotor charges the state after each update. -/
def grid := roundedGrid 12 4 (by decide)
def chain : Graph := ⟨31, fun x => (x*x+7)%31, fun _ => 0⟩
def step (x : Nat) := if x < 16 then (x*x+11)%31 else (5*x+17)%31
def rotor : Graph := ⟨31, step, fun x => step x⟩

theorem chain_cert : Returns chain grid := by
  apply returns_of_first
  have checked : ∀ j : Fin 31, pos chain j 16 = pos chain j 12 := by decide +kernel
  exact fun j hj => checked ⟨j,hj⟩

theorem rotor_cert : Returns rotor grid := by
  apply returns_of_first
  have checked : ∀ j : Fin 31, pos rotor j 16 = pos rotor j 12 := by decide +kernel
  exact fun j hj => checked ⟨j,hj⟩

/-- The second rotor starts at the chain result, which varies with the
phase. These two sum cells cover every clock and every admitted start. -/
theorem scout_exact (n j : Nat) (hj : j < 31) :
    let i := key grid n
    let a := sumCell rotor grid i j
    let b := sumCell rotor grid i (pos chain j i)
    value (a.1+b.1, a.2+b.2) (n/grid.period) =
      total rotor j n + total rotor (pos chain j n) n := by
  have range : ∀ k, pos chain j k < 31 := by
    intro k
    cases k with
    | zero => exact hj
    | succ k => rw [pos]; exact Nat.mod_lt _ (by decide : 0 < 31)
  have same := (graph_exact chain_cert n j hj).1
  dsimp only
  rw [same, ← (graph_exact rotor_cert n j hj).2,
    ← (graph_exact rotor_cert n _ (range n)).2]
  simp only [value, Int.add_mul]
  omega

end Scout

#print axioms mature
#print axioms laps
#print axioms graph_exact
#print axioms linear_exact
#print axioms cell_exact
#print axioms evaluate_exact
#print axioms Scout.scout_exact
end Raptor.JointPhase
