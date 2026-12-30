import Std

/-! Integer semantics of the inverse templates in plugins/inverse/index.js.
    The coefficients are inputs to this model. It does not verify the parser.
    For slopes ±1, wrap the plain result in some. For other nonzero slopes,
    none denotes NotFound. All division and remainder truncate toward zero. -/
namespace Raptor.Inverse

def affine (a b x : Int) := a * x + b

def recover (a b y : Int) : Option Int :=
  let d := y - b
  if a = 1 then some d
  else if a = -1 then some (-d)
  else if d.tmod a ≠ 0 then none
  else some (d.tdiv a)

theorem recover_eq (a b y : Int) :
    recover a b y =
      if (y - b).tmod a = 0 then some ((y - b).tdiv a) else none := by
  by_cases hp : a = 1
  · simp [recover, hp, Int.tmod_one, Int.tdiv_one]
  by_cases hn : a = -1
  · simp [recover, hn, Int.tmod_neg, Int.tmod_one, Int.tdiv_neg, Int.tdiv_one]
  simp [recover, hp, hn]

theorem negative_slope (a b y : Int) :
    recover (-a) b y = (recover a b y).map (fun x => -x) := by
  rw [recover_eq, recover_eq, Int.tmod_neg, Int.tdiv_neg]
  split <;> rfl

variable {a b x y z : Int}

theorem round_trip (ha : a ≠ 0) : recover a b (affine a b x) = some x := by
  rw [recover_eq, affine, Int.add_sub_cancel, Int.mul_tmod_right, if_pos rfl,
      Int.mul_tdiv_cancel_left x ha]

theorem recover_iff (ha : a ≠ 0) : recover a b y = some x ↔ affine a b x = y := by
  constructor
  · rw [recover_eq]
    split
    · rename_i remainder
      intro h
      rw [affine, ← Option.some.inj h, Int.mul_tdiv_cancel_of_tmod_eq_zero remainder]
      omega
    · simp
  · rintro rfl
    exact round_trip ha

theorem unique (ha : a ≠ 0) (hx : affine a b x = y) (hz : affine a b z = y) : x = z :=
  Option.some.inj (((recover_iff ha).mpr hx).symm.trans ((recover_iff ha).mpr hz))

theorem not_found_iff (ha : a ≠ 0) :
    recover a b y = none ↔ ¬ ∃ x, affine a b x = y := by
  simp only [← recover_iff ha]
  cases recover a b y <;> simp

/-- Concrete witnesses for the rejection diagnostics. -/
def Collision (f : Int → Int) (u v w : Int) : Prop := u ≠ v ∧ f u = w ∧ f v = w

theorem Collision.no_inverse {f : Int → Int} {u v w : Int} (h : Collision f u v w)
    (g : Int → Option Int) : ¬ ∀ n, g (f n) = some n := by
  intro inverse
  have equal := congrArg g (h.2.1.trans h.2.2.symm)
  rw [inverse, inverse] at equal
  exact h.1 (Option.some.inj equal)

def quadratic (q a b x : Int) := q * x * x + a * x + b

theorem even_quadratic (q b : Int) : Collision (quadratic q 0 b) (-1) 1 (q + b) := by
  simp [Collision, quadratic]

theorem quadratic_collision (q : Int) (ha : a ≠ 0) (h : a.tmod q = 0) :
    Collision (quadratic q a b) 0 ((-a).tdiv q) b := by
  have rem : (-a).tmod q = 0 := by rw [Int.neg_tmod, h, Int.neg_zero]
  have eq := Int.mul_tdiv_cancel_of_tmod_eq_zero rem
  refine ⟨?_, by simp [quadratic], ?_⟩
  · intro bad
    rw [← bad, Int.mul_zero] at eq
    omega
  · rw [quadratic, ← Int.add_mul, eq, show -a + a = 0 by omega, Int.zero_mul, Int.zero_add]

theorem constant_collision (b : Int) : Collision (affine 0 b) 0 1 b := by
  simp [Collision, affine]

theorem quotient_collision {k : Int} (hk : 1 < k) :
    Collision (fun x => x.tdiv k) 0 1 0 := by
  exact ⟨by decide, Int.zero_tdiv k, Int.tdiv_eq_zero_of_lt (by decide) hk⟩

theorem remainder_collision {k : Int} (hk : 0 < k) :
    Collision (fun x => x.tmod k) 0 k 0 :=
  ⟨by omega, Int.zero_tmod k, Int.tmod_self⟩

end Raptor.Inverse
