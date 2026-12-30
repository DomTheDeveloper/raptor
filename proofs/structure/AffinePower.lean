import Std
/-! Exact composition/powering of invariant affine updates. -/
namespace Raptor.AffinePower

structure Affine where
  a : Int
  b : Int

def Affine.eval (f : Affine) (x : Int) : Int := f.a*x + f.b
def Affine.comp (f g : Affine) : Affine := ⟨f.a*g.a, f.a*g.b + f.b⟩
def Affine.id : Affine := ⟨1,0⟩

theorem Affine.eval_comp (f g : Affine) (x : Int) :
    (f.comp g).eval x = f.eval (g.eval x) := by
  simp only [Affine.comp, Affine.eval]
  grind

theorem Affine.comp_assoc (f g h : Affine) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  simp only [Affine.comp, Affine.mk.injEq]
  constructor <;> grind

theorem Affine.comp_id (f : Affine) : f.comp Affine.id = f := by cases f <;> simp [Affine.comp, Affine.id]
theorem Affine.id_comp (f : Affine) : Affine.id.comp f = f := by cases f <;> simp [Affine.comp, Affine.id]

def iterate (f : Affine) : Nat → Int → Int
  | 0, x => x
  | n+1, x => f.eval (iterate f n x)

theorem iterate_add (f : Affine) (m n : Nat) (x : Int) :
    iterate f (m+n) x = iterate f m (iterate f n x) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [Nat.succ_add, iterate, iterate, ih]

theorem iterate_square (f : Affine) (n : Nat) (x : Int) :
    iterate (f.comp f) n x = iterate f (2*n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate, Affine.eval_comp, ih, show 2*(n+1) = 2*n+1+1 by omega, iterate, iterate]

def Affine.power (f : Affine) (n : Nat) : Affine :=
  if n = 0 then Affine.id
  else
    let g := Affine.power (f.comp f) (n/2)
    if n%2 = 0 then g else f.comp g
termination_by n
decreasing_by omega

theorem power_correct (f : Affine) (n : Nat) (x : Int) :
    (f.power n).eval x = iterate f n x := by
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    rw [Affine.power]
    split
    · next h => subst n; simp [Affine.id, Affine.eval, iterate]
    · next h =>
      have hh : n/2 < n := by omega
      split
      · next even =>
        rw [ih (n/2) hh, iterate_square, show 2*(n/2) = n by omega]
      · next odd =>
        rw [Affine.eval_comp, ih (n/2) hh, iterate_square]
        conv =>
          rhs
          rw [show n = 2*(n/2)+1 by omega, iterate]

end Raptor.AffinePower
#print axioms Raptor.AffinePower.Affine.eval_comp
#print axioms Raptor.AffinePower.power_correct
