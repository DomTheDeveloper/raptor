import Std

/-! Natural-number laws for the structural RTL backend. Inputs and loop
    starts are nonnegative. Each update reads only loop-invariant data
    and the index. The JavaScript matcher checks these preconditions. -/
namespace Raptor.Polynomial

structure Poly where
  c₀ : Nat
  c₁ : Nat
  c₂ : Nat

def Poly.eval (p : Poly) (i : Nat) := p.c₀ + p.c₁*i + p.c₂*i*i

theorem poly_add (p q : Poly) (i : Nat) :
    Poly.eval ⟨p.c₀+q.c₀, p.c₁+q.c₁, p.c₂+q.c₂⟩ i = p.eval i + q.eval i := by
  simp only [Poly.eval]
  grind

-- Every allowed product is constant times quadratic, quadratic times
-- constant, or affine times affine. No higher coefficient is discarded.
theorem poly_mul (p q : Poly) (i : Nat)
    (degree : p.c₁ = 0 ∧ p.c₂ = 0 ∨ q.c₁ = 0 ∧ q.c₂ = 0 ∨ p.c₂ = 0 ∧ q.c₂ = 0) :
    Poly.eval ⟨p.c₀*q.c₀, p.c₀*q.c₁ + p.c₁*q.c₀,
      p.c₀*q.c₂ + p.c₁*q.c₁ + p.c₂*q.c₀⟩ i = p.eval i * q.eval i := by
  simp only [Poly.eval]
  rcases degree with h|h|h <;> simp only [h.1, h.2] <;> grind

def triangle (n : Nat) := n*(n-1)/2
def squares (n : Nat) := n*(n-1)*(2*n-1)/6

theorem triangle_succ (n : Nat) : triangle (n+1) = triangle n + n := by
  have h : (n+1)*n = n*(n-1) + 2*n := by
    cases n with
    | zero => decide
    | succ n => simp only [Nat.succ_sub_one]; grind
  unfold triangle
  rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by decide)]

theorem squares_succ (n : Nat) : squares (n+1) = squares n + n*n := by
  have h : (n+1)*n*(2*(n+1)-1) = n*(n-1)*(2*n-1) + 6*(n*n) := by
    cases n with
    | zero => decide
    | succ n =>
      rw [show 2*(n.succ+1)-1 = 2*n+3 by omega, show 2*n.succ-1 = 2*n+1 by omega,
          Nat.succ_sub_one]
      grind
  unfold squares
  rw [Nat.add_sub_cancel, h, Nat.add_mul_div_left _ _ (by decide)]

def run (p : Poly) (seed start n : Nat) :=
  (List.range n).foldl (fun total j => total + p.eval (start + j)) seed

def closed (p : Poly) (seed start n : Nat) :=
  seed + (p.c₀*n + p.c₁*(start*n + triangle n) +
    p.c₂*(start*start*n + 2*start*triangle n + squares n))

theorem fold_correct (p : Poly) (seed start n : Nat) :
    run p seed start n = closed p seed start n := by
  unfold run closed
  induction n with
  | zero => simp [triangle, squares]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        triangle_succ, squares_succ]
    unfold Poly.eval
    grind

-- A driver can mean an input port or a numerical literal. The unbounded
-- interpretation and the unsigned implementation share the same topology.
inductive Circuit where
  | driver (value upper : Nat) (fits : value ≤ upper)
  | add (l r : Circuit)
  | mul (l r : Circuit)

def Circuit.eval : Circuit → Nat
  | .driver x _ _ => x
  | .add l r => l.eval + r.eval
  | .mul l r => l.eval * r.eval

def Circuit.maximum : Circuit → Nat
  | .driver _ hi _ => hi
  | .add l r => l.maximum + r.maximum
  | .mul l r => l.maximum * r.maximum

def Circuit.rtl (w : Nat) : Circuit → BitVec w
  | .driver x _ _ => BitVec.ofNat w x
  | .add l r => l.rtl w + r.rtl w
  | .mul l r => l.rtl w * r.rtl w

theorem maximum_safe (c : Circuit) : c.eval ≤ c.maximum := by
  induction c with
  | driver _ _ h => exact h
  | add _ _ hl hr => exact Nat.add_le_add hl hr
  | mul _ _ hl hr => exact Nat.mul_le_mul hl hr

theorem low_bits (c : Circuit) (w : Nat) : c.rtl w = BitVec.ofNat w c.eval := by
  induction c with
  | driver => rfl
  | add _ _ hl hr => rw [Circuit.rtl, hl, hr, Circuit.eval, BitVec.ofNat_add]
  | mul _ _ hl hr => rw [Circuit.rtl, hl, hr, Circuit.eval, BitVec.ofNat_mul]

theorem exact_width (c : Circuit) (w : Nat) (fits : c.maximum < 2^w) :
    (c.rtl w).toNat = c.eval := by
  rw [low_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (maximum_safe c) fits)]

-- Match the actual port widths, constants and register input expressions.
def dot16RTL (x : BitVec 16) := x * x * 10000#16 + 56568#16

theorem dot16_example (x : BitVec 16) :
    (dot16RTL x).toNat = run ⟨x.toNat*x.toNat, 1, 0⟩ 0 0 10000 % 65536 := by
  rw [fold_correct]
  have h : closed ⟨x.toNat*x.toNat, 1, 0⟩ 0 0 10000 =
      x.toNat*x.toNat*10000 + 49995000 := by
    simp [closed, triangle]
  rw [h, show 65536 = 2^16 by decide, ← BitVec.toNat_ofNat]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

def quadraticRTL (x : BitVec 32) (y : BitVec 16) (z : BitVec 8) :=
  x * 10000#32 + y.setWidth 32 * 49995000#32 + z.setWidth 32 * 2570853208#32

theorem quadratic_example (x : BitVec 32) (y : BitVec 16) (z : BitVec 8) :
    (quadraticRTL x y z).toNat =
      run ⟨x.toNat, y.toNat, z.toNat⟩ 0 0 10000 % 4294967296 := by
  rw [fold_correct]
  have h : closed ⟨x.toNat, y.toNat, z.toNat⟩ 0 0 10000 =
      x.toNat * 10000 + y.toNat * 49995000 + z.toNat * 333283335000 := by
    simp [closed, triangle, squares]
  rw [h, show 4294967296 = 2^32 by decide, ← BitVec.toNat_ofNat]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

def productRTL (x y : BitVec 16) :=
  x.setWidth 46 * y.setWidth 46 * 10000#46 + 49995000#46

theorem product_example (x y : BitVec 16) :
    (productRTL x y).toNat = run ⟨x.toNat*y.toNat, 1, 0⟩ 0 0 10000 := by
  rw [fold_correct]
  have h : closed ⟨x.toNat*y.toNat, 1, 0⟩ 0 0 10000 =
      x.toNat*y.toNat*10000 + 49995000 := by
    simp [closed, triangle]
  have bound := Nat.mul_le_mul (show x.toNat ≤ 65535 by have := x.isLt; omega)
    (show y.toNat ≤ 65535 by have := y.isLt; omega)
  rw [h, ← Nat.mod_eq_of_lt (show x.toNat*y.toNat*10000 + 49995000 < 2^46 by omega),
      ← BitVec.toNat_ofNat]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  rfl

end Raptor.Polynomial
