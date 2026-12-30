import Std

/-! A finite-difference jump for an arbitrary deterministic state transition.
The compiler must establish the zero difference symbolically, for all states.
No linearity of the transition or the observed function is assumed. -/
namespace Raptor.PolynomialJump
variable {S : Type}

def run (f : S → S) (s : S) : Nat → S
  | 0 => s
  | n+1 => f (run f s n)

def bin : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => bin n k + bin n (k+1)

@[simp] theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

def delta (f : S → S) (r : S → Int) (s : S) := r (f s) - r s
def diff (f : S → S) (r : S → Int) : Nat → S → Int
  | 0 => r
  | k+1 => diff f (delta f r) k

def expansion (f : S → S) (r : S → Int) (s : S) (n : Nat) : Nat → Int
  | 0 => 0
  | k+1 => expansion f r s n k + bin n k * diff f r k s

theorem at_zero (f : S → S) (r : S → Int) (s : S) (d : Nat) :
    expansion f r s 0 (d+1) = r s := by
  induction d with
  | zero => simp [expansion, diff]
  | succ d ih => rw [expansion, ih, bin, Int.zero_mul, Int.add_zero]

theorem successor (f : S → S) (r : S → Int) (s : S) (n d : Nat) :
    expansion f r s (n+1) (d+1) =
      expansion f r s n (d+1) + expansion f (delta f r) s n d := by
  induction d with
  | zero => simp [expansion]
  | succ d ih =>
    have step (g : S → Int) (m : Nat) : expansion f g s n (m+1) =
        expansion f g s n m + bin n m * diff f g m s := by rw [expansion]
    rw [expansion, ih, bin, diff, Int.add_mul,
        step r (d+1), step (delta f r) d, diff]
    omega

theorem jump (f : S → S) (r : S → Int) (s : S) (n d : Nat)
    (zero : ∀ x, diff f r d x = 0) :
    expansion f r s n d = r (run f s n) := by
  induction d generalizing n r with
  | zero => exact (zero (run f s n)).symm
  | succ d ih =>
    induction n with
    | zero => exact at_zero f r s d
    | succ n hn =>
      rw [successor, hn, ih (delta f r) n zero, delta, run]
      omega

theorem run_add (f : S → S) (s : S) (m n : Nat) :
    run f s (m+n) = run f (run f s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, run, ih, run]

def block (f : S → S) (p : Nat) (s : S) := run f s p

theorem blocks (f : S → S) (s : S) (p q : Nat) :
    run (block f p) s q = run f s (q*p) := by
  induction q with
  | zero => simp [run]
  | succ q ih => rw [run, block, ih, Nat.succ_mul, run_add]

theorem phased_jump (f : S → S) (r : S → Int) (s : S) (n d p : Nat)
    (zero : ∀ x, diff (block f p) r d x = 0) :
    expansion (block f p) r (run f s (n%p)) (n/p) d = r (run f s n) := by
  rw [jump _ _ _ _ _ zero, blocks, ← run_add, Nat.mul_comm (n/p), Nat.mod_add_div]

/-- The scaled accumulator in a nested sum uses this shift of the binomial basis. -/
def partialSum (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => partialSum g n + g n

theorem sum_bin (m k : Nat) : partialSum (fun j => bin j k) m = bin m (k+1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [partialSum, ih, bin, Int.add_comm]

theorem falling_step (n k : Nat) :
    bin n (k+1) * ((k : Int)+1) = bin n k * ((n : Int)-k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp at h
      simp [bin,h]
      omega
    | succ k =>
      have h := ih k
      have h' := ih (k+1)
      simp only [Int.natCast_succ] at h' ⊢
      simp only [bin]
      grind

def trips (gap : Int) (stride : Nat) :=
  if gap > 0 then (gap.toNat - 1) / stride + 1 else 0

theorem first_stop (gap : Int) (stride i : Nat) (hs : 0 < stride) :
    trips gap stride ≤ i ↔ gap ≤ (i*stride : Nat) := by
  unfold trips
  split
  · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hs]
    omega
  · omega

theorem distance (f : S → S) (g : S → Int) (stride : Nat)
    (h : ∀ x, g (f x) = g x - stride) (s : S) (i : Nat) :
    g (run f s i) = g s - ↑(i * stride) := by
  induction i with
  | zero => simp [run]
  | succ i ih => rw [run, h, ih, Nat.succ_mul, Int.natCast_add]; omega

theorem stop_iff (f : S → S) (g : S → Int) (stride : Nat) (hs : 0 < stride)
    (h : ∀ x, g (f x) = g x - stride) (s : S) (i : Nat) :
    g (run f s i) ≤ 0 ↔ trips (g s) stride ≤ i := by
  rw [distance f g stride h, first_stop _ _ _ hs]
  omega

#print axioms phased_jump
#print axioms stop_iff
#print axioms falling_step
#print axioms sum_bin
end Raptor.PolynomialJump
