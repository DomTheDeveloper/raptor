/-
  Rust numbers in Raptor.   check.sh checks this file.

  A wrap number wraps around at the end of its type, and a clamp number stops there.
  certified/src/numbers.js writes both as exact arithmetic, and certified/src/fast.js
  turns that back into machine words. Here is why both are right:

    * What the pass writes is what Rust computes: the wrapping operations of BitVec,
      without a sign and in two's complement.
    * Wrapping after every operation gives the same as wrapping once at the end, for
      sums, differences and products.
    * A wrap that never does anything can be left out, in a loop of any length as well.
    * A clamped number is the nearest one that fits.

  x.tmod m is Raptor's %, which rounds toward zero. x % m is never negative here.
-/
namespace Numbers

/-- The one number from lo up to lo + m - 1 that differs from x by a multiple of m. -/
def wrap (lo m x : Int) : Int := (x - lo) % m + lo

theorem wrap_fits {m : Int} (lo x : Int) (hm : 0 < m) : lo ≤ wrap lo m x ∧ wrap lo m x < lo + m := by
  have h := Int.emod_nonneg (x - lo) (Int.ne_of_gt hm)
  have g := Int.emod_lt_of_pos (x - lo) hm
  unfold wrap; omega

/-- A number that fits stays as it is. -/
theorem wrap_same {lo m x : Int} (h : lo ≤ x) (g : x < lo + m) : wrap lo m x = x := by
  unfold wrap; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem wrap_differs (lo m x : Int) : ∃ k, wrap lo m x = x + m * k := by
  refine ⟨-((x - lo) / m), ?_⟩
  have h := Int.emod_add_mul_ediv (x - lo) m
  unfold wrap; rw [Int.mul_neg]; omega

theorem wrap_turns (lo m x k : Int) : wrap lo m (x + m * k) = wrap lo m x := by
  unfold wrap
  rw [show x + m * k - lo = (x - lo) + m * k by omega, Int.add_mul_emod_self_left]

/-- Only one number fits and differs by a multiple of m. -/
theorem wrap_only {lo m x y : Int} (h : lo ≤ y) (g : y < lo + m) (d : ∃ k, y = x + m * k) :
    y = wrap lo m x := by
  obtain ⟨k, e⟩ := d
  rw [← wrap_turns lo m x k, ← e, wrap_same h g]

/-! ### What the pass writes -/

/-- The remainder of a number that a multiple of m made positive: (x + c - lo) % m + lo. -/
theorem written {m : Int} (lo x k : Int) (h : 0 ≤ x - lo + m * k) :
    (x - lo + m * k).tmod m + lo = wrap lo m x := by
  rw [Int.tmod_eq_emod_of_nonneg h, Int.add_mul_emod_self_left]; rfl

/-- The form for a number of which nothing is known: ((x - lo) % m + m) % m + lo. -/
theorem written_unknown {m : Int} (lo x : Int) (hm : 0 < m) :
    ((x - lo).tmod m + m).tmod m + lo = wrap lo m x := by
  have l := Int.lt_tmod_of_pos (x - lo) hm
  have e := Int.tmod_add_mul_tdiv (x - lo) m
  rw [Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ (x - lo).tmod m + m), Int.add_emod_right,
    show (x - lo).tmod m = (x - lo) + m * (-((x - lo).tdiv m)) by rw [Int.mul_neg]; omega,
    Int.add_mul_emod_self_left]; rfl

/-- The turn of a remainder: if the number inside fits, the remainder only takes c off again. -/
theorem turn {m : Int} (lo x k : Int) (h : lo ≤ x) (g : x < lo + m) (hk : 0 ≤ m * k) :
    (x - lo + m * k).tmod m = (x - lo + m * k) - m * k := by
  have e := written (m := m) lo x k (by omega)
  rw [wrap_same h g] at e; omega

/-! ### Wrapping after every operation, or once -/

theorem wrap_add (lo m a b : Int) : wrap lo m (wrap lo m a + wrap lo m b) = wrap lo m (a + b) := by
  obtain ⟨j, e⟩ := wrap_differs lo m a; obtain ⟨k, f⟩ := wrap_differs lo m b
  rw [e, f, show a + m * j + (b + m * k) = a + b + m * (j + k) by rw [Int.mul_add]; omega, wrap_turns]

theorem wrap_sub (lo m a b : Int) : wrap lo m (wrap lo m a - wrap lo m b) = wrap lo m (a - b) := by
  obtain ⟨j, e⟩ := wrap_differs lo m a; obtain ⟨k, f⟩ := wrap_differs lo m b
  rw [e, f, show a + m * j - (b + m * k) = a - b + m * (j - k) by rw [Int.mul_sub]; omega, wrap_turns]

theorem wrap_mul (lo m a b : Int) : wrap lo m (wrap lo m a * wrap lo m b) = wrap lo m (a * b) := by
  obtain ⟨j, e⟩ := wrap_differs lo m a; obtain ⟨k, f⟩ := wrap_differs lo m b
  have : (a + m * j) * (b + m * k) = a * b + m * (a * k + j * b + j * (m * k)) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.add_assoc,
      Int.mul_left_comm a m k, Int.add_left_comm (m * (j * b))]
  rw [e, f, this, wrap_turns]

/-- A quotient does not have this property, so / wraps its two sides first, as Rust does. -/
theorem quotient_differs : wrap 0 256 (wrap 0 256 (200 + 100) / 2) ≠ wrap 0 256 ((200 + 100) / 2) := by
  decide

/-- A number of 64 bits holds enough to find the wrapped number of a smaller type. -/
theorem wrap_low {m n : Int} (lo x : Int) (d : m ∣ n) : wrap lo m (wrap 0 n x) = wrap lo m x := by
  obtain ⟨c, rfl⟩ := d; obtain ⟨k, e⟩ := wrap_differs 0 (m * c) x
  rw [e, Int.mul_assoc, wrap_turns]

/-! ### The same as Rust -/

/-- u8, u16, u32, u64, u128 and usize. -/
theorem unsigned (w : Nat) (x : Int) : ((BitVec.ofInt w x).toNat : Int) = wrap 0 (2 ^ w) x := by
  have p : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have h := Int.emod_nonneg x (Int.ne_of_gt p)
  unfold wrap; rw [BitVec.toNat_ofInt]
  simp only [Int.natCast_pow, Int.cast_ofNat_Int, Int.sub_zero, Int.add_zero]
  exact Int.toNat_of_nonneg h

/-- i8, i16, i32, i64, i128 and isize. -/
theorem signed (w : Nat) (x : Int) : (BitVec.ofInt (w + 1) x).toInt = wrap (-2 ^ w) (2 ^ (w + 1)) x := by
  have p : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
  have t : (2 : Int) ^ (w + 1) = 2 * 2 ^ w := by rw [Int.pow_succ]; omega
  have hi := BitVec.toInt_lt (x := BitVec.ofInt (w + 1) x)
  have low := BitVec.le_toInt (x := BitVec.ofInt (w + 1) x)
  simp only [Nat.add_sub_cancel] at hi low
  refine wrap_only low (by omega) ?_
  rw [BitVec.toInt_ofInt]
  refine ⟨-((x - Int.bmod x (2 ^ (w + 1))) / 2 ^ (w + 1)), ?_⟩
  have d : (2 : Int) ^ (w + 1) ∣ x - Int.bmod x (2 ^ (w + 1)) := by
    have := Int.dvd_self_sub_bmod (x := x) (m := 2 ^ (w + 1))
    simpa using this
  have := Int.mul_ediv_cancel' d
  rw [Int.mul_neg, this]; omega

theorem u_add {w : Nat} (a b : BitVec w) : ((a + b).toNat : Int) = wrap 0 (2 ^ w) (a.toNat + b.toNat) := by
  rw [← unsigned, BitVec.ofInt_add]; simp
theorem u_sub {w : Nat} (a b : BitVec w) : ((a - b).toNat : Int) = wrap 0 (2 ^ w) (a.toNat - b.toNat) := by
  rw [← unsigned, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]; simp [BitVec.sub_eq_add_neg]
theorem u_mul {w : Nat} (a b : BitVec w) : ((a * b).toNat : Int) = wrap 0 (2 ^ w) (a.toNat * b.toNat) := by
  rw [← unsigned, BitVec.ofInt_mul]; simp
theorem i_add {w : Nat} (a b : BitVec (w + 1)) : (a + b).toInt = wrap (-2 ^ w) (2 ^ (w + 1)) (a.toInt + b.toInt) := by
  rw [← signed, BitVec.ofInt_add]; simp
theorem i_sub {w : Nat} (a b : BitVec (w + 1)) : (a - b).toInt = wrap (-2 ^ w) (2 ^ (w + 1)) (a.toInt - b.toInt) := by
  rw [← signed, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]; simp [BitVec.sub_eq_add_neg]
theorem i_mul {w : Nat} (a b : BitVec (w + 1)) : (a * b).toInt = wrap (-2 ^ w) (2 ^ (w + 1)) (a.toInt * b.toInt) := by
  rw [← signed, BitVec.ofInt_mul]; simp

/-! ### Leaving a wrap out

  tamed in engine.js looks for wraps that never do anything. It proves that first with
  the wraps in place, leaves them out, and then proves it again without them. Either
  proof is enough. A step is one turn of a loop or one call. -/

def after {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => after step n (step s)

/-- Two programs that agree wherever the first one can be agree for good. -/
theorem left_out {S : Type} {f g : S → S} (s : S) (same : ∀ n, f (after f n s) = g (after f n s)) (n : Nat) :
    after f n s = after g n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    show after f n (f s) = after g n (g s)
    rw [← show f s = g s from same 0]; exact ih (f s) fun k => same (k + 1)

/-- So if the exact numbers always fit, a loop with wraps and one without are the same. -/
theorem calm_loop {lo m : Int} (next : Int → Int) (s : Int)
    (fits : ∀ n, lo ≤ next (after next n s) ∧ next (after next n s) < lo + m) (n : Nat) :
    after (fun x => wrap lo m (next x)) n s = after next n s :=
  (left_out s (fun k => (wrap_same (fits k).1 (fits k).2).symm) n).symm

/-- It is enough as well if the numbers fit while the wraps are in place. -/
theorem calm_first {lo m : Int} (next : Int → Int) (s : Int)
    (fits : ∀ n, let x := after (fun x => wrap lo m (next x)) n s; lo ≤ next x ∧ next x < lo + m) (n : Nat) :
    after (fun x => wrap lo m (next x)) n s = after next n s :=
  left_out s (fun k => wrap_same (fits k).1 (fits k).2) n

/-! ### Clamped numbers -/

def clamp (lo hi x : Int) : Int := min (max x lo) hi

theorem clamp_fits {lo hi : Int} (x : Int) (h : lo ≤ hi) : lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi := by
  unfold clamp; omega
theorem clamp_same {lo hi x : Int} (h : lo ≤ x) (g : x ≤ hi) : clamp lo hi x = x := by unfold clamp; omega
/-- No number that fits is nearer. -/
theorem clamp_nearest {lo hi : Int} (x y : Int) (h : lo ≤ y) (g : y ≤ hi) :
    (x - clamp lo hi x).natAbs ≤ (x - y).natAbs := by unfold clamp; omega

/-- After a machine sum of 64 bits that overflowed, the sign of the first number tells the
    end of the range. -/
theorem clamp_add {t a b : Int} (_ : -t ≤ a ∧ a < t) (hb : -t ≤ b ∧ b < t)
    (far : ¬(-t ≤ a + b ∧ a + b < t)) : clamp (-t) (t - 1) (a + b) = if a < 0 then -t else t - 1 := by
  unfold clamp; split <;> omega
theorem clamp_sub {t a b : Int} (_ : -t ≤ a ∧ a < t) (hb : -t ≤ b ∧ b < t)
    (far : ¬(-t ≤ a - b ∧ a - b < t)) : clamp (-t) (t - 1) (a - b) = if a < 0 then -t else t - 1 := by
  unfold clamp; split <;> omega
theorem clamp_mul {t a b : Int} (ht : 0 < t) (far : ¬(-t ≤ a * b ∧ a * b < t)) :
    clamp (-t) (t - 1) (a * b) = if (a < 0 ↔ b < 0) then t - 1 else -t := by
  by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp only [ha, hb, iff_true, iff_false, not_true, if_true, if_false]
  · have := Int.mul_pos_of_neg_of_neg ha hb; unfold clamp; omega
  · have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha) (Int.not_lt.1 hb); unfold clamp; omega
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.not_lt.1 ha) (Int.le_of_lt hb); unfold clamp; omega
  · have := Int.mul_nonneg (Int.not_lt.1 ha) (Int.not_lt.1 hb); unfold clamp; omega

end Numbers
#print axioms Numbers.wrap_fits
#print axioms Numbers.wrap_same
#print axioms Numbers.wrap_differs
#print axioms Numbers.wrap_turns
#print axioms Numbers.wrap_only
#print axioms Numbers.written
#print axioms Numbers.written_unknown
#print axioms Numbers.turn
#print axioms Numbers.wrap_add
#print axioms Numbers.wrap_sub
#print axioms Numbers.wrap_mul
#print axioms Numbers.quotient_differs
#print axioms Numbers.wrap_low
#print axioms Numbers.unsigned
#print axioms Numbers.signed
#print axioms Numbers.u_add
#print axioms Numbers.u_sub
#print axioms Numbers.u_mul
#print axioms Numbers.i_add
#print axioms Numbers.i_sub
#print axioms Numbers.i_mul
#print axioms Numbers.left_out
#print axioms Numbers.calm_loop
#print axioms Numbers.calm_first
#print axioms Numbers.clamp_fits
#print axioms Numbers.clamp_same
#print axioms Numbers.clamp_nearest
#print axioms Numbers.clamp_add
#print axioms Numbers.clamp_sub
#print axioms Numbers.clamp_mul
