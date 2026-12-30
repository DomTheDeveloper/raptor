import Std

/-! The actual nested loop in examples/live/pair-distance.rap, in Int.
This proof uses a telescoping identity independent of the jump algorithm. -/
namespace Raptor.LivePairs

def row (i : Int) : Nat → Int
  | 0 => 0
  | j+1 => row i j + (i - j)*(i - j)

def pairs : Nat → Int
  | 0 => 0
  | n+1 => pairs n + row n n

def cubic (x : Int) := x*(x+1)*(2*x+1)

theorem telescope (i : Int) (j : Nat) :
    6 * row i j = cubic i - cubic (i-j) := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [row, Int.mul_add, ih, Int.natCast_succ]
    unfold cubic
    grind

theorem row_total (n : Nat) : 6 * row n n = cubic n := by
  simpa [cubic] using telescope n n

def numerator (x : Int) := ((x*x - 1)*x)*x

theorem all_pairs (n : Nat) : 12 * pairs n = numerator n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pairs, Int.mul_add, ih, Int.natCast_succ]
    have h := row_total n
    unfold cubic at h
    unfold numerator
    grind

theorem closed (n : Nat) : numerator n / 12 = pairs n := by
  rw [← all_pairs, Int.mul_comm, Int.mul_ediv_cancel _ (by decide)]

theorem at_100000 : pairs 100000 = 8333333332500000000 := by
  rw [← closed]
  decide +kernel

/-- For the concrete emitted arithmetic, the 64-bit partial product and
the widened numerator fit even at the top of the admitted range. -/
theorem widths (n : Nat) (h : n ≤ 100000) :
    n*n*n < 2^63 ∧ n*n*n*n < 2^127 ∧ n*n*n*n/12 < 2^63 := by
  have h2 := Nat.mul_le_mul h h
  have h3 := Nat.mul_le_mul h2 h
  have h4 := Nat.mul_le_mul h3 h
  omega

#print axioms all_pairs
#print axioms closed
#print axioms at_100000
#print axioms widths
def half (x : Int) := x * (x-1) / 2

theorem twice_half (x : Int) : 2 * half x = x * (x-1) := by
  have h : x * (x-1) % 2 = 0 := by
    rw [Int.mul_emod]
    have : x%2 = 0 ∨ (x-1)%2 = 0 := by omega
    rcases this with a | a <;> simp [a]
  unfold half
  omega

/-- Exactly the two consecutive products selected by the compiler. -/
theorem split_numerator (x : Int) : 4 * (half (x+1) * half x) = numerator x := by
  have h : 4 * (half (x+1) * half x) = 2 * half (x+1) * (2 * half x) := by grind
  rw [h, twice_half, twice_half]
  unfold numerator
  grind

theorem split_pairs (n : Nat) :
    half ((n : Int)+1) * half n = 3 * pairs n := by
  have a := split_numerator n
  have b := all_pairs n
  omega

theorem pairs_bound (n : Nat) (h : n ≤ 100000) :
    0 ≤ pairs n ∧ pairs n < 9223372036854775808 := by
  have hn : 0 ≤ (n : Int) := by omega
  have h2 : 0 ≤ (n : Int)*n := Int.mul_nonneg hn hn
  have hi : (n : Int)*n ≤ 10000000000 := by
    have hi' : n*n ≤ 100000*100000 := Nat.mul_le_mul h h
    omega
  have h4 : ((n : Int)*n)*(n*n) ≤ 10000000000*10000000000 := by
    exact Int.mul_le_mul hi hi h2 (by decide)
  have ha : 12 * pairs n = ((n : Int)*n)*(n*n) - (n : Int)*n := by
    rw [all_pairs, numerator]
    grind
  have hp : (n : Int)*n ≤ ((n : Int)*n)*(n*n) := by
    by_cases hz : (n : Int)*n = 0
    · rw [hz]; simp
    · have h1 : 1 ≤ (n : Int)*n := by omega
      have hh := Int.mul_le_mul_of_nonneg_left h1 h2
      simpa using hh
  omega

theorem halves_fit (n : Nat) (h : n ≤ 100000) :
    0 ≤ (n : Int)*(n-1) ∧ (n : Int)*(n-1) < 2^64 ∧
    0 ≤ ((n : Int)+1)*n ∧ ((n : Int)+1)*n < 2^64 := by
  have h2 : n*n ≤ 100000*100000 := Nat.mul_le_mul h h
  have hn : n ≤ n*n := by
    cases n with
    | zero => simp
    | succ n => exact Nat.le_mul_of_pos_left _ (by omega)
  rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.one_mul]
  omega

theorem split_word (n : Nat) (h : n ≤ 100000) :
    (half ((n : Int)+1) * half n * 12297829382473034411) % 2^64 = pairs n := by
  rw [split_pairs, Int.mul_comm 3, Int.mul_assoc,
      Int.mul_emod (pairs n) (3 * 12297829382473034411)]
  have inv : (3 * 12297829382473034411 : Int) % 2^64 = 1 := by decide
  rw [inv, Int.mul_one, Int.emod_emod]
  obtain ⟨lo,hi⟩ := pairs_bound n h
  exact Int.emod_eq_of_lt lo (by omega)

/-- The adjacent factors share a triangular number. -/
theorem adjacent_half (x : Int) : half (x+1) - x = half x := by
  have a := twice_half (x+1)
  have b := twice_half x
  grind

/-- Unsigned subtraction recovers the second half on the legal range. -/
theorem adjacent_word (n : Nat) (h : n ≤ 100000) :
    (half ((n : Int)+1) * ((half ((n : Int)+1) - n) % 2^64) *
      12297829382473034411) % 2^64 = pairs n := by
  rw [adjacent_half]
  have hh := halves_fit n h
  have ht := twice_half n
  rw [Int.emod_eq_of_lt (a := half n) (by omega) (by omega)]
  exact split_word n h

#print axioms adjacent_word
#print axioms split_word
#print axioms halves_fit
end Raptor.LivePairs
