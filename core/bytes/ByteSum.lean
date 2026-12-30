import Init

/- Model a block mask as a list of active lanes. A missing lane contributes
   zero even when the comparison would have accepted a zero byte. -/
namespace ByteSum

def total (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => w x + total w xs

def vector (w : Nat → Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, x :: xs => w x + vector w n xs

theorem block (w : Nat → Nat) (n : Nat) (xs : List Nat) :
    vector w n xs + total w (xs.drop n) = total w xs := by
  induction n generalizing xs with
  | zero => simp [vector]
  | succ n ih =>
    cases xs with
    | nil => simp [vector, total]
    | cons x xs =>
      simp [vector, total, Nat.add_assoc, ih]

theorem tail_exact (w : Nat → Nat) (xs : List Nat) (h : xs.length < 64) :
    vector w 64 xs = total w xs := by
  have H : xs.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
  have step := block w 64 xs
  rw [H] at step
  exact step

def run (w : Nat → Nat) : List Nat → List Nat → Nat
  | [], xs => vector w 64 xs
  | width :: ws, xs => vector w width xs + run w ws (xs.drop width)

def capacity : List Nat → Nat
  | [] => 64
  | width :: ws => width + capacity ws

theorem schedule_exact (w : Nat → Nat) (widths xs : List Nat)
    (h : xs.length < capacity widths) : run w widths xs = total w xs := by
  induction widths generalizing xs with
  | nil => exact tail_exact w xs h
  | cons width ws ih =>
    have pos (ys : List Nat) : 0 < capacity ys := by
      induction ys with
      | nil => exact Nat.zero_lt_succ _
      | cons v vs hi => simp only [capacity]; omega
    have hws := pos ws
    simp only [capacity] at h
    have bound : (xs.drop width).length < capacity ws := by
      rw [List.length_drop]
      omega
    rw [run, ih _ bound, block]

theorem safe_sum (w : Nat → Nat) (xs : List Nat)
    (values : ∀ x, x ∈ xs → w x ≤ 255)
    (len : xs.length ≤ 2^32 - 1) : total w xs < 2^64 := by
  have b (ys : List Nat) (bounded : ∀ x, x ∈ ys → w x ≤ 255) :
      total w ys ≤ ys.length * 255 := by
    induction ys with
    | nil => exact Nat.le_refl 0
    | cons x tail ih =>
      have a := bounded x (by simp)
      have d := ih (by intro y hy; exact bounded y (by simp [hy]))
      simp only [total, List.length_cons]
      omega
  have := b xs values
  omega

#print axioms block
#print axioms tail_exact
#print axioms schedule_exact
#print axioms safe_sum
end ByteSum
