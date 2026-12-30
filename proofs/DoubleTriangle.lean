import Init

/- Mathematical obligations for the standalone and checked paths. These
   lemmas do not model the parsers, AST matchers, target C++ or CPU. -/
namespace Raptor.DoubleTriangle

-- A read of the previous byte (or flag) can be replaced by a read
-- from the original stream. The seed is observable exactly at index 0.
variable {α σ : Type}

def previous (seed : σ) (input : Nat → α) (save : α → σ) : Nat → σ
  | 0 => seed
  | i+1 => save (input i)

def sequential (seed : σ) (input : Nat → α) (save : α → σ)
    (term : σ → α → Int) : Nat → σ × Int
  | 0 => (seed, 0)
  | i+1 =>
    let (p,s) := sequential seed input save term i
    (save (input i), s + term p (input i))

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => sum f i + f i

theorem shift (seed : σ) (input : Nat → α) (save : α → σ)
    (term : σ → α → Int) (n : Nat) :
    sequential seed input save term n =
      (previous seed input save n, sum (fun i => term (previous seed input save i) (input i)) n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sequential, ih, sum, previous]

theorem split_sum (f : Nat → Int) (off n : Nat) :
    sum f (off + n) = sum f off + sum (fun j => f (off + j)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [Nat.add_succ, sum, ih, sum, Int.add_assoc]

theorem safe_window (lag width i n j : Nat) (start : lag ≤ i)
    (room : i + width ≤ n) (lane : j < width) :
    i - lag + j < n ∧ i + j < n := by omega

theorem chunk_bound (f : Nat → Int) (h : ∀ i, -65535 ≤ f i ∧ f i ≤ 65535)
    (n : Nat) (size : n ≤ 32768) :
    -2147483648 ≤ sum f n ∧ sum f n ≤ 2147483647 := by
  have step : ∀ k : Nat, -(65535 * (k : Int)) ≤ sum f k ∧ sum f k ≤ 65535 * k := by
    intro k
    induction k with
    | zero => simp [sum]
    | succ k ih =>
      have := h k
      rw [sum]
      omega
  have := step n
  omega

-- The table builder must establish each entry for its index. Successful
-- checking of all residues suffices for every allowed nonnegative input.
theorem table_lookup (m n : Nat) (hm : 0 < m) (body : Nat → Int)
    (table : Fin m → Int) (entries : ∀ i : Fin m, table i = body i.val) :
    table ⟨n % m, Nat.mod_lt n hm⟩ = body (n % m) :=
  entries ⟨n % m, Nat.mod_lt n hm⟩

theorem decimal_guard (n d : Nat) (digit : d < 10) :
    n ≤ (9223372036854775807 - d) / 10 ↔ 10 * n + d ≤ 9223372036854775807 := by
  omega

end Raptor.DoubleTriangle
