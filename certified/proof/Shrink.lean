/- Termination of magnitude-shrinking loops, over the unbounded integers.
   Raptor `/` and `%` truncate toward zero: `Int.tdiv` and `Int.tmod`. -/

/-- `v = e % v` with `v ≠ 0` strictly shrinks `|v|`, whatever `e` is. -/
theorem remainder_shrinks (e v : Int) (h : v ≠ 0) :
    (e.tmod v).natAbs < v.natAbs := by
  rw [Int.natAbs_tmod]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr h)

/-- `v = v / k` with `v ≠ 0` and `k ≥ 2` strictly shrinks `|v|`. -/
theorem quotient_shrinks (v k : Int) (h : v ≠ 0) (hk : 2 ≤ k) :
    (v.tdiv k).natAbs < v.natAbs := by
  rw [Int.natAbs_tdiv]
  exact Nat.div_lt_self (Int.natAbs_pos.mpr h) (by omega)

/-- The accepted loop tests all exclude zero. -/
theorem tests_exclude_zero (v l : Int) :
    (v ≠ 0 → v ≠ 0) ∧ (0 ≤ l → l < v → v ≠ 0) ∧ (0 < l → l ≤ v → v ≠ 0) ∧
    (l ≤ 0 → v < l → v ≠ 0) ∧ (l < 0 → v ≤ l → v ≠ 0) := by
  refine ⟨id, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- Any loop state whose tracked variable strictly shrinks while the test holds
    has no infinite run. `S` includes every other variable of the program. -/
theorem no_infinite_run {S : Type} (v : S → Int) (test : S → Prop) (step : S → S)
    (shrink : ∀ s, test s → (v (step s)).natAbs < (v s).natAbs)
    (run : Nat → S) (next : ∀ n, run (n + 1) = step (run n)) :
    ¬ ∀ n, test (run n) := by
  intro all
  have bound : ∀ n, (v (run n)).natAbs + n ≤ (v (run 0)).natAbs := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := shrink (run n) (all n)
      rw [next n]
      omega
  have := bound ((v (run 0)).natAbs + 1)
  omega

/-- Range facts now used by the checker: a remainder lies between zero and its dividend. -/
theorem remainder_between (a b : Int) :
    min a 0 ≤ a.tmod b ∧ a.tmod b ≤ max a 0 := by
  have hle : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  rcases Int.le_total 0 a with h | h
  · have := Int.tmod_nonneg b h
    omega
  · have h2 : 0 ≤ (-a).tmod b := Int.tmod_nonneg b (by omega)
    rw [Int.neg_tmod] at h2
    omega

/-- A nonnegative value divided by a positive one stays in `[0, a]`. -/
theorem quotient_between (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a.tdiv b ∧ a.tdiv b ≤ a := by
  have h1 := Int.tdiv_nonneg ha (Int.le_of_lt hb)
  have h2 : (a.tdiv b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _
  omega

#print axioms remainder_shrinks
#print axioms quotient_shrinks
#print axioms tests_exclude_zero
#print axioms no_infinite_run
#print axioms remainder_between
#print axioms quotient_between
