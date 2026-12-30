import Std

/-!
The native loop checks all complete vectors using a single unsigned OR.
This model covers that check and a signed 32-bit lane of the positive-square
sum. The lane may be any sequence drawn from the checked prefix, so the
bound also applies to each partial sum, for either vector width.
-/
namespace Raptor.GuardedLanes

def Fits (x : Int64) : Prop := -2048 ≤ x.toInt ∧ x.toInt ≤ 2047

/-- The cast and addition use unsigned 64-bit wraparound, including at
    the two signed endpoints. -/
theorem bias_check (x : Int64) : x.toUInt64 + 2048 < 4096 ↔ Fits x := by
  have bits (v : BitVec 64) :
      v + 2048 < 4096 ↔ -2048 ≤ v.toInt ∧ v.toInt ≤ 2047 := by
    rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toInt_eq_toNat_cond,
        show (2048 : BitVec 64).toNat = 2048 by rfl,
        show (4096 : BitVec 64).toNat = 4096 by rfl]
    have bound := v.isLt
    split <;> omega
  exact bits x.toBitVec

theorem or_check (a b : UInt64) :
    (a ||| b) < 4096 ↔ a < 4096 ∧ b < 4096 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_or, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]
  exact ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩,
    fun h => Nat.or_lt_two_pow (n := 12) h.1 h.2⟩

def scan (seen : UInt64) (x : Int64) := seen ||| (x.toUInt64 + 2048)

theorem scan_check (xs : List Int64) (seen : UInt64) :
    xs.foldl scan seen < 4096 ↔ seen < 4096 ∧ ∀ x ∈ xs, Fits x := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, scan, or_check, bias_check]
    simp [and_assoc]

theorem block_check (xs : List Int64) :
    xs.foldl scan 0 < 4096 ↔ ∀ x ∈ xs, Fits x := by
  rw [scan_check, and_iff_right (by decide)]

private theorem square_bounds (z : Int) (h : -2048 ≤ z ∧ z ≤ 2047) :
    0 ≤ z*z ∧ z*z ≤ 4194304 := by
  have bound (n : Int) (lo : 0 ≤ n) (hi : n ≤ 2048) :
      0 ≤ n*n ∧ n*n ≤ 4194304 :=
    ⟨Int.mul_nonneg lo lo, Int.mul_le_mul hi hi lo (by decide)⟩
  by_cases hz : 0 ≤ z
  · exact bound z hz (by omega)
  · rw [← Int.neg_mul_neg z z]
    exact bound (-z) (by omega) (by omega)

/-- The multiplication is safe even on negative lanes that will later
    be masked out. -/
theorem square_exact (x : Int64) (h : Fits x) :
    x.toInt32.toInt = x.toInt ∧
    (x.toInt32 * x.toInt32).toInt = x.toInt * x.toInt := by
  have bounds := square_bounds x.toInt h
  unfold Fits at h
  have cast : x.toInt32.toInt = x.toInt := by
    rw [Int64.toInt_toInt32]
    apply Int.bmod_eq_self_of_le <;> omega
  refine ⟨cast, ?_⟩
  rw [Int32.toInt_mul, cast]
  apply Int.bmod_eq_self_of_le <;> omega

def masked (x : Int64) : Int32 :=
  if 0 < x.toInt32 then x.toInt32 * x.toInt32 else 0

def term (x : Int64) : Int :=
  if 0 < x.toInt then x.toInt * x.toInt else 0

theorem masked_exact (x : Int64) (h : Fits x) :
    (masked x).toInt = term x ∧ 0 ≤ term x ∧ term x ≤ 4194304 := by
  obtain ⟨cast, mul⟩ := square_exact x h
  unfold masked term
  simp only [Int32.lt_iff_toInt_lt, cast, show (0 : Int32).toInt = 0 by rfl]
  split
  · exact ⟨mul, square_bounds _ h⟩
  · exact ⟨rfl, by decide⟩

def step (acc : Int32) (x : Int64) := acc + masked x

/-- Each remaining item reserves room for one worst-case square. -/
theorem accumulate (xs : List Int64) (acc : Int32)
    (good : ∀ x ∈ xs, Fits x) (lo : 0 ≤ acc.toInt)
    (room : acc.toInt + xs.length * 4194304 ≤ 2147483647) :
    (xs.foldl step acc).toInt = acc.toInt + (xs.map term).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨val, bounds⟩ := masked_exact x (good x (by simp))
    rw [List.length_cons] at room
    have next : (step acc x).toInt = acc.toInt + term x := by
      rw [step, Int32.toInt_add, val]
      apply Int.bmod_eq_self_of_le <;> omega
    rw [List.foldl_cons, ih _ (fun y hy => good y (by simp [hy])) (by omega) (by omega),
        next, List.map_cons, List.sum_cons, Int.add_assoc]

theorem filter_sum (xs : List Int64) :
    (xs.map term).sum =
      ((xs.filter (fun x => decide (0 < x.toInt))).map (fun x => x.toInt * x.toInt)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : 0 < x.toInt <;> simp [List.filter_cons, term, h, ih]

/-- A lane containing at most 511 checked values computes exactly the
    mathematical sum of squares of its positive inputs. -/
theorem guarded_lane (block lane : List Int64) (passed : block.foldl scan 0 < 4096)
    (fromBlock : ∀ x ∈ lane, x ∈ block) (size : lane.length ≤ 511) :
    (lane.foldl step 0).toInt =
      ((lane.filter (fun x => decide (0 < x.toInt))).map (fun x => x.toInt * x.toInt)).sum := by
  have good : ∀ x ∈ lane, Fits x := fun x hx =>
    (block_check block).mp passed x (fromBlock x hx)
  rw [accumulate lane 0 good (by decide) (by change (0 : Int) + _ ≤ _; omega),
      filter_sum, show (0 : Int32).toInt = 0 by rfl, Int.zero_add]

end Raptor.GuardedLanes
