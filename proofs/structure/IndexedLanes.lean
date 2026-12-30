import Std
/-! Source indices and safe loads for normalized indexed AVX2 loops.
Widths 4, 8 and 16 are instances of these quantified laws. -/
namespace Raptor.IndexedLanes

theorem fullLoad (n width block lane secondary : Nat)
    (_hw : 0 < width) (hb : block < n/width) (hl : lane < width)
    (hs : n ≤ secondary) :
    block*width+lane < n ∧ block*width+lane < secondary := by
  have h₁ := Nat.mul_le_mul_right width (show block+1 ≤ n/width by omega)
  have h₂ := Nat.div_mul_le_self n width
  rw [Nat.add_mul, Nat.one_mul] at h₁
  omega

theorem scalarTail (n width j secondary : Nat)
    (h : j < n%width) (hs : n ≤ secondary) :
    n/width*width+j < n ∧ n/width*width+j < secondary := by
  have eq := Nat.div_add_mod n width
  rw [Nat.mul_comm width] at eq
  omega

theorem cover (n width i : Nat) (hw : 0 < width) (hi : i < n) :
    (∃ b j, b < n/width ∧ j < width ∧ i = b*width+j) ∨
    (∃ j, j < n%width ∧ i = n/width*width+j) := by
  by_cases h : i < n/width*width
  · left
    refine ⟨i/width, i%width, (Nat.div_lt_iff_lt_mul hw).2 h, Nat.mod_lt _ hw, ?_⟩
    have eq := Nat.div_add_mod i width
    rw [Nat.mul_comm width] at eq
    omega
  · right
    refine ⟨i-n/width*width, ?_, by omega⟩
    have eq := Nat.div_add_mod n width
    rw [Nat.mul_comm width] at eq
    omega

theorem fullUnique (width b c j k : Nat) (hw : 0 < width)
    (hj : j < width) (hk : k < width) (h : b*width+j = c*width+k) :
    b = c ∧ j = k := by
  have eb : (b*width+j)/width = b := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj]
    omega
  have ec : (c*width+k)/width = c := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk]
    omega
  rw [h, ec] at eb
  subst c
  omega

theorem disjoint (n width b j k : Nat)
    (_hw : 0 < width) (hb : b < n/width) (hj : j < width) :
    b*width+j ≠ n/width*width+k := by
  have h := Nat.mul_le_mul_right width (show b+1 ≤ n/width by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem blockStop (cursor n width blocks : Nat)
    (hc : cursor ≤ n) (hb : blocks ≤ (n-cursor)/width) :
    cursor+width*blocks ≤ n := by
  have h := Nat.mul_le_mul_left width hb
  have h' := Nat.div_mul_le_self (n-cursor) width
  rw [Nat.mul_comm _ width] at h'
  omega

theorem allStreams (n width block lane : Nat) (length : Nat → Nat)
    (used : Nat → Prop) (guard : ∀ k, used k → n ≤ length k)
    (hw : 0 < width) (hb : block < n/width) (hl : lane < width) :
    ∀ k, used k → block*width+lane < length k :=
  fun k hk => (fullLoad n width block lane (length k) hw hb hl (guard k hk)).2

theorem sumFits (xs : List Int) (bound seed : Int)
    (h : ∀ x ∈ xs, -bound ≤ x ∧ x ≤ bound) :
    seed - (xs.length:Int)*bound ≤ xs.foldl (·+·) seed ∧
      xs.foldl (·+·) seed ≤ seed + (xs.length:Int)*bound := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hr := ih (seed+x) (fun y hy => h y (by simp [hy]))
    simp only [List.foldl_cons, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem fourLanePrefixExact (xs : List Int) (bound : Int)
    (h : ∀ x ∈ xs, -bound ≤ x ∧ x ≤ bound)
    (flush : (xs.length : Int)*bound ≤ 2^63-1) :
    (BitVec.ofInt 64 (xs.foldl (·+·) 0)).toInt = xs.foldl (·+·) 0 := by
  have h' := sumFits xs bound 0 h
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem independent {ι : Type} (indices : List Nat) (seed : ι → Int)
    (step : ι → Int → Nat → Int) (i : ι) :
    (indices.foldl (fun accum j k => step k (accum k) j) seed) i =
      indices.foldl (step i) (seed i) := by
  induction indices generalizing seed with
  | nil => rfl
  | cons j js ih => exact ih _

end Raptor.IndexedLanes
#print axioms Raptor.IndexedLanes.cover
#print axioms Raptor.IndexedLanes.fullUnique
#print axioms Raptor.IndexedLanes.allStreams
#print axioms Raptor.IndexedLanes.fourLanePrefixExact
#print axioms Raptor.IndexedLanes.independent
