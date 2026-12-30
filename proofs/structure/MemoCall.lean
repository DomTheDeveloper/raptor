import Std

/-! Pure calls are keyed by function identity and the complete ordered list of
integer arguments. Only successful return values may be cached. The count
example threads the updated table through both recursive calls. -/
namespace Raptor.MemoCall

abbrev Key := Nat × List Int
abbrev Table (α : Type) := Key → Option α

def Consistent {α : Type} (eval cache : Table α) : Prop :=
  ∀ k v, cache k = some v → eval k = some v

theorem empty_consistent {α : Type} (eval : Table α) :
    Consistent eval (fun _ => none) := by
  intro k v h
  contradiction

def put {α : Type} (cache : Table α) (k : Key) (v : α) : Table α :=
  fun j => if j = k then some v else cache j

theorem put_consistent {α : Type} {eval cache : Table α} {k : Key} {v : α}
    (hc : Consistent eval cache) (hs : eval k = some v) :
    Consistent eval (put cache k v) := by
  intro j w hj
  unfold put at hj
  split at hj
  · subst j
    exact hs.trans hj
  · exact hc _ _ hj

theorem put_other {α : Type} (cache : Table α) (k j : Key) (v : α)
    (h : j.1 ≠ k.1 ∨ j.2 ≠ k.2) : put cache k v j = cache j := by
  have hn : j ≠ k := by intro he; subst j; simp at h
  exact if_neg hn

/-- An insertion may be skipped for any reason, including a full cache. -/
def memo {α : Type} (eval cache : Table α) (k : Key) (retain : Bool) :
    Option α × Table α :=
  match cache k with
  | some v => (some v, cache)
  | none =>
    match eval k with
    | some v => (some v, if retain then put cache k v else cache)
    | none => (none, cache)

theorem memo_correct {α : Type} {eval cache : Table α} (k : Key) (retain : Bool)
    (hc : Consistent eval cache) :
    (memo eval cache k retain).1 = eval k ∧ Consistent eval (memo eval cache k retain).2 := by
  unfold memo
  split
  · next v h => exact ⟨(hc _ _ h).symm, hc⟩
  · split
    · next v h =>
      cases retain
      · exact ⟨h.symm, hc⟩
      · exact ⟨h.symm, put_consistent hc h⟩
    · next h => exact ⟨h.symm, hc⟩

def count (n : Nat) : Nat :=
  if n ≤ 1 then 1 else count (n-1) + count (n/2)
termination_by n
decreasing_by all_goals omega

/-- Tabulation keeps the two concrete kernel reductions tractable. -/
def next (a : Array Nat) (n : Nat) : Nat :=
  if n ≤ 1 then 1 else a.getD (n-1) 0 + a.getD (n/2) 0

def build : Nat → Array Nat
  | 0 => #[]
  | n+1 => let a := build n; a.push (next a n)

theorem build_size (n : Nat) : (build n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

theorem getD_eq (a : Array Nat) (i : Nat) (h : i < a.size) :
    a.getD i 0 = a[i] := by
  unfold Array.getD
  rw [dif_pos h]
  rfl

theorem build_lookup (n i : Nat) (h : i < n) :
    (build n).getD i 0 = count i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [build]
    have hs := build_size n
    rw [getD_eq _ _ (by rw [Array.size_push]; omega)]
    by_cases hi : i < n
    · rw [Array.getElem_push_lt (by omega), ← getD_eq, ih i hi]
    · have hie : i = n := by omega
      subst i
      have eq : ∀ (a : Array Nat) (x : Nat) (j : Nat) (h : j = a.size),
          (a.push x)[j]'(by rw [Array.size_push, h]; omega) = x := by
        intro a x j he
        subst j
        rw [Array.getElem_push_eq]
      rw [eq _ _ _ hs.symm, count]
      unfold next
      split
      · rfl
      · rw [ih _ (by omega), ih _ (by omega)]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem count100 : count 100 = 102829 := by
  rw [← build_lookup 101 100 (by decide)]
  decide +kernel

theorem count200 : count 200 = 3694786 := by
  rw [← build_lookup 201 200 (by decide)]
  decide +kernel

def key (f n : Nat) : Key := (f, [Int.ofNat n])

def cachedCount (f n : Nat) (cache : Table Nat) : Nat × Table Nat :=
  match cache (key f n) with
  | some v => (v, cache)
  | none =>
    if n ≤ 1 then (1, put cache (key f n) 1)
    else
      let a := cachedCount f (n-1) cache
      let b := cachedCount f (n/2) a.2
      (a.1 + b.1, put b.2 (key f n) (a.1 + b.1))
termination_by n
decreasing_by all_goals omega

theorem cachedCount_correct (f : Nat) {eval : Table Nat}
    (hs : ∀ n, eval (key f n) = some (count n))
    (n : Nat) (cache : Table Nat) (hc : Consistent eval cache) :
    (cachedCount f n cache).1 = count n ∧
    Consistent eval (cachedCount f n cache).2 ∧
    (cachedCount f n cache).2 (key f n) = some (count n) := by
  induction n using Nat.strongRecOn generalizing cache with
  | ind n ih =>
    rw [cachedCount]
    split
    · next v h =>
      have hv := Option.some.inj ((hc _ _ h).symm.trans (hs n))
      exact ⟨hv, hc, by simp [h, hv]⟩
    · split
      · next hn =>
        have he : count n = 1 := by rw [count, if_pos hn]
        rw [he]
        exact ⟨rfl, put_consistent hc (by rw [hs, he]), by simp [put]⟩
      · next hn =>
        have ha := ih (n-1) (by omega) cache hc
        have hb := ih (n/2) (by omega) (cachedCount f (n-1) cache).2 ha.2.1
        have he : count n = count (n-1) + count (n/2) := by rw [count, if_neg hn]
        simp only [ha.1, hb.1, ← he]
        exact ⟨trivial, put_consistent hb.2.1 (hs n), by simp [put]⟩

theorem cachedCount_empty (f n : Nat) :
    (cachedCount f n (fun _ => none)).1 = count n := by
  let eval : Table Nat := fun k => some (count (k.2.headD 0).toNat)
  have hs : ∀ i, eval (key f i) = some (count i) := by
    intro i
    rfl
  exact (cachedCount_correct f hs n _ (empty_consistent eval)).1

theorem scaledAddress (x : Nat) (hx : x ≤ 1000000) :
    (BitVec.ofNat 32 (x + 2*x + 0x191ad)).toNat = count 100 + 3*x := by
  rw [BitVec.toNat_ofNat, count100]
  omega

#print axioms memo_correct
#print axioms cachedCount_correct
#print axioms cachedCount_empty
#print axioms count100
#print axioms count200
#print axioms scaledAddress
end Raptor.MemoCall
