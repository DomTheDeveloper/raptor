import Init
/-
Counting how often each value comes, and then telling each element where it goes: the rules behind
the facts "least" and "most" in src/relations.js. `num k v s n` is how many of the n places from s
on have the key v. An array is a function from places to numbers, and `put a i x` writes x at i.
-/
namespace Places

def num (k : Int → Int) (v s : Int) : Nat → Int
  | 0 => 0
  | n + 1 => num k v s n + if k (s + n) = v then 1 else 0

def put (a : Int → Int) (i x : Int) : Int → Int := fun v => if v = i then x else a v

/-- a[v] is at least the number of places that have the key v. -/
def Least (a k : Int → Int) (lo hi s : Int) (n : Nat) : Prop := ∀ v, lo ≤ v → v < hi → num k v s n ≤ a v

/-- a[v] and that number together are at most cap. -/
def Most (a k : Int → Int) (cap lo hi s : Int) (n : Nat) : Prop := ∀ v, lo ≤ v → v < hi → a v + num k v s n ≤ cap

variable {a k : Int → Int} {cap lo hi s i x v c : Int} {n : Nat}

/-! The number itself. -/

theorem num_floor : 0 ≤ num k v s n := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [num]; split <;> omega

theorem num_most : num k v s n ≤ n := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [num]; split <;> omega

/-- The first place instead of the last. -/
theorem num_first : num k v s (n + 1) = num k v (s + 1) n + if k s = v then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [num]
  | succ n ih =>
    rw [num, ih, num]
    have same : s + 1 + (n : Int) = s + ((n + 1 : Nat) : Int) := by omega
    rw [same]; omega

theorem num_last : num k v s (n + 1) = num k v s n + if k (s + n) = v then 1 else 0 := rfl

/-- A place that has the key is one of them. -/
theorem num_place {j : Nat} (inside : j < n) (own : k (s + j) = v) : 1 ≤ num k v s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [num]; have := num_floor (k := k) (v := v) (s := s) (n := n)
    by_cases last : j = n
    · subst last; simp [own]; omega
    · have := ih (by omega); split <;> omega

/-- A key with something added counts the same elements under another value. -/
theorem num_shift : num (fun j => k j + c) v s n = num k (v - c) s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [num, num, ih]
    by_cases h : k (s + n) + c = v
    · have : k (s + n) = v - c := by omega
      simp [this]
    · have : ¬ k (s + n) = v - c := by omega
      simp [h, this]

/-! How such a fact begins. -/

theorem least_none (floor : ∀ v, lo ≤ v → v < hi → 0 ≤ a v) : Least a k lo hi s 0 := fun v l h => floor v l h

theorem most_none : Most a k cap lo lo s n := fun v l h => by omega

/-! What a put does to it. -/

theorem put_own : put a i x i = x := by simp [put]
theorem put_other (h : v ≠ i) : put a i x v = a v := by simp [put, h]

/-- One more place is counted, and its element of the array went up. -/
theorem least_more (f : Least a k lo hi s n) (own : k (s + n) = i) (up : (lo ≤ i ∧ i < hi) → a i + 1 ≤ x) :
    Least (put a i x) k lo hi s (n + 1) := by
  intro v l h; have old := f v l h; rw [num_last]
  by_cases e : v = i
  · subst e; have := up ⟨l, h⟩; rw [put_own]; simp [own]; omega
  · have : ¬ k (s + n) = v := by omega
    rw [put_other e]; simp [this]; exact old

theorem least_more_first (f : Least a k lo hi (s + 1) n) (own : k s = i) (up : (lo ≤ i ∧ i < hi) → a i + 1 ≤ x) :
    Least (put a i x) k lo hi s (n + 1) := by
  intro v l h; have old := f v l h; rw [num_first]
  by_cases e : v = i
  · subst e; have := up ⟨l, h⟩; rw [put_own]; simp [own]; omega
  · have : ¬ k s = v := by omega
    rw [put_other e]; simp [this]; exact old

theorem least_keep (f : Least a k lo hi s n) (up : (lo ≤ i ∧ i < hi) → a i ≤ x) : Least (put a i x) k lo hi s n := by
  intro v l h; have old := f v l h
  by_cases e : v = i
  · subst e; have := up ⟨l, h⟩; rw [put_own]; omega
  · rw [put_other e]; exact old

/-- One place fewer is counted, and its element of the array went down by 1 at most. -/
theorem least_fewer (f : Least a k lo hi s (n + 1)) (own : k (s + n) = i) (down : a i - 1 ≤ x) : Least (put a i x) k lo hi s n := by
  intro v l h; have old := f v l h; rw [num_last] at old
  by_cases e : v = i
  · subst e; rw [put_own]; simp [own] at old; omega
  · rw [put_other e]; split at old <;> omega

theorem least_fewer_first (f : Least a k lo hi s (n + 1)) (own : k s = i) (down : a i - 1 ≤ x) : Least (put a i x) k lo hi (s + 1) n := by
  intro v l h; have old := f v l h; rw [num_first] at old
  by_cases e : v = i
  · subst e; rw [put_own]; simp [own] at old; omega
  · rw [put_other e]; split at old <;> omega

/-- A put at the edge leaves the rest as it is. -/
theorem least_narrow_first (f : Least a k lo hi s n) : Least (put a lo x) k (lo + 1) hi s n := by
  intro v l h; rw [put_other (by omega)]; exact f v (by omega) h

theorem least_narrow_last (f : Least a k lo (hi + 1) s n) : Least (put a hi x) k lo hi s n := by
  intro v l h; rw [put_other (by omega)]; exact f v l (by omega)

theorem most_keep (f : Most a k cap lo hi s n) (down : (lo ≤ i ∧ i < hi) → x ≤ a i) : Most (put a i x) k cap lo hi s n := by
  intro v l h; have old := f v l h
  by_cases e : v = i
  · subst e; have := down ⟨l, h⟩; rw [put_own]; omega
  · rw [put_other e]; exact old

/-- It may go up by 1 when the place that it was meant for is behind us. -/
theorem most_fewer (f : Most a k cap lo hi s (n + 1)) (own : k (s + n) = i) (up : x ≤ a i + 1) : Most (put a i x) k cap lo hi s n := by
  intro v l h; have old := f v l h; rw [num_last] at old
  by_cases e : v = i
  · subst e; rw [put_own]; simp [own] at old; omega
  · rw [put_other e]; split at old <;> omega

theorem most_fewer_first (f : Most a k cap lo hi s (n + 1)) (own : k s = i) (up : x ≤ a i + 1) : Most (put a i x) k cap lo hi (s + 1) n := by
  intro v l h; have old := f v l h; rw [num_first] at old
  by_cases e : v = i
  · subst e; rw [put_own]; simp [own] at old; omega
  · rw [put_other e]; split at old <;> omega

/-- Any new value will do that leaves room for all that are still to come. -/
theorem most_put (f : Most a k cap lo hi s n) (room : x + num k i s n ≤ cap) : Most (put a i x) k cap lo hi s n := by
  intro v l h
  by_cases e : v = i
  · subst e; rw [put_own]; exact room
  · rw [put_other e]; exact f v l h

theorem most_narrow_first (f : Most a k cap lo hi s n) : Most (put a lo x) k cap (lo + 1) hi s n := by
  intro v l h; rw [put_other (by omega)]; exact f v (by omega) h

theorem most_narrow_last (f : Most a k cap lo (hi + 1) s n) : Most (put a hi x) k cap lo hi s n := by
  intro v l h; rw [put_other (by omega)]; exact f v l (by omega)

/-- What holds for all places holds for a part of them. -/
theorem most_part {lo' hi' : Int} (f : Most a k cap lo hi s n) (l : lo ≤ lo') (h : hi' ≤ hi) : Most a k cap lo' hi' s n :=
  fun v p q => f v (by omega) (by omega)

/-- After a put with no room it still holds for the places before. -/
theorem most_before (f : Most a k cap lo hi s n) (h : i ≤ hi) : Most (put a i x) k cap lo i s n := by
  intro v l m; rw [put_other (by omega)]; exact f v l (by omega)

/-- A new array holds the same everywhere, and n places cannot have a key more than n times. -/
theorem most_new {fill : Int} (room : fill + n ≤ cap) : Most (fun _ => fill) k cap lo hi s n := by
  intro v _ _; have := num_most (k := k) (v := v) (s := s) (n := n); show fill + _ ≤ cap; omega

/-- One place more, if there is room for what goes there. -/
theorem most_stretch (f : Most a k cap lo hi s n) (room : a hi + num k hi s n ≤ cap) : Most a k cap lo (hi + 1) s n := by
  intro v l h
  by_cases e : v = hi
  · subst e; exact room
  · exact f v l (by omega)

/-! The step from counts to places. What came before v and the count of v itself make the next place,
    and it is at most the number of elements. -/

/-- total and what is still to come stay the same together: total += count[v]. -/
theorem together {total rest one : Int} (h : total + rest = cap) : (total + one) + (rest - one) = cap := by omega

/-- So the place of v has room for all elements of that key. -/
theorem room_of {total rest one : Int} (h : total + rest ≤ cap) (part : one ≤ rest) (all : num k v s n ≤ one) : total + num k v s n ≤ cap := by omega

/-! And that is why the places are inside the array. -/

/-- out[pos[x]] = x; pos[x] += 1 -/
theorem forward_inside (f : Most a k cap lo hi s (n + 1)) (own : k s = i) (low : lo ≤ i) (high : i < hi) (floor : 0 ≤ a i) : 0 ≤ a i ∧ a i < cap := by
  have := f i low high; have := num_place (k := k) (v := i) (s := s) (n := n + 1) (j := 0) (by omega) (by simpa using own); omega

/-- count[x] -= 1; out[count[x]] = x -/
theorem backward_inside (f : Least a k lo hi s (n + 1)) (own : k (s + n) = i) (low : lo ≤ i) (high : i < hi) (top : a i ≤ cap) : 0 ≤ a i - 1 ∧ a i - 1 < cap := by
  have := f i low high; have := num_place (k := k) (v := i) (s := s) (n := n + 1) (j := n) (by omega) own; omega

/-! Lists that get an element when its count reaches a number: deg[v] -= 1; if deg[v] == 0: append(queue, v) -/

/-- Of the places that a loop has passed, each is in the list or is one that can still come. -/
theorem passed {trips listed waiting : Int} (h : listed + waiting ≤ trips) (either : (listed' = listed + 1 ∧ waiting' = waiting) ∨ (listed' = listed ∧ waiting' ≤ waiting + 1)) :
    listed' + waiting' ≤ trips + 1 := by omega

/-! A counter that all calls share. If each of i trips takes at most the room of one call, all take i times that. -/
theorem trips_room (used : Nat → Int) (room : Int) (start : used 0 = 0) (step : ∀ i, used (i + 1) ≤ used i + room) (i : Nat) : used i ≤ i * room := by
  induction i with
  | zero => simp [start]
  | succ i ih => have := step i; rw [Int.natCast_succ, Int.add_mul]; omega

/-- row + 1 up to a limit is n - 1 down to 0. -/
theorem upwards {row limit : Nat} (h : row < limit) : (limit - (row + 1)) + 1 = limit - row := by omega

end Places

#print axioms Places.num_floor
#print axioms Places.num_most
#print axioms Places.num_first
#print axioms Places.num_last
#print axioms Places.num_place
#print axioms Places.num_shift
#print axioms Places.least_none
#print axioms Places.most_none
#print axioms Places.put_own
#print axioms Places.put_other
#print axioms Places.least_more
#print axioms Places.least_more_first
#print axioms Places.least_keep
#print axioms Places.least_fewer
#print axioms Places.least_fewer_first
#print axioms Places.least_narrow_first
#print axioms Places.least_narrow_last
#print axioms Places.most_keep
#print axioms Places.most_fewer
#print axioms Places.most_fewer_first
#print axioms Places.most_put
#print axioms Places.most_narrow_first
#print axioms Places.most_narrow_last
#print axioms Places.most_part
#print axioms Places.most_before
#print axioms Places.most_new
#print axioms Places.most_stretch
#print axioms Places.together
#print axioms Places.room_of
#print axioms Places.forward_inside
#print axioms Places.backward_inside
#print axioms Places.passed
#print axioms Places.trips_room
#print axioms Places.upwards
