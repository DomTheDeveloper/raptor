import Std

/-! The first parameter varies fastest. A row contains exactly the bytes
produced for one argument tuple. The evaluator supplied to the model is
assumed deterministic and successful on the admitted integer box. -/
namespace Raptor.OutputTable

def Valid : List Nat → List Nat → Prop
  | [], [] => True
  | r :: rs, d :: ds => d < r ∧ Valid rs ds
  | _, _ => False

def index : List Nat → List Nat → Nat
  | r :: rs, d :: ds => d + r * index rs ds
  | _, _ => 0

def decode : List Nat → Nat → List Nat
  | [], _ => []
  | r :: rs, i => i % r :: decode rs (i / r)

theorem index_lt {rs ds : List Nat} (h : Valid rs ds) :
    index rs ds < rs.prod := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [Valid, index]
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      change d < r ∧ Valid rs ds at h
      have hm := Nat.mul_le_mul_left r (Nat.succ_le_of_lt (ih h.2))
      rw [Nat.mul_succ] at hm
      rw [index, List.prod_cons]
      omega

theorem decode_index {rs ds : List Nat} (h : Valid rs ds) :
    decode rs (index rs ds) = ds := by
  induction rs generalizing ds with
  | nil => cases ds <;> simp_all [Valid, decode]
  | cons r rs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      change d < r ∧ Valid rs ds at h
      rw [index, decode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h.1, Nat.zero_add, ih h.2]

theorem no_alias {rs a b : List Nat} (ha : Valid rs a) (hb : Valid rs b)
    (he : index rs a = index rs b) : a = b := by
  exact (decode_index ha).symm.trans ((congrArg (decode rs) he).trans (decode_index hb))

theorem cover {rs : List Nat} {i : Nat} (h : i < rs.prod) :
    Valid rs (decode rs i) ∧ index rs (decode rs i) = i := by
  induction rs generalizing i with
  | nil =>
    rw [List.prod_nil] at h
    simp [decode, Valid, index, show i = 0 by omega]
  | cons r rs ih =>
    rw [List.prod_cons] at h
    have hr : r > 0 := by
      apply Nat.pos_of_ne_zero
      intro hn
      simp [hn] at h
    have ht := ih ((Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact h))
    rw [decode, Valid, index, ht.2, Nat.mod_add_div]
    exact ⟨⟨Nat.mod_lt i hr, ht.1⟩, rfl⟩

theorem bounded_row {rs ds : List Nat} (h : Valid rs ds) (cap : rs.prod ≤ 256) :
    index rs ds < 256 ∧ (BitVec.ofNat 8 (index rs ds)).toNat = index rs ds := by
  have hi := Nat.lt_of_lt_of_le (index_lt h) cap
  exact ⟨hi, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]⟩

abbrev Bytes := List UInt8

/-- A row may be a prefix or an interior substring of another row.
Different rows may share bytes. No disjointness premise is required. -/
def Fits (payload row : Bytes) (off len : Nat) : Prop :=
  ∃ pre post : Bytes, payload = pre ++ (row ++ post) ∧ off = pre.length ∧ len = row.length

def slice (payload : Bytes) (off len : Nat) : Bytes := (payload.drop off).take len

theorem slice_eq {payload row : Bytes} {off len : Nat} (h : Fits payload row off len) :
    off + len ≤ payload.length ∧ slice payload off len = row := by
  obtain ⟨pre, post, rfl, rfl, rfl⟩ := h
  constructor
  · rw [List.length_append, List.length_append]
    omega
  · unfold slice
    rw [List.drop_left, List.take_left]

/-- A successful slice comparison yields a witness for the packed row. The
bounds check covers the empty-row case, where equality alone is insufficient. -/
theorem checked_fit {payload row : Bytes} {off : Nat} (hb : off ≤ payload.length)
    (hc : slice payload off row.length = row) :
    Fits payload row off row.length := by
  refine ⟨payload.take off, (payload.drop off).drop row.length, ?_, ?_, rfl⟩
  · have hs := List.take_append_drop row.length (payload.drop off)
    unfold slice at hc
    rw [hc] at hs
    rw [hs, List.take_append_drop]
  · rw [List.length_take, Nat.min_eq_left hb]

theorem append_new (payload row : Bytes) :
    Fits (payload ++ row) row payload.length row.length :=
  ⟨payload, [], by simp, rfl, rfl⟩

theorem append_keeps {payload row : Bytes} {off len : Nat}
    (h : Fits payload row off len) (more : Bytes) :
    Fits (payload ++ more) row off len := by
  obtain ⟨pre, post, rfl, rfl, rfl⟩ := h
  exact ⟨pre, post ++ more, by simp [List.append_assoc], rfl, rfl⟩

theorem reuse_prefix (row rest : Bytes) : Fits (row ++ rest) row 0 row.length :=
  ⟨[], rest, rfl, rfl, rfl⟩

/-- The unsigned offset check also rejects wrapped words below the lower bound. -/
theorem offset_guard (x lo hi : UInt64) (h : lo.toNat ≤ hi.toNat) :
    (x-lo).toNat ≤ hi.toNat-lo.toNat ↔ lo.toNat ≤ x.toNat ∧ x.toNat ≤ hi.toNat := by
  rw [UInt64.toNat_sub]
  have hx := x.toNat_lt
  have hl := lo.toNat_lt
  have hh := hi.toNat_lt
  omega

abbrev Axes := List (Int × Int)

def radices (axes : Axes) : List Nat := axes.map (fun p => (p.2-p.1+1).toNat)

def args : Axes → List Nat → List Int
  | (lo,_) :: rest, d :: ds => (lo + d) :: args rest ds
  | _, _ => []

def guard : Axes → List Int → Option (List Nat)
  | [], [] => some []
  | (lo,hi) :: rest, x :: xs =>
    if lo ≤ x ∧ x ≤ hi then (guard rest xs).map (List.cons (x-lo).toNat) else none
  | _, _ => none

theorem guard_sound {axes : Axes} {xs : List Int} {ds : List Nat}
    (h : guard axes xs = some ds) :
    Valid (radices axes) ds ∧ args axes ds = xs := by
  induction axes generalizing xs ds with
  | nil =>
    cases xs <;> simp [guard] at h
    subst ds
    simp [Valid, radices, args]
  | cons p rest ih =>
    obtain ⟨lo,hi⟩ := p
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [guard] at h
      split at h
      · cases hg : guard rest xs with
        | none => simp [hg] at h
        | some tail =>
          simp [hg] at h
          subst ds
          obtain ⟨hv,ha⟩ := ih hg
          change Valid ((hi-lo+1).toNat :: radices rest) _ ∧ _
          rw [Valid, args, ha]
          exact ⟨⟨by omega, hv⟩, by congr 1; omega⟩
      · contradiction

theorem guard_complete {axes : Axes} {ds : List Nat} (h : Valid (radices axes) ds) :
    guard axes (args axes ds) = some ds := by
  induction axes generalizing ds with
  | nil => cases ds <;> simp_all [Valid, radices, args, guard]
  | cons p rest ih =>
    obtain ⟨lo,hi⟩ := p
    cases ds with
    | nil => contradiction
    | cons d ds =>
      change d < (hi-lo+1).toNat ∧ Valid (radices rest) ds at h
      rw [args, guard, if_pos (by omega), ih h.2]
      simp
      omega

def rows (axes : Axes) (eval : List Int → Bytes) : List Bytes :=
  (List.range (radices axes).prod).map (fun i => eval (args axes (decode (radices axes) i)))

theorem row_lookup {axes : Axes} {xs : List Int} {ds : List Nat}
    (h : guard axes xs = some ds) (eval : List Int → Bytes) :
    (rows axes eval)[index (radices axes) ds]? = some (eval xs) := by
  obtain ⟨hv,ha⟩ := guard_sound h
  rw [rows, List.getElem?_map, List.getElem?_range (index_lt hv), Option.map_some,
      decode_index hv, ha]

structure Packed where
  payload : Bytes
  off : Nat → Nat
  len : Nat → Nat

def Packed.ok (p : Packed) (rs : List Bytes) : Prop :=
  ∀ i row, rs[i]? = some row → Fits p.payload row (p.off i) (p.len i)

/-- The fallback may report failures or other observations. On a miss the
original computation is returned without assuming it successfully emits bytes. -/
def dispatch {α : Type} (axes : Axes) (p : Packed) (emit : Bytes → α)
    (fallback : List Int → α) (xs : List Int) : α :=
  match guard axes xs with
  | none => fallback xs
  | some ds =>
    let i := index (radices axes) ds
    emit (slice p.payload (p.off i) (p.len i))

theorem guarded_fallback {α : Type} (axes : Axes) (p : Packed) (eval : List Int → Bytes)
    (hp : p.ok (rows axes eval)) (emit : Bytes → α) (fallback : List Int → α)
    (hs : ∀ xs ds, guard axes xs = some ds → emit (eval xs) = fallback xs)
    (xs : List Int) : dispatch axes p emit fallback xs = fallback xs := by
  unfold dispatch
  split
  · rfl
  · next ds h =>
    have he := (slice_eq (hp _ _ (row_lookup h eval))).2
    exact (congrArg emit he).trans (hs xs ds h)

theorem partial_guard (x : Int) :
    guard [(0,128)] [x] = some [x.toNat] ↔ 0 ≤ x ∧ x ≤ 128 := by
  simp [guard]

#print axioms no_alias
#print axioms cover
#print axioms bounded_row
#print axioms checked_fit
#print axioms slice_eq
#print axioms offset_guard
#print axioms guard_complete
#print axioms guarded_fallback
end Raptor.OutputTable
