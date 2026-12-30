import Theory
/-
What theory.js and least.js use about primes, proved here from nothing but Lean itself:
  primes_high    at most 6 * n / digits(n) of the numbers up to n are prime (Chebyshev)
  primes_low     and at least (2^k - 1) / k of those up to 2^k
  primes_window  enough of them lie between n / 16 and n
  bertrand       there is a prime between m and 2 * m, by Erdős's proof
-/
namespace Theory

theorem Prime.pos {p : Nat} (h : Prime p) : 0 < p := by have := h.1; omega
theorem Prime.coprime {p a : Nat} (h : Prime p) (no : ¬ p ∣ a) : Nat.Coprime p a := by
  have d := Nat.gcd_dvd_left p a; have e := Nat.gcd_dvd_right p a
  have pos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left _ h.pos
  rcases Nat.lt_or_ge (Nat.gcd p a) 2 with l | g
  · show Nat.gcd p a = 1; omega
  · rw [h.2 _ g d] at e; exact absurd e no
theorem Prime.split {p a b : Nat} (h : Prime p) (d : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases c : p ∣ a
  · exact .inl c
  · exact .inr ((h.coprime c).dvd_of_dvd_mul_left d)
theorem Prime.pow_split {p a b : Nat} (h : Prime p) (j : Nat) (no : ¬ p ∣ a) (d : p^j ∣ a*b) : p^j ∣ b :=
  ((h.coprime no).pow_left j).dvd_of_dvd_mul_left d
theorem Prime.of_pow {p a : Nat} (h : Prime p) : ∀ j, p ∣ a^j → p ∣ a
  | 0, d => by rw [Nat.pow_zero] at d; have := Nat.le_of_dvd Nat.one_pos d; have := h.1; omega
  | j+1, d => by rw [Nat.pow_succ] at d; exact (h.split d).elim (h.of_pow j) id
theorem Prime.eq {p q : Nat} (h : Prime p) (g : Prime q) (d : p ∣ q) : p = q := g.2 p h.1 d
theorem small (j : Nat) : j < 2^j := Nat.lt_two_pow_self
theorem Prime.big {p : Nat} (h : Prime p) (j : Nat) : j < p^j := Nat.lt_of_lt_of_le (small j) (Nat.pow_le_pow_left h.1 j)

/-- A number divides another one if each of its prime powers does. -/
theorem by_powers {k Q : Nat} (pos : 0 < k) (h : ∀ p j, Prime p → p^j ∣ k → p^j ∣ Q) : k ∣ Q := by
  obtain ⟨k', e⟩ := Nat.gcd_dvd_left k Q
  have gp : 0 < Nat.gcd k Q := Nat.gcd_pos_of_pos_left _ pos
  rcases Nat.lt_or_ge k' 2 with l | g
  · have : k' = 1 := by
      rcases (by omega : k' = 0 ∨ k' = 1) with z | o
      · rw [z] at e; omega
      · exact o
    rw [this, Nat.mul_one] at e; rw [e]; exact Nat.gcd_dvd_right k Q
  · obtain ⟨p, hp, d⟩ := has_prime k' g
    have all : ∀ j, p^j ∣ Nat.gcd k Q := by
      intro j; induction j with
      | zero => exact Nat.one_dvd _
      | succ j ih =>
        have : p^(j+1) ∣ k := by
          have x := Nat.mul_dvd_mul ih d; rw [← e] at x; rw [Nat.pow_succ]; exact x
        exact Nat.dvd_gcd this (h p _ hp this)
    have := Nat.le_of_dvd gp (all (Nat.gcd k Q)); have := hp.big (Nat.gcd k Q); omega

/-- Is n prime, by trial division? -/
def isp (n : Nat) : Bool := decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || n % d != 0
theorem isp_iff (n : Nat) : isp n = true ↔ Prime n := by
  simp only [isp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨two, all⟩; refine ⟨two, fun d hd dv => ?_⟩
    have le := Nat.le_of_dvd (by omega) dv
    rcases Nat.lt_or_ge d n with l | g
    · rcases all d l with a | a
      · omega
      · exact absurd (Nat.mod_eq_zero_of_dvd dv) a
    · omega
  · rintro ⟨two, all⟩; refine ⟨two, fun d l => ?_⟩
    rcases Nat.lt_or_ge d 2 with a | a
    · exact .inl a
    · exact .inr fun z => by have := all d a (Nat.dvd_of_mod_eq_zero z); omega

/-- How many primes there are up to n. -/
def primes : Nat → Nat | 0 => 0 | n+1 => primes n + if isp (n+1) then 1 else 0
/-- The product of f(p) for all primes p up to n. -/
def over (f : Nat → Nat) : Nat → Nat | 0 => 1 | n+1 => if isp (n+1) then over f n * f (n+1) else over f n
theorem over_pos {f : Nat → Nat} (h : ∀ p, 0 < f p) (n : Nat) : 0 < over f n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [over]; split; exact Nat.mul_pos ih (h _); exact ih
theorem over_mul (f g : Nat → Nat) (n : Nat) : over (fun p => f p * g p) n = over f n * over g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [over]; split; rw [ih]; ac_rfl; exact ih
theorem over_dvd (f : Nat → Nat) (n p : Nat) (h : Prime p) (le : p ≤ n) : f p ∣ over f n := by
  induction n with
  | zero => have := h.1; omega
  | succ n ih =>
    rw [over]; by_cases e : p = n+1
    · subst e; rw [if_pos ((isp_iff _).2 h)]; exact Nat.dvd_mul_left _ _
    · have := ih (by omega); split; exact Nat.dvd_trans this (Nat.dvd_mul_right _ _); exact this
theorem dvd_over (e : Nat → Nat) (n p : Nat) (h : Prime p) (d : p ∣ over (fun q => q^e q) n) : p ≤ n := by
  induction n with
  | zero => rw [over] at d; have := Nat.le_of_dvd Nat.one_pos d; have := h.1; omega
  | succ n ih =>
    rw [over] at d; split at d
    · next q => rcases h.split d with a | a
                · have := ih a; omega
                · have := h.eq ((isp_iff _).1 q) (h.of_pow _ a); omega
    · have := ih d; omega
/-- Powers of different primes divide a number together if each one does. -/
theorem over_dvd_of (e : Nat → Nat) (n X : Nat) (h : ∀ p, p ≤ n → Prime p → p^e p ∣ X) : over (fun q => q^e q) n ∣ X := by
  induction n with
  | zero => exact Nat.one_dvd _
  | succ n ih =>
    have d := ih fun p a b => h p (by omega) b
    rw [over]; split
    · next q =>
      have q := (isp_iff _).1 q
      have no : ¬ (n+1) ∣ over (fun q => q^e q) n := fun a => by have := dvd_over e n _ q a; omega
      exact (Nat.Coprime.pow_left _ (q.coprime no)).symm.mul_dvd_of_dvd_of_dvd d (h _ (by omega) q)
    · exact d
theorem over_le (f : Nat → Nat) (b n : Nat) (h : ∀ p, p ≤ n → f p ≤ b) : over f n ≤ b^primes n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih fun p a => h p (by omega)
    rw [over, primes]; split
    · rw [Nat.pow_succ]; exact Nat.mul_le_mul this (h _ (by omega))
    · exact this
theorem primes_mono {a b : Nat} (h : a ≤ b) : primes a ≤ primes b := by
  induction h with | refl => exact Nat.le_refl _ | step _ ih => rw [primes]; omega
theorem primes_le (n : Nat) : primes n ≤ n := by
  induction n with | zero => exact Nat.le_refl _ | succ n ih => rw [primes]; split <;> omega

-- Binomial coefficients.
theorem choose_fact (a b : Nat) : choose (a+b) a * (fact a * fact b) = fact (a+b) := by
  induction a generalizing b with
  | zero => simp [choose, fact]
  | succ a iha =>
    induction b with
    | zero => simp [choose_self, fact]
    | succ b ihb =>
      have x := iha (b+1); have y := ihb
      have e : a+1+(b+1) = (a+(b+1))+1 := by omega
      have e' : a+1+b = a+(b+1) := by omega
      rw [e'] at y; rw [e, choose, Nat.add_mul]
      have p : choose (a+(b+1)) a * (fact (a+1) * fact (b+1)) = (a+1) * fact (a+(b+1)) := by rw [← x]; simp only [fact]; ac_rfl
      have q : choose (a+(b+1)) (a+1) * (fact (a+1) * fact (b+1)) = (b+1) * fact (a+(b+1)) := by rw [← y]; simp only [fact]; ac_rfl
      rw [p, q, ← Nat.add_mul, fact]; congr 1; try omega
theorem choose_pair (n k : Nat) : choose (n+1) k + choose (n+1) (k+1) ≤ 2^(n+1) := by
  induction n generalizing k with
  | zero => match k with | 0 => decide | 1 => decide | k+2 => simp [choose]
  | succ n ih =>
    rw [Nat.pow_succ]
    match k with
    | 0 => have := ih 0; have a : choose (n+1+1) 0 = 1 := rfl; have b : choose (n+1) 0 = 1 := rfl
           have := choose_next (n+1) 0; have := Nat.one_le_two_pow (n := n+1); omega
    | k+1 => have := ih k; have := ih (k+1); have := choose_next (n+1) k; have := choose_next (n+1) (k+1); omega
theorem absorb (n : Nat) : ∀ k, (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n with
  | zero => intro k; match k with | 0 => rfl | k+1 => simp [choose]
  | succ n ih =>
    intro k; match k with
    | 0 => have := ih 0; have a := choose_next (n+1) 0; simp only [choose] at *; omega
    | k+1 =>
      have x := ih k; have y := ih (k+1); have a := choose_next (n+1) (k+1); have b := choose_next n k
      rw [a, Nat.mul_add, y, b, Nat.mul_add, Nat.mul_add (n+1+1)]; rw [b, Nat.mul_add] at x
      have : (k+1+1) * choose n k = (k+1)*choose n k + choose n k := by rw [Nat.succ_mul]
      have : (k+1+1) * choose n (k+1) = (k+1)*choose n (k+1) + choose n (k+1) := by rw [Nat.succ_mul]
      have : (n+1+1) * choose n k = (n+1)*choose n k + choose n k := by rw [Nat.succ_mul]
      have : (n+1+1) * choose n (k+1) = (n+1)*choose n (k+1) + choose n (k+1) := by rw [Nat.succ_mul]
      omega
theorem absorb_low (r k : Nat) : (r+1) * choose (k+r+1) k = (k+r+1) * choose (k+r) k := by
  match k with
  | 0 => simp [choose]
  | k+1 =>
    have x := absorb (k+1+r) k; have a := choose_next (k+1+r) k; have y := absorb (k+1+r) (k+1)
    have b := choose_next (k+1+r) (k+1)
    have x' : (k+1) * choose (k+1+r) k + (k+1) * choose (k+1+r) (k+1) = (k+1+r+1) * choose (k+1+r) k := by rw [← Nat.mul_add, ← a, x]
    have s : (k+1+r+1) * choose (k+1+r) k = (k+1) * choose (k+1+r) k + (r+1) * choose (k+1+r) k := by rw [← Nat.add_mul]; congr 1; try omega
    have t : (k+1+r+1) * choose (k+1+r) (k+1) = (k+1) * choose (k+1+r) (k+1) + (r+1) * choose (k+1+r) (k+1) := by rw [← Nat.add_mul]; congr 1; try omega
    rw [a, Nat.mul_add]; omega

/-- The central coefficient is at most 4^m, and at least 4^m / (2m). -/
theorem central_le (m : Nat) : choose (2*m) m ≤ 4^m := by
  rcases m with _ | m
  · decide
  · have := choose_pair (2*m+1) (m+1)
    rw [show (4:Nat) = 2^2 from rfl, ← Nat.pow_mul]; have e : 2*(m+1) = 2*m+1+1 := by omega
    rw [e]; omega
theorem central_next (m : Nat) : (m+1) * choose (2*(m+1)) (m+1) = 2 * ((2*m+1) * choose (2*m) m) := by
  have x := absorb (2*m+1) m; have y := absorb_low m m
  rw [show 2*(m+1) = 2*m+1+1 by omega, x]
  rw [show m+m+1 = 2*m+1 by omega, show m+m = 2*m by omega] at y
  rw [show 2*m+1+1 = 2*(m+1) by omega, Nat.mul_assoc, y]
theorem central_ge (m : Nat) : 4^(m+1) ≤ 2*(m+1) * choose (2*(m+1)) (m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have x := central_next (m+1)
    have : 2*(m+1+1) * choose (2*(m+1+1)) (m+1+1) = 4 * ((2*(m+1)+1) * choose (2*(m+1)) (m+1)) := by
      rw [Nat.mul_assoc, x, ← Nat.mul_assoc]
    rw [this, Nat.pow_succ, Nat.mul_comm]; apply Nat.mul_le_mul_left
    exact Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))

/-- The least common multiple of 1, 2, ..., n. -/
def common : Nat → Nat | 0 => 1 | n+1 => Nat.lcm (common n) (n+1)
theorem common_pos (n : Nat) : 0 < common n := by
  induction n with | zero => exact Nat.one_pos | succ n ih => exact Nat.lcm_pos ih (by omega)
theorem common_dvd (n X : Nat) (h : ∀ k, 1 ≤ k → k ≤ n → k ∣ X) : common n ∣ X := by
  induction n with
  | zero => exact Nat.one_dvd _
  | succ n ih => exact Nat.lcm_dvd (ih fun k a b => h k a (by omega)) (h _ (by omega) (by omega))
theorem choose_pos (n : Nat) : ∀ k, k ≤ n → 0 < choose n k := by
  induction n with
  | zero => intro k h; have : k = 0 := by omega
            subst this; decide
  | succ n ih => intro k h; match k with | 0 => exact Nat.one_pos | k+1 => rw [choose_next]; have := ih k (by omega); omega
/-- The harmonic triangle of Leibniz: 1/c = 1/a - 1/b. If a and b divide D, so does c. -/
theorem leibniz {a b c D : Nat} (pa : 0 < a) (pb : 0 < b) (e : a*b + c*a = c*b) (da : a ∣ D) (db : b ∣ D) : c ∣ D := by
  obtain ⟨u, hu⟩ := da; obtain ⟨v, hv⟩ := db
  refine ⟨u - v, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pa pb)
  have x : a*b*(c*(u-v)) = c*b*(a*u) - c*a*(b*v) := by
    rw [Nat.mul_sub, Nat.mul_sub]; congr 1 <;> ac_rfl
  rw [x, ← hu, ← hv, ← e, Nat.add_mul]; omega
theorem row_dvd (k : Nat) : ∀ n, k ≤ n → (n+1) * choose n k ∣ common (n+1) := by
  induction k with
  | zero => intro n _; simp only [choose, Nat.mul_one]; exact Nat.dvd_lcm_right _ _
  | succ k ih =>
    intro n h; obtain ⟨r, e⟩ : ∃ r, n = k+r+1 := ⟨n-k-1, by omega⟩
    subst e
    have da := Nat.dvd_trans (ih (k+r) (by omega)) (Nat.dvd_lcm_left (common (k+r+1)) (k+r+1+1)); have db := ih (k+r+1) (by omega)
    have x := absorb_low r k; have y := absorb (k+r) k
    refine leibniz (Nat.mul_pos (by omega) (choose_pos _ _ (by omega))) (Nat.mul_pos (by omega) (choose_pos _ _ (by omega))) ?_ da db
    generalize choose (k+r+1) k = P at *; generalize choose (k+r+1) (k+1) = Q at *
    generalize (k+r+1) * choose (k+r) k = A at *
    have s : A*P = (k+1)*(P*Q) := by rw [← y]; ac_rfl
    have t : A*Q = (r+1)*(P*Q) := by rw [← x]; ac_rfl
    have l : A*((k+r+1+1)*P) = (k+r+1+1)*(A*P) := by ac_rfl
    have m : (k+r+1+1)*Q*A = (k+r+1+1)*(A*Q) := by ac_rfl
    have n : (k+r+1+1)*Q*((k+r+1+1)*P) = (k+r+1+1)*((k+r+1+1)*(P*Q)) := by ac_rfl
    rw [l, m, n, s, t, ← Nat.mul_add, ← Nat.add_mul]; congr 2; try omega
theorem central_dvd (m : Nat) : (m+1) * choose (2*(m+1)) (m+1) ∣ common (2*(m+1)) := by
  have x := row_dvd m (2*m+1) (by omega); have y := absorb (2*m+1) m
  rw [show 2*(m+1) = 2*m+1+1 by omega, y]; exact x

/-- The largest exponent with p^e at most n. -/
def high (p n : Nat) : Nat → Nat | 0 => 0 | j+1 => if p^(j+1) ≤ n then j+1 else high p n j
theorem high_le (p n : Nat) (h : 1 ≤ n) : ∀ j, p^high p n j ≤ n
  | 0 => h
  | j+1 => by rw [high]; split; assumption; exact high_le p n h j
theorem high_ge (p n i : Nat) (h : p^i ≤ n) : ∀ j, i ≤ j → i ≤ high p n j
  | 0, l => by omega
  | j+1, l => by
    rw [high]; split
    · exact l
    · next no => exact high_ge p n i h j (by rcases Nat.lt_or_ge i (j+1) with a | a; omega; exact absurd (by rw [show j+1 = i by omega]; exact h) no)
/-- p^e, where e is the largest exponent with p^e at most n. -/
def tall (n p : Nat) : Nat := p^high p n n
theorem tall_dvd (n p j : Nat) (hp : Prime p) (h : p^j ≤ n) : p^j ∣ tall n p :=
  Nat.pow_dvd_pow p (high_ge p n j h n (by have := hp.big j; omega))
theorem common_le (n : Nat) (h : 1 ≤ n) : common n ≤ n^primes n := by
  have pos : 0 < over (tall n) n := by
    apply Nat.pos_of_ne_zero; intro z
    have : ∀ m, over (tall n) m ≠ 0 := by
      intro m; induction m with
      | zero => exact Nat.one_ne_zero
      | succ m ih => rw [over]; split
                     · exact Nat.mul_ne_zero ih (Nat.ne_of_gt (Nat.pow_pos (by omega)))
                     · exact ih
    exact this n z
  refine Nat.le_trans (Nat.le_of_dvd pos (common_dvd n _ fun k a b => by_powers a fun p j hp d => ?_)) (over_le _ n n fun p _ => high_le p n h n)
  have le := Nat.le_of_dvd a d
  rcases j with _ | j
  · exact Nat.one_dvd _
  · have : p ≤ n := Nat.le_trans (by have := Nat.pow_le_pow_right hp.pos (show 1 ≤ j+1 by omega); rw [Nat.pow_one] at this; exact this) (Nat.le_trans le b)
    exact Nat.dvd_trans (tall_dvd n p (j+1) hp (Nat.le_trans le b)) (over_dvd _ n p hp this)
/-- Chebyshev, from below: 2^k <= 1 + k * primes(2^k). -/
theorem primes_low (k : Nat) : 2^(k+1) ≤ 1 + (k+1) * primes (2^(k+1)) := by
  obtain ⟨m, e⟩ : ∃ m, 2^k = m+1 := ⟨2^k-1, by have := Nat.one_le_two_pow (n := k); omega⟩
  have two : 2^(k+1) = 2*(m+1) := by rw [Nat.pow_succ, e]; omega
  have a := central_ge m; have b := Nat.le_of_dvd (common_pos _) (central_dvd m); have c := common_le (2*(m+1)) (by omega)
  have : 4^(m+1) ≤ 2 * (2*(m+1))^primes (2*(m+1)) := by
    rw [Nat.mul_assoc] at a; exact Nat.le_trans a (Nat.mul_le_mul_left 2 (Nat.le_trans b c))
  rw [← two, show (4:Nat) = 2^2 from rfl, ← Nat.pow_mul, ← two, ← Nat.pow_mul] at this
  rw [Nat.mul_comm 2, ← Nat.pow_succ] at this
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 this; omega

theorem fact_no {p : Nat} (hp : Prime p) : ∀ n, n < p → ¬ p ∣ fact n
  | 0, _ => fun d => by have := Nat.le_of_dvd Nat.one_pos d; have := hp.1; omega
  | n+1, l => fun d => (hp.split d).elim (fun a => by have := Nat.le_of_dvd (by omega) a; omega) (fact_no hp n (by omega))
/-- The primes above a, one by one, and 1 for the others. -/
def above (a : Nat) (q : Nat) : Nat := q^(if a < q then 1 else 0)
theorem above_yes {a q : Nat} (h : a < q) : above a q = q := by rw [above, if_pos h, Nat.pow_one]
theorem above_no {a q : Nat} (h : ¬ a < q) : above a q = 1 := by rw [above, if_neg h, Nat.pow_zero]
theorem over_stop (f : Nat → Nat) (s d : Nat) (h : ∀ p, s < p → f p = 1) : over f (s+d) = over f s := by
  induction d with
  | zero => rfl
  | succ d ih => rw [show s+(d+1) = s+d+1 from rfl, over, h _ (by omega), ih, Nat.mul_one]; split <;> rfl
theorem over_none (f : Nat → Nat) (s : Nat) (h : ∀ p, p ≤ s → f p = 1) : over f s = 1 := by
  induction s with
  | zero => rfl
  | succ s ih => rw [over, h _ (Nat.le_refl _), ih fun p a => h p (by omega)]; split <;> rfl
theorem over_cut (a d : Nat) : over (fun q => q) (a+d) = over (fun q => q) a * over (above a) (a+d) := by
  induction d with
  | zero => rw [Nat.add_zero, over_none (above a) a fun p h => above_no (by omega), Nat.mul_one]
  | succ d ih =>
    rw [show a+(d+1) = a+d+1 from rfl, over, over, above_yes (by omega), ih]; split
    · rw [Nat.mul_assoc]
    · rfl
theorem above_dvd (a n X : Nat) (h : ∀ p, a < p → p ≤ n → Prime p → p ∣ X) : over (above a) n ∣ X :=
  over_dvd_of (fun q => if a < q then 1 else 0) n X fun p le hp => by
    by_cases c : a < p
    · simp only [c, if_true, Nat.pow_one]; exact h p c le hp
    · simp only [c, if_false, Nat.pow_zero]; exact Nat.one_dvd _
theorem above_ge (a d : Nat) : a^primes (a+d) ≤ over (above a) (a+d) * a^primes a := by
  induction d with
  | zero => rw [Nat.add_zero, over_none (above a) a fun p h => above_no (by omega), Nat.one_mul]; exact Nat.le_refl _
  | succ d ih =>
    rw [show a+(d+1) = a+d+1 from rfl, over, primes, above_yes (by omega)]; split
    · rw [Nat.pow_succ, Nat.mul_right_comm]; exact Nat.mul_le_mul ih (by omega)
    · exact ih
theorem central_primes (m p : Nat) (a : m < p) (b : p ≤ 2*m) (hp : Prime p) : p ∣ choose (2*m) m := by
  have e := choose_fact m m; rw [← Nat.two_mul] at e
  have d := fact_dvd (2*m) p hp.pos b; rw [← e] at d
  exact (hp.split d).elim id fun d => (hp.split d).elim (fun x => absurd x (fact_no hp m a)) (fun x => absurd x (fact_no hp m a))
/-- Chebyshev, from above: k * primes(2^k) <= 3 * 2^k. -/
theorem primes_step (k : Nat) : k * primes (2^(k+1)) ≤ k * primes (2^k) + 2^(k+1) := by
  have a := above_ge (2^k) (2^k); rw [← Nat.two_mul] at a
  have b := Nat.le_of_dvd (choose_pos _ _ (by omega)) (above_dvd (2^k) (2*2^k) _ fun p x y z => central_primes (2^k) p x y z)
  have c := Nat.le_trans a (Nat.mul_le_mul_right _ (Nat.le_trans b (central_le _)))
  rw [show (4:Nat) = 2^2 from rfl, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_succ'] at c
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 c; rw [Nat.pow_succ'] at *; omega
theorem primes_up (k : Nat) : k * primes (2^k) ≤ 3 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 5 with l | g
    · match k, l with
      | 0, _ => decide
      | 1, _ => decide
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide +kernel
    · have x := primes_step k; have five : 5 * primes (2^(k+1)) ≤ k * primes (2^(k+1)) := Nat.mul_le_mul_right _ g
      rw [Nat.succ_mul]; rw [Nat.pow_succ] at *; omega
/-- With k + 1 binary digits in n, at most 6 * n / (k + 1) of the numbers up to n are prime. -/
theorem primes_high (n k : Nat) (a : 2^k ≤ n) (b : n < 2^(k+1)) : (k+1) * primes n ≤ 6 * n := by
  have := Nat.mul_le_mul_left (k+1) (primes_mono (Nat.le_of_lt b)); have := primes_up (k+1); rw [Nat.pow_succ] at *; omega
theorem primes_add (a d : Nat) : primes (a+d) ≤ primes a + d := by
  induction d with | zero => exact Nat.le_refl _ | succ d ih => rw [show a+(d+1) = a+d+1 from rfl, primes]; split <;> omega
theorem sixteen (j : Nat) : 16*(j+7) ≤ 2^(j+7) := by
  induction j with | zero => decide | succ j ih => rw [show j+1+7 = j+7+1 by omega, Nat.pow_succ]; omega
theorem window_small : ∀ j < 7, 2 ≤ j → 2^(j+3+1) + 8*(j+3+1)*primes (2^j+3) ≤ 8*(j+3+1)*primes (2^(j+3)-1) := by decide +kernel
/-- With k + 1 binary digits in U, there are at least 2^(k+1) / (8 * (k+1)) primes from U/16 + 4 to U - 1. -/
theorem primes_window (U k : Nat) (big : 32 ≤ U) (a : 2^k ≤ U) (b : U < 2^(k+1)) :
    2^(k+1) + 8*(k+1)*primes (U/16+3) ≤ 8*(k+1)*primes (U-1) := by
  obtain ⟨j, e⟩ : ∃ j, k = j+3 := ⟨k-3, by
    rcases Nat.lt_or_ge k 3 with l | g
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ 3 by omega); omega
    · omega⟩
  subst e
  have p : 2^(j+3) = 8*2^j := by rw [Nat.pow_add]; omega
  have q : 2^(j+3+1) = 16*2^j := by rw [Nat.pow_succ, p]; omega
  have lo := Nat.mul_le_mul_left (8*(j+3+1)) (primes_mono (show U/16+3 ≤ 2^j+3 by omega))
  have hi := Nat.mul_le_mul_left (8*(j+3+1)) (primes_mono (show 2^(j+3)-1 ≤ U-1 by omega))
  refine Nat.le_trans (Nat.add_le_add_left lo _) (Nat.le_trans ?_ hi)
  rcases Nat.lt_or_ge j 7 with l | g
  · have two : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with l | g
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+3+1 ≤ 5 by omega); omega
      · exact g
    exact window_small j l two
  · have x := primes_up j; have y := primes_low (j+2); have z := primes_add (2^j) 3
    have w := primes_add (2^(j+3)-1) 1; rw [Nat.sub_add_cancel Nat.one_le_two_pow] at w
    have s := sixteen (j-7); rw [Nat.sub_add_cancel g] at s
    have seven : 7 * primes (2^j) ≤ j * primes (2^j) := Nat.mul_le_mul_right _ g
    have r : (j+3+1) * primes (2^j) = j * primes (2^j) + 4 * primes (2^j) := by rw [← Nat.add_mul]
    have r' : (j+3+1) * primes (2^(j+3)) = (j+3) * primes (2^(j+3)) + primes (2^(j+3)) := by rw [Nat.succ_mul]
    have A := Nat.mul_le_mul_left (j+3+1) z; have B := Nat.mul_le_mul_left (j+3+1) w; rw [Nat.mul_add] at A B
    have y : 2^(j+3) ≤ 1 + (j+3) * primes (2^(j+3)) := y
    rw [Nat.mul_assoc, Nat.mul_assoc, q]; rw [p] at *; omega

/-- The primes up to n multiply to at most 4^n. -/
theorem primorial (n : Nat) : over (fun q => q) n ≤ 4^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact Nat.le_refl _
    | 1 => exact Nat.le_of_ble_eq_true rfl
    | 2 => exact Nat.le_of_ble_eq_true rfl
    | n+3 =>
      by_cases odd : n % 2 = 0
      · obtain ⟨m, e⟩ : ∃ m, n+3 = 2*m+1 := ⟨(n+2)/2, by omega⟩
        rw [e, show 2*m+1 = m+1+m by omega, over_cut]
        have a := absorb (2*m) m; have b := absorb_low m m; rw [show m+m+1 = 2*m+1 by omega, show m+m = 2*m by omega, ← a] at b
        have s := Nat.eq_of_mul_eq_mul_left (by omega) b; have q := choose_pair (2*m) m
        have four : (4:Nat)^m = 2^(2*m) := by rw [Nat.pow_mul]
        rw [Nat.pow_succ] at q
        have c := Nat.le_of_dvd (choose_pos (2*m+1) m (by omega)) (above_dvd (m+1) (m+1+m) _ fun p x y hp => by
          have f := choose_fact m (m+1); have d := fact_dvd (m+(m+1)) p hp.pos (by omega); rw [← f, show m+(m+1) = 2*m+1 by omega] at d
          exact (hp.split d).elim id fun d => (hp.split d).elim (fun x => absurd x (fact_no hp m (by omega))) (fun x => absurd x (fact_no hp (m+1) (by omega))))
        rw [Nat.pow_add]; exact Nat.mul_le_mul (ih _ (by omega)) (by omega)
      · have no : isp (n+2+1) = false := by
          cases h : isp (n+2+1) with
          | false => rfl
          | true => have := ((isp_iff _).1 h).2 2 (by omega) (Nat.dvd_of_mod_eq_zero (by omega)); omega
        have := ih (n+2) (by omega); rw [show n+3 = n+2+1 from rfl, over, no, Nat.pow_succ]; simp only [Bool.false_eq_true, if_false]; omega

theorem common_pow {p : Nat} (hp : Prime p) (j n : Nat) (d : p^(j+1) ∣ common n) : p^(j+1) ≤ n := by
  induction n with
  | zero => have := Nat.le_of_dvd Nat.one_pos d; have := hp.big (j+1); omega
  | succ n ih =>
    have mul : p^(j+1) ∣ common n * (n+1) := Nat.dvd_trans d (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    have pos := common_pos n
    have g := Nat.gcd_pos_of_pos_left (n+1) pos
    obtain ⟨a, ea⟩ := Nat.gcd_dvd_left (common n) (n+1); obtain ⟨b, eb⟩ := Nat.gcd_dvd_right (common n) (n+1)
    have l : Nat.lcm (common n) (n+1) = Nat.gcd (common n) (n+1) * (a*b) := by
      apply Nat.eq_of_mul_eq_mul_left g; rw [Nat.gcd_mul_lcm]
      have : common n * (n+1) = Nat.gcd (common n) (n+1) * a * (Nat.gcd (common n) (n+1) * b) := by rw [← ea, ← eb]
      rw [this]; ac_rfl
    rw [common, l] at d
    by_cases c : p ∣ a
    · have : ¬ p ∣ b := fun h => by
        have x : Nat.gcd (common n) (n+1) * p ∣ Nat.gcd (common n) (n+1) :=
          Nat.dvd_gcd (by conv => rhs; rw [ea]
                          exact Nat.mul_dvd_mul_left _ c) (by conv => rhs; rw [eb]
                                                              exact Nat.mul_dvd_mul_left _ h)
        have := Nat.le_of_dvd g x; have := Nat.mul_le_mul_left (Nat.gcd (common n) (n+1)) hp.1; omega
      rw [show Nat.gcd (common n) (n+1) * (a*b) = b * (Nat.gcd (common n) (n+1) * a) by ac_rfl, ← ea] at d
      have := ih (hp.pow_split _ this d); omega
    · rw [show Nat.gcd (common n) (n+1) * (a*b) = a * (Nat.gcd (common n) (n+1) * b) by ac_rfl, ← eb] at d
      exact Nat.le_of_dvd (by omega) (hp.pow_split _ c d)
theorem fact_one {p : Nat} (hp : Prime p) (i : Nat) (l : i < p) : ∃ R, fact (p+i) = p*R ∧ ¬ p ∣ R := by
  induction i with
  | zero => obtain ⟨q, e⟩ : ∃ q, p = q+1 := ⟨p-1, by have := hp.pos; omega⟩
            subst e; exact ⟨fact q, rfl, fact_no hp q (by omega)⟩
  | succ i ih =>
    obtain ⟨R, a, b⟩ := ih (by omega); refine ⟨(p+i+1)*R, ?_, fun d => (hp.split d).elim (fun d => ?_) b⟩
    · rw [show p+(i+1) = p+i+1 from rfl, fact, a]; ac_rfl
    · have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (Nat.dvd_refl p)).1 (show p ∣ p+(i+1) from d)); omega
theorem fact_two {p : Nat} (hp : Prime p) (three : 3 ≤ p) (i : Nat) (l : i < p) : ∃ R, fact (2*p+i) = p*(p*R) ∧ ¬ p ∣ R := by
  induction i with
  | zero =>
    obtain ⟨R, a, b⟩ := fact_one hp (p-1) (by omega)
    refine ⟨2*R, ?_, fun d => (hp.split d).elim (fun d => by have := Nat.le_of_dvd (by omega) d; omega) b⟩
    rw [show 2*p+0 = p+(p-1)+1 by omega, fact, a, show p+(p-1)+1 = 2*p by omega]; ac_rfl
  | succ i ih =>
    obtain ⟨R, a, b⟩ := ih (by omega); refine ⟨(2*p+i+1)*R, ?_, fun d => (hp.split d).elim (fun d => ?_) b⟩
    · rw [show 2*p+(i+1) = 2*p+i+1 from rfl, fact, a]; ac_rfl
    · have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (Nat.dvd_mul_left p 2)).1 (show p ∣ 2*p+(i+1) from d)); omega
/-- Erdős: no prime from 2m/3 to m divides the central coefficient. -/
theorem central_gap {p m : Nat} (hp : Prime p) (three : 3 ≤ p) (a : p ≤ m) (b : 2*m < 3*p) : ¬ p ∣ choose (2*m) m := by
  intro d; have e := choose_fact m m
  obtain ⟨R, r, nr⟩ := fact_one hp (m-p) (by omega); obtain ⟨T, s, nt⟩ := fact_two hp three (2*m-2*p) (by omega)
  rw [show p+(m-p) = m by omega] at r; rw [show 2*p+(2*m-2*p) = m+m by omega] at s
  rw [r, s, show m+m = 2*m by omega] at e
  have : p*(p*(choose (2*m) m * (R*R))) = p*(p*T) := by rw [← e]; ac_rfl
  have := Nat.eq_of_mul_eq_mul_left hp.pos (Nat.eq_of_mul_eq_mul_left hp.pos this)
  exact nt (this ▸ Nat.dvd_trans d (Nat.dvd_mul_right _ _))

theorem over_most (f : Nat → Nat) (b n : Nat) (h : ∀ p, p ≤ n → f p ≤ b) (one : 1 ≤ b) : over f n ≤ b^n :=
  Nat.le_trans (over_le f b n h) (Nat.pow_le_pow_right one (primes_le n))
theorem over_same (f g : Nat → Nat) (n : Nat) (h : ∀ p, p ≤ n → f p = g p) : over f n = over g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [over, over, h _ (Nat.le_refl _), ih fun p a => h p (by omega)]
theorem root (n : Nat) : ∃ s, s*s ≤ n ∧ n < (s+1)*(s+1) := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨s, a, b⟩ := ih
    rcases Nat.lt_or_ge (n+1) ((s+1)*(s+1)) with l | g
    · exact ⟨s, by omega, l⟩
    · exact ⟨s+1, g, by have : (s+1+1)*(s+1+1) = (s+1)*(s+1) + 2*(s+1) + 1 := by rw [Nat.mul_add, Nat.add_mul]; omega
                        omega⟩
theorem eight (j : Nat) : 12*(j+7+1) < 2^(j+7) := by
  induction j with | zero => decide | succ j ih => rw [show j+1+7 = j+7+1 by omega, Nat.pow_succ]; omega
theorem between (n : Nat) (h : 1 ≤ n) : ∃ t, 4^t ≤ n ∧ n < 4^(t+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with z | pos
    · subst z; exact ⟨0, by decide⟩
    · obtain ⟨t, a, b⟩ := ih pos
      rcases Nat.lt_or_ge (n+1) (4^(t+1)) with l | g
      · exact ⟨t, by omega, l⟩
      · exact ⟨t+1, g, by rw [Nat.pow_succ 4 (t+1)]; omega⟩
theorem bertrand_big (m : Nat) (big : 8192 ≤ m) : ∃ p, m < p ∧ p ≤ 2*m ∧ Prime p := by
  refine Classical.byContradiction fun none => ?_
  have none : ∀ p, m < p → p ≤ 2*m → ¬ Prime p := fun p a b c => none ⟨p, a, b, c⟩
  obtain ⟨s, lo, hi⟩ := root (2*m); obtain ⟨t, below, up⟩ := between (2*m) (by omega)
  have seven : 7 ≤ t := by
    rcases Nat.lt_or_ge t 7 with l | g
    · have := Nat.pow_le_pow_right (by decide : 0 < 4) (show t+1 ≤ 7 by omega); omega
    · exact g
  have s3 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with l | g
    · have := Nat.mul_le_mul (show s+1 ≤ 2 by omega) (show s+1 ≤ 2 by omega); omega
    · exact g
  have sN : s ≤ 2*m := Nat.le_trans (Nat.le_mul_self s) lo
  let g := fun p => if p ≤ s then tall (2*m) p else 1
  let h := fun p => if 3*p ≤ 2*m then p else 1
  have gp : ∀ p, 1 ≤ p → 0 < g p := fun p a => by
    show 0 < if p ≤ s then tall (2*m) p else 1
    split; exact Nat.pow_pos a; decide
  have hp0 : ∀ p, 1 ≤ p → 0 < h p := fun p a => by
    show 0 < if 3*p ≤ 2*m then p else 1
    split; exact a; decide
  have pos : ∀ n, 0 < over (fun p => g p * h p) n := by
    intro n; induction n with
    | zero => exact Nat.one_pos
    | succ n ih => rw [over]; split
                   · exact Nat.mul_pos ih (Nat.mul_pos (gp _ (by omega)) (hp0 _ (by omega)))
                   · exact ih
  have dv : choose (2*m) m ∣ over (fun p => g p * h p) (2*m) := by
    refine by_powers (choose_pos _ _ (by omega)) fun p j hp d => ?_
    rcases j with _ | j
    · exact Nat.one_dvd _
    · have dc : p^(j+1) ∣ common (2*m) := by
        obtain ⟨n, e⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
        rw [e] at d ⊢; exact Nat.dvd_trans d (Nat.dvd_trans (Nat.dvd_mul_left _ _) (central_dvd n))
      have le := common_pow hp j _ dc
      have p1 : p ∣ p^(j+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      have pN : p ≤ 2*m := Nat.le_trans (Nat.le_of_dvd (Nat.pow_pos hp.pos) p1) le
      have pm : p ≤ m := by
        rcases Nat.lt_or_ge m p with l | g
        · exact absurd hp (none p l pN)
        · exact g
      refine Nat.dvd_trans ?_ (over_dvd _ (2*m) p hp pN)
      by_cases c : p ≤ s
      · have e : g p = tall (2*m) p := if_pos c
        show p^(j+1) ∣ g p * h p
        rw [e]; exact Nat.dvd_trans (tall_dvd _ p _ hp le) (Nat.dvd_mul_right _ _)
      · have j0 : j = 0 := by
          rcases j with _ | j
          · rfl
          · have x := Nat.pow_le_pow_right hp.pos (show 2 ≤ j+1+1 by omega); rw [Nat.pow_two] at x
            have := Nat.mul_le_mul (show s+1 ≤ p by omega) (show s+1 ≤ p by omega); omega
        subst j0; have d := Nat.dvd_trans p1 d
        have three : 3*p ≤ 2*m := by
          rcases Nat.lt_or_ge (2*m) (3*p) with l | g
          · exact absurd d (central_gap hp (by omega) pm l)
          · exact g
        have e : h p = p := if_pos three
        show p^(0+1) ∣ g p * h p
        rw [e, Nat.zero_add, Nat.pow_one]; exact Nat.dvd_mul_left _ _
  have a := Nat.le_of_dvd (pos _) dv; rw [over_mul] at a
  have G : over g (2*m) ≤ (2*m)^s := by
    have e : over g (2*m) = over g s := by
      rw [show 2*m = s+(2*m-s) by omega]
      have := over_stop g s (2*m-s) (fun p l => if_neg (by omega)); exact this
    rw [e]; refine over_most g (2*m) s (fun p _ => ?_) (by omega)
    show (if p ≤ s then tall (2*m) p else 1) ≤ 2*m
    split
    · exact high_le p _ (by omega) _
    · omega
  have H : over h (2*m) ≤ 4^(2*m/3) := by
    have e : over h (2*m) = over h (2*m/3) := by
      have := over_stop h (2*m/3) (2*m-2*m/3) (fun p l => if_neg (by omega)); rw [show 2*m/3+(2*m-2*m/3) = 2*m by omega] at this; exact this
    rw [e, over_same h (fun q => q) _ fun p l => if_pos (by omega)]; exact primorial _
  have c : 4^m ≤ 2*m * choose (2*m) m := by
    obtain ⟨n, e⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    rw [e]; exact central_ge n
  have c := Nat.le_trans c (Nat.mul_le_mul_left (2*m) (Nat.le_trans a (Nat.mul_le_mul G H)))
  rw [← Nat.mul_assoc, ← Nat.pow_succ'] at c
  have c := Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt up) (s+1)))
  rw [← Nat.pow_mul, ← Nat.pow_add] at c
  have c := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).1 c
  have st : s+1 ≤ 2^(t+1) := by
    rcases Nat.lt_or_ge s (2^(t+1)) with l | g
    · exact l
    · have := Nat.mul_le_mul g g; rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_mul] at this; have : (2^2)^(t+1) = 4^(t+1) := rfl; omega
  have x := Nat.mul_le_mul_left (t+1) st
  have six : 4^t ≤ 6*((t+1)*2^(t+1)) := by omega
  have f : (4:Nat)^t = 2^t*2^t := by rw [show (4:Nat) = 2*2 from rfl, Nat.mul_pow]
  have k : 6*((t+1)*2^(t+1)) = 12*(t+1)*2^t := by rw [Nat.pow_succ, show 12 = 6*2 from rfl]; ac_rfl
  rw [f, k] at six
  have := Nat.le_of_mul_le_mul_right six (Nat.pow_pos (by decide)); have e := eight (t-7); rw [Nat.sub_add_cancel seven] at e; omega
theorem prime_at (p : Nat) (h : isp p = true) (m : Nat) (a : m < p) (b : p ≤ 2*m) : ∃ p, m < p ∧ p ≤ 2*m ∧ Prime p := ⟨p, a, b, (isp_iff p).1 h⟩
/-- Bertrand: for every m from 1 up there is a prime above m that is at most 2m. -/
theorem bertrand (m : Nat) (one : 1 ≤ m) : ∃ p, m < p ∧ p ≤ 2*m ∧ Prime p := by
  rcases Nat.lt_or_ge m 8192 with l | g
  · rcases Nat.lt_or_ge m 2 with x | x; exact prime_at 2 (by decide) m x (by omega)
    rcases Nat.lt_or_ge m 3 with x | x; exact prime_at 3 (by decide) m x (by omega)
    rcases Nat.lt_or_ge m 5 with x | x; exact prime_at 5 (by decide) m x (by omega)
    rcases Nat.lt_or_ge m 7 with x | x; exact prime_at 7 (by decide) m x (by omega)
    rcases Nat.lt_or_ge m 13 with x | x; exact prime_at 13 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 23 with x | x; exact prime_at 23 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 43 with x | x; exact prime_at 43 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 83 with x | x; exact prime_at 83 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 163 with x | x; exact prime_at 163 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 317 with x | x; exact prime_at 317 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 631 with x | x; exact prime_at 631 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 1259 with x | x; exact prime_at 1259 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 2503 with x | x; exact prime_at 2503 (by decide +kernel) m x (by omega)
    rcases Nat.lt_or_ge m 5003 with x | x; exact prime_at 5003 (by decide +kernel) m x (by omega)
    exact prime_at 9973 (by decide +kernel) m (by omega) (by omega)
  · exact bertrand_big m g
#print axioms primes_low
#print axioms primes_high
#print axioms primes_window
#print axioms primorial
#print axioms bertrand
end Theory
