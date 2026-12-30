From Coq Require Import Arith.PeanoNat Lia.

(* Unsigned magnitude on the grid chosen for one binary64 operation. *)
Definition distance (x y : nat) : nat := (x - y) + (y - x).
Definition pick (q r d : nat) : nat :=
  if ((d <? 2 * r) || ((2 * r =? d) && (q mod 2 =? 1)))%bool
  then q + 1 else q.
Definition nearest (n d : nat) : nat := pick (n / d) (n mod d) d.

Theorem midpoint_even n d :
  2 * (n mod d) = d -> nearest n d mod 2 = 0.
Proof.
  intro tie. unfold nearest, pick.
  rewrite tie, Nat.ltb_irrefl, Nat.eqb_refl.
  destruct ((n / d mod 2) =? 1) eqn:H.
  - apply Nat.eqb_eq in H. cbn [orb andb]. rewrite Nat.Div0.add_mod. rewrite H. reflexivity.
  - apply Nat.eqb_neq in H. cbn [orb andb]. pose proof (Nat.mod_upper_bound (n / d) 2 ltac:(lia)). lia.
Qed.

Theorem minimum_error n d k :
  d > 0 -> distance n (nearest n d * d) <= distance n (k*d).
Proof.
  intro pos.
  pose proof (Nat.mod_upper_bound n d ltac:(lia)) as b.
  pose proof (Nat.div_mod n d ltac:(lia)) as h.
  rewrite Nat.mul_comm in h.
  unfold distance, nearest, pick.
  destruct (Nat.le_gt_cases k (n / d)) as [lower|upper].
  - apply (Nat.mul_le_mono_r _ _ d) in lower.
    destruct (d <? 2*(n mod d)) eqn:cmp,
             (2*(n mod d) =? d) eqn:eq,
             ((n/d mod 2) =? 1);
      apply Nat.ltb_lt in cmp || apply Nat.ltb_ge in cmp;
      apply Nat.eqb_eq in eq || apply Nat.eqb_neq in eq;
      cbn [orb andb]; try rewrite Nat.mul_add_distr_r; lia.
  - assert (u : n / d + 1 <= k) by lia.
    apply (Nat.mul_le_mono_r _ _ d) in u.
    rewrite Nat.mul_add_distr_r in u.
    destruct (d <? 2*(n mod d)) eqn:cmp,
             (2*(n mod d) =? d) eqn:eq,
             ((n/d mod 2) =? 1);
      apply Nat.ltb_lt in cmp || apply Nat.ltb_ge in cmp;
      apply Nat.eqb_eq in eq || apply Nat.eqb_neq in eq;
      cbn [orb andb]; try rewrite Nat.mul_add_distr_r; lia.
Qed.

Theorem carry_exact p : 2 * 2^p = 2^(p+1).
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Theorem no_sqrt_tie n m : 4*n <> (2*m+1)*(2*m+1).
Proof.
  assert (H : (2*m+1)*(2*m+1) = 4*(m*m + m) + 1) by nia.
  lia.
Qed.

Print Assumptions midpoint_even.
Print Assumptions minimum_error.
Print Assumptions carry_exact.
Print Assumptions no_sqrt_tie.
