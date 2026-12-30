(* The source reduction is a sum of contributions from each valid byte.
   A masked load can zero inactive bytes even when the predicate accepts
   zero. Keep the predicate mask as well as the load mask. *)
From Coq Require Import List ZArith Lia.
Import ListNotations.

Section ByteReduction.
  Variable weight : Z -> Z.

  Fixpoint total (xs : list Z) : Z :=
    match xs with
    | [] => 0%Z
    | x::tail => (weight x + total tail)%Z
    end.

  Fixpoint vector (width : nat) (xs : list Z) : Z :=
    match width with
    | 0 => 0%Z
    | S n =>
        let active := match xs with [] => false | _::_ => true end in
        let loaded := hd 0%Z xs in
        ((if active then weight loaded else 0%Z) + vector n (tl xs))%Z
    end.

  Lemma masked_exact width xs :
    vector width xs = total (firstn width xs).
  Proof.
    revert xs. induction width as [|n H]; intros [|x xs]; simpl; auto.
    - rewrite H, firstn_nil. reflexivity.
    - rewrite H. reflexivity.
  Qed.

  Theorem tail_exact xs : length xs < 64 -> vector 64 xs = total xs.
  Proof.
    intros H. rewrite masked_exact, firstn_all2 by lia. reflexivity.
  Qed.

  Lemma total_app xs ys : total (xs ++ ys) = (total xs + total ys)%Z.
  Proof. induction xs; simpl; [reflexivity|lia]. Qed.

  Theorem block_step width xs :
    (vector width xs + total (skipn width xs))%Z = total xs.
  Proof. rewrite masked_exact, <- total_app, firstn_skipn. reflexivity. Qed.

  (* Split at any succession of unrolled 512-byte or single 64-byte groups.
     The final load projects away inactive lanes. *)
  Fixpoint run (widths : list nat) (xs : list Z) : Z :=
    match widths with
    | [] => vector 64 xs
    | w::ws => (vector w xs + run ws (skipn w xs))%Z
    end.

  Theorem schedule_exact widths xs :
    length xs < list_sum widths + 64 -> run widths xs = total xs.
  Proof.
    revert xs. induction widths as [|w ws IH]; intros xs H.
    - apply tail_exact. exact H.
    - change (length xs < (w + list_sum ws) + 64) in H.
      change ((vector w xs + run ws (skipn w xs))%Z = total xs).
      rewrite IH by (rewrite length_skipn; lia).
      apply block_step.
  Qed.

  Hypothesis range : forall x, (0 <= x <= 255 -> 0 <= weight x <= 255)%Z.

  Lemma bounded xs : Forall (fun x => (0 <= x <= 255)%Z) xs ->
    (0 <= total xs <= 255 * Z.of_nat (length xs))%Z.
  Proof.
    intros H. induction H as [|x xs B H IH].
    - simpl. lia.
    - change (0 <= weight x + total xs <= 255 * Z.of_nat (S (length xs)))%Z.
      rewrite Nat2Z.inj_succ. specialize (range x B). lia.
  Qed.

  Theorem safe_sum xs :
    Forall (fun x => (0 <= x <= 255)%Z) xs ->
    (Z.of_nat (length xs) <= 2^32-1)%Z ->
    (0 <= total xs < 2^64)%Z.
  Proof. intros HX H. pose proof (bounded xs HX). lia. Qed.
End ByteReduction.

Print Assumptions tail_exact.
Print Assumptions schedule_exact.
Print Assumptions safe_sum.
