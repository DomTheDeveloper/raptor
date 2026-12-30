(* Calibrate. End-to-end statement for a finite Raptor fragment.
   ASCII source bytes -> checked source -> x86-64 bytes -> three decoded
   instructions. Hardware, loader, and the caller ABI appear as assumptions.
   Every executable component below is a transparent Gallina definition. *)
From Coq Require Import String Ascii List Lia Arith ZArith.
Import ListNotations.
Open Scope list_scope.

Definition bytes := list nat.
Definition ascii_bytes (s : string) : bytes :=
  map nat_of_ascii (list_ascii_of_string s).

Fixpoint same (x y : bytes) : bool :=
  match x,y with
  | [], [] => true
  | u::xs, v::ys => Nat.eqb u v && same xs ys
  | _, _ => false
  end.

Lemma same_iff (x y : bytes) : same x y = true <-> x = y.
Proof.
  revert y. induction x as [|u xs IH]; intros [|v ys]; cbn [same].
  - tauto.
  - split; discriminate.
  - split; discriminate.
  - rewrite Bool.andb_true_iff, Nat.eqb_eq, IH.
    split. intros [-> ->]; reflexivity. intros E; inversion E; auto.
Qed.

Definition header : bytes :=
  ascii_bytes "def calibrate(x: int) -> int:"%string ++ [10] ++
  ascii_bytes "    require x >= 0"%string ++ [10] ++
  ascii_bytes "    require x <= 65535"%string ++ [10] ++
  ascii_bytes "    ensure result == x * "%string.
Definition tail_line : bytes := [10] ++ ascii_bytes "    return x * "%string.
Definition plus_sep : bytes := [32;43;32].

(* Normal decimal notation for the allowed immediate domain 0..127. *)
Definition dec (n : nat) : bytes :=
  if Nat.ltb n 10 then [48+n]
  else if Nat.ltb n 100 then [48+n/10; 48+n mod 10]
  else [48+n/100; 48+(n/10) mod 10; 48+n mod 10].
Definition expr (a b : nat) := dec a ++ plus_sep ++ dec b.
Definition raw (a b c d : nat) := header ++ expr a b ++ tail_line ++ expr c d ++ [10].
Definition render (a b : nat) := raw a b a b.

(* Scan exactly a decimal prefix and fail closed via a later canonical check.
   The fuel bound also applies to untrusted inputs without a separator. *)
Fixpoint scan (fuel acc : nat) (s : bytes) : nat :=
  match fuel, s with
  | S k, c::tail =>
    if ((48 <=? c) && (c <=? 57))%bool then scan k (acc*10+(c-48)) tail else acc
  | _,_ => acc
  end.
Definition number (s : bytes) := scan 3 0 s.

Lemma first_nondigit n a s u t :
  (t < 48 \/ 57 < t) ->
  scan n a (s ++ t::u) = scan n a s.
Proof.
  intros Ht. revert a s. induction n as [|n IH]; intros a [|c s]; try reflexivity.
  - cbn [app scan]. destruct (48 <=? t) eqn:E1, (t <=? 57) eqn:E2;
      try reflexivity. apply Nat.leb_le in E1. apply Nat.leb_le in E2. lia.
  - cbn [app scan]. destruct ((48 <=? c) && (c <=? 57))%bool; auto.
Qed.

(* Exhaustively discharge the bounded decimal lemma in the kernel. *)
Lemma dec_lemma : forallb (fun n => Nat.eqb (number (dec n)) n) (seq 0 128) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma scan_decimal n t rest :
  n <= 127 -> t < 48 -> number (dec n ++ t::rest) = n.
Proof.
  intros Hn Ht. pose proof dec_lemma as Q.
  rewrite forallb_forall in Q.
  specialize (Q n (proj2 (in_seq 128 0 n) ltac:(lia))).
  apply Nat.eqb_eq in Q. unfold number. rewrite first_nondigit; auto.
Qed.

Lemma skip_prefix (x y : bytes) : skipn (List.length x) (x ++ y) = y.
Proof.
  rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(* The four literals are scanned independently. The final comparison enforces
   all whitespace, operators, digit spellings, input requirements and EOF. *)
Definition extract (s : bytes) : nat * nat :=
  let a := number s in
  let b := number (skipn (List.length (dec a ++ plus_sep)) s) in
  (a,b).

Lemma extract_expression a b t rest :
  a <= 127 -> b <= 127 -> t < 48 ->
  extract (expr a b ++ t::rest) = (a,b).
Proof.
  intros Ha Hb Ht. unfold extract, expr.
  rewrite <- !app_assoc.
  change ((number (dec a ++ 32 :: 43 :: 32 :: (dec b ++ t::rest)),
          number (skipn (List.length (dec (number (dec a ++ 32 :: 43 :: 32 :: (dec b ++ t::rest))) ++ plus_sep))
                        (dec a ++ plus_sep ++ dec b ++ t::rest))) = (a,b)).
  rewrite (scan_decimal a 32) by lia.
  rewrite (app_assoc (dec a) plus_sep), skip_prefix.
  rewrite scan_decimal by auto. reflexivity.
Qed.

Definition fields (s : bytes) : (nat*nat) * (nat*nat) :=
  let start := skipn (List.length header) s in
  let '(a,b) := extract start in
  let second := skipn (List.length (expr a b ++ tail_line)) start in
  ((a,b),extract second).

Lemma fields_raw a b c d :
  a <= 127 -> b <= 127 -> c <= 127 -> d <= 127 ->
  fields (raw a b c d) = ((a,b),(c,d)).
Proof.
  intros. unfold fields, raw. rewrite skip_prefix.
  assert (Q : extract (expr a b ++ tail_line ++ expr c d ++ [10]) = (a,b)).
  { unfold tail_line. cbn [app]. apply extract_expression; lia. }
  rewrite Q. rewrite (app_assoc (expr a b) tail_line), skip_prefix.
  rewrite (extract_expression c d 10 []) by lia. reflexivity.
Qed.

Definition parse (s : bytes) : option (nat*nat) :=
  let '((a,b),(c,d)) := fields s in
  if ((a <=? 127) && (b <=? 127) && (a =? c) && (b =? d) &&
      same s (raw a b c d))%bool
  then Some (a,b) else None.

Theorem accepted_grammar s a b :
  parse s = Some (a,b) <-> a <= 127 /\ b <= 127 /\ s = render a b.
Proof.
  split.
  - unfold parse. destruct (fields s) as [[j k] [u v]].
    destruct ((j <=? 127) && (k <=? 127) && (j =? u) && (k =? v) &&
              same s (raw j k u v))%bool eqn:E; try discriminate.
    intros K. inversion K; subst j k.
    rewrite !Bool.andb_true_iff, !Nat.leb_le, !Nat.eqb_eq, same_iff in E.
    destruct E as [[[[E1 E2] E3] E4] E5]. subst u v. auto.
  - intros [Ha [Hb ->]]. unfold parse, render.
    rewrite fields_raw by auto.
    rewrite (proj2 (Nat.leb_le a 127) Ha), (proj2 (Nat.leb_le b 127) Hb).
    rewrite !Nat.eqb_refl, (proj2 (same_iff _ _) eq_refl). reflexivity.
Qed.

Theorem reject_bad_contract a b c d :
  a <= 127 -> b <= 127 -> c <= 127 -> d <= 127 ->
  (a <> c \/ b <> d) -> parse (raw a b c d) = None.
Proof.
  intros Ha Hb Hc Hd E. unfold parse. rewrite fields_raw by auto.
  destruct ((a <=? 127) && (b <=? 127) && (a =? c) && (b =? d) &&
            same (raw a b c d) (raw a b c d))%bool eqn:F; auto.
  rewrite !Bool.andb_true_iff, !Nat.eqb_eq in F. tauto.
Qed.

Definition encode (a b : nat) : bytes := [72;107;199;a;72;131;192;b;195].
Definition compile (s : bytes) : option bytes :=
  match parse s with Some (a,b) => Some (encode a b) | None => None end.

Definition verify (src code : list nat) : bool :=
  match compile src with Some object => same object code | None => false end.

Theorem verify_iff src code :
  verify src code = true <-> compile src = Some code.
Proof.
  unfold verify. destruct (compile src) as [bs|].
  - rewrite same_iff. split. intros ->; reflexivity. intro H; inversion H; auto.
  - split; discriminate.
Qed.

Theorem object_correspondence src code :
  verify src code = true <->
  exists a b, a <= 127 /\ b <= 127 /\ src = render a b /\ code = encode a b.
Proof.
  rewrite verify_iff. unfold compile. split.
  - destruct (parse src) as [[a b]|] eqn:Hp; try discriminate.
    intro H. inversion H; subst code.
    apply accepted_grammar in Hp. exists a,b. tauto.
  - intros (a & b & Ha & Hb & E & ->).
    rewrite (proj2 (accepted_grammar src a b) (conj Ha (conj Hb E))). reflexivity.
Qed.

(* The machine specification. Code storage is immutable at base, with
   instruction offsets computed from RIP. Data memory is a partial mapping
   from byte addresses to readable 64-bit words. The only data read is RET's
   load of the caller's return address. We project away arithmetic flags
   and everything that no instruction here reads. *)
Open Scope Z_scope.
Definition modulus : Z := 2^64.
Definition wrap (x : Z) := x mod modulus.
Definition imm8 (n : nat) : Z :=
  if Nat.ltb n 128 then Z.of_nat n else Z.of_nat n - 256.
Inductive instruction :=
 | IMulRaxRdi (a : nat)
 | AddRax (b : nat)
 | Ret.
Definition decode (bs : bytes) : option instruction :=
  match bs with
  | 72%nat :: 107%nat :: 199%nat :: c :: _ =>
      if Nat.ltb c 256 then Some (IMulRaxRdi c) else None
  | 72%nat :: 131%nat :: 192%nat :: c :: _ =>
      if Nat.ltb c 256 then Some (AddRax c) else None
  | 195%nat :: _ => Some Ret
  | _ => None
  end.
Record state := State {
  rip : Z; rsp : Z; rdi : Z; rax : Z; ram : Z -> option Z
}.
Definition fetch (base : Z) (code : bytes) (m : state) : option instruction :=
  if rip m <? base then None else decode (skipn (Z.to_nat (rip m - base)) code).

Definition step (base : Z) (code : bytes) (s : state) : option state :=
  match fetch base code s with
  | Some (IMulRaxRdi a) =>
     Some (State (wrap (rip s + 4)) (rsp s) (rdi s)
                 (wrap (rdi s * imm8 a)) (ram s))
  | Some (AddRax b) =>
     Some (State (wrap (rip s + 4)) (rsp s) (rdi s)
                 (wrap (rax s + imm8 b)) (ram s))
  | Some Ret =>
     match (ram s) (rsp s) with
     | Some addr =>
       Some (State addr (wrap (rsp s + 8)) (rdi s) (rax s) (ram s))
     | None => None
     end
  | None => None
  end.

Fixpoint execute (n : nat) (base : Z) (code : bytes) (s : state) : option state :=
  match n with
  | O => Some s
  | S rest =>
    match step base code s with
    | None => None
    | Some s' => execute rest base code s'
    end
  end.

Lemma read_only base code m out :
  step base code m = Some out -> ram out = ram m.
Proof.
  unfold step. destruct (fetch base code m) as [[x|y|]|]; try discriminate;
  try (intro H; inversion H; reflexivity).
  destruct (ram m (rsp m)); try discriminate. intro H; inversion H; reflexivity.
Qed.

Lemma no_writes n base code m out :
  execute n base code m = Some out -> ram out = ram m.
Proof.
  revert m. induction n as [|n IH]; intros m H; cbn [execute] in H.
  - inversion H; reflexivity.
  - destruct (step base code m) as [next|] eqn:E; try discriminate.
    rewrite (IH next H). eapply read_only; eauto.
Qed.

Definition apply_affine (a b : nat) (x : Z) : Z :=
  x * Z.of_nat a + Z.of_nat b.

Definition source_result (s : bytes) (x : Z) : option Z :=
  if ((0 <=? x) && (x <=? 65535))%bool then
    match parse s with
    | None => None
    | Some (a,b) => Some (apply_affine a b x)
    end
  else None.

Lemma source_meaning a b x :
  (a <= 127)%nat -> (b <= 127)%nat -> 0 <= x <= 65535 ->
  source_result (render a b) x = Some (x*Z.of_nat a + Z.of_nat b).
Proof.
  intros Ha Hb [H1 H2]. unfold source_result.
  rewrite (proj2 (Z.leb_le _ _) H1), (proj2 (Z.leb_le _ _) H2).
  rewrite (proj2 (accepted_grammar _ a b) (conj Ha (conj Hb eq_refl))). reflexivity.
Qed.

(* Safety conditions that link the byte decoder, arithmetic interpretation
   and the caller. Base and stack pointer can vary over all nonwrapping
   placements. Readability and canonical return target are caller duties. *)
Record valid_call (base x sp ret : Z) (mem : Z -> option Z) : Prop := {
  fits_code : 0 <= base /\ base+8 < modulus;
  fits_sp : 0 <= sp /\ sp+8 < modulus;
  fits_ret : 0 <= ret < modulus;
  valid_stack : mem sp = Some ret;
  permitted_input : 0 <= x <= 65535
}.

Lemma entry_fetch base sp x old mem a b :
  (a <= 127)%nat ->
  fetch base (encode a b) (State base sp x old mem) = Some (IMulRaxRdi a).
Proof.
  intros Ha. unfold fetch. cbn [rip].
  rewrite Z.ltb_irrefl, Z.sub_diag.
  change ((if Nat.ltb a 256 then Some (IMulRaxRdi a) else None) = Some (IMulRaxRdi a)).
  rewrite (proj2 (Nat.ltb_lt a 256) ltac:(lia)). reflexivity.
Qed.

Lemma middle_fetch base sp x old mem a b :
  (b <= 127)%nat ->
  fetch base (encode a b) (State (base+4) sp x old mem) = Some (AddRax b).
Proof.
  intros Hb. unfold fetch. cbn [rip].
  rewrite (proj2 (Z.ltb_ge (base+4) base) ltac:(lia)).
  replace (base + 4 - base) with 4 by lia.
  change ((if Nat.ltb b 256 then Some (AddRax b) else None) = Some (AddRax b)).
  rewrite (proj2 (Nat.ltb_lt b 256) ltac:(lia)). reflexivity.
Qed.

Lemma return_fetch base sp x old mem a b :
  fetch base (encode a b) (State (base+8) sp x old mem) = Some Ret.
Proof.
  unfold fetch. cbn [rip].
  rewrite (proj2 (Z.ltb_ge (base+8) base) ltac:(lia)).
  replace (base + 8 - base) with 8 by lia. reflexivity.
Qed.

Lemma sign_extension n : (n <= 127)%nat -> imm8 n = Z.of_nat n.
Proof.
  intros H. unfold imm8. rewrite (proj2 (Nat.ltb_lt n 128) ltac:(lia)).
  reflexivity.
Qed.

Lemma result_range a b x :
  (a <= 127)%nat -> (b <= 127)%nat -> 0 <= x <= 65535 ->
  0 <= x*Z.of_nat a <= 8322945 /\ 0 <= apply_affine a b x <= 8323072.
Proof.
  intros Ha Hb Hx. unfold apply_affine.
  assert (Hmul : x * Z.of_nat a <= 65535 * 127).
  { apply Z.mul_le_mono_nonneg; lia. }
  assert (Hlo : 0 <= x*Z.of_nat a) by (apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

Lemma no_wrap y : 0 <= y < modulus -> wrap y = y.
Proof. intro H. apply Z.mod_small. exact H. Qed.

Theorem precise_steps base sp x old mem ret a b :
  (a <= 127)%nat -> (b <= 127)%nat ->
  valid_call base x sp ret mem ->
  let image := encode a b in
  let entry := State base sp x old mem in
  let product := State (base+4) sp x (x * Z.of_nat a) mem in
  let sum := State (base+8) sp x (apply_affine a b x) mem in
  let exit := State ret (sp+8) x (apply_affine a b x) mem in
  step base image entry = Some product /\
  step base image product = Some sum /\
  step base image sum = Some exit.
Proof.
  intros Ha Hb [Hcode Hsp Hret Hstack Hx].
  specialize (result_range a b x Ha Hb Hx) as [Hproduct Hsum].
  assert (Hm : 8323072 < modulus) by (unfold modulus; lia).
  cbv zeta. split.
  - unfold step. rewrite entry_fetch by auto. cbn [rip rsp rdi ram].
    rewrite sign_extension by auto.
    rewrite (no_wrap (base + 4)) by lia.
    rewrite (no_wrap (x * Z.of_nat a)) by lia. reflexivity.
  - split.
    + unfold step. rewrite middle_fetch by auto. cbn [rip rsp rdi ram rax].
      rewrite sign_extension by auto. replace (base + 4 + 4) with (base + 8) by lia.
      rewrite (no_wrap (base+8)) by lia.
      fold (apply_affine a b x).
      rewrite no_wrap by lia. reflexivity.
    + unfold step. rewrite return_fetch. cbn [rip rsp rdi ram rax].
      rewrite Hstack. rewrite no_wrap by lia. reflexivity.
Qed.

Theorem execution a b base x sp old ret mem :
  (a <= 127)%nat -> (b <= 127)%nat ->
  valid_call base x sp ret mem ->
  execute 3 base (encode a b) (State base sp x old mem)
  = Some (State ret (sp+8) x (apply_affine a b x) mem).
Proof.
  intros Ha Hb V.
  destruct (precise_steps base sp x old mem ret a b Ha Hb V) as [I [J K]].
  cbn [execute]. rewrite I, J, K. reflexivity.
Qed.

Theorem end_to_end src code base x sp old ret mem :
  verify src code = true ->
  valid_call base x sp ret mem ->
  exists a b y,
    (a <= 127)%nat /\ (b <= 127)%nat /\
    src = raw a b a b /\ code = encode a b /\
    y = x * Z.of_nat a + Z.of_nat b /\
    source_result src x = Some y /\
    0 <= y < 2^63 /\
    execute 3 base code (State base sp x old mem) =
       Some (State ret (sp+8) x y mem).
Proof.
  intros H V. apply object_correspondence in H.
  destruct H as (a & b & Ha & Hb & -> & ->).
  pose proof (permitted_input _ _ _ _ _ V) as Hx.
  pose proof (result_range a b x Ha Hb Hx) as [_ Hr].
  exists a,b,(apply_affine a b x).
  split; [assumption|]. split; [assumption|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply source_meaning; assumption|].
  split; [lia|]. apply execution; assumption.
Qed.

(* A direct statement about the output of the compiler, quantified over
   every accepted input source text, code placement, and valid caller. *)
Corollary compiler_sound src code base x sp old ret mem :
  compile src = Some code -> valid_call base x sp ret mem ->
  exists y, source_result src x = Some y /\
     execute 3 base code (State base sp x old mem) =
       Some (State ret (sp+8) x y mem).
Proof.
  intros H V. apply verify_iff in H.
  destruct (end_to_end src code base x sp old ret mem H V)
    as [a [b [y [_ [_ [_ [_ [_ [A [_ B]]]]]]]]]].
  exists y. auto.
Qed.

(* Corrupting any byte of a verified image invalidates its certificate. *)
Theorem unique_code src code altered :
  verify src code = true -> altered <> code -> verify src altered = false.
Proof.
  rewrite verify_iff. intros H E.
  destruct (verify src altered) eqn:F; auto. apply verify_iff in F. congruence.
Qed.

(* Excluded inputs are a caller error, not checked by the nine bytes. *)
Theorem input_excluded src x :
  x < 0 \/ 65535 < x -> source_result src x = None.
Proof.
  intro E. unfold source_result.
  destruct ((0 <=? x) && (x <=? 65535))%bool eqn:H; auto.
  rewrite Bool.andb_true_iff, !Z.leb_le in H. lia.
Qed.
Close Scope Z_scope.

(* Concrete checks include an independently spelled source string. *)
Definition example_text :=
  ascii_bytes "def calibrate(x: int) -> int:"%string ++ [10] ++
  ascii_bytes "    require x >= 0"%string ++ [10] ++
  ascii_bytes "    require x <= 65535"%string ++ [10] ++
  ascii_bytes "    ensure result == x * 3 + 7"%string ++ [10] ++
  ascii_bytes "    return x * 3 + 7"%string ++ [10].
Example exact_image : verify example_text [72;107;199;3;72;131;192;7;195] = true.
Proof. vm_compute. reflexivity. Qed.
Example upper_boundary : verify (render 127 127) [72;107;199;127;72;131;192;127;195] = true.
Proof. vm_compute. reflexivity. Qed.
Example immediate_too_large : parse (render 128 7) = None.
Proof. vm_compute. reflexivity. Qed.
Example source_mismatch : parse (raw 3 7 3 8) = None.
Proof. vm_compute. reflexivity. Qed.
Example no_trailing_bytes : parse (example_text ++ [0]) = None.
Proof. vm_compute. reflexivity. Qed.
Example changed_addend : verify example_text [72;107;199;3;72;131;192;8;195] = false.
Proof. vm_compute. reflexivity. Qed.
Example short_img : verify example_text [72;107;199;3;72;131;192;7] = false.
Proof. vm_compute. reflexivity. Qed.
Example failed_ret : execute 3 0 (encode 3 7) (State 0 100 41 0 (fun _ => None)) = None.
Proof. vm_compute. reflexivity. Qed.

(* Source, image and memory footprint consequences. *)
Theorem unambiguous_source a b c d :
  a <= 127 -> b <= 127 -> c <= 127 -> d <= 127 ->
  render a b = render c d -> a = c /\ b = d.
Proof.
  intros Ha Hb Hc Hd E. pose proof (proj2 (accepted_grammar _ a b) (conj Ha (conj Hb eq_refl))) as F.
  rewrite E in F. rewrite (proj2 (accepted_grammar _ c d) (conj Hc (conj Hd eq_refl))) in F.
  inversion F. auto.
Qed.

Theorem unique_source src altered code :
  verify src code = true -> altered <> src -> verify altered code = false.
Proof.
  intros V N. destruct (verify altered code) eqn:E; auto.
  rewrite object_correspondence in V, E.
  destruct V as (a & b & Ha & Hb & -> & ->).
  destruct E as (c & d & Hc & Hd & -> & F).
  unfold encode in F. injection F as F1 F2. subst; contradiction.
Qed.

Theorem code_layout src code :
  verify src code = true ->
  List.length code = 9 /\ Forall (fun n => n < 256) code.
Proof.
  rewrite object_correspondence.
  intros (a & b & Ha & Hb & _ & ->). unfold encode.
  split; [reflexivity|]. repeat (apply Forall_cons; [lia|]); apply Forall_nil.
Qed.

Lemma valid_literal n : n <= 127 -> Forall (fun k => k < 128) (dec n).
Proof.
  intros H. assert (Q : forallb (fun n => forallb (fun k => k <? 128) (dec n)) (seq 0 128) = true).
  { vm_compute. reflexivity. }
  rewrite forallb_forall in Q. specialize (Q n (proj2 (in_seq 128 0 n) ltac:(lia))).
  rewrite forallb_forall in Q. apply Forall_forall. intros y E.
  apply Nat.ltb_lt. apply Q. exact E.
Qed.

Theorem ascii_only src code :
  verify src code = true -> Forall (fun k => k < 128) src.
Proof.
  rewrite object_correspondence.
  intros (a & b & Ha & Hb & -> & _).
  unfold render, raw, expr. rewrite !Forall_app.
  pose proof (valid_literal _ Ha) as A.
  pose proof (valid_literal _ Hb) as B.
  assert (prov : forall l : list nat, forallb (fun x => x <? 128) l = true -> Forall (fun x => x < 128) l).
  { intros l F. rewrite Forall_forall. rewrite forallb_forall in F.
    intros x X. apply Nat.ltb_lt. auto. }
  repeat split; try assumption; apply prov; vm_compute; reflexivity.
Qed.

Open Scope Z_scope.
(* Any change to all of RAM except the caller's word leaves the observed
   return value and control flow unchanged. The changed RAM is preserved. *)
Theorem read_footprint src code base x sp old ret mem other :
  verify src code = true -> valid_call base x sp ret mem ->
  other sp = mem sp ->
  exists y, source_result src x = Some y /\
  execute 3 base code (State base sp x old mem) = Some (State ret (sp+8) x y mem) /\
  execute 3 base code (State base sp x old other) = Some (State ret (sp+8) x y other).
Proof.
  intros H V A. apply verify_iff in H.
  assert (W : valid_call base x sp ret other).
  { destruct V. constructor; auto. rewrite A. assumption. }
  destruct (compiler_sound src code base x sp old ret mem H V) as (y & Y & Q).
  destruct (compiler_sound src code base x sp old ret other H W) as (z & F & K).
  rewrite Y in F. inversion F; subst z. exists y. auto.
Qed.

Theorem missing_stack src code base x sp old mem :
  verify src code = true -> 0 <= base -> base + 8 < modulus ->
  mem sp = None ->
  execute 3 base code (State base sp x old mem) = None.
Proof.
  rewrite object_correspondence. intros (a & b & Ha & Hb & _ & ->) HL HH missing.
  cbn [execute]. unfold step at 1. rewrite entry_fetch by auto.
  cbn [rip rsp rdi rax ram]. rewrite (no_wrap (base+4)) by lia.
  unfold step at 1. rewrite middle_fetch by auto.
  cbn [rip rsp rdi rax ram]. replace (base+4+4) with (base+8) by lia.
  rewrite (no_wrap (base+8)) by lia.
  unfold step. rewrite return_fetch. cbn [ram rsp]. rewrite missing. reflexivity.
Qed.
Close Scope Z_scope.
