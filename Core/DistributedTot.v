(** * DistributedTot — soundness of the Distributed-tot rule (Section 5.2).

    Partial correctness (Distributed.v) tracks the (θ, C)-expectation of
    every occurrence's virtual completion.  Total correctness has to show
    that the mass carrying that expectation terminates.  The paper's
    argument runs along the checkpoint normal form; here it runs along a
    "shadow": for every occurrence a sub-multiset of its virtual completion
    consisting of states that satisfy θ, carry positive mass, and descend
    from the initial θ-mass through θ-states only.  The shadows carry at
    least V_Γ (the premises of the rule, exactly as for Distributed), and
    the bound function t strictly decreases on them at every rendezvous
    while the pending code only shrinks between rendezvous.  A single
    natural-number measure on live occurrences therefore drops at every
    round, so after finitely many rounds every live shadow is empty and all
    the expectation sits in terminated occurrences. **)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From Stdlib Require Import Reals.Reals Lra ZArith Bool.Bool.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts
                                Configurations Distributed.
Import ListNotations.

Local Open Scope R_scope.
Local Open Scope matrix_scope.

(** ****************************************************************** **)
(** * Sub-multisets                                                     **)
(** ****************************************************************** **)

(* [submset E F]: E is a sub-multiset of F (Semantics.v). *)

Lemma submset_perm : forall {A} (E F F' : list A), Permutation F F' -> submset E F -> submset E F'.
Proof. intros A E F F' Hp (rest & Hr). exists rest. eapply Permutation_trans; [apply Permutation_sym; exact Hp | exact Hr]. Qed.

Lemma submset_in : forall {A} (E F : list A) x, submset E F -> In x E -> In x F.
Proof. intros A E F x (rest & Hr) Hx. eapply Permutation_in; [apply Permutation_sym; exact Hr |]. apply in_or_app. auto. Qed.

Lemma submset_trans : forall {A} (E F G : list A), submset E F -> submset F G -> submset E G.
Proof.
  intros A E F G (r1 & H1) (r2 & H2). exists (r1 ++ r2).
  eapply Permutation_trans; [exact H2 |]. rewrite app_assoc. apply Permutation_app_tail. exact H1.
Qed.

Lemma submset_nil_r : forall {A} (E : list A), submset E [] -> E = [].
Proof.
  intros A E (rest & Hr). apply Permutation_nil in Hr. destruct E; [reflexivity | discriminate].
Qed.

Lemma submset_single : forall {A} (E : list A) a, submset E [a] -> E = [] \/ E = [a].
Proof.
  intros A E a (rest & Hr).
  destruct E as [| b [| c E']]; [left; reflexivity | |].
  - right. simpl in Hr. apply Permutation_length_1_inv in Hr.
    destruct rest; [| discriminate]. injection Hr as ->. reflexivity.
  - exfalso. apply Permutation_length in Hr. simpl in Hr. rewrite length_app in Hr. simpl in Hr. lia.
Qed.

Lemma submset_flat_map : forall {A B} (f : A -> list B) (E F : list A),
    submset E F -> submset (flat_map f E) (flat_map f F).
Proof.
  intros A B f E F (rest & Hr). exists (flat_map f rest).
  rewrite <- flat_map_app. apply Permutation_flat_map. exact Hr.
Qed.

Lemma submset_app_split : forall {A} (E A1 A2 : list A),
    submset E (A1 ++ A2) ->
    exists E1 E2, Permutation E (E1 ++ E2) /\ submset E1 A1 /\ submset E2 A2.
Proof.
  intros A E A1; revert E; induction A1 as [| a A1 IH]; intros E A2 (rest & Hr).
  - exists [], E. split; [apply Permutation_refl |]. split; [exists []; apply Permutation_refl |].
    exists rest. exact Hr.
  - simpl in Hr.
    assert (Hin : In a (E ++ rest)) by (eapply Permutation_in; [exact Hr | left; reflexivity]).
    apply in_app_or in Hin as [Hin | Hin].
    + destruct (in_split _ _ Hin) as (E1 & E2 & ->).
      assert (Hr' : Permutation (A1 ++ A2) ((E1 ++ E2) ++ rest)).
      { rewrite <- app_assoc.
        apply (Permutation_app_inv [] (A1 ++ A2) E1 (E2 ++ rest) a). simpl.
        eapply Permutation_trans; [exact Hr |]. rewrite <- app_assoc. apply Permutation_refl. }
      destruct (IH (E1 ++ E2) A2 (ex_intro _ rest Hr')) as (F1 & F2 & Hp & (r1 & H1) & H2).
      exists (a :: F1), F2. split; [| split].
      * eapply Permutation_trans; [apply Permutation_sym; apply Permutation_middle |].
        simpl. apply Permutation_cons; [reflexivity | exact Hp].
      * exists r1. simpl. apply Permutation_cons; [reflexivity | exact H1].
      * exact H2.
    + destruct (in_split _ _ Hin) as (r1 & r2 & ->).
      assert (Hr' : Permutation (A1 ++ A2) (E ++ r1 ++ r2)).
      { rewrite app_assoc.
        apply (Permutation_app_inv [] (A1 ++ A2) (E ++ r1) r2 a). simpl.
        eapply Permutation_trans; [exact Hr |]. rewrite app_assoc. apply Permutation_refl. }
      destruct (IH E A2 (ex_intro _ (r1 ++ r2) Hr')) as (F1 & F2 & Hp & (r & H1) & H2).
      exists F1, F2. split; [exact Hp | split; [| exact H2]].
      exists (a :: r). simpl. eapply Permutation_trans; [apply perm_skip; exact H1 |].
      apply Permutation_middle.
Qed.

Lemma submset_flat_map_split : forall {A B} (f : A -> list B) (H : list A) (E : list B),
    submset E (flat_map f H) ->
    exists Es, Forall2 (fun x E' => submset E' (f x)) H Es /\ Permutation E (concat Es).
Proof.
  intros A B f H; induction H as [| h H IH]; intros E HE; simpl in HE.
  - apply submset_nil_r in HE. subst. exists []. split; [constructor | apply Permutation_refl].
  - destruct (submset_app_split E (f h) (flat_map f H) HE) as (E1 & E2 & Hp & H1 & H2).
    destruct (IH E2 H2) as (Es & HF & Hp2).
    exists (E1 :: Es). split; [constructor; assumption |].
    simpl. eapply Permutation_trans; [exact Hp |]. apply Permutation_app_head. exact Hp2.
Qed.

(** Splitting a list by a property decided pointwise. **)
Lemma split_by : forall {A} (Q : A -> Prop) (l : list A),
    (forall x, Q x \/ ~ Q x) ->
    exists l1 l2, Permutation l (l1 ++ l2) /\ Forall Q l1 /\ Forall (fun x => ~ Q x) l2.
Proof.
  intros A Q l Hdec; induction l as [| x l IH].
  - exists [], []. split; [apply Permutation_refl | split; constructor].
  - destruct IH as (l1 & l2 & Hp & H1 & H2).
    destruct (Hdec x) as [Hx | Hx].
    + exists (x :: l1), l2. split; [simpl; apply Permutation_cons; [reflexivity | exact Hp] |].
      split; [constructor; assumption | exact H2].
    + exists l1, (x :: l2). split; [| split; [exact H1 | constructor; assumption]].
      eapply Permutation_trans; [apply Permutation_cons; [reflexivity | exact Hp] |].
      apply Permutation_middle.
Qed.

Lemma Rsum_le_eq : forall {A} (f g : A -> R) (l : list A),
    (forall x, In x l -> f x <= g x) -> Rsum g l <= Rsum f l ->
    forall x, In x l -> f x = g x.
Proof.
  intros A f g l; induction l as [| a l IH]; intros Hle Hsum x Hx; [contradiction |].
  rewrite !Rsum_cons in Hsum.
  pose proof (Hle a (or_introl eq_refl)) as Ha.
  pose proof (Rsum_le_in f g l (fun y Hy => Hle y (or_intror Hy))) as Hl.
  destruct Hx as [<- | Hx]; [lra |].
  apply IH; [intros y Hy; apply Hle; right; exact Hy | lra | exact Hx].
Qed.

Lemma forallb_false_in : forall {A} (f : A -> bool) (l : list A),
    forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  intros A f l; induction l as [| a l IH]; simpl; intro H; [discriminate |].
  apply andb_false_iff in H as [H | H].
  - exists a. auto.
  - destruct (IH H) as (x & Hx & Hfx). exists x. auto.
Qed.

Lemma flat_map_nil_in : forall {A B} (f : A -> list B) (l : list A) x,
    flat_map f l = [] -> In x l -> f x = [].
Proof.
  intros A B f l x H Hx. induction l as [| a l IH]; [contradiction |].
  simpl in H. apply app_eq_nil in H as [Ha Hl]. destruct Hx as [<- | Hx]; [exact Ha | apply IH; assumption].
Qed.

Lemma in_sum_le : forall {A} (f : A -> nat) (l : list A) x,
    In x l -> (f x <= fold_right plus 0 (map f l))%nat.
Proof.
  intros A f l x Hx; induction l as [| a l IH]; [contradiction |].
  simpl. destruct Hx as [<- | Hx]; [lia |]. specialize (IH Hx). lia.
Qed.

(** ****************************************************************** **)
(** * The rule                                                          **)
(** ****************************************************************** **)

Lemma Forall2_impl_in : forall {A B} (R R' : A -> B -> Prop) (l : list A) (l' : list B),
    Forall2 R l l' -> (forall x y, In x l -> In y l' -> R x y -> R' x y) -> Forall2 R' l l'.
Proof.
  intros A B R R' l l' H; induction H as [| x y l l' Hxy H IH]; intro Himp; constructor.
  - apply Himp; [left; reflexivity | left; reflexivity | exact Hxy].
  - apply IH. intros x' y' Hx' Hy' Hr. apply Himp; [right; exact Hx' | right; exact Hy' | exact Hr].
Qed.

Lemma Forall2_concat : forall {A B} (R : A -> B -> Prop) (ls : list (list A)) (ms : list (list B)),
    Forall2 (Forall2 R) ls ms -> Forall2 R (concat ls) (concat ms).
Proof. intros A B R ls ms H; induction H; simpl; [constructor | apply Forall2_app; assumption]. Qed.

Section Tot.
  Context {dim : nat} (Σ : interp dim) (P : program) (Γ : assertion dim) (θ : formula) (C : qpred dim)
          (t : expr) (ξ : var).
  Hypothesis Hwf : wf_interp Σ.
  Hypothesis Hstd : standard_rels Σ.
  Hypothesis Hwfp : well_formed P.
  Hypothesis Hsep : separated Σ P.
  Hypothesis HwfΘ : wf_assertion Σ (mk_assertion θ C).
  Hypothesis Hξ : ~ In ξ (formula_vars θ ++ expr_vars t ++ program_cv P).
  Hypothesis Ht : forall s, holds Σ s θ -> exists z, eval Σ s t = v_int z /\ (0 <= z)%Z.
  Hypothesis Hterm : forall s, holds Σ s θ -> no_pair_enabled Σ P s -> holds Σ s (term_formula P).
  Hypothesis Hinit : valid_den Σ Γ (init_block P) (mk_assertion θ C).
  Hypothesis Hcomm : forall i j bra brb x e, matching_pair P i j bra brb x e ->
      valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C).
  Hypothesis Hbnd : forall i j bra brb x e, matching_pair P i j bra brb x e ->
      valid_den Σ (mk_assertion (f_and (pair_guard θ bra brb) (f_eq t (e_var ξ))) q_id)
                (comm_block bra brb x e) (mk_assertion (f_bexp (b_lt t (e_var ξ))) q_id).

  Let Hown : ownership P := proj1 (proj2 Hwfp).

  Lemma ξ_notin_θ : ~ In ξ (formula_vars θ).
  Proof. intro H. apply Hξ. apply in_or_app. auto. Qed.
  Lemma ξ_notin_t : ~ In ξ (expr_vars t).
  Proof. intro H. apply Hξ. apply in_or_app. right. apply in_or_app. auto. Qed.
  Lemma ξ_notin_cv : ~ In ξ (program_cv P).
  Proof. intro H. apply Hξ. apply in_or_app. right. apply in_or_app. auto. Qed.

  (** ** Good states and junk **)

  Definition good (st : cqstate dim) : Prop := holds Σ (fst st) θ /\ 0 < fst (trace (snd st)).

  Lemma good_dec : forall st, good st \/ ~ good st.
  Proof.
    intros [s ρ]. unfold good, holds. simpl.
    destruct (formula_holds Σ s θ); destruct (Rlt_dec 0 (fst (trace ρ))); auto;
      right; intros [H1 H2]; auto; discriminate.
  Qed.

  Lemma not_good_zero : forall st, qstate_ok (snd st) -> ~ good st -> expectation Σ (mk_assertion θ C) st = 0.
  Proof.
    intros [s ρ] Hok Hng. simpl in Hok. unfold good in Hng. simpl in Hng.
    destruct (formula_holds Σ s θ) eqn:Hθ.
    - assert (Htr : fst (trace ρ) <= 0).
      { destruct (Rlt_dec 0 (fst (trace ρ))) as [Hlt | Hlt]; [exfalso; apply Hng; split; [exact Hθ | exact Hlt] | lra]. }
      pose proof (expectation_le_trace Σ (mk_assertion θ C) s ρ HwfΘ Hok). pose proof (wf_nonneg Σ (mk_assertion θ C) HwfΘ s ρ Hok). lra.
    - apply expectation_not_holds. exact Hθ.
  Qed.

  Lemma post_ens_junk : forall J, ens_ok J -> Forall (fun st => ~ good st) J -> post_ens Σ (mk_assertion θ C) J = 0.
  Proof.
    intros J Hok Hj. rewrite post_ens_Rsum. rewrite (Rsum_ext_in _ (fun _ => 0)); [apply Rsum_const0 |].
    intros st Hst. unfold ens_ok in Hok. rewrite Forall_forall in Hok, Hj. apply not_good_zero; auto.
  Qed.

  (** ** Measures **)

  Definition tval (st : cqstate dim) : nat :=
    match eval Σ (fst st) t with v_int z => Z.to_nat z | _ => 0%nat end.
  Definition tmax (E : ensemble dim) : nat := list_max (map tval E).

  Lemma tmax_le_in : forall E E', (forall st, In st E' -> In st E) -> (tmax E' <= tmax E)%nat.
  Proof.
    intros E E' Hin. unfold tmax. apply list_max_le. apply Forall_forall. intros k Hk.
    apply in_map_iff in Hk as (st & <- & Hst).
    pose proof (proj1 (list_max_le (map tval E) (list_max (map tval E))) (Nat.le_refl _)) as HF.
    rewrite Forall_forall in HF. apply HF. apply in_map. apply Hin. exact Hst.
  Qed.

  Lemma tmax_lt : forall E E', E' <> [] ->
      (forall st2, In st2 E' -> exists st1, In st1 E /\ (tval st2 < tval st1)%nat) -> (tmax E' < tmax E)%nat.
  Proof.
    intros E E' Hne Hlt. unfold tmax. apply list_max_lt; [destruct E'; [contradiction | discriminate] |].
    apply Forall_forall. intros k Hk. apply in_map_iff in Hk as (st2 & <- & Hst2).
    destruct (Hlt st2 Hst2) as (st1 & Hst1 & H12).
    pose proof (proj1 (list_max_le (map tval E) (list_max (map tval E))) (Nat.le_refl _)) as HF.
    rewrite Forall_forall in HF. specialize (HF (tval st1) (in_map _ _ _ Hst1)). lia.
  Qed.

  Definition csize (T : proc_res) : nat := match T with pr_loop R _ => rsize R | pr_done => 0%nat end.
  Definition psize (D : dresidual) : nat := fold_right plus 0%nat (map csize D).
  Definition isdone (T : proc_res) : bool := match T with pr_done => true | _ => false end.
  Definition ndone (D : dresidual) : nat := length (filter isdone D).
  Definition gproc_size (S : gproc) : nat :=
    (lsize (p_init S) + fold_right plus 0%nat (map (fun br => lsize (br_body br)) (p_loop S)))%nat.
  Definition gsize : nat := fold_right plus 0%nat (map gproc_size P).
  Definition K : nat := (gsize + length P + 1)%nat.
  Definition mu (D : dresidual) : nat := (psize D + (length P - ndone D))%nat.
  Definition nu (o : occurrence dim) (E : ensemble dim) : nat := ((tmax E + 1) * K + mu (fst o))%nat.

  Lemma psize_app : forall D1 D2, psize (D1 ++ D2) = (psize D1 + psize D2)%nat.
  Proof.
    intros; unfold psize; rewrite map_app, fold_right_app.
    induction (map csize D1) as [| a l IH]; simpl; [reflexivity | rewrite IH; lia].
  Qed.
  Lemma psize_cons : forall T D, psize (T :: D) = (csize T + psize D)%nat.
  Proof. reflexivity. Qed.
  Lemma ndone_app : forall D1 D2, ndone (D1 ++ D2) = (ndone D1 + ndone D2)%nat.
  Proof. intros; unfold ndone; rewrite filter_app, length_app; reflexivity. Qed.
  Lemma ndone_cons : forall T D, ndone (T :: D) = ((if isdone T then 1 else 0) + ndone D)%nat.
  Proof. intros; unfold ndone; simpl; destruct (isdone T); reflexivity. Qed.
  Lemma ndone_le : forall D, (ndone D <= length D)%nat.
  Proof. intro D. unfold ndone. induction D as [| T D IH]; simpl; [lia |]. destruct (isdone T); simpl; lia. Qed.

  Lemma mu_set_nth_loop : forall D i R0 K0 R,
      nth_error D i = Some (pr_loop R0 K0) -> (rsize R < rsize R0)%nat ->
      (mu (set_nth D i (pr_loop R K0)) < mu D)%nat.
  Proof.
    intros D i R0 K0 R HD Hlt. destruct (nth_error_split_at D i _ HD) as (D1 & D2 & -> & <-).
    rewrite set_nth_app. unfold mu. rewrite !psize_app, !psize_cons, !ndone_app, !ndone_cons. simpl. lia.
  Qed.

  Lemma mu_set_nth_done : forall D i K0,
      nth_error D i = Some (pr_loop ↓ K0) -> length D = length P ->
      (mu (set_nth D i pr_done) < mu D)%nat.
  Proof.
    intros D i K0 HD Hlen. destruct (nth_error_split_at D i _ HD) as (D1 & D2 & -> & <-).
    rewrite set_nth_app. unfold mu. rewrite !psize_app, !psize_cons, !ndone_app, !ndone_cons. simpl.
    pose proof (ndone_le D1). pose proof (ndone_le D2). rewrite length_app in Hlen. simpl in Hlen. lia.
  Qed.

  Lemma not_terminated_loop : forall D i R K0,
      nth_error D i = Some (pr_loop R K0) -> dres_terminated_b D = false.
  Proof.
    intros D i R K0 HD. apply not_true_is_false. intro H. unfold dres_terminated_b in H.
    rewrite forallb_forall in H. specialize (H _ (nth_error_In _ _ HD)). discriminate.
  Qed.

  (** ** The size invariant: pending code is a residual of the process's own code **)

  Definition size_inv (D : dresidual) : Prop :=
    forall k R K', nth_error D k = Some (pr_loop R K') ->
      exists Sk, nth_error P k = Some Sk /\ (rsize R <= gproc_size Sk)%nat.

  Lemma body_size_le : forall S br, In br (p_loop S) -> (lsize (br_body br) <= gproc_size S)%nat.
  Proof. intros S br H. unfold gproc_size. pose proof (in_sum_le (fun br => lsize (br_body br)) _ _ H). lia. Qed.

  Lemma psize_le_gsize_gen : forall D Q,
      length D = length Q ->
      (forall k R K', nth_error D k = Some (pr_loop R K') ->
         exists Sk, nth_error Q k = Some Sk /\ (rsize R <= gproc_size Sk)%nat) ->
      (psize D <= fold_right plus 0%nat (map gproc_size Q))%nat.
  Proof.
    intros D; induction D as [| T D IH]; intros Q Hlen Hinv; destruct Q as [| Sq Q]; simpl in *; try discriminate;
      [unfold psize; simpl; lia |].
    assert (Hrec : (psize D <= fold_right plus 0%nat (map gproc_size Q))%nat).
    { apply IH; [lia |]. intros k R K' Hk. apply (Hinv (S k) R K' Hk). }
    assert (Hhd : (csize T <= gproc_size Sq)%nat).
    { destruct T as [| R K']; simpl; [lia |].
      destruct (Hinv 0%nat R K' eq_refl) as (Sk & HSk & Hle). simpl in HSk. injection HSk as <-. exact Hle. }
    unfold psize in *. simpl. lia.
  Qed.

  Lemma mu_le : forall D, length D = length P -> size_inv D -> (mu D <= gsize + length P)%nat.
  Proof.
    intros D Hlen Hinv. unfold mu, gsize.
    pose proof (psize_le_gsize_gen D P Hlen Hinv). lia.
  Qed.

  Lemma size_inv_initial : size_inv (prog_res P).
  Proof.
    intros k R K' HT. unfold prog_res in HT. rewrite nth_error_map in HT.
    destruct (nth_error P k) as [Sk |] eqn:HSk; [| discriminate]. simpl in HT. injection HT as <- <-.
    exists Sk. split; [reflexivity |]. simpl. unfold gproc_size. lia.
  Qed.

  Lemma comp_step_size : forall D st H,
      occ_inv Σ P (D, st) -> size_inv D -> Σ ⊳ ‹ D, st › ⇝ H -> Forall (fun o => size_inv (fst o)) H.
  Proof.
    intros D st H (Hlen & Hinv & _) Hsz Hstep. simpl in Hlen, Hinv.
    inversion Hstep as [D0 i L K0 st0 Gl HD Hl
                       | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                       | D0 i Ki s ρ HDi Hfalse]; subst.
    - apply Forall_forall. intros o Ho. unfold ungroup in Ho.
      apply in_flat_map in Ho as (c & Hc & Ho). apply in_map_iff in Ho as (st' & <- & _).
      apply in_map_iff in Hc as (c0 & <- & Hc0). simpl.
      intros k R K' HT. destruct (Nat.eq_dec i k) as [<- | Hik].
      + rewrite nth_error_set_nth_eq in HT by (apply (nth_error_length _ _ _ HD)). injection HT as <- <-.
        destruct (Hsz i _ _ HD) as (Si & HSi & Hle). exists Si. split; [exact HSi |].
        pose proof (local_step_rsize Σ L [st] Gl Hl c0 Hc0). simpl in Hle. lia.
      + rewrite nth_error_set_nth_neq in HT by exact Hik. apply (Hsz k R K' HT).
    - destruct (Hinv i _ HDi) as (Si & HSi & HKi & _). destruct (Hinv j _ HDj) as (Sj & HSj & HKj & _).
      simpl in HKi, HKj. subst Ki Kj.
      constructor; [| constructor]. simpl. intros k R K' HT.
      destruct (Nat.eq_dec j k) as [<- | Hjk].
      + rewrite nth_error_set_nth_eq in HT by (rewrite set_nth_length; apply (nth_error_length _ _ _ HDj)).
        injection HT as <- <-. exists Sj. split; [exact HSj |]. simpl. apply body_size_le. apply (nth_error_In _ _ Hb).
      + rewrite nth_error_set_nth_neq in HT by exact Hjk.
        destruct (Nat.eq_dec i k) as [<- | Hik].
        * rewrite nth_error_set_nth_eq in HT by (apply (nth_error_length _ _ _ HDi)).
          injection HT as <- <-. exists Si. split; [exact HSi |]. simpl. apply body_size_le. apply (nth_error_In _ _ Ha).
        * rewrite nth_error_set_nth_neq in HT by exact Hik. apply (Hsz k R K' HT).
    - constructor; [| constructor]. simpl. intros k R K' HT.
      destruct (Nat.eq_dec i k) as [<- | Hik].
      + rewrite nth_error_set_nth_eq in HT by (apply (nth_error_length _ _ _ HDi)). discriminate.
      + rewrite nth_error_set_nth_neq in HT by exact Hik. apply (Hsz k R K' HT).
  Qed.

  Lemma round_size : forall G G',
      cfg_inv Σ P G -> Forall (fun o => size_inv (fst o)) G -> Σ ⊳ G ⟹ G' -> Forall (fun o => size_inv (fst o)) G'.
  Proof.
    intros G G' Hinv Hsz (Hs & HF & ->).
    unfold cfg_inv in Hinv. induction HF as [| o H G Hs' Hadv HF IH]; simpl; [constructor |].
    inversion Hinv as [| ? ? Ho HG]; subst. inversion Hsz as [| ? ? Hso HsG]; subst.
    apply Forall_app. split; [| apply IH; assumption].
    inversion Hadv as [? ? Hstep | ? Hne']; subst.
    - destruct o as [D st]. apply (comp_step_size D st H Ho Hso Hstep).
    - constructor; [exact Hso | constructor].
  Qed.

  (** ** A live occurrence can always move **)

  Lemma pend_nil_components : forall D k T,
      pend D = [] -> nth_error D k = Some T -> T = pr_done \/ exists K', T = pr_loop ↓ K'.
  Proof.
    intros D k T Hp HT. pose proof (flat_map_nil_in pend_of D T Hp (nth_error_In _ _ HT)) as H.
    destruct T as [| [| L] K']; simpl in H; [left; reflexivity | right; exists K'; reflexivity | discriminate].
  Qed.

  Lemma fconj_true_in : forall s (ps : list formula),
      formula_holds Σ s (fconj ps) = true -> forall p, In p ps -> formula_holds Σ s p = true.
  Proof.
    intros s ps; induction ps as [| p ps IH]; simpl; intros H q Hq; [contradiction |].
    apply andb_true_iff in H as [Hp Hps]. destruct Hq as [<- | Hq]; [exact Hp | apply IH; assumption].
  Qed.

  Lemma term_formula_false : forall s,
      formula_holds Σ s (term_formula P) = true ->
      forall i Si, nth_error P i = Some Si -> Forall (fun br => evalb Σ s (br_cond br) = false) (p_loop Si).
  Proof.
    intros s H i Si HSi. apply Forall_forall. intros br Hbr.
    unfold term_formula in H.
    pose proof (fconj_true_in s _ H (f_not (f_bexp (br_cond br)))) as Hp.
    simpl in Hp. apply negb_true_iff. apply Hp.
    apply in_flat_map. exists Si. split; [apply (nth_error_In _ _ HSi) |].
    apply in_map_iff. exists br. auto.
  Qed.

  Lemma live_not_stuck : forall D (st st1 : cqstate dim),
      occ_inv Σ P (D, st) -> dres_terminated_b D = false ->
      In st1 (VC Σ (D, st)) -> holds Σ (fst st1) θ ->
      ~ enabled Σ (D, st) -> False.
  Proof.
    intros D st st1 (Hlen & Hinv & Hok) Hnt Hst1 Hθ Hne'. simpl in Hlen, Hinv, Hok.
    destruct (pend D) as [| L Ls] eqn:Hpend.
    - unfold VC in Hst1. simpl in Hst1. rewrite Hpend in Hst1. simpl in Hst1.
      destruct Hst1 as [<- | []]. destruct st as [s ρ]. simpl in Hθ.
      assert (Hnp : no_pair_enabled Σ P s).
      { intros i j bra brb x e Hm [Hga Hgb].
        inversion Hm as [i' j' Si Sj a b bra' brb' x' e' Hij HSi HSj Ha Hb Heff]; subst.
        assert (Hi : (i < length D)%nat) by (rewrite Hlen; apply (nth_error_length _ _ _ HSi)).
        assert (Hj : (j < length D)%nat) by (rewrite Hlen; apply (nth_error_length _ _ _ HSj)).
        destruct (nth_error D i) as [Ti |] eqn:HDi; [| apply nth_error_None in HDi; lia].
        destruct (nth_error D j) as [Tj |] eqn:HDj; [| apply nth_error_None in HDj; lia].
        destruct (pend_nil_components D i Ti Hpend HDi) as [-> | (Ki & ->)].
        - destruct (Hinv i _ HDi) as (Si' & HSi' & Hfalse). rewrite HSi in HSi'. injection HSi' as <-.
          rewrite Forall_forall in Hfalse. specialize (Hfalse bra (nth_error_In _ _ Ha)).
          unfold holds in Hga. cbn [formula_holds] in Hga. cbn [fst] in Hfalse. rewrite Hfalse in Hga. discriminate.
        - destruct (pend_nil_components D j Tj Hpend HDj) as [-> | (Kj & ->)].
          + destruct (Hinv j _ HDj) as (Sj' & HSj' & Hfalse). rewrite HSj in HSj'. injection HSj' as <-.
            rewrite Forall_forall in Hfalse. specialize (Hfalse brb (nth_error_In _ _ Hb)).
            unfold holds in Hgb. cbn [formula_holds] in Hgb. cbn [fst] in Hfalse. rewrite Hfalse in Hgb. discriminate.
          + destruct (Hinv i _ HDi) as (Si' & HSi' & HKi & _). rewrite HSi in HSi'. injection HSi' as <-.
            destruct (Hinv j _ HDj) as (Sj' & HSj' & HKj & _). rewrite HSj in HSj'. injection HSj' as <-.
            simpl in HKi, HKj. subst Ki Kj.
            apply Hne'. eexists.
            apply (Semantics.Communicate Σ D i j (p_loop Si) (p_loop Sj) a b bra brb x e s ρ);
              [lia | exact HDi | exact HDj | exact Ha | exact Hb | exact Heff | exact Hga | exact Hgb]. }
      pose proof (Hterm s Hθ Hnp) as HT. unfold holds in HT.
      destruct (forallb_false_in _ _ Hnt) as (T & HT' & Hd).
      destruct (In_nth_error _ _ HT') as [k Hk].
      destruct (pend_nil_components D k T Hpend Hk) as [-> | (K' & ->)]; [discriminate |].
      destruct (Hinv k _ Hk) as (Sk & HSk & HK & _). simpl in HK. subst K'.
      apply Hne'. eexists. apply (Semantics.Loop_Exit Σ D k (p_loop Sk) s ρ Hk).
      apply (term_formula_false s HT k Sk HSk).
    - assert (HL : In L (pend D)) by (rewrite Hpend; left; reflexivity).
      destruct (pend_in D L HL) as (k & K' & Hk).
      destruct (local_step_total Σ L [st]) as [Gl HGl].
      apply Hne'. eexists. apply (Semantics.Interleave Σ D k L K' st Gl Hk HGl).
  Qed.

  (** ** The bound function decreases at every rendezvous **)

  (** The communication block and guard formula, oriented as the premises are. **)
  Lemma orient : forall D i j Ki Kj a b bra brb x e s (ρ : qstate dim),
      occ_inv Σ P (D, (s, ρ)) -> i <> j ->
      nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
      nth_error Ki a = Some bra -> nth_error Kj b = Some brb ->
      eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
      exists cb φg,
        (forall st, Permutation (denote1 Σ cb st) (denote1 Σ (comm_block bra brb x e) st))
        /\ valid_den Σ (mk_assertion (f_and φg (f_eq t (e_var ξ))) q_id) cb
                     (mk_assertion (f_bexp (b_lt t (e_var ξ))) q_id)
        /\ (forall s', evalb Σ s' (br_cond bra) = true -> evalb Σ s' (br_cond brb) = true ->
              formula_holds Σ s' φg = formula_holds Σ s' θ)
        /\ (forall s' v, formula_holds Σ (s' ⟪ ξ ↦ v ⟫) φg = formula_holds Σ s' φg)
        /\ incl (lblock_cv cb) (program_cv P).
  Proof.
    intros D i j Ki Kj a b bra brb x e s ρ (Hlen & Hinv & Hok) Hij HDi HDj Ha Hb Heff.
    simpl in Hinv.
    destruct (Hinv i _ HDi) as (Si & HSi & HKi & _). destruct (Hinv j _ HDj) as (Sj & HSj & HKj & _).
    simpl in HKi, HKj. subst Ki Kj.
    pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
    assert (Hcv : forall bra' brb' Si' Sj' x' e', In bra' (p_loop Si') -> In brb' (p_loop Sj') ->
                    In Si' P -> In Sj' P -> eff (br_act bra') (br_act brb') = Some (l_assign x' e') ->
                    incl (lblock_cv (comm_block bra' brb' x' e')) (program_cv P)).
    { intros bra' brb' Si' Sj' x' e' Hbra' Hbrb' HSi' HSj' Heff' z Hz.
      destruct (eff_vars _ _ _ _ Heff') as [Hx' He'].
      unfold program_cv. apply in_flat_map. unfold lblock_cv, comm_block in Hz. simpl in Hz.
      destruct Hz as [-> | Hz].
      - destruct Hx' as [Hx' | Hx']; [exists Si' | exists Sj']; split; try assumption;
          apply gproc_cv_change; [apply (gproc_change_act Si' bra' Hbra' _ Hx') | apply (gproc_change_act Sj' brb' Hbrb' _ Hx')].
      - apply in_app_or in Hz as [Hz | Hz].
        + apply in_app_or in Hz as [Hz | Hz]; [exists Si' | exists Sj']; split; try assumption;
            apply gproc_cv_change; [apply (gproc_change_body Si' bra' Hbra' z Hz) | apply (gproc_change_body Sj' brb' Hbrb' z Hz)].
        + apply in_app_or in Hz as [Hz | Hz].
          * apply He' in Hz. apply in_app_or in Hz as [Hz | Hz]; [exists Si' | exists Sj']; split; try assumption;
              apply gproc_cv_read; [apply (gproc_read_act Si' bra' Hbra' z Hz) | apply (gproc_read_act Sj' brb' Hbrb' z Hz)].
          * apply in_app_or in Hz as [Hz | Hz]; [exists Si' | exists Sj']; split; try assumption;
              apply gproc_cv_read; [apply (gproc_read_body Si' bra' Hbra' z Hz) | apply (gproc_read_body Sj' brb' Hbrb' z Hz)]. }
    assert (Hguard : forall br' S', In br' (p_loop S') -> In S' P -> ~ In ξ (bexpr_vars (br_cond br'))).
    { intros br' S' Hbr' HS' Hc. apply ξ_notin_cv. unfold program_cv. apply in_flat_map. exists S'. split; [exact HS' |].
      apply gproc_cv_read. apply (gproc_read_guard S' br' Hbr' ξ Hc). }
    assert (Hpg : forall br1 br2 S1 S2, In br1 (p_loop S1) -> In br2 (p_loop S2) -> In S1 P -> In S2 P ->
                  forall s' v, formula_holds Σ (s' ⟪ ξ ↦ v ⟫) (pair_guard θ br1 br2) = formula_holds Σ s' (pair_guard θ br1 br2)).
    { intros br1 br2 S1 S2 H1 H2 HS1 HS2 s' v. apply formula_holds_update_notin.
      unfold pair_guard. simpl. intro Hc. apply in_app_or in Hc as [Hc | Hc]; [apply ξ_notin_θ; exact Hc |].
      apply in_app_or in Hc as [Hc | Hc]; [apply (Hguard br1 S1 H1 HS1 Hc) | apply (Hguard br2 S2 H2 HS2 Hc)]. }
    destruct (lt_eq_lt_dec i j) as [[Hlt | Heq] | Hgt]; [| contradiction |].
    - exists (comm_block bra brb x e), (pair_guard θ bra brb). split; [| split; [| split; [| split]]].
      + intro st. apply Permutation_refl.
      + apply (Hbnd i j bra brb x e). apply (mk_matching_pair P i j Si Sj a b bra brb x e Hlt HSi HSj Ha Hb Heff).
      + intros s' Hga Hgb. unfold pair_guard. simpl. rewrite Hga, Hgb. rewrite !andb_true_r. reflexivity.
      + apply (Hpg bra brb Si Sj Hbra Hbrb (nth_error_In _ _ HSi) (nth_error_In _ _ HSj)).
      + apply (Hcv bra brb Si Sj x e Hbra Hbrb (nth_error_In _ _ HSi) (nth_error_In _ _ HSj) Heff).
    - exists (comm_block brb bra x e), (pair_guard θ brb bra).
      assert (Heff' : eff (br_act brb) (br_act bra) = Some (l_assign x e)) by (rewrite eff_sym; exact Heff).
      split; [| split; [| split; [| split]]].
      + intros [s' ρ']. rewrite !denote1_comm_block.
        apply (comm2 Σ (br_body brb) (br_body bra) _ Hwf).
        apply (blocks_indep Σ P j i Sj Si _ _ Hown Hsep (not_eq_sym Hij) HSj HSi);
          split; [| split | | split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body.
      + apply (Hbnd j i brb bra x e). apply (mk_matching_pair P j i Sj Si b a brb bra x e Hgt HSj HSi Hb Ha Heff').
      + intros s' Hga Hgb. unfold pair_guard. simpl. rewrite Hga, Hgb. rewrite !andb_true_r. reflexivity.
      + apply (Hpg brb bra Sj Si Hbrb Hbra (nth_error_In _ _ HSj) (nth_error_In _ _ HSi)).
      + apply (Hcv brb bra Sj Si x e Hbrb Hbra (nth_error_In _ _ HSj) (nth_error_In _ _ HSi) Heff').
  Qed.

  Lemma bound_state : forall D i j Ki Kj a b bra brb x e s (ρ : qstate dim) st1 st2,
      occ_inv Σ P (D, (s, ρ)) -> i <> j ->
      nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
      nth_error Ki a = Some bra -> nth_error Kj b = Some brb ->
      eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
      sat Σ s (br_cond bra) -> sat Σ s (br_cond brb) ->
      In st1 (VC Σ (D, (s, ρ))) -> good st1 ->
      In st2 (denote1 Σ (comm_block bra brb x e) st1) -> good st2 ->
      (tval st2 < tval st1)%nat.
  Proof.
    intros D i j Ki Kj a b bra brb x e s ρ st1 st2 Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb Hst1 Hg1 Hst2 Hg2.
    pose proof Hinv as (Hlen & Hcomps & Hok). simpl in Hcomps, Hok.
    destruct (Hcomps i _ HDi) as (Si & HSi & HKi & _). destruct (Hcomps j _ HDj) as (Sj & HSj & HKj & _).
    simpl in HKi, HKj. subst Ki Kj.
    pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
    destruct (orient D i j _ _ a b bra brb x e s ρ Hinv Hij HDi HDj Ha Hb Heff)
      as (cb & φg & Hcb & Hv & Hφg & Hφξ & Hcbcv).
    pose proof (run_ok Σ (pend D) (s, ρ) Hwf Hok) as HVCok. unfold ens_ok in HVCok. rewrite Forall_forall in HVCok.
    pose proof (HVCok st1 Hst1) as Hok1.
    destruct st1 as [s1 ρ1]. simpl in Hok1. destruct Hg1 as [Hθ1 Htr1]. simpl in Hθ1, Htr1.
    assert (Hga : evalb Σ s1 (br_cond bra) = true).
    { rewrite <- Hsa. apply (pend_guard_stable Σ P (s, ρ) D i Si (p_loop Si) bra (s1, ρ1) Hown Hcomps HDi HSi Hbra Hst1). }
    assert (Hgb : evalb Σ s1 (br_cond brb) = true).
    { rewrite <- Hsb. apply (pend_guard_stable Σ P (s, ρ) D j Sj (p_loop Sj) brb (s1, ρ1) Hown Hcomps HDj HSj Hbrb Hst1). }
    destruct (Ht s1 Hθ1) as (z1 & Hz1 & Hz1pos).
    set (s1' := s1 ⟪ ξ ↦ v_int z1 ⟫).
    (* the bound premise applies at s1[ξ ↦ ⟦t⟧s1] *)
    assert (Hpre : holds Σ s1' (f_and φg (f_eq t (e_var ξ)))).
    { unfold holds. simpl. apply andb_true_iff. split.
      - unfold s1'. rewrite Hφξ. rewrite (Hφg s1 Hga Hgb). exact Hθ1.
      - unfold f_eq, b_eq. simpl.
        rewrite (eval_expr_agree (i_fn Σ) s1' s1 t)
          by (intros w Hw; unfold s1'; apply store_update_neq; intro E; apply ξ_notin_t; rewrite E; exact Hw).
        unfold eval in Hz1. rewrite Hz1. unfold s1'. rewrite store_update_eq.
        destruct Hstd as (Heq & _). rewrite Heq. apply Z.eqb_refl. }
    assert (Hdef : defined_in Σ (mk_assertion (f_and φg (f_eq t (e_var ξ))) q_id) s1')
      by (exists (I (2 ^ dim)); reflexivity).
    pose proof (Hv s1' ρ1 Hok1 Hpre Hdef) as HV.
    rewrite (expectation_defined Σ (mk_assertion (f_and φg (f_eq t (e_var ξ))) q_id) s1' ρ1 (I (2 ^ dim)) Hpre eq_refl) in HV.
    rewrite Mmult_1_l in HV by apply Hok1.
    (* the block's output, with ξ reset *)
    set (F' := denote1 Σ cb (s1, ρ1)).
    assert (HF'ok : ens_ok F') by (apply denote1_ok; assumption).
    unfold ens_ok in HF'ok. rewrite Forall_forall in HF'ok.
    assert (Hden : denote1 Σ cb (s1', ρ1) = map (upd_st ξ (v_int z1)) F').
    { unfold s1', F'. apply denote1_upd. intro Hc. apply ξ_notin_cv. apply Hcbcv. exact Hc. }
    rewrite Hden in HV. rewrite post_ens_Rsum, Rsum_map in HV.
    (* each summand is tr(ρ₂) if t < ξ there and 0 otherwise *)
    set (cond := fun st : cqstate dim => evalb Σ ((fst st) ⟪ ξ ↦ v_int z1 ⟫) (b_lt t (e_var ξ))).
    assert (Hcond : forall st, cond st = evalb Σ ((fst st) ⟪ ξ ↦ v_int z1 ⟫) (b_lt t (e_var ξ))) by reflexivity.
    clearbody cond.
    assert (Hterms : forall st, In st F' ->
              expectation Σ (mk_assertion (f_bexp (b_lt t (e_var ξ))) q_id) (upd_st ξ (v_int z1) st)
              = if cond st then fst (trace (snd st)) else 0).
    { intros [s2 ρ2] Hst. rewrite Hcond. unfold upd_st. simpl. rewrite expectation_eq. simpl.
      rewrite Mmult_1_l by apply (HF'ok (s2, ρ2) Hst). reflexivity. }
    rewrite (Rsum_ext_in _ (fun st => if cond st then fst (trace (snd st)) else 0) F' Hterms) in HV.
    assert (Htr : Rsum (fun st : cqstate dim => fst (trace (snd st))) F' = fst (trace ρ1)).
    { change (Rsum (fun st : cqstate dim => fst (trace (snd st))) F') with (re_trace F').
      unfold F'. apply denote1_trace; assumption. }
    assert (Hle : forall st, In st F' -> (if cond st then fst (trace (snd st)) else 0) <= fst (trace (snd st))).
    { intros st Hst. destruct (cond st); [lra |]. apply trace_nonneg_ok. apply (HF'ok st Hst). }
    rewrite <- Htr in HV.
    pose proof (Rsum_le_eq _ _ F' Hle HV) as Heq.
    (* st2 is an output of positive mass, so t < ξ there *)
    assert (Hst2' : In st2 F').
    { unfold F'. eapply Permutation_in; [apply Permutation_sym; apply Hcb | exact Hst2]. }
    specialize (Heq st2 Hst2'). cbv beta in Heq. destruct Hg2 as [Hθ2 Htr2].
    revert Heq. destruct (cond st2) eqn:Hc; intro Heq; [| simpl in Heq; lra].
    rewrite Hcond in Hc. destruct st2 as [s2 ρ2]. simpl in Hθ2, Htr2. simpl in Hc.
    destruct (Ht s2 Hθ2) as (z2 & Hz2 & Hz2pos). unfold eval in Hz2.
    unfold b_lt in Hc. simpl in Hc.
    rewrite (eval_expr_agree (i_fn Σ) (s2 ⟪ ξ ↦ v_int z1 ⟫) s2 t) in Hc
      by (intros w Hw; apply store_update_neq; intro E; apply ξ_notin_t; rewrite E; exact Hw).
    rewrite Hz2, store_update_eq in Hc. destruct Hstd as (_ & _ & Hlt & _). rewrite Hlt in Hc.
    apply Z.ltb_lt in Hc.
    unfold tval, eval. simpl. unfold eval in Hz1. rewrite Hz1, Hz2. apply Z2Nat.inj_lt; assumption.
  Qed.

  (** ** Shadows **)

  Definition shadow (o : occurrence dim) (E : ensemble dim) : Prop := submset E (VC Σ o) /\ Forall good E.

  Lemma in_ungroup_map : forall D i K0 (Gl : local_config dim) o,
      In o (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K0), snd c)) Gl)) ->
      exists c st', In c Gl /\ In st' (snd c) /\ o = (set_nth D i (pr_loop (fst c) K0), st').
  Proof.
    intros D i K0 Gl o Ho. unfold ungroup in Ho. apply in_flat_map in Ho as (c' & Hc' & Ho).
    apply in_map_iff in Ho as (st' & <- & Hst'). apply in_map_iff in Hc' as (c & <- & Hc).
    exists c, st'. auto.
  Qed.

  Lemma shadow_step : forall o H E,
      occ_inv Σ P o -> size_inv (fst o) -> shadow o E -> advance_of (occ_step Σ) o H ->
      exists Es, Forall2 shadow H Es
        /\ post_ens Σ (mk_assertion θ C) E <= Rsum (post_ens Σ (mk_assertion θ C)) Es
        /\ Forall2 (fun o' E' => dres_terminated_b (fst o') = false -> E' <> [] ->
                       dres_terminated_b (fst o) = false /\ E <> [] /\ (nu o' E' < nu o E)%nat) H Es.
  Proof.
    intros [D st] H E Hinv Hsz [Hsub Hgood] Hadv.
    inversion Hadv as [? ? Hstep | ? Hne']; subst.
    2:{ exists [E]. split; [constructor; [split; assumption | constructor] |].
        split; [rewrite Rsum_single; lra |].
        constructor; [| constructor]. intros Hnt HE. exfalso.
        destruct E as [| st1 E']; [contradiction |].
        inversion Hgood as [| ? ? Hg1 _]; subst.
        apply (live_not_stuck D st st1 Hinv Hnt); [apply (submset_in _ _ _ Hsub); left; reflexivity | apply Hg1 | exact Hne']. }
    unfold occ_step in Hstep. simpl in Hstep.
    inversion Hstep as [D0 i L K0 st0 Gl HD Hl
                       | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                       | D0 i Ki s ρ HDi Hfalse]; subst.
    - (* Interleave *)
      pose proof Hinv as (Hlen & Hcomps & Hok). simpl in Hlen, Hcomps.
      pose proof (VC_interleave Σ P D i L K0 st Gl Hwf Hown Hsep Hcomps HD Hl) as Hperm.
      destruct (submset_flat_map_split (VC Σ) _ E (submset_perm _ _ _ Hperm Hsub)) as (Es & HF & HpE).
      assert (Hin : forall x E', In E' Es -> In x E' -> In x E).
      { intros x E' HE' Hx. eapply Permutation_in; [apply Permutation_sym; exact HpE |].
        apply in_concat. exists E'. auto. }
      exists Es. split; [| split].
      + apply (Forall2_impl_in _ _ _ _ HF). intros o' E' _ HE' Hs'. split; [exact Hs' |].
        apply Forall_forall. intros x Hx. rewrite Forall_forall in Hgood. apply Hgood. apply (Hin x E' HE' Hx).
      + rewrite (post_ens_perm Σ (mk_assertion θ C) E (concat Es) HpE), post_ens_Rsum, Rsum_concat.
        apply Req_le. apply Rsum_ext_in. intros E' _. symmetry. apply post_ens_Rsum.
      + apply (Forall2_impl_in _ _ _ _ HF). intros o' E' Ho' HE' Hs' Hnt' HE'ne.
        split; [apply (not_terminated_loop D i _ _ HD) |].
        split.
        * destruct E' as [| x E'']; [contradiction |]. destruct E as [| y E0]; [| discriminate].
          exfalso. apply (Hin x (x :: E'') HE' (or_introl eq_refl)).
        * destruct (in_ungroup_map D i K0 Gl o' Ho') as (c & st' & Hc & Hst' & ->).
          pose proof (local_step_rsize Σ L [st] Gl Hl c Hc) as Hrs.
          assert (Hmu : (mu (set_nth D i (pr_loop (fst c) K0)) < mu D)%nat)
            by (apply (mu_set_nth_loop D i (r_more L) K0 (fst c) HD); simpl; exact Hrs).
          assert (Htm : (tmax E' <= tmax E)%nat) by (apply tmax_le_in; intros st2 Hst2; apply (Hin st2 E' HE' Hst2)).
          unfold nu. simpl.
          assert (Hprod : ((tmax E' + 1) * K <= (tmax E + 1) * K)%nat) by (apply Nat.mul_le_mono_r; lia).
          set (PA := ((tmax E' + 1) * K)%nat) in *. set (PB := ((tmax E + 1) * K)%nat) in *. lia.
    - (* Communicate *)
      pose proof Hinv as (Hlen & Hcomps & Hok). simpl in Hlen, Hcomps, Hok.
      pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
      set (cb := comm_block bra brb x e).
      set (D' := set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki)) j (pr_loop (r_more (br_body brb)) Kj)).
      set (st' := (s ⟪ x ↦ eval Σ s e ⟫, ρ)).
      pose proof (VC_communicate Σ P D i j Ki Kj bra brb x e s ρ Hwf Hown Hsep Hinv Hij HDi HDj Hbra Hbrb Heff) as Hperm.
      fold cb D' st' in Hperm.
      set (F := flat_map (denote1 Σ cb) E).
      assert (HF : submset F (VC Σ (D', st'))).
      { apply (submset_perm _ _ _ (Permutation_sym Hperm)). apply submset_flat_map. exact Hsub. }
      pose proof (run_ok Σ (pend D) (s, ρ) Hwf Hok) as HVCok. unfold ens_ok in HVCok. rewrite Forall_forall in HVCok.
      assert (HFok : ens_ok F).
      { unfold F, ens_ok. apply Forall_flat_map_intro. intros st1 Hst1. apply denote1_ok; [exact Hwf |].
        apply HVCok. apply (submset_in _ _ _ Hsub Hst1). }
      destruct (split_by good F good_dec) as (E' & J & HpF & HE' & HJ).
      assert (HE'F : forall st, In st E' -> In st F).
      { intros st Hst. eapply Permutation_in; [apply Permutation_sym; exact HpF |]. apply in_or_app. auto. }
      exists [E']. split; [| split].
      + constructor; [| constructor]. split; [| exact HE'].
        apply (submset_trans E' F _); [exists J; exact HpF | exact HF].
      + rewrite Rsum_single.
        apply Rle_trans with (post_ens Σ (mk_assertion θ C) F).
        * unfold F. rewrite !post_ens_Rsum, Rsum_flat_map. apply Rsum_le_in. intros st1 Hst1. rewrite <- post_ens_Rsum.
          apply (comm_state_bound Σ P θ C D i j Ki Kj a b bra brb x e s ρ st1 Hwf Hown Hsep HwfΘ Hcomm Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb).
          apply (submset_in _ _ _ Hsub Hst1).
        * rewrite (post_ens_perm Σ (mk_assertion θ C) F (E' ++ J) HpF), post_ens_Rsum, Rsum_app, <- !post_ens_Rsum.
          rewrite (post_ens_junk J); [lra | | exact HJ].
          unfold ens_ok. apply Forall_forall. intros st Hst. unfold ens_ok in HFok. rewrite Forall_forall in HFok.
          apply HFok. eapply Permutation_in; [apply Permutation_sym; exact HpF |]. apply in_or_app. auto.
      + constructor; [| constructor]. intros Hnt' HE'ne. simpl.
        split; [apply (not_terminated_loop D i _ _ HDi) |].
        split.
        * destruct E as [| st1 E1]; [| discriminate]. exfalso. apply HE'ne.
          unfold F in HpF. simpl in HpF. apply Permutation_nil in HpF. apply app_eq_nil in HpF as [-> _]. reflexivity.
        * assert (Htmax : (tmax E' < tmax E)%nat).
          { apply tmax_lt; [exact HE'ne |]. intros st2 Hst2.
            pose proof (HE'F st2 Hst2) as Hst2F. unfold F in Hst2F. apply in_flat_map in Hst2F as (st1 & Hst1 & Hst2').
            exists st1. split; [exact Hst1 |].
            rewrite Forall_forall in Hgood, HE'.
            apply (bound_state D i j Ki Kj a b bra brb x e s ρ st1 st2 Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb
                     (submset_in _ _ _ Hsub Hst1) (Hgood st1 Hst1) Hst2' (HE' st2 Hst2)). }
          assert (Hmu' : (mu D' <= gsize + length P)%nat).
          { apply mu_le.
            - unfold D'. rewrite !set_nth_length. exact Hlen.
            - pose proof (comp_step_size D (s, ρ) _ Hinv Hsz Hstep) as Hs'. inversion Hs' as [| ? ? Hd _]; subst. exact Hd. }
          unfold nu. simpl.
          assert (HK : (mu D' < K)%nat) by (unfold K; lia).
          set (A := tmax E') in *. set (B := tmax E) in *.
          assert (HAB : ((A + 2) * K <= (B + 1) * K)%nat) by (apply Nat.mul_le_mono_r; lia).
          replace ((A + 2) * K)%nat with ((A + 1) * K + K)%nat in HAB by ring.
          set (PA := ((A + 1) * K)%nat) in *. set (PB := ((B + 1) * K)%nat) in *. lia.
    - (* Loop-Exit *)
      pose proof Hinv as (Hlen & Hcomps & Hok). simpl in Hlen.
      assert (HVC : VC Σ (set_nth D i pr_done, (s, ρ)) = VC Σ (D, (s, ρ)))
        by (unfold VC; simpl; rewrite (pend_set_done D i Ki HDi); reflexivity).
      exists [E]. split; [| split].
      + constructor; [| constructor]. split; [rewrite HVC; exact Hsub | exact Hgood].
      + rewrite Rsum_single. lra.
      + constructor; [| constructor]. intros _ HE. split; [apply (not_terminated_loop D i _ _ HDi) |]. split; [exact HE |].
        unfold nu. simpl. pose proof (mu_set_nth_done D i Ki HDi Hlen).
        set (PA := ((tmax E + 1) * K)%nat) in *. lia.
  Qed.

  (** ** Shadows along a computation **)

  Definition shadows (G : config dim) (Sh : list (ensemble dim)) (n N0 : nat) : Prop :=
    Forall2 (fun o E => shadow o E /\ (dres_terminated_b (fst o) = false -> E <> [] -> (nu o E + n <= N0)%nat)) G Sh.

  Lemma shadows_round : forall G G' Sh n N0,
      cfg_inv Σ P G -> Forall (fun o => size_inv (fst o)) G -> shadows G Sh n N0 -> Σ ⊳ G ⟹ G' ->
      exists Sh', shadows G' Sh' (S n) N0 /\ Rsum (post_ens Σ (mk_assertion θ C)) Sh <= Rsum (post_ens Σ (mk_assertion θ C)) Sh'.
  Proof.
    intros G G' Sh n N0 Hinv Hsz Hsh (Hs & HF & ->).
    revert Sh Hsh Hinv Hsz. induction HF as [| o H G Hs' Hadv HF IH]; intros Sh Hsh Hinv Hsz.
    - inversion Hsh; subst. exists []. split; [constructor | simpl; lra].
    - inversion Hsh as [| ? E ? Sh0 [Hshad Hnu] Hsh0]; subst.
      inversion Hinv as [| ? ? Ho HG]; subst. inversion Hsz as [| ? ? Hso HsG]; subst.
      destruct (IH Sh0 Hsh0 HG HsG) as (Sh' & Hsh' & Hle).
      destruct (shadow_step o H E Ho Hso Hshad Hadv) as (Es & HFs & Hpost & Hnus).
      exists (Es ++ Sh'). split.
      + simpl. apply Forall2_app; [| exact Hsh'].
        clear - HFs Hnus Hnu. induction HFs as [| o' E' H' Es' Hsh1 HFs' IHF]; [constructor |].
        inversion Hnus as [| ? ? ? ? Hnu1 Hnus']; subst. constructor; [| apply IHF; exact Hnus'].
        split; [exact Hsh1 |]. intros Hnt' HE'. destruct (Hnu1 Hnt' HE') as (Hnt & HE & Hlt). pose proof (Hnu Hnt HE). lia.
      + rewrite Rsum_app, Rsum_cons. lra.
  Qed.

  Lemma post_ens_cons : forall Δ' (st : cqstate dim) E,
      post_ens Σ Δ' (st :: E) = expectation Σ Δ' st + post_ens Σ Δ' E.
  Proof. intros. rewrite !post_ens_Rsum. apply Rsum_cons. Qed.

  (** Once every live shadow is empty, the shadows' expectation sits in the
      terminated part. **)
  Lemma shadows_final : forall G Sh,
      cfg_inv Σ P G ->
      Forall2 (fun o E => shadow o E /\ (dres_terminated_b (fst o) = false -> E = [])) G Sh ->
      Rsum (post_ens Σ (mk_assertion θ C)) Sh <= post_ens Σ (mk_assertion (f_and θ (term_formula P)) C) (term_part G).
  Proof.
    intros G Sh Hinv HF. unfold cfg_inv in Hinv.
    induction HF as [| o E G Sh [Hshad HE] HF IH].
    - simpl. rewrite Rsum_nil. unfold term_part. simpl. rewrite post_ens_Rsum, Rsum_nil. lra.
    - inversion Hinv as [| ? ? Ho HG]; subst. specialize (IH HG).
      rewrite Rsum_cons. unfold term_part in *.
      destruct o as [D [s' ρ']]. simpl in HE. simpl.
      destruct (dres_terminated_b D) eqn:Hterm'.
      + simpl. rewrite post_ens_cons.
        destruct Hshad as [Hsub _].
        assert (Hsub' : submset E [(s', ρ')]).
        { unfold VC in Hsub. simpl in Hsub. rewrite (pend_terminated D Hterm') in Hsub. simpl in Hsub. exact Hsub. }
        destruct (submset_single E (s', ρ') Hsub') as [-> | ->].
        * rewrite post_ens_Rsum, Rsum_nil.
          pose proof (wf_nonneg Σ (mk_assertion (f_and θ (term_formula P)) C) HwfΘ s' ρ' (proj2 (proj2 Ho))). lra.
        * rewrite post_ens_single.
          pose proof (W_terminated Σ P θ C D (s', ρ') Ho Hterm') as HW. unfold W, VC in HW. simpl in HW.
          rewrite (pend_terminated D Hterm') in HW. simpl in HW. rewrite post_ens_single in HW. rewrite HW. lra.
      + rewrite (HE eq_refl), post_ens_Rsum, Rsum_nil. simpl. lra.
  Qed.

  (** ** The rule **)

  Theorem tot_sound : Σ ⊨ₜ {{ Γ }} P {{ (mk_assertion (f_and θ (term_formula P)) C) }}.
  Proof.
    intros s ρ Hok Hφ Hdef terms Hterms l Hl. simpl in Hterms. destruct Hterms as (π & Hc & Hterms).
    pose proof (computation_inv Σ P s ρ π Hwf Hwfp Hok Hc) as Hinv.
    assert (Hsz : forall n, Forall (fun o => size_inv (fst o)) (π n)).
    { intro n; induction n as [| n IH].
      - destruct Hc as (H0 & _). rewrite H0. constructor; [apply size_inv_initial | constructor].
      - destruct Hc as (_ & Hstep). apply (round_size _ _ (Hinv n) IH (Hstep n)). }
    set (F0 := denote1 Σ (init_block P) (s, ρ)).
    destruct (split_by good F0 good_dec) as (E0 & J0 & Hp0 & HE0 & HJ0).
    assert (HVC0 : VC Σ (prog_res P, (s, ρ)) = F0)
      by (unfold VC; simpl; rewrite pend_prog_res, run_seq_all; reflexivity).
    set (N0 := nu (prog_res P, (s, ρ)) E0).
    assert (Hsh : forall n, exists Sh, shadows (π n) Sh n N0 /\ expectation Σ Γ (s, ρ) <= Rsum (post_ens Σ (mk_assertion θ C)) Sh).
    { intro n; induction n as [| n IH].
      - destruct Hc as (H0 & _). rewrite H0. exists [E0]. split.
        + unfold initial. constructor; [| constructor]. split.
          * split; [| exact HE0]. unfold VC. simpl. rewrite pend_prog_res, run_seq_all.
            exists J0. exact Hp0.
          * intros _ _. unfold N0. rewrite Nat.add_0_r. apply Nat.le_refl.
        + rewrite Rsum_single. apply Rle_trans with (post_ens Σ (mk_assertion θ C) F0); [apply Hinit; assumption |].
          rewrite (post_ens_perm Σ (mk_assertion θ C) F0 (E0 ++ J0) Hp0), post_ens_Rsum, Rsum_app, <- !post_ens_Rsum.
          rewrite (post_ens_junk J0); [lra | | exact HJ0].
          pose proof (denote1_ok Σ (init_block P) (s, ρ) Hwf Hok) as HF0. fold F0 in HF0. unfold ens_ok in *.
          rewrite Forall_forall in *. intros st Hst. apply HF0.
          eapply Permutation_in; [apply Permutation_sym; exact Hp0 |]. apply in_or_app. auto.
      - destruct IH as (Sh & Hshn & Hle). destruct Hc as (_ & Hstep).
        destruct (shadows_round (π n) (π (S n)) Sh n N0 (Hinv n) (Hsz n) Hshn (Hstep n)) as (Sh' & Hsh' & Hle').
        exists Sh'. split; [exact Hsh' | lra]. }
    destruct (Hsh (S N0)) as (Sh & HshN & Hle).
    assert (Hfinal : Rsum (post_ens Σ (mk_assertion θ C)) Sh <= post_ens Σ (mk_assertion (f_and θ (term_formula P)) C) (term_part (π (S N0)))).
    { apply (shadows_final _ _ (Hinv (S N0))).
      apply (Forall2_impl_in _ _ _ _ HshN). intros o E _ _ [Hshad Hnu]. split; [exact Hshad |].
      intro Hnt. destruct E as [| e E']; [reflexivity |]. exfalso.
      specialize (Hnu Hnt ltac:(discriminate)). lia. }
    pose proof (lub_upper _ _ Hl (S N0)) as Hup. cbv beta in Hup. rewrite Hterms in Hup.
    lra.
  Qed.

End Tot.

Theorem distributed_tot_sound : forall {dim} (Σ : interp dim) P Γ θ C t ξ,
    wf_interp Σ -> standard_rels Σ -> well_formed P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    ~ In ξ (formula_vars θ ++ expr_vars t ++ program_cv P) ->
    (forall s, holds Σ s θ -> exists z, eval Σ s t = v_int z /\ (0 <= z)%Z) ->
    (forall s, holds Σ s θ -> no_pair_enabled Σ P s -> holds Σ s (term_formula P)) ->
    valid_den Σ Γ (init_block P) (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (f_and (pair_guard θ bra brb) (f_eq t (e_var ξ))) q_id)
                 (comm_block bra brb x e)
                 (mk_assertion (f_bexp (b_lt t (e_var ξ))) q_id)) ->
    Σ ⊨ₜ {{ Γ }} P {{ mk_assertion (f_and θ (term_formula P)) C }}.
Proof.
  intros dim Σ P Γ θ C t ξ Hwf Hstd Hwfp Hsep HwfΘ Hξ Ht Hterm Hinit Hcomm Hbnd.
  apply (tot_sound Σ P Γ θ C t ξ Hwf Hstd Hwfp Hsep HwfΘ Hξ Ht Hterm Hinit Hcomm Hbnd).
Qed.
