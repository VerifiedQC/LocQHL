(** * Distributed — soundness of the Distributed rule (Section 5.2).

    The paper proves the rule through the checkpoint normal form of
    Lemma A.8.  The proof here avoids reordering computations: every
    occurrence (D, (σ, ρ)) is assigned the potential
        W(D, σ, ρ) ≜ Post_(θ,C)(⟦L_1; …; L_k⟧(σ, ρ)),
    where L_1, …, L_k are the sequential quantum programs still pending in
    D, in process
    order — the (θ, C)-expectation of the "virtual checkpoint" the
    occurrence reaches once its pending code has run.  Independence of the
    processes' code (ownership, and distinct register positions) makes W
    insensitive to the order in which that code runs, so
      - an Interleave step preserves the total potential,
      - a Communicate step does not decrease it (the rendezvous premise),
      - a Loop-Exit step leaves it unchanged,
    while a terminated occurrence has W = V_(θ ∧ TERM, C) and any other has
    W ≤ tr(ρ).  Summing over the configurations of a computation gives
        V_Γ(σ, ρ) ≤ Post_Δ(term(G_n)) + tr(ρ) − tr(term(G_n))
    for every n, and passing to the limit gives ⊨par. **)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From Stdlib Require Import Reals.Reals Lra ZArith Bool.Bool.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts
                                Configurations.
Import ListNotations.

Local Open Scope R_scope.
Local Open Scope matrix_scope.

(** ****************************************************************** **)
(** * Pending code and the potential                                    **)
(** ****************************************************************** **)

Definition pend_of (T : proc_res) : list lblock :=
  match T with pr_loop (r_more L) _ => [L] | _ => [] end.

Definition pend (D : dresidual) : list lblock := flat_map pend_of D.

Lemma pend_app : forall D1 D2, pend (D1 ++ D2) = pend D1 ++ pend D2.
Proof. intros; apply flat_map_app. Qed.

Lemma pend_cons : forall T D, pend (T :: D) = pend_of T ++ pend D.
Proof. reflexivity. Qed.

Lemma pend_prog_res : forall P, pend (prog_res P) = map p_init P.
Proof. intro P; induction P as [| S P IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma set_nth_app : forall {A} (l1 l2 : list A) a a',
    set_nth (l1 ++ a :: l2) (length l1) a' = l1 ++ a' :: l2.
Proof. intros A l1; induction l1 as [| b l1 IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma run_pend_of_res : forall {dim} (Σ : interp dim) R K st,
    run Σ (pend_of (pr_loop R K)) st = denote_res Σ R st.
Proof. intros dim Σ [| L] K st; simpl; [reflexivity | apply flat_map_singleton]. Qed.

Lemma pend_in : forall D L, In L (pend D) -> exists k K, nth_error D k = Some (pr_loop (r_more L) K).
Proof.
  intros D L H. unfold pend in H. apply in_flat_map in H as (T & HT & HL).
  destruct T as [| [| L0] K]; simpl in HL; try contradiction. destruct HL as [<- | []].
  destruct (In_nth_error _ _ HT) as [k Hk]. exists k, K. exact Hk.
Qed.

Lemma pend_terminated : forall D, dres_terminated_b D = true -> pend D = [].
Proof.
  intro D; induction D as [| T D IH]; intro H; simpl in *; [reflexivity |].
  apply andb_true_iff in H as [HT HD]. destruct T; [| discriminate]. simpl. apply IH. exact HD.
Qed.

(** The virtual completion of an occurrence, and the potential. **)
Definition VC {dim} (Σ : interp dim) (o : occurrence dim) : ensemble dim :=
  run Σ (pend (fst o)) (snd o).

Definition W {dim} (Σ : interp dim) (Θ : assertion dim) (o : occurrence dim) : R :=
  post_ens Σ Θ (VC Σ o).

Definition Phi {dim} (Σ : interp dim) (Θ : assertion dim) (G : config dim) : R :=
  Rsum (W Σ Θ) G.

Lemma post_ens_flat_map_VC : forall {dim} (Σ : interp dim) Θ (H : config dim),
    post_ens Σ Θ (flat_map (VC Σ) H) = Rsum (W Σ Θ) H.
Proof. intros. unfold W. rewrite post_ens_Rsum, Rsum_flat_map. reflexivity. Qed.

(** ****************************************************************** **)
(** * Independence of the pending code                                  **)
(** ****************************************************************** **)

(** Lemma 3.2 (Disjoint sequential quantum programs).  "Let P be well
    formed and let L_i be a sequential quantum program occurring in S_i,
    or skip, for each i.  Then for all i ≠ j, L_i and L_j change disjoint
    classical variables, neither changes a variable the other reads, and
    they act on disjoint quantum registers."  A program occurring in S_i
    has its footprints within those of S_i ([res_sub]), which is all the
    proof uses, together with the ownership clause of Definition 3.1. **)
Lemma blocks_disjoint : forall P i j Si Sj L L',
    ownership P -> i <> j ->
    nth_error P i = Some Si -> nth_error P j = Some Sj ->
    res_sub (r_more L) Si -> res_sub (r_more L') Sj ->
    disjoint (lblock_change L) (lblock_cv L')
    /\ disjoint (lblock_change L') (lblock_cv L)
    /\ qv_disjoint (lblock_qv L) (lblock_qv L').
Proof.
  intros P i j Si Sj L L' Hown Hij Hi Hj (C1 & R1 & Q1) (C2 & R2 & Q2). simpl in *.
  destruct (Hown i j Si Sj Hij Hi Hj) as [Dij Qij].
  destruct (Hown j i Sj Si (not_eq_sym Hij) Hj Hi) as [Dji _].
  split; [| split].
  - intros z Hz Hz'. apply (Dij z (C1 z Hz)). unfold lblock_cv in Hz'.
    apply in_app_or in Hz' as [Hz' | Hz'];
      [apply gproc_cv_change; apply C2 | apply gproc_cv_read; apply R2]; exact Hz'.
  - intros z Hz Hz'. apply (Dji z (C2 z Hz)). unfold lblock_cv in Hz'.
    apply in_app_or in Hz' as [Hz' | Hz'];
      [apply gproc_cv_change; apply C1 | apply gproc_cv_read; apply R1]; exact Hz'.
  - intros u Hu Hu'. exact (Qij u (claims_incl u _ _ Q1 Hu) (claims_incl u _ _ Q2 Hu')).
Qed.

(** With the positions of Σ: footprint-disjoint blocks of distinct
    processes are independent in the sense of Denotation.v. **)
Lemma blocks_indep : forall {dim} (Σ : interp dim) P i j Si Sj L L',
    ownership P -> separated Σ P -> i <> j ->
    nth_error P i = Some Si -> nth_error P j = Some Sj ->
    res_sub (r_more L) Si -> res_sub (r_more L') Sj -> indep Σ L L'.
Proof.
  intros dim Σ P i j Si Sj L L' Hown Hsep Hij Hi Hj (C1 & R1 & Q1) (C2 & R2 & Q2). simpl in *.
  destruct (Hown i j Si Sj Hij Hi Hj) as [Dij _].
  destruct (Hown j i Sj Si (not_eq_sym Hij) Hj Hi) as [Dji _].
  split; [| split].
  - intros z Hz Hz'. apply (Dij z (C1 z Hz)). unfold lblock_cv in Hz'.
    apply in_app_or in Hz' as [Hz' | Hz'];
      [apply gproc_cv_change; apply C2 | apply gproc_cv_read; apply R2]; exact Hz'.
  - intros z Hz Hz'. apply (Dji z (C2 z Hz)). unfold lblock_cv in Hz'.
    apply in_app_or in Hz' as [Hz' | Hz'];
      [apply gproc_cv_change; apply C1 | apply gproc_cv_read; apply R1]; exact Hz'.
  - intros u u' Hu Hu'. apply (Hsep i j Si Sj u u' Hij Hi Hj); eapply claims_incl; eassumption.
Qed.

(** The invariant on the components of D, at an arbitrary store. **)
Definition comps_inv {dim} (Σ : interp dim) (P : program) (s : store) (D : dresidual) : Prop :=
  forall k T, nth_error D k = Some T -> proc_inv Σ P s k T.

(** A block of S_i is independent of all the code pending in D outside
    component i, when component i itself has no pending code or is the
    block in question. **)
Lemma pend_indep_except : forall {dim} (Σ : interp dim) P s D i Si L,
    ownership P -> separated Σ P -> comps_inv Σ P s D ->
    nth_error P i = Some Si -> res_sub (r_more L) Si ->
    (forall K', nth_error D i <> Some (pr_loop (r_more L) K') -> True) ->
    (forall L' K', nth_error D i = Some (pr_loop (r_more L') K') -> False) ->
    Forall (fun L' => indep Σ L L') (pend D).
Proof.
  intros dim Σ P s D i Si L Hown Hsep Hinv HSi Hsub _ Hnone.
  apply Forall_forall. intros L' HL'.
  destruct (pend_in D L' HL') as (k & K' & Hk).
  destruct (Hinv k _ Hk) as (Sk & HSk & _ & Hsub').
  destruct (Nat.eq_dec i k) as [<- | Hik]; [exfalso; exact (Hnone L' K' Hk) |].
  apply (blocks_indep Σ P i k Si Sk L L' Hown Hsep Hik HSi HSk Hsub Hsub').
Qed.

Lemma pend_prefix_indep : forall {dim} (Σ : interp dim) P s D1 T D2 L Si,
    ownership P -> separated Σ P -> comps_inv Σ P s (D1 ++ T :: D2) ->
    nth_error P (length D1) = Some Si -> res_sub (r_more L) Si ->
    Forall (fun L' => indep Σ L L') (pend D1).
Proof.
  intros dim Σ P s D1 T D2 L Si Hown Hsep Hinv HSi Hsub.
  apply Forall_forall. intros L' HL'.
  destruct (pend_in D1 L' HL') as (k & K' & Hk).
  pose proof (nth_error_length _ _ _ Hk) as Hlt.
  assert (Hk' : nth_error (D1 ++ T :: D2) k = Some (pr_loop (r_more L') K'))
    by (rewrite nth_error_app1 by exact Hlt; exact Hk).
  destruct (Hinv k _ Hk') as (Sk & HSk & _ & Hsub').
  apply (blocks_indep Σ P (length D1) k Si Sk L L' Hown Hsep); auto. lia.
Qed.

(** Running the code of D1 ++ T :: D2: the block of T can go first. **)
Lemma run_pend_split : forall {dim} (Σ : interp dim) D1 T D2 st,
    wf_interp Σ ->
    (forall L, In L (pend_of T) -> Forall (fun L' => indep Σ L L') (pend D1)) ->
    Permutation (run Σ (pend (D1 ++ T :: D2)) st)
                (flat_map (run Σ (pend D1 ++ pend D2)) (run Σ (pend_of T) st)).
Proof.
  intros dim Σ D1 T D2 st Hwf Hind. rewrite pend_app, pend_cons.
  destruct T as [| [| L] K]; simpl pend_of in *; simpl app.
  - simpl. rewrite app_nil_r. apply Permutation_refl.
  - simpl. rewrite app_nil_r. apply Permutation_refl.
  - rewrite run_single. apply run_move_front; [exact Hwf | apply Hind; left; reflexivity].
Qed.

Lemma pend_remove : forall D1 T D2, pend_of T = [] -> pend (D1 ++ T :: D2) = pend D1 ++ pend D2.
Proof. intros D1 T D2 H. rewrite pend_app, pend_cons, H. reflexivity. Qed.

Lemma incl_cv : forall L L', incl (lblock_change L) (lblock_change L') -> incl (lblock_read L) (lblock_read L') ->
    incl (lblock_cv L) (lblock_cv L').
Proof.
  intros L L' Hc Hr x Hx. unfold lblock_cv in *. apply in_app_or in Hx as [Hx | Hx]; apply in_or_app;
    [left; apply Hc | right; apply Hr]; exact Hx.
Qed.

(** ****************************************************************** **)
(** * The potential across one component step                           **)
(** ****************************************************************** **)

(** Interleave: the occurrence's virtual completion is the union of its
    successors' virtual completions. **)
Lemma VC_interleave : forall {dim} (Σ : interp dim) P D i L K st Gl,
    wf_interp Σ -> ownership P -> separated Σ P -> comps_inv Σ P (fst st) D ->
    nth_error D i = Some (pr_loop (r_more L) K) ->
    Σ ⊳ ‹ L, [st] › →ₗ Gl ->
    Permutation (VC Σ (D, st))
                (flat_map (VC Σ) (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) Gl))).
Proof.
  intros dim Σ P D i L K st Gl Hwf Hown Hsep Hinv HD Hl.
  destruct (nth_error_split_at D i _ HD) as (D1 & D2 & -> & <-).
  destruct (Hinv _ _ HD) as (Si & HSi & _ & Hsub).
  assert (Hind : Forall (fun L' => indep Σ L L') (pend D1))
    by (apply (pend_prefix_indep Σ P (fst st) D1 _ D2 L Si Hown Hsep Hinv HSi Hsub)).
  pose proof (local_step_res_incl Σ L [st] Gl Hl) as Hres.
  set (rest := pend D1 ++ pend D2).
  (* left side *)
  unfold VC at 1. simpl.
  eapply Permutation_trans.
  { apply (run_pend_split Σ D1 (pr_loop (r_more L) K) D2 st Hwf). intros L0 [<- | []]. exact Hind. }
  rewrite run_pend_of_res. simpl.
  (* right side *)
  assert (HR : Permutation
                 (flat_map (VC Σ)
                    (ungroup (map (fun c => (set_nth (D1 ++ pr_loop (r_more L) K :: D2) (length D1)
                                                     (pr_loop (fst c) K), snd c)) Gl)))
                 (flat_map (run Σ rest) (lconf_denote Σ Gl))).
  { unfold ungroup, lconf_denote. rewrite flat_map_map. rewrite !flat_map_flat_map.
    apply Permutation_flat_map_ext_in. intros c Hc.
    rewrite flat_map_map. cbn [fst snd].
    rewrite flat_map_flat_map.
    apply Permutation_flat_map_ext_in. intros st' _.
    unfold VC. simpl. rewrite set_nth_app.
    eapply Permutation_trans.
    { apply (run_pend_split Σ D1 (pr_loop (fst c) K) D2 st' Hwf).
      intros L' HL'. destruct c as [[| L0] E']; simpl in HL'; [contradiction |].
      destruct HL' as [-> | []].
      destruct (Hres _ Hc) as (I1 & I2 & I3). simpl in I1, I2, I3.
      eapply Forall_impl; [| exact Hind]. intros L1 H1. simpl in H1.
      apply (indep_mono Σ L' L L1 I1 (incl_cv _ _ I1 I2) I3 H1). }
    rewrite run_pend_of_res. apply Permutation_refl. }
  apply Permutation_sym. eapply Permutation_trans; [exact HR |].
  apply Permutation_flat_map.
  pose proof (local_step_denote Σ L [st] Gl Hl) as Hd. unfold denote in Hd. simpl in Hd.
  rewrite app_nil_r in Hd. apply Permutation_sym. exact Hd.
Qed.

Lemma W_interleave : forall {dim} (Σ : interp dim) P Θ D i L K st Gl,
    wf_interp Σ -> ownership P -> separated Σ P -> comps_inv Σ P (fst st) D ->
    nth_error D i = Some (pr_loop (r_more L) K) ->
    Σ ⊳ ‹ L, [st] › →ₗ Gl ->
    W Σ Θ (D, st) = Rsum (W Σ Θ) (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) Gl)).
Proof.
  intros. unfold W at 1.
  rewrite (post_ens_perm Σ Θ _ _ (VC_interleave Σ P D i L K st Gl H H0 H1 H2 H3 H4)).
  apply post_ens_flat_map_VC.
Qed.

(** Loop-Exit: nothing pending changes. **)
Lemma pend_set_done : forall D i Ki,
    nth_error D i = Some (pr_loop ↓ Ki) -> pend (set_nth D i pr_done) = pend D.
Proof.
  intros D i Ki HD. destruct (nth_error_split_at D i _ HD) as (D1 & D2 & -> & <-).
  rewrite set_nth_app, !pend_app, !pend_cons. reflexivity.
Qed.

(** Communicate: inserting the two bodies and running them first. **)
Lemma VC_two : forall {dim} (Σ : interp dim) P s D i j Ki Kj La Lb Si Sj st',
    wf_interp Σ -> ownership P -> separated Σ P -> comps_inv Σ P s D ->
    i <> j -> nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
    nth_error P i = Some Si -> nth_error P j = Some Sj ->
    res_sub (r_more La) Si -> res_sub (r_more Lb) Sj ->
    Permutation (run Σ (pend (set_nth (set_nth D i (pr_loop (r_more La) Ki)) j (pr_loop (r_more Lb) Kj))) st')
                (flat_map (run Σ (pend D)) (denote1 Σ (l_seq La Lb) st')).
Proof.
  intros dim Σ P s D i j Ki Kj La Lb Si Sj st' Hwf Hown Hsep Hinv Hij HDi HDj HSi HSj Ha Hb.
  set (Dmid := set_nth D i (pr_loop (r_more La) Ki)).
  assert (Hmid_inv : comps_inv Σ P s Dmid).
  { intros k T HT. unfold Dmid in HT. destruct (Nat.eq_dec i k) as [<- | Hik].
    - rewrite nth_error_set_nth_eq in HT by (apply (nth_error_length _ _ _ HDi)). injection HT as <-.
      destruct (Hinv _ _ HDi) as (Si' & HSi' & HK & _). rewrite HSi in HSi'. injection HSi' as <-.
      exists Si. split; [exact HSi | split; [exact HK | exact Ha]].
    - rewrite nth_error_set_nth_neq in HT by exact Hik. apply Hinv. exact HT. }
  assert (HDj' : nth_error Dmid j = Some (pr_loop ↓ Kj))
    by (unfold Dmid; rewrite nth_error_set_nth_neq by exact Hij; exact HDj).
  (* step 1: insert Lb at j and run it first *)
  destruct (nth_error_split_at Dmid j _ HDj') as (E1 & E2 & HE & HlenE).
  assert (Hind_b : Forall (fun L' => indep Σ Lb L') (pend E1)).
  { rewrite <- HlenE in HSj. rewrite HE in Hmid_inv.
    apply (pend_prefix_indep Σ P s E1 _ E2 Lb Sj Hown Hsep Hmid_inv HSj Hb). }
  rewrite <- HlenE, HE, set_nth_app.
  eapply Permutation_trans.
  { apply (run_pend_split Σ E1 (pr_loop (r_more Lb) Kj) E2 st' Hwf). intros L0 [<- | []]. exact Hind_b. }
  rewrite run_pend_of_res. simpl denote_res.
  rewrite <- (pend_remove E1 (pr_loop ↓ Kj) E2 eq_refl), <- HE.
  (* step 2: La at i *)
  destruct (nth_error_split_at D i _ HDi) as (F1 & F2 & HF & HlenF).
  assert (Hind_a : Forall (fun L' => indep Σ La L') (pend F1)).
  { rewrite <- HlenF in HSi. rewrite HF in Hinv.
    apply (pend_prefix_indep Σ P s F1 _ F2 La Si Hown Hsep Hinv HSi Ha). }
  assert (HDmid : Dmid = F1 ++ pr_loop (r_more La) Ki :: F2)
    by (unfold Dmid; rewrite HF, <- HlenF; apply set_nth_app).
  eapply Permutation_trans.
  { apply Permutation_flat_map_ext_in. intros st1 _. rewrite HDmid.
    eapply Permutation_trans.
    { apply (run_pend_split Σ F1 (pr_loop (r_more La) Ki) F2 st1 Hwf). intros L0 [<- | []]. exact Hind_a. }
    rewrite run_pend_of_res. simpl denote_res.
    rewrite <- (pend_remove F1 (pr_loop ↓ Ki) F2 eq_refl), <- HF. apply Permutation_refl. }
  rewrite <- flat_map_flat_map.
  apply Permutation_flat_map.
  change (denote1 Σ (l_seq La Lb) st') with (flat_map (denote1 Σ Lb) (denote1 Σ La st')).
  destruct (Hinv _ _ HDi) as (Si' & HSi' & _). destruct (Hinv _ _ HDj) as (Sj' & HSj' & _).
  apply (comm2 Σ Lb La st' Hwf).
  apply (blocks_indep Σ P j i Sj Si Lb La Hown Hsep (not_eq_sym Hij) HSj HSi Hb Ha).
Qed.

(** The communication block Eff; L_i,a; L_j,b is independent of every block
    pending outside components i and j. **)
Lemma comm_block_indep : forall {dim} (Σ : interp dim) P s D i j Si Sj bra brb x e Ki Kj,
    ownership P -> separated Σ P -> comps_inv Σ P s D -> i <> j ->
    nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
    nth_error P i = Some Si -> nth_error P j = Some Sj ->
    In bra (p_loop Si) -> In brb (p_loop Sj) ->
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
    Forall (fun L' => indep Σ (comm_block bra brb x e) L') (pend D).
Proof.
  intros dim Σ P s D i j Si Sj bra brb x e Ki Kj Hown Hsep Hinv Hij HDi HDj HSi HSj Hbra Hbrb Heff.
  destruct (eff_vars _ _ _ _ Heff) as [Hx He].
  apply Forall_forall. intros L' HL'.
  destruct (pend_in D L' HL') as (k & K' & Hk).
  destruct (Hinv k _ Hk) as (Sk & HSk & _ & (C' & R' & Q')). simpl in C', R', Q'.
  assert (Hik : i <> k) by (intro; subst; rewrite HDi in Hk; discriminate).
  assert (Hjk : j <> k) by (intro; subst; rewrite HDj in Hk; discriminate).
  destruct (Hown i k Si Sk Hik HSi HSk) as [Dik _].
  destruct (Hown j k Sj Sk Hjk HSj HSk) as [Djk _].
  destruct (Hown k i Sk Si (not_eq_sym Hik) HSk HSi) as [Dki _].
  destruct (Hown k j Sk Sj (not_eq_sym Hjk) HSk HSj) as [Dkj _].
  assert (Hchg : forall z, In z (lblock_change (comm_block bra brb x e)) ->
                  In z (gproc_change Si) \/ In z (gproc_change Sj)).
  { intros z Hz. unfold comm_block in Hz. simpl in Hz.
    destruct Hz as [-> | Hz].
    - destruct Hx as [Hx | Hx]; [left; apply (gproc_change_act Si bra Hbra z Hx) | right; apply (gproc_change_act Sj brb Hbrb z Hx)].
    - apply in_app_or in Hz as [Hz | Hz]; [left; apply (gproc_change_body Si bra Hbra z Hz) | right; apply (gproc_change_body Sj brb Hbrb z Hz)]. }
  assert (Hrd : forall z, In z (lblock_read (comm_block bra brb x e)) ->
                 In z (gproc_read Si) \/ In z (gproc_read Sj)).
  { intros z Hz. unfold comm_block in Hz. simpl in Hz.
    apply in_app_or in Hz as [Hz | Hz].
    - apply He in Hz. apply in_app_or in Hz as [Hz | Hz]; [left; apply (gproc_read_act Si bra Hbra z Hz) | right; apply (gproc_read_act Sj brb Hbrb z Hz)].
    - apply in_app_or in Hz as [Hz | Hz]; [left; apply (gproc_read_body Si bra Hbra z Hz) | right; apply (gproc_read_body Sj brb Hbrb z Hz)]. }
  split; [| split].
  - intros z Hz Hz'. destruct (Hchg z Hz) as [Hz1 | Hz1].
    + apply (Dik z Hz1). unfold lblock_cv in Hz'. apply in_app_or in Hz' as [Hz' | Hz'];
        [apply gproc_cv_change; apply C' | apply gproc_cv_read; apply R']; exact Hz'.
    + apply (Djk z Hz1). unfold lblock_cv in Hz'. apply in_app_or in Hz' as [Hz' | Hz'];
        [apply gproc_cv_change; apply C' | apply gproc_cv_read; apply R']; exact Hz'.
  - intros z Hz Hz'. unfold lblock_cv in Hz'. apply in_app_or in Hz' as [Hz' | Hz'].
    + destruct (Hchg z Hz') as [Hz1 | Hz1]; [apply (Dki z (C' z Hz)); apply gproc_cv_change; exact Hz1 | apply (Dkj z (C' z Hz)); apply gproc_cv_change; exact Hz1].
    + destruct (Hrd z Hz') as [Hz1 | Hz1]; [apply (Dki z (C' z Hz)); apply gproc_cv_read; exact Hz1 | apply (Dkj z (C' z Hz)); apply gproc_cv_read; exact Hz1].
  - intros u u' Hu Hu'. unfold comm_block in Hu. simpl in Hu.
    assert (Hu2 : claims u (lblock_qv (br_body bra) ++ lblock_qv (br_body brb))).
    { destruct Hu as [Hu | (a & i' & -> & Hu)]; [left; exact Hu | right; exists a, i'; auto]. }
    assert (HuK : claims u' (gproc_qv Sk)) by (eapply claims_incl; [exact Q' | exact Hu']).
    destruct Hu2 as [Hu2 | (a & i' & -> & Hu2)].
    + apply in_app_or in Hu2 as [Hu2 | Hu2].
      * apply (Hsep i k Si Sk u u' Hik HSi HSk); [| exact HuK]. left. apply (gproc_qv_body Si bra Hbra _ Hu2).
      * apply (Hsep j k Sj Sk u u' Hjk HSj HSk); [| exact HuK]. left. apply (gproc_qv_body Sj brb Hbrb _ Hu2).
    + apply in_app_or in Hu2 as [Hu2 | Hu2].
      * apply (Hsep i k Si Sk _ u' Hik HSi HSk); [| exact HuK]. right. exists a, i'. split; [reflexivity | apply (gproc_qv_body Si bra Hbra _ Hu2)].
      * apply (Hsep j k Sj Sk _ u' Hjk HSj HSk); [| exact HuK]. right. exists a, i'. split; [reflexivity | apply (gproc_qv_body Sj brb Hbrb _ Hu2)].
Qed.

(** The guards of components i and j are untouched by the code pending in
    the other components. **)
Lemma pend_guard_stable : forall {dim} (Σ : interp dim) P (st : cqstate dim) D i Si Ki br st1,
    ownership P -> comps_inv Σ P (fst st) D ->
    nth_error D i = Some (pr_loop ↓ Ki) -> nth_error P i = Some Si -> In br (p_loop Si) ->
    In st1 (run Σ (pend D) st) -> evalb Σ (fst st1) (br_cond br) = evalb Σ (fst st) (br_cond br).
Proof.
  intros dim Σ P st D i Si Ki br st1 Hown Hinv HDi HSi Hbr Hst1.
  apply evalb_agree. intros z Hz.
  apply (run_store_frame Σ (pend D) st st1 Hst1 z).
  intros L' HL' Hz'.
  destruct (pend_in D L' HL') as (k & K' & Hk).
  destruct (Hinv k _ Hk) as (Sk & HSk & _ & (C' & _ & _)). simpl in C'.
  assert (Hik : i <> k) by (intro; subst; rewrite HDi in Hk; discriminate).
  destruct (Hown k i Sk Si (not_eq_sym Hik) HSk HSi) as [Dki _].
  apply (Dki z (C' z Hz')). apply gproc_cv_read. apply (gproc_read_guard Si br Hbr z Hz).
Qed.

Lemma denote1_comm_block : forall {dim} (Σ : interp dim) bra brb x e s (ρ : qstate dim),
    denote1 Σ (comm_block bra brb x e) (s, ρ)
    = denote1 Σ (l_seq (br_body bra) (br_body brb)) (s ⟪ x ↦ eval Σ s e ⟫, ρ).
Proof. intros. unfold comm_block. simpl. rewrite app_nil_r. reflexivity. Qed.

(** Communicate: the successor's virtual completion is the communication
    block run on the current one. **)
Lemma VC_communicate : forall {dim} (Σ : interp dim) P D i j Ki Kj bra brb x e s (ρ : qstate dim),
    wf_interp Σ -> ownership P -> separated Σ P -> occ_inv Σ P (D, (s, ρ)) ->
    i <> j ->
    nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
    In bra Ki -> In brb Kj ->
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
    Permutation
      (VC Σ (set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki)) j (pr_loop (r_more (br_body brb)) Kj),
             (s ⟪ x ↦ eval Σ s e ⟫, ρ)))
      (flat_map (denote1 Σ (comm_block bra brb x e)) (VC Σ (D, (s, ρ)))).
Proof.
  intros dim Σ P D i j Ki Kj bra brb x e s ρ Hwf Hown Hsep (Hlen & Hinv & Hok) Hij HDi HDj Hbra Hbrb Heff.
  simpl in Hinv, Hok.
  destruct (Hinv _ _ HDi) as (Si & HSi & HKi & _). destruct (Hinv _ _ HDj) as (Sj & HSj & HKj & _).
  simpl in HKi, HKj. subst Ki Kj.
  assert (Hsub_a : res_sub (r_more (br_body bra)) Si)
    by (split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body).
  assert (Hsub_b : res_sub (r_more (br_body brb)) Sj)
    by (split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body).
  unfold VC. cbn [fst snd].
  eapply Permutation_trans.
  { apply (VC_two Σ P s D i j _ _ _ _ Si Sj (s ⟪ x ↦ eval Σ s e ⟫, ρ) Hwf Hown Hsep Hinv Hij HDi HDj HSi HSj Hsub_a Hsub_b). }
  eapply Permutation_trans.
  2:{ apply Permutation_sym. apply run_comm_block; [exact Hwf |].
      apply (comm_block_indep Σ P s D i j Si Sj bra brb x e _ _ Hown Hsep Hinv Hij HDi HDj HSi HSj Hbra Hbrb Heff). }
  rewrite denote1_comm_block. apply Permutation_refl.
Qed.

(** At any state of the current virtual completion both guards hold, so the
    rendezvous premise bounds the (θ, C)-expectation by that of the block's
    output, whichever way round the paper orients the pair. **)
Lemma comm_state_bound : forall {dim} (Σ : interp dim) P θ C D i j Ki Kj a b bra brb x e s (ρ : qstate dim) st1,
    wf_interp Σ -> ownership P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    occ_inv Σ P (D, (s, ρ)) ->
    i <> j ->
    nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
    nth_error Ki a = Some bra -> nth_error Kj b = Some brb ->
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
    sat Σ s (br_cond bra) -> sat Σ s (br_cond brb) ->
    In st1 (VC Σ (D, (s, ρ))) ->
    expectation Σ (mk_assertion θ C) st1
    <= post_ens Σ (mk_assertion θ C) (denote1 Σ (comm_block bra brb x e) st1).
Proof.
  intros dim Σ P θ C D i j Ki Kj a b bra brb x e s ρ st1 Hwf Hown Hsep HwfΘ Hcomm
         (Hlen & Hinv & Hok) Hij HDi HDj Ha Hb Heff Hsa Hsb Hst1.
  simpl in Hinv, Hok.
  destruct (Hinv _ _ HDi) as (Si & HSi & HKi & _). destruct (Hinv _ _ HDj) as (Sj & HSj & HKj & _).
  simpl in HKi, HKj. subst Ki Kj.
  pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
  assert (Hsub_a : res_sub (r_more (br_body bra)) Si)
    by (split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body).
  assert (Hsub_b : res_sub (r_more (br_body brb)) Sj)
    by (split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body).
  set (Θ := mk_assertion θ C).
  pose proof (run_ok Σ (pend D) (s, ρ) Hwf Hok) as HVCok. unfold ens_ok in HVCok. rewrite Forall_forall in HVCok.
  pose proof (HVCok st1 Hst1) as Hok1.
  destruct st1 as [s1 ρ1]. simpl in Hok1.
  assert (Hga : evalb Σ s1 (br_cond bra) = true).
  { rewrite <- Hsa. apply (pend_guard_stable Σ P (s, ρ) D i Si (p_loop Si) bra (s1, ρ1) Hown Hinv HDi HSi Hbra Hst1). }
  assert (Hgb : evalb Σ s1 (br_cond brb) = true).
  { rewrite <- Hsb. apply (pend_guard_stable Σ P (s, ρ) D j Sj (p_loop Sj) brb (s1, ρ1) Hown Hinv HDj HSj Hbrb Hst1). }
  assert (Hval : forall cb, Permutation (denote1 Σ cb (s1, ρ1)) (denote1 Σ (comm_block bra brb x e) (s1, ρ1)) ->
                   valid_den Σ (mk_assertion (pair_guard θ bra brb) C) cb Θ \/
                   valid_den Σ (mk_assertion (pair_guard θ brb bra) C) cb Θ ->
                   expectation Σ Θ (s1, ρ1) <= post_ens Σ Θ (denote1 Σ (comm_block bra brb x e) (s1, ρ1))).
  { intros cb Hcb Hv. rewrite <- (post_ens_perm Σ Θ _ _ Hcb).
    assert (Hnn : nonneg_assertion Σ Θ) by (apply wf_nonneg; exact HwfΘ).
    destruct (expectation_cases Σ Θ s1 ρ1) as [[Hh Hd] | H0].
    2:{ rewrite H0. apply post_ens_nonneg; [exact Hnn | apply denote1_ok; assumption]. }
    assert (Hpg1 : holds Σ s1 (pair_guard θ bra brb)).
    { unfold holds, pair_guard in *. simpl. unfold holds in Hh. simpl in Hh. rewrite Hh, Hga, Hgb. reflexivity. }
    assert (Hpg2 : holds Σ s1 (pair_guard θ brb bra)).
    { unfold holds, pair_guard in *. simpl. unfold holds in Hh. simpl in Hh. rewrite Hh, Hga, Hgb. reflexivity. }
    destruct Hd as [X HX].
    rewrite (expectation_defined Σ Θ s1 ρ1 X Hh HX).
    destruct Hv as [Hv | Hv].
    - pose proof (Hv s1 ρ1 Hok1 Hpg1 (ex_intro _ X HX)) as HV.
      rewrite (expectation_defined Σ (mk_assertion (pair_guard θ bra brb) C) s1 ρ1 X Hpg1 HX) in HV.
      exact HV.
    - pose proof (Hv s1 ρ1 Hok1 Hpg2 (ex_intro _ X HX)) as HV.
      rewrite (expectation_defined Σ (mk_assertion (pair_guard θ brb bra) C) s1 ρ1 X Hpg2 HX) in HV.
      exact HV. }
  destruct (lt_eq_lt_dec i j) as [[Hlt | Heq] | Hgt]; [| contradiction |].
  - apply (Hval (comm_block bra brb x e)); [apply Permutation_refl |].
    left. apply (Hcomm i j bra brb x e). apply (mk_matching_pair P i j Si Sj a b bra brb x e Hlt HSi HSj Ha Hb Heff).
  - apply (Hval (comm_block brb bra x e)).
    + rewrite !denote1_comm_block.
      apply (comm2 Σ (br_body brb) (br_body bra) _ Hwf).
      apply (blocks_indep Σ P j i Sj Si _ _ Hown Hsep (not_eq_sym Hij) HSj HSi Hsub_b Hsub_a).
    + right. apply (Hcomm j i brb bra x e). rewrite eff_sym in Heff.
      apply (mk_matching_pair P j i Sj Si b a brb bra x e Hgt HSj HSi Hb Ha Heff).
Qed.

(** The rendezvous step does not decrease the potential. **)
Lemma W_communicate : forall {dim} (Σ : interp dim) P θ C D i j Ki Kj a b bra brb x e s (ρ : qstate dim),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    occ_inv Σ P (D, (s, ρ)) ->
    i <> j ->
    nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
    nth_error Ki a = Some bra -> nth_error Kj b = Some brb ->
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
    sat Σ s (br_cond bra) -> sat Σ s (br_cond brb) ->
    W Σ (mk_assertion θ C) (D, (s, ρ))
    <= W Σ (mk_assertion θ C)
         (set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki)) j (pr_loop (r_more (br_body brb)) Kj),
          (s ⟪ x ↦ eval Σ s e ⟫, ρ)).
Proof.
  intros dim Σ P θ C D i j Ki Kj a b bra brb x e s ρ Hwf (Hne & Hown & _) Hsep HwfΘ Hcomm Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb.
  pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
  unfold W at 2.
  rewrite (post_ens_perm Σ _ _ _ (VC_communicate Σ P D i j Ki Kj bra brb x e s ρ Hwf Hown Hsep Hinv Hij HDi HDj Hbra Hbrb Heff)).
  unfold W. rewrite !post_ens_Rsum, Rsum_flat_map. apply Rsum_le_in. intros st1 Hst1.
  rewrite <- post_ens_Rsum.
  apply (comm_state_bound Σ P θ C D i j Ki Kj a b bra brb x e s ρ st1 Hwf Hown Hsep HwfΘ Hcomm Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb Hst1).
Qed.

(** ** One component step, and one round **)

Lemma W_step : forall {dim} (Σ : interp dim) P θ C D st H,
    wf_interp Σ -> well_formed P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    occ_inv Σ P (D, st) -> Σ ⊳ ‹ D, st › ⇝ H ->
    W Σ (mk_assertion θ C) (D, st) <= Rsum (W Σ (mk_assertion θ C)) H.
Proof.
  intros dim Σ P θ C D st H Hwf Hwfp Hsep HwfΘ Hcomm Hinv Hstep.
  pose proof Hwfp as (Hne & Hown & _).
  inversion Hstep as [D0 i L K st0 Gl HD Hl
                     | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                     | D0 i Ki s ρ HDi Hfalse]; subst.
  - (* Interleave *)
    destruct Hinv as (_ & Hinv & _). simpl in Hinv.
    rewrite (W_interleave Σ P _ D i L K st Gl Hwf Hown Hsep Hinv HD Hl). apply Rle_refl.
  - (* Communicate *)
    rewrite Rsum_single.
    apply (W_communicate Σ P θ C D i j Ki Kj a b bra brb x e s ρ Hwf Hwfp Hsep HwfΘ Hcomm Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb).
  - (* Loop-Exit *)
    rewrite Rsum_single. unfold W, VC. simpl. rewrite (pend_set_done D i Ki HDi). apply Rle_refl.
Qed.

Lemma Phi_round : forall {dim} (Σ : interp dim) P θ C G G',
    wf_interp Σ -> well_formed P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    cfg_inv Σ P G -> Σ ⊳ G ⟹ G' ->
    Phi Σ (mk_assertion θ C) G <= Phi Σ (mk_assertion θ C) G'.
Proof.
  intros dim Σ P θ C G G' Hwf Hwfp Hsep HwfΘ Hcomm Hinv (Hs & HF & ->).
  unfold Phi. rewrite Rsum_concat.
  unfold cfg_inv in Hinv.
  induction HF as [| o H G Hs' Hadv HF IH]; [rewrite !Rsum_nil; lra |].
  inversion Hinv as [| ? ? Ho HG]; subst. rewrite !Rsum_cons.
  apply Rplus_le_compat; [| apply IH; exact HG].
  inversion Hadv as [? ? Hstep | ? Hne]; subst.
  - destruct o as [D st]. apply (W_step Σ P θ C D st H Hwf Hwfp Hsep HwfΘ Hcomm Ho Hstep).
  - rewrite Rsum_single. apply Rle_refl.
Qed.

(** ** The potential of a configuration, bounded by its terminated part **)

Lemma fconj_true : forall {dim} (Σ : interp dim) s (ps : list formula),
    (forall p, In p ps -> formula_holds Σ s p = true) -> formula_holds Σ s (fconj ps) = true.
Proof.
  intros dim Σ s ps H; induction ps as [| p ps IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). simpl. apply IH. intros q Hq. apply H. right. exact Hq.
Qed.

Lemma term_formula_holds : forall {dim} (Σ : interp dim) P s,
    (forall i Si, nth_error P i = Some Si -> Forall (fun br => evalb Σ s (br_cond br) = false) (p_loop Si)) ->
    formula_holds Σ s (term_formula P) = true.
Proof.
  intros dim Σ P s H. unfold term_formula. apply fconj_true. intros p Hp.
  apply in_flat_map in Hp as (S & HS & Hp). apply in_map_iff in Hp as (br & <- & Hbr).
  destruct (In_nth_error _ _ HS) as [i Hi]. specialize (H i S Hi). rewrite Forall_forall in H.
  simpl. rewrite (H br Hbr). reflexivity.
Qed.

Lemma W_terminated : forall {dim} (Σ : interp dim) P θ C D st,
    occ_inv Σ P (D, st) -> dres_terminated_b D = true ->
    W Σ (mk_assertion θ C) (D, st) = expectation Σ (mk_assertion (f_and θ (term_formula P)) C) st.
Proof.
  intros dim Σ P θ C D [s ρ] (Hlen & Hinv & _) Hterm. simpl in Hlen, Hinv.
  unfold W, VC. simpl. rewrite (pend_terminated D Hterm). simpl. rewrite post_ens_single.
  rewrite !expectation_eq. simpl.
  assert (HT : formula_holds Σ s (term_formula P) = true).
  { apply term_formula_holds. intros i Si HSi.
    assert (Hi : (i < length D)%nat) by (rewrite Hlen; apply (nth_error_length _ _ _ HSi)).
    destruct (nth_error D i) as [T |] eqn:HT; [| apply nth_error_None in HT; lia].
    destruct (Hinv i T HT) as (Si' & HSi' & HTi). rewrite HSi in HSi'. injection HSi' as <-.
    destruct T as [| R K]; [exact HTi |].
    exfalso. unfold dres_terminated_b in Hterm. rewrite forallb_forall in Hterm.
    specialize (Hterm _ (nth_error_In _ _ HT)). discriminate. }
  rewrite HT, andb_true_r. reflexivity.
Qed.

Lemma W_le_trace : forall {dim} (Σ : interp dim) Θ D (st : cqstate dim),
    wf_interp Σ -> wf_assertion Σ Θ -> qstate_ok (snd st) -> W Σ Θ (D, st) <= fst (trace (snd st)).
Proof.
  intros dim Σ Θ D st Hwf HwfΘ Hok. unfold W, VC. simpl.
  rewrite <- (run_trace Σ (pend D) st Hwf Hok). apply post_ens_le_trace; [exact HwfΘ |].
  apply run_ok; assumption.
Qed.

Lemma Phi_bound : forall {dim} (Σ : interp dim) P θ C G,
    wf_interp Σ -> wf_assertion Σ (mk_assertion θ C) -> cfg_inv Σ P G ->
    Phi Σ (mk_assertion θ C) G
    <= post_ens Σ (mk_assertion (f_and θ (term_formula P)) C) (term_part G)
       + (cfg_trace G - re_trace (term_part G)).
Proof.
  intros dim Σ P θ C G Hwf HwfΘ Hinv.
  unfold Phi. rewrite (Rsum_filter_split _ (fun o => dres_terminated_b (fst o)) G).
  rewrite cfg_trace_Rsum, (Rsum_filter_split _ (fun o => dres_terminated_b (fst o)) G).
  unfold term_part. rewrite post_ens_Rsum, Rsum_map.
  change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E). rewrite Rsum_map.
  unfold cfg_inv in Hinv. rewrite Forall_forall in Hinv.
  assert (H1 : Rsum (W Σ (mk_assertion θ C)) (filter (fun o => dres_terminated_b (fst o)) G)
               = Rsum (fun o => expectation Σ (mk_assertion (f_and θ (term_formula P)) C) (snd o))
                      (filter (fun o => dres_terminated_b (fst o)) G)).
  { apply Rsum_ext_in. intros [D st] Ho. apply filter_In in Ho as [Ho Ht]. simpl in Ht.
    apply (W_terminated Σ P θ C D st (Hinv _ Ho) Ht). }
  assert (H2 : Rsum (W Σ (mk_assertion θ C)) (filter (fun o => negb (dres_terminated_b (fst o))) G)
               <= Rsum (fun o => fst (trace (snd (snd o)))) (filter (fun o => negb (dres_terminated_b (fst o))) G)).
  { apply Rsum_le_in. intros [D st] Ho. apply filter_In in Ho as [Ho _].
    destruct (Hinv _ Ho) as (_ & _ & Hok). simpl in Hok.
    apply (W_le_trace Σ _ D st Hwf HwfΘ Hok). }
  (* the summands differ only in implicit type annotations; line them up *)
  match goal with
  | |- ?a + ?b <= ?e + (?t1 + ?t2 - ?t3) =>
      assert (Ha : a = e) by (etransitivity; [exact H1 | reflexivity]);
      assert (Hb : b <= t2) by (eapply Rle_trans; [exact H2 | apply Req_le; reflexivity]);
      assert (Ht : t3 = t1) by reflexivity;
      rewrite Ha, Ht; lra
  end.
Qed.

(** ****************************************************************** **)
(** * The rule                                                          **)
(** ****************************************************************** **)

Theorem distributed_sound : forall {dim} (Σ : interp dim) P Γ θ C,
    wf_interp Σ -> well_formed P -> separated Σ P ->
    wf_assertion Σ (mk_assertion θ C) ->
    valid_den Σ Γ (init_block P) (mk_assertion θ C) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C)) ->
    Σ ⊨ₚ {{ Γ }} P {{ mk_assertion (f_and θ (term_formula P)) C }}.
Proof.
  intros dim Σ P Γ θ C Hwf Hwfp Hsep HwfΘ Hinit Hcomm s ρ Hok Hφ Hdef terms Hterms l v Hl Hv.
  simpl in Hterms. destruct Hterms as (π & Hc & Hterms).
  pose proof (computation_inv Σ P s ρ π Hwf Hwfp Hok Hc) as Hinv.
  pose proof (computation_trace Σ P s ρ π Hwf Hwfp Hok Hc) as Htr.
  (* the potential never decreases *)
  assert (Hmono : forall n, Phi Σ (mk_assertion θ C) (π 0%nat) <= Phi Σ (mk_assertion θ C) (π n)).
  { intro n; induction n as [| n IH]; [apply Rle_refl |].
    apply Rle_trans with (Phi Σ (mk_assertion θ C) (π n)); [exact IH |].
    destruct Hc as (_ & Hstep). apply (Phi_round Σ P θ C _ _ Hwf Hwfp Hsep HwfΘ Hcomm (Hinv n) (Hstep n)). }
  (* initially it is at least V_Γ *)
  assert (Hinit' : expectation Σ Γ (s, ρ) <= Phi Σ (mk_assertion θ C) (π 0%nat)).
  { destruct Hc as (H0 & _). rewrite H0. unfold Phi, initial. rewrite Rsum_single.
    unfold W, VC. simpl. rewrite pend_prog_res, run_seq_all. apply Hinit; assumption. }
  (* and it is bounded by the terminated part plus the untreated mass *)
  assert (Hbound : forall n, expectation Σ Γ (s, ρ)
                     <= post_ens Σ (mk_assertion (f_and θ (term_formula P)) C) (terms n)
                        + fst (trace ρ) - re_trace (terms n)).
  { intro n. rewrite Hterms.
    pose proof (Phi_bound Σ P θ C (π n) Hwf HwfΘ (Hinv n)) as Hb. rewrite Htr in Hb.
    pose proof (Hmono n). lra. }
  destruct Hv as (t & Ht & ->).
  pose proof (par_limit_bound _ _ l t _ (fst (trace ρ)) Hbound Hl Ht). lra.
Qed.
