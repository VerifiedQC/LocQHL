(** * Configurations — invariants of the configurations a well-formed
      program reaches, and the auxiliary rules for programs.

    Part 1: along any computation of a well-formed program every occurrence
    (D, (σ, ρ)) satisfies [occ_inv]: D has one component per process, the
    code pending in component i is code of S_i (its footprint is within
    that of S_i), a terminated component's guards are all false in σ, and ρ
    is a legitimate state.  Total trace is preserved by every round.

    Part 2: the auxiliary rules Conseq, Assert-Eq and Aux-Subst for program
    subjects.  Aux-Subst transports a whole computation along σ ↦ σ[y ↦ v]
    for a variable y the program neither reads nor writes. **)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From Stdlib Require Import Reals.Reals Lra ZArith Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts.
Import ListNotations.

Local Open Scope R_scope.
Local Open Scope matrix_scope.

(** ****************************************************************** **)
(** * Part 1 — Invariants along computations                            **)
(** ****************************************************************** **)

(** ** Footprints of residuals **)

Definition res_change (R : residual) : list var :=
  match R with r_done => [] | r_more L => lblock_change L end.
Definition res_read (R : residual) : list var :=
  match R with r_done => [] | r_more L => lblock_read L end.
Definition res_qv (R : residual) : list qclaim :=
  match R with r_done => [] | r_more L => lblock_qv L end.

Lemma res_change_seq : forall R S, res_change (residual_seq R S) = res_change R ++ lblock_change S.
Proof. intros [| L] S; reflexivity. Qed.
Lemma res_read_seq : forall R S, res_read (residual_seq R S) = res_read R ++ lblock_read S.
Proof. intros [| L] S; reflexivity. Qed.
Lemma res_qv_seq : forall R S, res_qv (residual_seq R S) = res_qv R ++ lblock_qv S.
Proof. intros [| L] S; reflexivity. Qed.

(** A local step only leaves behind code of the block it stepped. **)
Lemma local_step_res_incl : forall {dim} (Σ : interp dim) L E G,
    Σ ⊳ ‹ L, E › →ₗ G ->
    forall c, In c G ->
      incl (res_change (fst c)) (lblock_change L)
      /\ incl (res_read (fst c)) (lblock_read L)
      /\ incl (res_qv (fst c)) (lblock_qv L).
Proof.
  intros dim Σ L E G H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E];
    intros c Hc; simpl in *.
  - destruct Hc as [<- | []]. simpl. auto using incl_nil_l.
  - destruct Hc as [<- | []]. simpl. auto using incl_nil_l.
  - destruct Hc as [<- | []]. simpl. auto using incl_nil_l.
  - destruct Hc as [<- | []]. simpl. auto using incl_nil_l.
  - destruct Hc as [<- | []]. simpl. auto using incl_nil_l.
  - apply in_map_iff in Hc as (c' & <- & Hc'). simpl.
    destruct (IH c' Hc') as (H1 & H2 & H3).
    rewrite res_change_seq, res_read_seq, res_qv_seq.
    split; [| split]; apply incl_app; try (apply incl_appl; assumption); apply incl_appr; apply incl_refl.
  - destruct Hc as [<- | [<- | []]]; simpl.
    + split; [| split].
      * intros x Hx. apply in_or_app. left. exact Hx.
      * intros x Hx. apply in_or_app. right. apply in_or_app. left. exact Hx.
      * intros x Hx. apply in_or_app. left. exact Hx.
    + split; [| split].
      * intros x Hx. apply in_or_app. right. exact Hx.
      * intros x Hx. apply in_or_app. right. apply in_or_app. right. exact Hx.
      * intros x Hx. apply in_or_app. right. exact Hx.
Qed.

(** The states a local step produces agree with an input state outside
    change(L), are legitimate, and have the same total trace. **)
Lemma local_step_frame : forall {dim} (Σ : interp dim) L E G,
    Σ ⊳ ‹ L, E › →ₗ G ->
    forall c, In c G -> forall st', In st' (snd c) ->
      exists st, In st E /\ forall z, ~ In z (lblock_change L) -> fst st' z = fst st z.
Proof.
  intros dim Σ L E G H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E];
    intros c Hc st' Hst'; simpl in *.
  - destruct Hc as [<- | []]. simpl in Hst'. exists st'. auto.
  - destruct Hc as [<- | []]. simpl in Hst'. apply in_map_iff in Hst' as ([s ρ] & <- & Hin).
    exists (s, ρ). split; [exact Hin |]. intros z Hz. simpl. apply store_update_neq. intro; subst; apply Hz; auto.
  - destruct Hc as [<- | []]. simpl in Hst'. apply in_map_iff in Hst' as ([s ρ] & <- & Hin).
    exists (s, ρ). split; [exact Hin | reflexivity].
  - destruct Hc as [<- | []]. simpl in Hst'. apply in_map_iff in Hst' as ([s ρ] & <- & Hin).
    exists (s, ρ). split; [exact Hin | reflexivity].
  - destruct Hc as [<- | []]. simpl in Hst'. apply in_flat_map in Hst' as ([s ρ] & Hin & Hst').
    apply in_map_iff in Hst' as (m & <- & _).
    exists (s, ρ). split; [exact Hin |]. intros z Hz. simpl. apply store_update_neq. intro; subst; apply Hz; auto.
  - apply in_map_iff in Hc as (c' & <- & Hc'). simpl in Hst'.
    destruct (IH c' Hc' st' Hst') as (st & Hin & Hfr).
    exists st. split; [exact Hin |]. intros z Hz. apply Hfr. intro Hz'. apply Hz. apply in_or_app. auto.
  - destruct Hc as [<- | [<- | []]]; simpl in Hst'; apply filter_In in Hst' as [Hin _];
      exists st'; split; [exact Hin | reflexivity | exact Hin | reflexivity].
Qed.

Lemma local_step_ok : forall {dim} (Σ : interp dim) L E G,
    wf_interp Σ -> ens_ok E -> Σ ⊳ ‹ L, E › →ₗ G -> forall c, In c G -> ens_ok (snd c).
Proof.
  intros dim Σ L E G Hwf HE H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E];
    intros c Hc; simpl in *; unfold ens_ok in *.
  - destruct Hc as [<- | []]. exact HE.
  - destruct Hc as [<- | []]. simpl. apply Forall_map. eapply Forall_impl; [| exact HE].
    intros [s ρ] Hok. exact Hok.
  - destruct Hc as [<- | []]. simpl. apply Forall_map. eapply Forall_impl; [| exact HE].
    intros [s ρ] Hok. simpl in *. apply qstate_ok_init; [apply wf_interp_pos; exact Hwf | exact Hok].
  - destruct Hc as [<- | []]. simpl. apply Forall_map. eapply Forall_impl; [| exact HE].
    intros [s ρ] Hok. simpl in *. apply qstate_ok_unitary; [apply wf_interp_unitary; exact Hwf | exact Hok].
  - destruct Hc as [<- | []]. simpl. apply Forall_flat_map_intro. intros [s ρ] Hin.
    rewrite Forall_forall in HE. specialize (HE _ Hin). simpl in HE.
    apply Forall_map. apply Forall_forall. intros m Hm. simpl.
    destruct (wf_interp_meas Σ Hwf M (resolve_regs Σ s qs)) as [Hc' HWF].
    apply qstate_ok_meas; [exact Hc' | apply HWF | exact Hm | exact HE].
  - apply in_map_iff in Hc as (c' & <- & Hc'). simpl. apply (IH HE c' Hc').
  - destruct Hc as [<- | [<- | []]]; simpl; apply Forall_forall; intros st Hst;
      apply filter_In in Hst as [Hst _]; rewrite Forall_forall in HE; apply HE; exact Hst.
Qed.

Lemma local_step_trace : forall {dim} (Σ : interp dim) L E G,
    wf_interp Σ -> ens_ok E -> Σ ⊳ ‹ L, E › →ₗ G ->
    Rsum (fun c => re_trace (snd c)) G = re_trace E.
Proof.
  intros dim Σ L E G Hwf HE H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E];
    simpl; unfold ens_ok in *.
  - rewrite Rsum_single. reflexivity.
  - rewrite Rsum_single. simpl.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite Rsum_map. apply Rsum_ext_in. intros [s ρ] _. reflexivity.
  - rewrite Rsum_single. simpl.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite Rsum_map. apply Rsum_ext_in. intros [s ρ] Hin. simpl.
    rewrite Forall_forall in HE. specialize (HE _ Hin). simpl in HE.
    rewrite trace_init; [reflexivity | apply wf_interp_pos; exact Hwf | apply HE].
  - rewrite Rsum_single. simpl.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite Rsum_map. apply Rsum_ext_in. intros [s ρ] Hin. simpl.
    rewrite Forall_forall in HE. specialize (HE _ Hin). simpl in HE.
    unfold apply_unitary. rewrite trace_super_unitary; [reflexivity | apply wf_interp_unitary; exact Hwf | apply HE].
  - rewrite Rsum_single. simpl.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite Rsum_flat_map. apply Rsum_ext_in. intros [s ρ] Hin. simpl.
    rewrite Forall_forall in HE. specialize (HE _ Hin). simpl in HE.
    rewrite Rsum_map. simpl.
    destruct (wf_interp_meas Σ Hwf M (resolve_regs Σ s qs)) as [Hc _].
    apply (trace_meas_sum (i_mm Σ M (resolve_regs Σ s qs)) ρ Hc). apply HE.
  - rewrite Rsum_map. simpl. exact (IH HE).
  - rewrite Rsum_cons, Rsum_single. simpl. unfold ensemble_filter.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite (Rsum_filter_split _ (fun st : cqstate dim => evalb Σ (fst st) b) E). reflexivity.
Qed.

(** ** The invariant **)

Definition res_sub (R : residual) (S : gproc) : Prop :=
  incl (res_change R) (gproc_change S)
  /\ incl (res_read R) (gproc_read S)
  /\ incl (res_qv R) (gproc_qv S).

Definition proc_inv {dim} (Σ : interp dim) (P : program) (s : store) (i : nat) (T : proc_res) : Prop :=
  exists Si, nth_error P i = Some Si /\
    match T with
    | pr_done     => Forall (fun br => evalb Σ s (br_cond br) = false) (p_loop Si)
    | pr_loop R K => K = p_loop Si /\ res_sub R Si
    end.

Definition occ_inv {dim} (Σ : interp dim) (P : program) (o : occurrence dim) : Prop :=
  length (fst o) = length P
  /\ (forall i T, nth_error (fst o) i = Some T -> proc_inv Σ P (fst (snd o)) i T)
  /\ qstate_ok (snd (snd o)).

Definition cfg_inv {dim} (Σ : interp dim) (P : program) (G : config dim) : Prop :=
  Forall (occ_inv Σ P) G.

Lemma gproc_change_init : forall S, incl (lblock_change (p_init S)) (gproc_change S).
Proof. intros S x Hx. unfold gproc_change. apply in_or_app. auto. Qed.
Lemma gproc_read_init : forall S, incl (lblock_read (p_init S)) (gproc_read S).
Proof. intros S x Hx. unfold gproc_read. apply in_or_app. auto. Qed.
Lemma gproc_qv_init : forall S, incl (lblock_qv (p_init S)) (gproc_qv S).
Proof. intros S x Hx. unfold gproc_qv. apply in_or_app. auto. Qed.

Lemma gproc_change_body : forall S br, In br (p_loop S) -> incl (lblock_change (br_body br)) (gproc_change S).
Proof.
  intros S br Hbr x Hx. unfold gproc_change. apply in_or_app. right. apply in_flat_map. exists br.
  split; [exact Hbr |]. unfold branch_change. apply in_or_app. auto.
Qed.
Lemma gproc_read_body : forall S br, In br (p_loop S) -> incl (lblock_read (br_body br)) (gproc_read S).
Proof.
  intros S br Hbr x Hx. unfold gproc_read. apply in_or_app. right. apply in_flat_map. exists br.
  split; [exact Hbr |]. unfold branch_read. apply in_or_app. right. apply in_or_app. auto.
Qed.
Lemma gproc_qv_body : forall S br, In br (p_loop S) -> incl (lblock_qv (br_body br)) (gproc_qv S).
Proof.
  intros S br Hbr x Hx. unfold gproc_qv. apply in_or_app. right. apply in_flat_map. exists br. auto.
Qed.
Lemma gproc_read_guard : forall S br, In br (p_loop S) -> incl (bexpr_vars (br_cond br)) (gproc_read S).
Proof.
  intros S br Hbr x Hx. unfold gproc_read. apply in_or_app. right. apply in_flat_map. exists br.
  split; [exact Hbr |]. unfold branch_read. apply in_or_app. auto.
Qed.
Lemma gproc_change_act : forall S br, In br (p_loop S) -> incl (caction_change (br_act br)) (gproc_change S).
Proof.
  intros S br Hbr x Hx. unfold gproc_change. apply in_or_app. right. apply in_flat_map. exists br.
  split; [exact Hbr |]. unfold branch_change. apply in_or_app. auto.
Qed.
Lemma gproc_read_act : forall S br, In br (p_loop S) -> incl (caction_read (br_act br)) (gproc_read S).
Proof.
  intros S br Hbr x Hx. unfold gproc_read. apply in_or_app. right. apply in_flat_map. exists br.
  split; [exact Hbr |]. unfold branch_read. apply in_or_app. right. apply in_or_app. auto.
Qed.

Lemma gproc_cv_change : forall S x, In x (gproc_change S) -> In x (gproc_cv S).
Proof. intros S x H. unfold gproc_cv. apply in_or_app. auto. Qed.
Lemma gproc_cv_read : forall S x, In x (gproc_read S) -> In x (gproc_cv S).
Proof. intros S x H. unfold gproc_cv. apply in_or_app. auto. Qed.

Lemma res_sub_incl : forall R L S,
    incl (res_change R) (lblock_change L) -> incl (res_read R) (lblock_read L) -> incl (res_qv R) (lblock_qv L) ->
    res_sub (r_more L) S -> res_sub R S.
Proof.
  intros R L S H1 H2 H3 (S1 & S2 & S3). simpl in *.
  split; [| split]; eapply incl_tran; eassumption.
Qed.

(** Eff(α, β) ≡ x := e assigns the input's variable and reads the output's expression. **)
Lemma eff_vars : forall α β x e,
    eff α β = Some (l_assign x e) ->
    (In x (caction_change α) \/ In x (caction_change β))
    /\ incl (expr_vars e) (caction_read α ++ caction_read β).
Proof.
  intros [c e1 | c x1] [c' e2 | c' x2] x e H; simpl in H; try discriminate.
  - destruct (Nat.eqb c c'); [| discriminate]. injection H as <- <-. simpl.
    split; [right; left; reflexivity | intros z Hz; apply in_or_app; left; exact Hz].
  - destruct (Nat.eqb c' c); [| discriminate]. injection H as <- <-. simpl.
    split; [left; left; reflexivity | intros z Hz; exact Hz].
Qed.

Lemma nth_error_length : forall {A} (l : list A) i a, nth_error l i = Some a -> (i < length l)%nat.
Proof. intros A l i a H. apply nth_error_Some. rewrite H. discriminate. Qed.

(** The initial configuration satisfies the invariant. **)
Lemma initial_inv : forall {dim} (Σ : interp dim) P s (ρ : qstate dim),
    qstate_ok ρ -> occ_inv Σ P (prog_res P, (s, ρ)).
Proof.
  intros dim Σ P s ρ Hok. split; [| split].
  - apply prog_res_length.
  - intros i T HT. simpl in HT. simpl. unfold prog_res in HT. rewrite nth_error_map in HT.
    destruct (nth_error P i) as [Si |] eqn:HSi; [| discriminate]. simpl in HT. injection HT as <-.
    exists Si. split; [exact HSi |]. simpl. split; [reflexivity |].
    split; [| split]; simpl; auto using gproc_change_init, gproc_read_init, gproc_qv_init.
  - exact Hok.
Qed.

(** Ownership keeps a terminated component's guards false while the others move. **)
Lemma done_guards_stable : forall {dim} (Σ : interp dim) P i j Si Sj s s' (xs : list var),
    ownership P -> i <> j -> nth_error P i = Some Si -> nth_error P j = Some Sj ->
    incl xs (gproc_change Si) ->
    (forall z, ~ In z xs -> s' z = s z) ->
    Forall (fun br => evalb Σ s (br_cond br) = false) (p_loop Sj) ->
    Forall (fun br => evalb Σ s' (br_cond br) = false) (p_loop Sj).
Proof.
  intros dim Σ P i j Si Sj s s' xs Hown Hij Hi Hj Hxs Hfr HF.
  rewrite Forall_forall in *. intros br Hbr.
  rewrite <- (HF br Hbr). apply evalb_agree. intros z Hz. apply Hfr. intro Hz'.
  destruct (Hown i j Si Sj Hij Hi Hj) as [Hdisj _].
  apply (Hdisj z (Hxs z Hz')). apply gproc_cv_read.
  apply (gproc_read_guard Sj br Hbr z Hz).
Qed.

Lemma comp_step_inv : forall {dim} (Σ : interp dim) P D st H,
    wf_interp Σ -> well_formed P -> occ_inv Σ P (D, st) ->
    Σ ⊳ ‹ D, st › ⇝ H -> cfg_inv Σ P H.
Proof.
  intros dim Σ P D st H Hwf (Hne & Hown & _) (Hlen & Hproc & Hok) Hstep.
  simpl in Hlen, Hproc, Hok.
  inversion Hstep as [D0 i L K st0 Gl HD Hl
                     | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                     | D0 i Ki s ρ HDi Hfalse]; subst; unfold cfg_inv.
  - (* Interleave *)
    destruct (Hproc i _ HD) as (Si & HSi & HK & Hsub).
    apply Forall_forall. intros o' Ho'.
    unfold ungroup in Ho'. apply in_flat_map in Ho' as (c & Hc & Ho').
    apply in_map_iff in Ho' as (st' & <- & Hst').
    apply in_map_iff in Hc as (c0 & <- & Hc0). simpl in Hst'. simpl.
    destruct (local_step_frame Σ _ _ _ Hl c0 Hc0 st' Hst') as (st0 & Hst0 & Hfr).
    destruct Hst0 as [<- | []].
    pose proof (local_step_res_incl Σ _ _ _ Hl c0 Hc0) as (I1 & I2 & I3).
    pose proof (nth_error_length _ _ _ HD) as Hlt.
    split; [| split].
    + simpl. rewrite set_nth_length. exact Hlen.
    + intros j T HT. simpl in HT.
      destruct (Nat.eq_dec i j) as [<- | Hij].
      * rewrite nth_error_set_nth_eq in HT by exact Hlt. injection HT as <-.
        exists Si. split; [exact HSi |]. simpl. split; [exact HK |].
        apply (res_sub_incl _ L Si I1 I2 I3 Hsub).
      * rewrite nth_error_set_nth_neq in HT by exact Hij.
        destruct (Hproc j T HT) as (Sj & HSj & HTj). exists Sj. split; [exact HSj |].
        destruct T as [| R K']; [| exact HTj].
        apply (done_guards_stable Σ P i j Si Sj (fst st) (fst st') (lblock_change L) Hown Hij HSi HSj);
          [apply Hsub | exact Hfr | exact HTj].
    + simpl. pose proof (local_step_ok Σ L [st] Gl Hwf) as Hok'.
      assert (HE : ens_ok [st]) by (constructor; [exact Hok | constructor]).
      specialize (Hok' HE Hl c0 Hc0). unfold ens_ok in Hok'. rewrite Forall_forall in Hok'.
      apply (Hok' st' Hst').
  - (* Communicate *)
    destruct (Hproc i _ HDi) as (Si & HSi & HKi & _).
    destruct (Hproc j _ HDj) as (Sj & HSj & HKj & _).
    simpl in HKi, HKj. subst Ki Kj.
    pose proof (nth_error_length _ _ _ HDi) as Hlti.
    pose proof (nth_error_length _ _ _ HDj) as Hltj.
    pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
    destruct (eff_vars _ _ _ _ Heff) as [Hx _].
    constructor; [| constructor]. split; [| split].
    + simpl. rewrite !set_nth_length. exact Hlen.
    + intros k T HT. simpl in HT.
      destruct (Nat.eq_dec j k) as [<- | Hjk].
      * rewrite nth_error_set_nth_eq in HT by (rewrite set_nth_length; exact Hltj). injection HT as <-.
        exists Sj. split; [exact HSj |]. simpl. split; [reflexivity |].
        split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body.
      * rewrite nth_error_set_nth_neq in HT by exact Hjk.
        destruct (Nat.eq_dec i k) as [<- | Hik].
        { rewrite nth_error_set_nth_eq in HT by exact Hlti. injection HT as <-.
          exists Si. split; [exact HSi |]. simpl. split; [reflexivity |].
          split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body. }
        rewrite nth_error_set_nth_neq in HT by exact Hik.
        destruct (Hproc k T HT) as (Sk & HSk & HTk). exists Sk. split; [exact HSk |].
        destruct T as [| R K']; [| exact HTk]. simpl.
        destruct Hx as [Hx | Hx].
        { apply (done_guards_stable Σ P i k Si Sk s (s ⟪ x ↦ eval Σ s e ⟫) [x] Hown Hik HSi HSk).
          - intros z [<- | []]. apply (gproc_change_act Si bra Hbra x Hx).
          - intros z Hz. apply store_update_neq. intro; subst; apply Hz; left; reflexivity.
          - exact HTk. }
        { apply (done_guards_stable Σ P j k Sj Sk s (s ⟪ x ↦ eval Σ s e ⟫) [x] Hown Hjk HSj HSk).
          - intros z [<- | []]. apply (gproc_change_act Sj brb Hbrb x Hx).
          - intros z Hz. apply store_update_neq. intro; subst; apply Hz; left; reflexivity.
          - exact HTk. }
    + exact Hok.
  - (* Loop-Exit *)
    destruct (Hproc i _ HDi) as (Si & HSi & HKi & _). simpl in HKi. subst Ki.
    pose proof (nth_error_length _ _ _ HDi) as Hlti.
    constructor; [| constructor]. split; [| split].
    + simpl. rewrite set_nth_length. exact Hlen.
    + intros k T HT. simpl in HT.
      destruct (Nat.eq_dec i k) as [<- | Hik].
      * rewrite nth_error_set_nth_eq in HT by exact Hlti. injection HT as <-.
        exists Si. split; [exact HSi | exact Hfalse].
      * rewrite nth_error_set_nth_neq in HT by exact Hik. apply Hproc. exact HT.
    + exact Hok.
Qed.

Lemma round_inv : forall {dim} (Σ : interp dim) P G G',
    wf_interp Σ -> well_formed P -> cfg_inv Σ P G -> Σ ⊳ G ⟹ G' -> cfg_inv Σ P G'.
Proof.
  intros dim Σ P G G' Hwf Hwfp Hinv (Hs & HF & ->).
  unfold cfg_inv in *. induction HF as [| o H G Hs' Hadv HF IH]; simpl; [constructor |].
  inversion Hinv as [| ? ? Ho HG]; subst. apply Forall_app. split; [| apply IH; exact HG].
  inversion Hadv as [? ? Hstep | ? Hne]; subst.
  - destruct o as [D st]. apply (comp_step_inv Σ P D st H Hwf Hwfp Ho Hstep).
  - constructor; [exact Ho | constructor].
Qed.

Lemma computation_inv : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) π,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> computation Σ P (s, ρ) π ->
    forall n, cfg_inv Σ P (π n).
Proof.
  intros dim Σ P s ρ π Hwf Hwfp Hok (H0 & Hstep) n. induction n as [| n IH].
  - rewrite H0. constructor; [apply initial_inv; exact Hok | constructor].
  - apply (round_inv Σ P (π n) (π (S n)) Hwf Hwfp IH (Hstep n)).
Qed.

(** ** Legitimacy and trace of configurations **)

Definition cfg_ok {dim} (G : config dim) : Prop := Forall (fun o => qstate_ok (snd (snd o))) G.

Lemma cfg_inv_ok : forall {dim} (Σ : interp dim) P G, cfg_inv Σ P G -> cfg_ok G.
Proof. intros dim Σ P G H. eapply Forall_impl; [| exact H]. intros o (_ & _ & Hok). exact Hok. Qed.

Definition cfg_trace {dim} (G : config dim) : R := re_trace (map snd G).

Lemma cfg_trace_Rsum : forall {dim} (G : config dim),
    cfg_trace G = Rsum (fun o => fst (trace (snd (snd o)))) G.
Proof. intros. unfold cfg_trace, re_trace, Rsum. rewrite map_map. reflexivity. Qed.

Lemma ungroup_snd : forall {dim} (Gs : grouped dim),
    map snd (ungroup Gs) = flat_map snd Gs.
Proof.
  intros dim Gs. unfold ungroup. rewrite map_flat_map. apply flat_map_ext_in. intros c _.
  rewrite map_map. simpl. apply map_id.
Qed.

Lemma comp_step_trace : forall {dim} (Σ : interp dim) D st H,
    wf_interp Σ -> qstate_ok (snd st) -> Σ ⊳ ‹ D, st › ⇝ H -> cfg_trace H = fst (trace (snd st)).
Proof.
  intros dim Σ D st H Hwf Hok Hstep.
  inversion Hstep as [D0 i L K st0 Gl HD Hl
                     | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                     | D0 i Ki s ρ HDi Hfalse]; subst; unfold cfg_trace.
  - rewrite ungroup_snd.
    change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite Rsum_flat_map, Rsum_map. simpl.
    assert (HE : ens_ok [st]) by (constructor; [exact Hok | constructor]).
    pose proof (local_step_trace Σ L [st] Gl Hwf HE Hl) as Ht. unfold re_trace in Ht.
    simpl in Ht. rewrite Rplus_0_r in Ht. rewrite <- Ht. reflexivity.
  - simpl. unfold re_trace. simpl. lra.
  - simpl. unfold re_trace. simpl. lra.
Qed.

Lemma round_trace : forall {dim} (Σ : interp dim) G G',
    wf_interp Σ -> cfg_ok G -> Σ ⊳ G ⟹ G' -> cfg_trace G' = cfg_trace G.
Proof.
  intros dim Σ G G' Hwf Hok (Hs & HF & ->).
  rewrite !cfg_trace_Rsum. unfold cfg_ok in Hok.
  induction HF as [| o H G Hs' Hadv HF IH]; simpl; [reflexivity |].
  inversion Hok as [| ? ? Ho HG]; subst. rewrite Rsum_app, Rsum_cons, (IH HG). f_equal.
  inversion Hadv as [? ? Hstep | ? Hne]; subst.
  - destruct o as [D st]. pose proof (comp_step_trace Σ D st H Hwf Ho Hstep) as Ht.
    rewrite cfg_trace_Rsum in Ht. exact Ht.
  - rewrite Rsum_single. reflexivity.
Qed.

Lemma computation_trace : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) π,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> computation Σ P (s, ρ) π ->
    forall n, cfg_trace (π n) = fst (trace ρ).
Proof.
  intros dim Σ P s ρ π Hwf Hwfp Hok Hc n.
  pose proof (computation_inv Σ P s ρ π Hwf Hwfp Hok Hc) as Hinv.
  destruct Hc as (H0 & Hstep). induction n as [| n IH].
  - rewrite H0. unfold cfg_trace, re_trace. simpl. lra.
  - rewrite (round_trace Σ (π n) (π (S n)) Hwf (cfg_inv_ok Σ P _ (Hinv n)) (Hstep n)). exact IH.
Qed.

(** ** The terminated part **)

Lemma term_part_ok : forall {dim} (G : config dim), cfg_ok G -> ens_ok (term_part G).
Proof.
  intros dim G H. unfold term_part, ens_ok. apply Forall_map. apply Forall_forall.
  intros o Ho. apply filter_In in Ho as [Ho _]. unfold cfg_ok in H. rewrite Forall_forall in H.
  apply H. exact Ho.
Qed.

Lemma term_part_trace_le : forall {dim} (G : config dim),
    cfg_ok G -> re_trace (term_part G) <= cfg_trace G.
Proof.
  intros dim G H. unfold term_part. rewrite cfg_trace_Rsum.
  change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  rewrite Rsum_map. apply Rsum_filter_le. intros o Ho. apply trace_nonneg_ok.
  unfold cfg_ok in H. rewrite Forall_forall in H. apply H. exact Ho.
Qed.

Lemma term_part_initial : forall {dim} P (st : cqstate dim),
    P <> [] -> term_part (initial P st) = [].
Proof.
  intros dim P st Hne. unfold initial, term_part. simpl.
  destruct P as [| S P']; [contradiction |]. reflexivity.
Qed.

(** Along a computation of a well-formed program from a legitimate state,
    the terminated parts are legitimate ensembles of total trace at most
    tr(ρ), so NT(π) ≥ 0, and Post_Δ(π) ≥ 0 for Δ with nonnegative
    expectation. **)
Lemma prog_terms_ok : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) terms,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> prog_terms Σ P (s, ρ) terms ->
    (forall n, ens_ok (terms n)) /\ (forall n, re_trace (terms n) <= fst (trace ρ)) /\ terms 0%nat = [].
Proof.
  intros dim Σ P s ρ terms Hwf Hwfp Hok (π & Hc & Hterms).
  pose proof (computation_inv Σ P s ρ π Hwf Hwfp Hok Hc) as Hinv.
  pose proof (computation_trace Σ P s ρ π Hwf Hwfp Hok Hc) as Htr.
  split; [| split].
  - intro n. rewrite Hterms. apply term_part_ok. apply (cfg_inv_ok Σ P). apply Hinv.
  - intro n. rewrite Hterms, <- (Htr n). apply term_part_trace_le. apply (cfg_inv_ok Σ P). apply Hinv.
  - rewrite Hterms. destruct Hc as (H0 & _). rewrite H0. apply term_part_initial. apply Hwfp.
Qed.

Lemma nt_nonneg : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) terms v,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> prog_terms Σ P (s, ρ) terms ->
    nt ρ terms v -> 0 <= v.
Proof.
  intros dim Σ P s ρ terms v Hwf Hwfp Hok Hterms (t & Ht & ->).
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (_ & Hle & _).
  pose proof (lub_least _ _ _ Ht Hle). lra.
Qed.

Lemma post_limit_nonneg : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) Δ terms l,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> prog_terms Σ P (s, ρ) terms ->
    post_limit Σ Δ terms l -> 0 <= l.
Proof.
  intros dim Σ P s ρ Δ terms l Hwf Hwfp Hok Hterms Hl.
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (_ & _ & H0).
  pose proof (lub_upper _ _ Hl 0%nat) as H. cbv beta in H. rewrite H0, post_ens_Rsum, Rsum_nil in H. lra.
Qed.

(** ****************************************************************** **)
(** * Part 2 — Auxiliary rules for programs                             **)
(** ****************************************************************** **)

(** ** Conseq **)

Lemma conseq_prog_par : forall {dim} (Σ : interp dim) P Γ' Γ Δ Δ',
    wf_interp Σ -> well_formed P -> nonneg_assertion Σ Δ' ->
    Γ' ⊨[Σ] Γ -> Σ ⊨ₚ {{ Γ }} P {{ Δ }} -> Δ ⊨[Σ] Δ' ->
    Σ ⊨ₚ {{ Γ' }} P {{ Δ' }}.
Proof.
  intros dim Σ P Γ' Γ Δ Δ' Hwf Hwfp Hnn Hpre H Hpost s ρ Hok Hφ' Hdef' terms Hterms l' v Hl' Hv.
  simpl in Hterms.
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (Hens & _ & _).
  assert (Hle : forall n, post_ens Σ Δ (terms n) <= post_ens Σ Δ' (terms n)).
  { intro n. apply post_ens_entails; [exact Hpost | exact Hnn | apply Hens]. }
  destruct (lub_exists (fun n => post_ens Σ Δ (terms n))) as [l Hl].
  { exists l'. intro n. apply Rle_trans with (post_ens Σ Δ' (terms n)); [apply Hle | apply (lub_upper _ _ Hl')]. }
  pose proof (lub_mono _ _ _ _ Hle Hl Hl') as Hll'.
  pose proof (H s ρ Hok (proj1 Hpre s Hφ') (proj1 (proj1 (proj2 Hpre) s Hφ') Hdef') terms Hterms l v Hl Hv) as HV.
  pose proof (expectation_entails_defined Σ Γ' Γ s ρ Hpre Hφ' Hdef' Hok). lra.
Qed.

Lemma conseq_prog_tot : forall {dim} (Σ : interp dim) P Γ' Γ Δ Δ',
    wf_interp Σ -> well_formed P -> nonneg_assertion Σ Δ' ->
    Γ' ⊨[Σ] Γ -> Σ ⊨ₜ {{ Γ }} P {{ Δ }} -> Δ ⊨[Σ] Δ' ->
    Σ ⊨ₜ {{ Γ' }} P {{ Δ' }}.
Proof.
  intros dim Σ P Γ' Γ Δ Δ' Hwf Hwfp Hnn Hpre H Hpost s ρ Hok Hφ' Hdef' terms Hterms l' Hl'.
  simpl in Hterms.
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (Hens & _ & _).
  assert (Hle : forall n, post_ens Σ Δ (terms n) <= post_ens Σ Δ' (terms n)).
  { intro n. apply post_ens_entails; [exact Hpost | exact Hnn | apply Hens]. }
  destruct (lub_exists (fun n => post_ens Σ Δ (terms n))) as [l Hl].
  { exists l'. intro n. apply Rle_trans with (post_ens Σ Δ' (terms n)); [apply Hle | apply (lub_upper _ _ Hl')]. }
  pose proof (lub_mono _ _ _ _ Hle Hl Hl') as Hll'.
  pose proof (H s ρ Hok (proj1 Hpre s Hφ') (proj1 (proj1 (proj2 Hpre) s Hφ') Hdef') terms Hterms l Hl) as HV.
  pose proof (expectation_entails_defined Σ Γ' Γ s ρ Hpre Hφ' Hdef' Hok). lra.
Qed.

(** ** Assert-Eq **)

Lemma asserteq_prog_par : forall {dim} (Σ : interp dim) P Γ Γ' Δ Δ',
    wf_interp Σ -> well_formed P -> nonneg_assertion Σ Δ ->
    Σ ⊨ₚ {{ Γ }} P {{ Δ }} -> Γ ≡V[Σ] Γ' -> Δ ≡V[Σ] Δ' ->
    Σ ⊨ₚ {{ Γ' }} P {{ Δ' }}.
Proof.
  intros dim Σ P Γ Γ' Δ Δ' Hwf Hwfp Hnn H HΓ HΔ s ρ Hok Hφ' Hdef' terms Hterms l' v Hl' Hv.
  simpl in Hterms.
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (Hens & _ & _).
  rewrite <- (HΓ s ρ Hok).
  assert (Hl : post_limit Σ Δ terms l').
  { apply (lub_ext (fun n => post_ens Σ Δ' (terms n))); [| exact Hl'].
    intro n. symmetry. apply post_ens_equiv; [exact HΔ | apply Hens]. }
  destruct (expectation_cases Σ Γ s ρ) as [[Hh Hd] | H0].
  - apply (H s ρ Hok Hh Hd terms Hterms l' v Hl Hv).
  - rewrite H0.
    pose proof (post_limit_nonneg Σ P s ρ Δ terms l' Hwf Hwfp Hok Hterms Hl).
    pose proof (nt_nonneg Σ P s ρ terms v Hwf Hwfp Hok Hterms Hv). lra.
Qed.

Lemma asserteq_prog_tot : forall {dim} (Σ : interp dim) P Γ Γ' Δ Δ',
    wf_interp Σ -> well_formed P -> nonneg_assertion Σ Δ ->
    Σ ⊨ₜ {{ Γ }} P {{ Δ }} -> Γ ≡V[Σ] Γ' -> Δ ≡V[Σ] Δ' ->
    Σ ⊨ₜ {{ Γ' }} P {{ Δ' }}.
Proof.
  intros dim Σ P Γ Γ' Δ Δ' Hwf Hwfp Hnn H HΓ HΔ s ρ Hok Hφ' Hdef' terms Hterms l' Hl'.
  simpl in Hterms.
  destruct (prog_terms_ok Σ P s ρ terms Hwf Hwfp Hok Hterms) as (Hens & _ & _).
  rewrite <- (HΓ s ρ Hok).
  assert (Hl : post_limit Σ Δ terms l').
  { apply (lub_ext (fun n => post_ens Σ Δ' (terms n))); [| exact Hl'].
    intro n. symmetry. apply post_ens_equiv; [exact HΔ | apply Hens]. }
  destruct (expectation_cases Σ Γ s ρ) as [[Hh Hd] | H0].
  - apply (H s ρ Hok Hh Hd terms Hterms l' Hl).
  - rewrite H0. apply (post_limit_nonneg Σ P s ρ Δ terms l' Hwf Hwfp Hok Hterms Hl).
Qed.

(** ** Aux-Subst: transporting a computation along σ ↦ σ[y ↦ v] **)

Definition upd_occ {dim} (y : var) (v : val) (o : occurrence dim) : occurrence dim :=
  (fst o, upd_st y v (snd o)).

Lemma store_update_shadow : forall (s : store) y v w, (s ⟪ y ↦ v ⟫) ⟪ y ↦ w ⟫ = s ⟪ y ↦ w ⟫.
Proof.
  intros. apply functional_extensionality. intro z. unfold store_update.
  destruct (Nat.eqb y z); reflexivity.
Qed.

Lemma store_update_same : forall (s : store) y, s ⟪ y ↦ s y ⟫ = s.
Proof.
  intros. apply functional_extensionality. intro z. unfold store_update.
  destruct (Nat.eqb y z) eqn:E; [apply Nat.eqb_eq in E; subst; reflexivity | reflexivity].
Qed.

Lemma filter_map_comm : forall {A B} (p : B -> bool) (f : A -> B) (l : list A),
    filter p (map f l) = map f (filter (fun x => p (f x)) l).
Proof.
  intros A B p f l; induction l as [| a l IH]; simpl; [reflexivity |].
  destruct (p (f a)); simpl; rewrite IH; reflexivity.
Qed.

Lemma local_step_upd : forall {dim} (Σ : interp dim) L E G y v,
    ~ In y (lblock_cv L) ->
    Σ ⊳ ‹ L, E › →ₗ G ->
    Σ ⊳ ‹ L, map (upd_st y v) E › →ₗ map (fun c => (fst c, map (upd_st y v) (snd c))) G.
Proof.
  intros dim Σ L E G y v Hy H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E]; simpl.
  - apply Semantics.Skip.
  - assert (Heq : map (upd_st y v) (map (fun '(s, ρ) => (s ⟪ x ↦ eval Σ s e ⟫, ρ)) E)
                  = map (fun '(s, ρ) => (s ⟪ x ↦ eval Σ s e ⟫, ρ)) (map (upd_st y v) E)).
    { rewrite !map_map. apply map_ext. intros [s ρ]. unfold upd_st. simpl.
      rewrite <- (eval_agree Σ s (s ⟪ y ↦ v ⟫) e)
        by (apply update_agree; intro Hc; apply Hy; apply lblock_cv_read; exact Hc).
      rewrite store_update_comm; [reflexivity |].
      intro; subst. apply Hy. apply lblock_cv_change. left. reflexivity. }
    rewrite Heq. apply Semantics.Assign.
  - assert (Heq : map (upd_st y v) (map (fun '(s, ρ) => (s, apply_init (reg_pos Σ s q) ρ)) E)
                  = map (fun '(s, ρ) => (s, apply_init (reg_pos Σ s q) ρ)) (map (upd_st y v) E)).
    { rewrite !map_map. apply map_ext. intros [s ρ]. unfold upd_st. simpl.
      rewrite <- (reg_pos_agree Σ s (s ⟪ y ↦ v ⟫) q)
        by (apply update_agree; intro Hc; apply Hy; apply lblock_cv_read; exact Hc).
      reflexivity. }
    rewrite Heq. apply Semantics.Init.
  - assert (Heq : map (upd_st y v) (map (fun '(s, ρ) => (s, apply_unitary (gate_op Σ s U ts qs) ρ)) E)
                  = map (fun '(s, ρ) => (s, apply_unitary (gate_op Σ s U ts qs) ρ)) (map (upd_st y v) E)).
    { rewrite !map_map. apply map_ext. intros [s ρ]. unfold upd_st. simpl.
      rewrite <- (gate_op_agree Σ s (s ⟪ y ↦ v ⟫) U ts qs)
        by (apply update_agree; intro Hc; apply Hy; apply lblock_cv_read; exact Hc).
      reflexivity. }
    rewrite Heq. apply Semantics.Unitary.
  - assert (Heq : map (upd_st y v)
                    (flat_map (fun '(s, ρ) =>
                       map (fun m => (s ⟪ x ↦ outcome_val m ⟫, apply_meas (meas_of Σ s M qs) m ρ))
                           (m_outcomes (meas_of Σ s M qs))) E)
                  = flat_map (fun '(s, ρ) =>
                       map (fun m => (s ⟪ x ↦ outcome_val m ⟫, apply_meas (meas_of Σ s M qs) m ρ))
                           (m_outcomes (meas_of Σ s M qs))) (map (upd_st y v) E)).
    { rewrite map_flat_map, flat_map_map. apply flat_map_ext_in. intros [s ρ] _. unfold upd_st. simpl.
      rewrite <- (meas_of_agree Σ s (s ⟪ y ↦ v ⟫) M qs)
        by (apply update_agree; intro Hc; apply Hy; apply lblock_cv_read; exact Hc).
      rewrite map_map. apply map_ext. intro m. simpl.
      rewrite store_update_comm; [reflexivity |].
      intro; subst. apply Hy. apply lblock_cv_change. left. reflexivity. }
    rewrite Heq. apply Semantics.Meas.
  - assert (Heq : map (fun c => (fst c, map (upd_st y v) (snd c))) (map (fun c => (residual_seq (fst c) S, snd c)) G)
                  = map (fun c => (residual_seq (fst c) S, snd c)) (map (fun c => (fst c, map (upd_st y v) (snd c))) G)).
    { rewrite !map_map. apply map_ext. intros [R E']. reflexivity. }
    rewrite Heq. apply Semantics.Seq. apply IH. intro Hc. apply Hy. apply lblock_cv_seq_l. exact Hc.
  - unfold ensemble_filter. cbn [map fst snd].
    assert (Hb : forall st : cqstate dim, evalb Σ (fst (upd_st y v st)) b = evalb Σ (fst st) b).
    { intros [s ρ]. unfold upd_st. simpl. symmetry. apply evalb_agree. apply update_agree.
      intro Hc. apply Hy. apply lblock_cv_read. simpl. apply in_or_app. auto. }
    assert (H1 : map (upd_st y v) (filter (fun st : store * qstate dim => evalb Σ (fst st) b) E)
                 = filter (fun st : store * qstate dim => evalb Σ (fst st) b) (map (upd_st y v) E)).
    { rewrite filter_map_comm. f_equal. apply filter_ext. intro st. symmetry. apply Hb. }
    assert (H0 : map (upd_st y v) (filter (fun st : store * qstate dim => negb (evalb Σ (fst st) b)) E)
                 = filter (fun st : store * qstate dim => negb (evalb Σ (fst st) b)) (map (upd_st y v) E)).
    { rewrite filter_map_comm. f_equal. apply filter_ext. intro st. rewrite Hb. reflexivity. }
    rewrite H1, H0. apply Semantics.Cond.
Qed.

Lemma ungroup_set_upd : forall {dim} D i K (Gl : local_config dim) y v,
    map (upd_occ y v) (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) Gl))
    = ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c))
                   (map (fun c => (fst c, map (upd_st y v) (snd c))) Gl)).
Proof.
  intros. unfold ungroup. rewrite map_flat_map, !flat_map_map. apply flat_map_ext_in. intros c _.
  simpl. unfold upd_occ. rewrite !map_map. reflexivity.
Qed.

(** y ∉ cv(P) means y is outside every footprint the invariant tracks. **)
Lemma program_cv_in : forall P x,
    In x (program_cv P) <-> In x (program_change P) \/ In x (program_read P).
Proof.
  intros P x. unfold program_cv, program_change, program_read.
  rewrite !in_flat_map. split.
  - intros (S & HS & Hx). unfold gproc_cv in Hx. apply in_app_or in Hx as [Hx | Hx]; [left | right]; exists S; auto.
  - intros [(S & HS & Hx) | (S & HS & Hx)]; exists S; split; try assumption;
      unfold gproc_cv; apply in_or_app; auto.
Qed.

Lemma program_cv_proc : forall P i Si x, nth_error P i = Some Si -> In x (gproc_cv Si) -> In x (program_cv P).
Proof.
  intros P i Si x Hi Hx. unfold program_cv. apply in_flat_map. exists Si. split; [| exact Hx].
  apply (nth_error_In P i Hi).
Qed.

Lemma comp_step_upd : forall {dim} (Σ : interp dim) P D s (ρ : qstate dim) H y v,
    occ_inv Σ P (D, (s, ρ)) -> ~ In y (program_cv P) ->
    Σ ⊳ ‹ D, (s, ρ) › ⇝ H -> Σ ⊳ ‹ D, (s ⟪ y ↦ v ⟫, ρ) › ⇝ map (upd_occ y v) H.
Proof.
  intros dim Σ P D s ρ H y v (Hlen & Hproc & _) Hy Hstep. simpl in Hproc.
  inversion Hstep as [D0 i L K st0 Gl HD Hl
                     | D0 i j Ki Kj a b bra brb x e s0 ρ0 Hij HDi HDj Ha Hb Heff Hsa Hsb
                     | D0 i Ki s0 ρ0 HDi Hfalse]; subst.
  - (* Interleave *)
    destruct (Hproc i _ HD) as (Si & HSi & _ & (S1 & S2 & _)). simpl in S1, S2.
    assert (HyL : ~ In y (lblock_cv L)).
    { intro Hc. apply Hy. apply (program_cv_proc P i Si y HSi). unfold lblock_cv in Hc.
      apply in_app_or in Hc as [Hc | Hc]; [apply gproc_cv_change; apply S1 | apply gproc_cv_read; apply S2]; exact Hc. }
    pose proof (local_step_upd Σ L [(s, ρ)] Gl y v HyL Hl) as Hl'. simpl in Hl'.
    rewrite ungroup_set_upd.
    apply (Semantics.Interleave Σ D i L K (s ⟪ y ↦ v ⟫, ρ) _ HD Hl').
  - (* Communicate *)
    destruct (Hproc i _ HDi) as (Si & HSi & HKi & _).
    destruct (Hproc j _ HDj) as (Sj & HSj & HKj & _). simpl in HKi, HKj. subst Ki Kj.
    pose proof (nth_error_In _ _ Ha) as Hbra. pose proof (nth_error_In _ _ Hb) as Hbrb.
    destruct (eff_vars _ _ _ _ Heff) as [Hx He].
    assert (Hyx : y <> x).
    { intro; subst. apply Hy. destruct Hx as [Hx | Hx].
      - apply (program_cv_proc P i Si x HSi). apply gproc_cv_change. apply (gproc_change_act Si bra Hbra x Hx).
      - apply (program_cv_proc P j Sj x HSj). apply gproc_cv_change. apply (gproc_change_act Sj brb Hbrb x Hx). }
    assert (Hye : ~ In y (expr_vars e)).
    { intro Hc. apply He in Hc. apply in_app_or in Hc as [Hc | Hc]; apply Hy.
      - apply (program_cv_proc P i Si y HSi). apply gproc_cv_read. apply (gproc_read_act Si bra Hbra y Hc).
      - apply (program_cv_proc P j Sj y HSj). apply gproc_cv_read. apply (gproc_read_act Sj brb Hbrb y Hc). }
    assert (Hga : ~ In y (bexpr_vars (br_cond bra))).
    { intro Hc. apply Hy. apply (program_cv_proc P i Si y HSi). apply gproc_cv_read. apply (gproc_read_guard Si bra Hbra y Hc). }
    assert (Hgb : ~ In y (bexpr_vars (br_cond brb))).
    { intro Hc. apply Hy. apply (program_cv_proc P j Sj y HSj). apply gproc_cv_read. apply (gproc_read_guard Sj brb Hbrb y Hc). }
    simpl. unfold upd_occ, upd_st. simpl.
    replace ((s ⟪ x ↦ eval Σ s e ⟫) ⟪ y ↦ v ⟫) with ((s ⟪ y ↦ v ⟫) ⟪ x ↦ eval Σ (s ⟪ y ↦ v ⟫) e ⟫).
    2:{ rewrite <- (eval_agree Σ s (s ⟪ y ↦ v ⟫) e) by (apply update_agree; exact Hye).
        apply store_update_comm. intro; subst; apply Hyx; reflexivity. }
    apply (Semantics.Communicate Σ D i j _ _ a b bra brb x e (s ⟪ y ↦ v ⟫) ρ Hij HDi HDj Ha Hb Heff).
    + unfold sat in *. rewrite <- (evalb_agree Σ s (s ⟪ y ↦ v ⟫)) by (apply update_agree; exact Hga). exact Hsa.
    + unfold sat in *. rewrite <- (evalb_agree Σ s (s ⟪ y ↦ v ⟫)) by (apply update_agree; exact Hgb). exact Hsb.
  - (* Loop-Exit *)
    destruct (Hproc i _ HDi) as (Si & HSi & HKi & _). simpl in HKi. subst Ki.
    simpl. unfold upd_occ, upd_st. simpl.
    apply (Semantics.Loop_Exit Σ D i (p_loop Si) (s ⟪ y ↦ v ⟫) ρ HDi).
    rewrite Forall_forall in *. intros br Hbr. rewrite <- (Hfalse br Hbr). symmetry. apply evalb_agree.
    apply update_agree. intro Hc. apply Hy. apply (program_cv_proc P i Si y HSi). apply gproc_cv_read.
    apply (gproc_read_guard Si br Hbr y Hc).
Qed.

Lemma occ_inv_upd : forall {dim} (Σ : interp dim) P D s (ρ : qstate dim) y v,
    occ_inv Σ P (D, (s, ρ)) -> ~ In y (program_cv P) -> occ_inv Σ P (D, (s ⟪ y ↦ v ⟫, ρ)).
Proof.
  intros dim Σ P D s ρ y v (Hlen & Hproc & Hok) Hy. split; [exact Hlen | split; [| exact Hok]].
  intros i T HT. destruct (Hproc i T HT) as (Si & HSi & HTi). exists Si. split; [exact HSi |].
  destruct T as [| R K]; [| exact HTi]. simpl in *.
  rewrite Forall_forall in *. intros br Hbr. rewrite <- (HTi br Hbr). symmetry. apply evalb_agree.
  apply update_agree. intro Hc. apply Hy. apply (program_cv_proc P i Si y HSi). apply gproc_cv_read.
  apply (gproc_read_guard Si br Hbr y Hc).
Qed.

Lemma enabled_upd : forall {dim} (Σ : interp dim) P D s (ρ : qstate dim) y v,
    occ_inv Σ P (D, (s, ρ)) -> ~ In y (program_cv P) ->
    (enabled Σ (D, (s, ρ)) <-> enabled Σ (D, (s ⟪ y ↦ v ⟫, ρ))).
Proof.
  intros dim Σ P D s ρ y v Hinv Hy. unfold enabled, enabled_of, occ_step. simpl. split.
  - intros [H Hstep]. exists (map (upd_occ y v) H). apply (comp_step_upd Σ P D s ρ H y v Hinv Hy Hstep).
  - intros [H Hstep]. exists (map (upd_occ y (s y)) H).
    pose proof (comp_step_upd Σ P D (s ⟪ y ↦ v ⟫) ρ H y (s y) (occ_inv_upd Σ P D s ρ y v Hinv Hy) Hy Hstep) as H'.
    rewrite store_update_shadow, store_update_same in H'. exact H'.
Qed.

Lemma round_upd : forall {dim} (Σ : interp dim) P G G' y v,
    cfg_inv Σ P G -> ~ In y (program_cv P) ->
    Σ ⊳ G ⟹ G' -> Σ ⊳ map (upd_occ y v) G ⟹ map (upd_occ y v) G'.
Proof.
  intros dim Σ P G G' y v Hinv Hy (Hs & HF & ->).
  exists (map (map (upd_occ y v)) Hs). split.
  - clear -HF Hinv Hy. induction HF as [| o H G Hs Hadv HF IH]; simpl; [constructor |].
    inversion Hinv as [| ? ? Ho HG]; subst. constructor; [| apply IH; exact HG].
    destruct o as [D [s ρ]]. inversion Hadv as [? ? Hstep | ? Hne]; subst.
    + apply adv_step. apply (comp_step_upd Σ P D s ρ H y v Ho Hy Hstep).
    + apply adv_stay. intro Hen. apply Hne. apply (enabled_upd Σ P D s ρ y v Ho Hy). exact Hen.
  - rewrite concat_map. reflexivity.
Qed.

Lemma computation_upd : forall {dim} (Σ : interp dim) P s (ρ : qstate dim) π y v,
    wf_interp Σ -> well_formed P -> qstate_ok ρ -> ~ In y (program_cv P) ->
    computation Σ P (s, ρ) π ->
    computation Σ P (s ⟪ y ↦ v ⟫, ρ) (fun n => map (upd_occ y v) (π n)).
Proof.
  intros dim Σ P s ρ π y v Hwf Hwfp Hok Hy Hc.
  pose proof (computation_inv Σ P s ρ π Hwf Hwfp Hok Hc) as Hinv.
  destruct Hc as (H0 & Hstep). split.
  - rewrite H0. reflexivity.
  - intro n. apply (round_upd Σ P (π n) (π (S n)) y v (Hinv n) Hy (Hstep n)).
Qed.

Lemma term_part_upd : forall {dim} (G : config dim) y v,
    term_part (map (upd_occ y v) G) = map (upd_st y v) (term_part G).
Proof.
  intros dim G y v. unfold term_part. rewrite filter_map_comm, !map_map. reflexivity.
Qed.

Lemma post_ens_upd : forall {dim} (Σ : interp dim) Δ y (v : val) E,
    post_ens Σ Δ (map (upd_st y v) E) = post_ens Σ (assertion_subst Δ y (e_val v)) E.
Proof.
  intros. rewrite !post_ens_Rsum, Rsum_map. apply Rsum_ext_in. intros [s ρ] _. unfold upd_st. simpl.
  rewrite expectation_subst. reflexivity.
Qed.

Lemma re_trace_upd : forall {dim} y v (E : ensemble dim), re_trace (map (upd_st y v) E) = re_trace E.
Proof.
  intros. change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  rewrite Rsum_map. apply Rsum_ext_in. intros [s ρ] _. reflexivity.
Qed.

Lemma auxsubst_prog_par : forall {dim} (Σ : interp dim) P Γ Δ y (v : val),
    wf_interp Σ -> well_formed P -> ~ In y (program_read P ++ program_change P) ->
    Σ ⊨ₚ {{ Γ }} P {{ Δ }} ->
    Σ ⊨ₚ {{ assertion_subst Γ y (e_val v) }} P {{ assertion_subst Δ y (e_val v) }}.
Proof.
  intros dim Σ P Γ Δ y v Hwf Hwfp Hy H s ρ Hok Hφ Hdef terms (π & Hc & Hterms) l w Hl Hw.
  assert (Hy' : ~ In y (program_cv P)).
  { intro Hc'. apply program_cv_in in Hc' as [Hc' | Hc']; apply Hy; apply in_or_app; auto. }
  rewrite expectation_subst. change (eval Σ s (e_val v)) with v.
  apply holds_subst in Hφ. apply defined_in_subst in Hdef. change (eval Σ s (e_val v)) with v in Hφ, Hdef.
  apply (H (s ⟪ y ↦ v ⟫) ρ Hok Hφ Hdef (fun n => map (upd_st y v) (terms n))).
  - exists (fun n => map (upd_occ y v) (π n)). split.
    + apply computation_upd; assumption.
    + intro n. rewrite Hterms. symmetry. apply term_part_upd.
  - apply (lub_ext (fun n => post_ens Σ (assertion_subst Δ y (e_val v)) (terms n))); [| exact Hl].
    intro n. symmetry. apply post_ens_upd.
  - destruct Hw as (t & Ht & ->). exists t. split; [| reflexivity].
    apply (lub_ext (fun n => re_trace (terms n))); [| exact Ht]. intro n. symmetry. apply re_trace_upd.
Qed.

Lemma auxsubst_prog_tot : forall {dim} (Σ : interp dim) P Γ Δ y (v : val),
    wf_interp Σ -> well_formed P -> ~ In y (program_read P ++ program_change P) ->
    Σ ⊨ₜ {{ Γ }} P {{ Δ }} ->
    Σ ⊨ₜ {{ assertion_subst Γ y (e_val v) }} P {{ assertion_subst Δ y (e_val v) }}.
Proof.
  intros dim Σ P Γ Δ y v Hwf Hwfp Hy H s ρ Hok Hφ Hdef terms (π & Hc & Hterms) l Hl.
  assert (Hy' : ~ In y (program_cv P)).
  { intro Hc'. apply program_cv_in in Hc' as [Hc' | Hc']; apply Hy; apply in_or_app; auto. }
  rewrite expectation_subst. change (eval Σ s (e_val v)) with v.
  apply holds_subst in Hφ. apply defined_in_subst in Hdef. change (eval Σ s (e_val v)) with v in Hφ, Hdef.
  apply (H (s ⟪ y ↦ v ⟫) ρ Hok Hφ Hdef (fun n => map (upd_st y v) (terms n))).
  - exists (fun n => map (upd_occ y v) (π n)). split.
    + apply computation_upd; assumption.
    + intro n. rewrite Hterms. symmetry. apply term_part_upd.
  - apply (lub_ext (fun n => post_ens Σ (assertion_subst Δ y (e_val v)) (terms n))); [| exact Hl].
    intro n. symmetry. apply post_ens_upd.
Qed.
