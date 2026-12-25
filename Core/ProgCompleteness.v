(** * ProgCompleteness — the program half of Theorem 5.4 (Appendix A.7).

    "Two facts about computations are used.  First, the reachable main-loop
    states are closed under L_init and under every B_d.  […]  Second,
    computations compose."  This module supplies both for the mechanized
    semantics, and from them the three facts the proof of Theorem 5.4
    needs of an invariant (θ, C) that satisfies condition (ii):

      [init_valid_den]   ⊨ {Γ} L_init {(θ, C)}, read denotationally,
      [comm_valid_den]   ⊨ {(θ ∧ g_d, C)} B_d {(θ, C)} for every matching pair,
      [term_value]       V_(θ,C)(τ, η) = V_Δ(τ, η) when τ ⊨ θ ∧ TERM.

    Part 1 is plumbing on configurations: rounds compose over multiset
    union, terminated parts only grow, and lineages are reachable by ⇝*.
    Part 2 gives every occurrence a computation, by a scheduler that fires
    the first enabled action.  Part 3 builds the computations the paper
    composes: a policy drives every lineage through a finite prefix (the
    local steps of L_init, or a rendezvous and its two bodies), after which
    each leaf follows a computation of its own; the terminated parts of the
    whole are those of the leaves, shifted by the leaves' depths.  Part 4
    takes the limits of such sums.  Part 5 instantiates the policies and
    proves the three facts. **)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Reals.Reals
                           Lra Lia Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts
                                Configurations Distributed WlpFacts.
Import ListNotations.

Local Open Scope R_scope.

(** ****************************************************************** **)
(** * Part 1 — Rounds, terminated parts, and reachability               **)
(** ****************************************************************** **)

Lemma round_concat : forall {O : Type} (step : O -> list O -> Prop) (Gs Gs' : list (list O)),
    Forall2 (round_of step) Gs Gs' -> round_of step (concat Gs) (concat Gs').
Proof.
  intros O step Gs Gs' H; induction H as [| G G' Gs Gs' HG HGs IH].
  - exists []. split; [constructor | reflexivity].
  - destruct HG as (Hs & HF & ->). destruct IH as (Hs' & HF' & Heq).
    exists (Hs ++ Hs'). split.
    + simpl. apply Forall2_app; assumption.
    + simpl. rewrite concat_app, Heq. reflexivity.
Qed.

Lemma term_part_app : forall {dim} (G1 G2 : config dim),
    term_part (G1 ++ G2) = term_part G1 ++ term_part G2.
Proof. intros. unfold term_part. rewrite filter_app, map_app. reflexivity. Qed.

Lemma term_part_concat : forall {dim} (Gs : list (config dim)),
    term_part (concat Gs) = concat (map term_part Gs).
Proof.
  intros dim Gs; induction Gs as [| G Gs IH]; simpl; [reflexivity |].
  rewrite term_part_app, IH. reflexivity.
Qed.

Lemma term_part_single : forall {dim} (o : occurrence dim),
    term_part [o] = if dres_terminated_b (fst o) then [snd o] else [].
Proof. intros dim o. unfold term_part. simpl. destruct (dres_terminated_b (fst o)); reflexivity. Qed.

Lemma post_ens_concat : forall {dim} (Σ : interp dim) Δ (Es : list (ensemble dim)),
    post_ens Σ Δ (concat Es) = Rsum (post_ens Σ Δ) Es.
Proof. intros. rewrite post_ens_Rsum, Rsum_concat. reflexivity. Qed.

Lemma re_trace_concat : forall {dim} (Es : list (ensemble dim)),
    re_trace (concat Es) = Rsum re_trace Es.
Proof.
  intros dim Es. change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  rewrite Rsum_concat. reflexivity.
Qed.

Lemma re_trace_app : forall {dim} (E1 E2 : ensemble dim), re_trace (E1 ++ E2) = re_trace E1 + re_trace E2.
Proof.
  intros dim E1 E2. change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  apply Rsum_app.
Qed.

(** A terminated occurrence takes no step. **)
Lemma terminated_not_enabled : forall {dim} (Σ : interp dim) (o : occurrence dim),
    dres_terminated_b (fst o) = true -> ~ enabled Σ o.
Proof.
  intros dim Σ [D st] Ht [H Hs]. simpl in *. unfold dres_terminated_b in Ht.
  rewrite forallb_forall in Ht.
  inversion Hs as [D0 i L K st0 Gl HD Hl
                  | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                  | D0 i Ki s ρ HDi Hfalse]; subst.
  - specialize (Ht _ (nth_error_In _ _ HD)). discriminate.
  - specialize (Ht _ (nth_error_In _ _ HDi)). discriminate.
  - specialize (Ht _ (nth_error_In _ _ HDi)). discriminate.
Qed.

(** Along a round the terminated part only grows. **)
Lemma round_term_mono : forall {dim} (Σ : interp dim) G G',
    Σ ⊳ G ⟹ G' -> exists rest, Permutation (term_part G') (term_part G ++ rest).
Proof.
  intros dim Σ G G' (Hs & HF & ->).
  induction HF as [| o H G Hs' Hadv HF IH].
  - exists []. simpl. apply Permutation_refl.
  - destruct IH as [rest IH]. simpl. rewrite term_part_app.
    replace (term_part (o :: G)) with (term_part [o] ++ term_part G)
      by (rewrite <- term_part_app; reflexivity).
    destruct Hadv as [o H Hstep | o Hne].
    + destruct (dres_terminated_b (fst o)) eqn:Ht.
      * exfalso. apply (terminated_not_enabled Σ o Ht). exists H. exact Hstep.
      * exists (term_part H ++ rest). rewrite term_part_single, Ht. simpl.
        eapply Permutation_trans; [apply Permutation_app_head; exact IH |].
        apply Permutation_app_swap_app.
    + exists rest. rewrite <- app_assoc. apply Permutation_app_head. exact IH.
Qed.

Lemma computation_of_term_mono : forall {dim} (Σ : interp dim) G0 π,
    computation_of (occ_step Σ) G0 π ->
    forall n, exists rest, Permutation (term_part (π (S n))) (term_part (π n) ++ rest).
Proof. intros dim Σ G0 π (_ & Hr) n. apply (round_term_mono Σ). apply Hr. Qed.

(** Invariant and trace along a computation from any occurrence. **)
Lemma comp_of_inv : forall {dim} (Σ : interp dim) P (o : occurrence dim) π,
    wf_interp Σ -> well_formed P -> occ_inv Σ P o ->
    computation_of (occ_step Σ) [o] π ->
    forall n, cfg_inv Σ P (π n) /\ cfg_trace (π n) = fst (trace (snd (snd o))).
Proof.
  intros dim Σ P o π Hwf Hwfp Hinv (H0 & Hr) n. induction n as [| n [IH1 IH2]].
  - rewrite H0. split; [constructor; [exact Hinv | constructor] |].
    unfold cfg_trace, re_trace. simpl. lra.
  - split.
    + apply (round_inv Σ P (π n) (π (S n)) Hwf Hwfp IH1 (Hr n)).
    + rewrite <- IH2. apply (round_trace Σ (π n) (π (S n)) Hwf (cfg_inv_ok Σ P _ IH1) (Hr n)).
Qed.

(** The sequences Post_Δ(term(G_n)) and tr(term(G_n)) are nondecreasing
    and bounded along a computation from an occurrence. **)
Definition nondecr (u : nat -> R) : Prop := forall n, u n <= u (S n).

Lemma comp_of_post_nondecr : forall {dim} (Σ : interp dim) P Δ (o : occurrence dim) π,
    wf_interp Σ -> well_formed P -> occ_inv Σ P o -> nonneg_assertion Σ Δ ->
    computation_of (occ_step Σ) [o] π ->
    nondecr (fun n => post_ens Σ Δ (term_part (π n))).
Proof.
  intros dim Σ P Δ o π Hwf Hwfp Hinv Hnn Hc n.
  destruct (computation_of_term_mono Σ _ _ Hc n) as [rest Hp].
  rewrite !post_ens_Rsum. apply (Rsum_sub_le _ _ rest _ Hp).
  intros [s ρ] Hin. apply Hnn.
  pose proof (term_part_ok _ (cfg_inv_ok Σ P _ (proj1 (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc (S n))))) as Hok.
  unfold ens_ok in Hok. rewrite Forall_forall in Hok. apply (Hok (s, ρ) Hin).
Qed.

Lemma comp_of_trace_nondecr : forall {dim} (Σ : interp dim) P (o : occurrence dim) π,
    wf_interp Σ -> well_formed P -> occ_inv Σ P o ->
    computation_of (occ_step Σ) [o] π ->
    nondecr (fun n => re_trace (term_part (π n))).
Proof.
  intros dim Σ P o π Hwf Hwfp Hinv Hc n.
  destruct (computation_of_term_mono Σ _ _ Hc n) as [rest Hp].
  change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  apply (Rsum_sub_le _ _ rest _ Hp).
  intros [s ρ] Hin. apply trace_nonneg_ok.
  pose proof (term_part_ok _ (cfg_inv_ok Σ P _ (proj1 (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc (S n))))) as Hok.
  unfold ens_ok in Hok. rewrite Forall_forall in Hok. apply (Hok (s, ρ) Hin).
Qed.

Lemma comp_of_post_bound : forall {dim} (Σ : interp dim) P Δ (o : occurrence dim) π,
    wf_interp Σ -> well_formed P -> occ_inv Σ P o -> wf_assertion Σ Δ ->
    computation_of (occ_step Σ) [o] π ->
    forall n, post_ens Σ Δ (term_part (π n)) <= fst (trace (snd (snd o))).
Proof.
  intros dim Σ P Δ o π Hwf Hwfp Hinv HΔ Hc n.
  destruct (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc n) as [Hi Ht].
  eapply Rle_trans; [apply post_ens_le_trace; [exact HΔ | apply term_part_ok; apply (cfg_inv_ok Σ P); exact Hi] |].
  rewrite <- Ht. apply term_part_trace_le. apply (cfg_inv_ok Σ P). exact Hi.
Qed.

Lemma comp_of_trace_bound : forall {dim} (Σ : interp dim) P (o : occurrence dim) π,
    wf_interp Σ -> well_formed P -> occ_inv Σ P o ->
    computation_of (occ_step Σ) [o] π ->
    forall n, re_trace (term_part (π n)) <= fst (trace (snd (snd o))).
Proof.
  intros dim Σ P o π Hwf Hwfp Hinv Hc n.
  destruct (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc n) as [Hi Ht].
  rewrite <- Ht. apply term_part_trace_le. apply (cfg_inv_ok Σ P). exact Hi.
Qed.

(** ** Reachability of lineages by ⇝* **)

Lemma mixed_step_frame : forall {dim} (Σ : interp dim) G1 G2 G0,
    Σ ⊳ G1 ⇝ G2 -> Σ ⊳ G1 ++ G0 ⇝ G2 ++ G0.
Proof.
  intros dim Σ G1 G2 G0 H. inversion H as [G o G1' H' Hperm Hstep]; subst.
  rewrite <- app_assoc. apply (Occurrence Σ (G1 ++ G0) o (G1' ++ G0) H'); [| exact Hstep].
  apply (Permutation_app_tail G0 Hperm).
Qed.

Lemma star_frame : forall {dim} (Σ : interp dim) G1 G2 G0,
    Σ ⊳ G1 ⇝* G2 -> Σ ⊳ G1 ++ G0 ⇝* G2 ++ G0.
Proof.
  intros dim Σ G1 G2 G0 H; induction H as [G | G1 G2 G3 Hs Hr IH].
  - apply star_refl.
  - eapply star_step; [apply mixed_step_frame; exact Hs | exact IH].
Qed.

Lemma star_perm_l : forall {dim} (Σ : interp dim) G1 G1' G2,
    Permutation G1 G1' -> Σ ⊳ G1' ⇝* G2 -> exists G2', Permutation G2 G2' /\ Σ ⊳ G1 ⇝* G2'.
Proof.
  intros dim Σ G1 G1' G2 Hp H. destruct H as [G | G1' Gm G2 Hs Hrest].
  - exists G1. split; [apply Permutation_sym; exact Hp | apply star_refl].
  - exists G2. split; [apply Permutation_refl |]. eapply star_step; [| exact Hrest].
    inversion Hs as [G o G0 H' Hperm Hstep]; subst. apply (Occurrence Σ G1 o G0 H'); [| exact Hstep].
    eapply Permutation_trans; [exact Hp | exact Hperm].
Qed.

(** x is reachable from G: some configuration reachable from G contains it. **)
Definition reach {dim} (Σ : interp dim) (G : config dim) (x : occurrence dim) : Prop :=
  exists G', Σ ⊳ G ⇝* G' /\ In x G'.

Lemma reach_refl : forall {dim} (Σ : interp dim) (o : occurrence dim), reach Σ [o] o.
Proof. intros. exists [o]. split; [apply star_refl | left; reflexivity]. Qed.

Lemma reach_in : forall {dim} (Σ : interp dim) (H : config dim) o x,
    In o H -> reach Σ [o] x -> reach Σ H x.
Proof.
  intros dim Σ H o x Ho (G' & Hstar & Hx).
  destruct (in_split _ _ Ho) as (H1 & H2 & ->).
  pose proof (star_frame Σ [o] G' (H1 ++ H2) Hstar) as Hf. simpl in Hf.
  destruct (star_perm_l Σ (H1 ++ o :: H2) (o :: H1 ++ H2) (G' ++ H1 ++ H2)) as (G2' & Hp & Hst);
    [apply Permutation_sym; apply Permutation_middle | exact Hf |].
  exists G2'. split; [exact Hst |]. eapply Permutation_in; [exact Hp |].
  apply in_or_app. left. exact Hx.
Qed.

Lemma reach_step : forall {dim} (Σ : interp dim) (o : occurrence dim) H x,
    Σ ⊳ ‹ fst o, snd o › ⇝ H -> reach Σ H x -> reach Σ [o] x.
Proof.
  intros dim Σ o H x Hs (G' & Hstar & Hx). exists G'. split; [| exact Hx].
  eapply star_step; [| exact Hstar].
  assert (Hst : Σ ⊳ [o] ⇝ H ⊎ []) by (apply (Occurrence Σ [o] o [] H); [apply Permutation_refl | exact Hs]).
  rewrite app_nil_r in Hst. exact Hst.
Qed.

Lemma reach_trans : forall {dim} (Σ : interp dim) G (o x : occurrence dim),
    reach Σ G o -> reach Σ [o] x -> reach Σ G x.
Proof.
  intros dim Σ G o x (G1 & H1 & Ho) Hx.
  destruct (reach_in Σ G1 o x Ho Hx) as (G2 & H2 & Hx').
  exists G2. split; [| exact Hx']. clear Ho Hx Hx'.
  induction H1 as [G | G G' G1 Hs Hr IH]; [exact H2 | eapply star_step; [exact Hs | apply IH; exact H2]].
Qed.

(** ** Classical projections
    "when quantum states are ignored": no rule of Figure 2 reads ρ to
    decide a residual or a classical state, so a lineage from (D, (σ, ρ))
    has a twin from (D, (σ, ρ')) with the same residuals and stores. **)
Definition cl {dim} (o : occurrence dim) : dresidual * store := (fst o, fst (snd o)).

Ltac pair_induction E E' HE IH :=
  revert E' HE; induction E as [| [s ρ] E IH]; intros [| [s' ρ'] E'] HE; simpl in HE;
  try discriminate; [reflexivity | injection HE as <- HE; simpl; rewrite (IH E' HE); reflexivity].

Lemma local_step_fun_cl : forall {dim} (Σ : interp dim) L (E E' : ensemble dim),
    map fst E = map fst E' ->
    map (fun c => (fst c, map fst (snd c))) (local_step_fun Σ L E)
    = map (fun c => (fst c, map fst (snd c))) (local_step_fun Σ L E').
Proof.
  intros dim Σ L; induction L as [| x e | q | U ts qs | x M qs | L1 IH1 L2 IH2 | b L1 IH1 L0 IH0];
    intros E E' HE; simpl.
  - rewrite HE. reflexivity.
  - do 2 f_equal. rewrite !map_map. pair_induction E E' HE IH.
  - do 2 f_equal. rewrite !map_map. pair_induction E E' HE IH.
  - do 2 f_equal. rewrite !map_map. pair_induction E E' HE IH.
  - do 2 f_equal. rewrite !map_flat_map.
    revert E' HE; induction E as [| [s ρ] E IH]; intros [| [s' ρ'] E'] HE; simpl in HE;
      try discriminate; [reflexivity |]. injection HE as <- HE. simpl. rewrite (IH E' HE).
    f_equal. rewrite !map_map. reflexivity.
  - pose proof (IH1 E E' HE) as H. rewrite !map_map in *. simpl.
    revert H. generalize (local_step_fun Σ L1 E) (local_step_fun Σ L1 E'). intros G G'.
    revert G'. induction G as [| [R F] G IH]; intros [| [R' F'] G'] H; simpl in H; try discriminate; [reflexivity |].
    injection H as H1 H2 H3. simpl. rewrite H1, H2, (IH G' H3). reflexivity.
  - unfold ensemble_filter. simpl.
    rewrite <- (filter_map_comm (fun s => evalb Σ s b) fst E),
            <- (filter_map_comm (fun s => evalb Σ s b) fst E'),
            <- (filter_map_comm (fun s => negb (evalb Σ s b)) fst E),
            <- (filter_map_comm (fun s => negb (evalb Σ s b)) fst E').
    rewrite HE. reflexivity.
Qed.

Lemma ungroup_cl : forall {dim} D i K (G G' : local_config dim),
    map (fun c => (fst c, map fst (snd c))) G = map (fun c => (fst c, map fst (snd c))) G' ->
    map cl (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) G))
    = map cl (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) G')).
Proof.
  intros dim D i K G; induction G as [| [R E] G IH]; intros [| [R' E'] G'] H; simpl in H;
    try discriminate; [reflexivity |].
  injection H as H1 H2 H3. unfold ungroup in *. simpl. rewrite !map_app.
  f_equal; [| apply (IH G' H3)].
  rewrite !map_map. unfold cl. simpl. rewrite H1. clear - H2.
  revert E' H2. induction E as [| [s ρ] E IHE]; intros [| [s' ρ'] E'] H2; simpl in H2;
    try discriminate; [reflexivity |].
  injection H2 as <- H5. simpl. rewrite (IHE E' H5). reflexivity.
Qed.

Lemma comp_step_cl : forall {dim} (Σ : interp dim) D s (ρ ρ' : qstate dim) H,
    Σ ⊳ ‹ D, (s, ρ) › ⇝ H -> exists H', Σ ⊳ ‹ D, (s, ρ') › ⇝ H' /\ map cl H' = map cl H.
Proof.
  intros dim Σ D s ρ ρ' H Hs.
  inversion Hs as [D0 i L K st0 Gl HD Hl
                  | D0 i j Ki Kj a b bra brb x e s0 ρ0 Hij HDi HDj Ha Hb Heff Hsa Hsb
                  | D0 i Ki s0 ρ0 HDi Hfalse]; subst.
  - rewrite (local_step_det Σ L [(s, ρ)] Gl _ Hl (local_step_fun_step Σ L [(s, ρ)])).
    eexists. split; [apply (Interleave Σ D i L K (s, ρ')); [exact HD | apply local_step_fun_step] |].
    apply ungroup_cl. apply local_step_fun_cl. reflexivity.
  - eexists. split; [apply (Communicate Σ D i j Ki Kj a b bra brb x e s ρ'); assumption | reflexivity].
  - eexists. split; [apply (Loop_Exit Σ D i Ki s ρ'); assumption | reflexivity].
Qed.

Lemma mixed_step_cl : forall {dim} (Σ : interp dim) G G' G0,
    Σ ⊳ G ⇝ G' -> Permutation (map cl G) (map cl G0) ->
    exists G0', Σ ⊳ G0 ⇝ G0' /\ Permutation (map cl G') (map cl G0').
Proof.
  intros dim Σ G G' G0 Hs Hp. inversion Hs as [G1 o G2 H Hperm Hstep]; subst.
  assert (Hin : In (cl o) (map cl G0)).
  { eapply Permutation_in; [exact Hp |]. apply in_map.
    eapply Permutation_in; [apply Permutation_sym; exact Hperm | left; reflexivity]. }
  apply in_map_iff in Hin as (o0 & Hcl & Ho0).
  destruct (in_split _ _ Ho0) as (A & B & ->).
  destruct o as [D [s ρ]]. destruct o0 as [D0 [s0 ρ0]]. unfold cl in Hcl. simpl in Hcl.
  injection Hcl as -> ->. simpl in Hstep.
  destruct (comp_step_cl Σ D s ρ ρ0 H Hstep) as (H0 & Hstep0 & Hcl0).
  exists (H0 ⊎ (A ++ B)). split.
  - apply (Occurrence Σ (A ++ (D, (s, ρ0)) :: B) (D, (s, ρ0)) (A ++ B) H0);
      [apply Permutation_sym; apply Permutation_middle | exact Hstep0].
  - rewrite !map_app, Hcl0. apply Permutation_app_head.
    apply (Permutation_cons_inv (a := cl (D, (s, ρ)))).
    eapply Permutation_trans.
    + change (cl (D, (s, ρ)) :: map cl G2) with (map cl ((D, (s, ρ)) :: G2)).
      apply Permutation_map. apply Permutation_sym. exact Hperm.
    + eapply Permutation_trans; [exact Hp |]. rewrite map_app. simpl.
      apply Permutation_sym. apply Permutation_middle.
Qed.

Lemma star_cl : forall {dim} (Σ : interp dim) G G' G0,
    Σ ⊳ G ⇝* G' -> Permutation (map cl G) (map cl G0) ->
    exists G0', Σ ⊳ G0 ⇝* G0' /\ Permutation (map cl G') (map cl G0').
Proof.
  intros dim Σ G G' G0 H; revert G0; induction H as [G | G1 G2 G3 Hs Hr IH]; intros G0 Hp.
  - exists G0. split; [apply star_refl | exact Hp].
  - destruct (mixed_step_cl Σ G1 G2 G0 Hs Hp) as (G0' & Hs' & Hp').
    destruct (IH G0' Hp') as (G0'' & Hr' & Hp''). exists G0''. split; [| exact Hp''].
    eapply star_step; [exact Hs' | exact Hr'].
Qed.

Lemma reach_cl : forall {dim} (Σ : interp dim) D s (ρ : qstate dim) D' s' (ρ' : qstate dim),
    reach Σ [(D, (s, ρ))] (D', (s', ρ')) ->
    forall ρ0 : qstate dim, exists ρ0' : qstate dim, reach Σ [(D, (s, ρ0))] (D', (s', ρ0')).
Proof.
  intros dim Σ D s ρ D' s' ρ' (G' & Hstar & Hin) ρ0.
  destruct (star_cl Σ _ _ [(D, (s, ρ0))] Hstar (Permutation_refl _)) as (G0' & Hstar0 & Hp).
  assert (Hin' : In (cl (D', (s', ρ'))) (map cl G0')) by (eapply Permutation_in; [exact Hp | apply in_map; exact Hin]).
  apply in_map_iff in Hin' as ([D'' [s'' ρ0']] & Hcl & Hin').
  unfold cl in Hcl. simpl in Hcl. injection Hcl as <- <-.
  exists ρ0'. exists G0'. split; assumption.
Qed.

(** ****************************************************************** **)
(** * Part 2 — A computation from every occurrence                     **)
(** ****************************************************************** **)

(** The candidate steps of an occurrence: Interleave on each process with
    pending code, Communicate on each matching pair of branches whose
    guards hold, Loop-Exit on each process whose guards all fail.  Every
    candidate is a step, and an occurrence with a step has a candidate. **)

Definition cand_inter {dim} (Σ : interp dim) (D : dresidual) (st : cqstate dim) : list (config dim) :=
  flat_map (fun i => match nth_error D i with
                     | Some (pr_loop (r_more L) K) =>
                         [ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c))
                                       (local_step_fun Σ L [st]))]
                     | _ => []
                     end) (seq 0 (length D)).

Definition cand_comm {dim} (Σ : interp dim) (D : dresidual) (s : store) (ρ : qstate dim)
  : list (config dim) :=
  flat_map (fun i => match nth_error D i with
    | Some (pr_loop ↓ Ki) =>
        flat_map (fun j => if Nat.eqb i j then [] else
          match nth_error D j with
          | Some (pr_loop ↓ Kj) =>
              flat_map (fun bra => flat_map (fun brb =>
                 match eff (br_act bra) (br_act brb) with
                 | Some (l_assign x e) =>
                     if andb (evalb Σ s (br_cond bra)) (evalb Σ s (br_cond brb))
                     then [[(set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki))
                                     j (pr_loop (r_more (br_body brb)) Kj),
                             (s ⟪ x ↦ eval Σ s e ⟫, ρ))]]
                     else []
                 | _ => []
                 end) Kj) Ki
          | _ => []
          end) (seq 0 (length D))
    | _ => []
    end) (seq 0 (length D)).

Definition cand_exit {dim} (Σ : interp dim) (D : dresidual) (s : store) (ρ : qstate dim)
  : list (config dim) :=
  flat_map (fun i => match nth_error D i with
    | Some (pr_loop ↓ Ki) =>
        if forallb (fun br => negb (evalb Σ s (br_cond br))) Ki
        then [[(set_nth D i pr_done, (s, ρ))]] else []
    | _ => []
    end) (seq 0 (length D)).

Definition cands {dim} (Σ : interp dim) (o : occurrence dim) : list (config dim) :=
  cand_inter Σ (fst o) (snd o)
  ++ cand_comm Σ (fst o) (fst (snd o)) (snd (snd o))
  ++ cand_exit Σ (fst o) (fst (snd o)) (snd (snd o)).

Lemma cands_step : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    In H (cands Σ o) -> Σ ⊳ ‹ fst o, snd o › ⇝ H.
Proof.
  intros dim Σ [D [s ρ]] H Hin. unfold cands in Hin. simpl in *.
  apply in_app_or in Hin as [Hin | Hin]; [| apply in_app_or in Hin as [Hin | Hin]].
  - unfold cand_inter in Hin. apply in_flat_map in Hin as (i & _ & Hin).
    destruct (nth_error D i) as [[| [| L] K] |] eqn:HD; simpl in Hin; try contradiction.
    destruct Hin as [<- | []]. apply (Interleave Σ D i L K (s, ρ)); [exact HD | apply local_step_fun_step].
  - unfold cand_comm in Hin. apply in_flat_map in Hin as (i & _ & Hin).
    destruct (nth_error D i) as [[| [| L] Ki] |] eqn:HDi; simpl in Hin; try contradiction.
    apply in_flat_map in Hin as (j & _ & Hin).
    destruct (Nat.eqb i j) eqn:Hij; [contradiction |]. apply Nat.eqb_neq in Hij.
    destruct (nth_error D j) as [[| [| L] Kj] |] eqn:HDj; simpl in Hin; try contradiction.
    apply in_flat_map in Hin as (bra & Hbra & Hin). apply in_flat_map in Hin as (brb & Hbrb & Hin).
    destruct (eff (br_act bra) (br_act brb)) as [[| x e | | | | |] |] eqn:Heff; simpl in Hin; try contradiction.
    destruct (andb (evalb Σ s (br_cond bra)) (evalb Σ s (br_cond brb))) eqn:Hg; [| contradiction].
    apply andb_true_iff in Hg as [Hga Hgb]. destruct Hin as [<- | []].
    destruct (In_nth_error _ _ Hbra) as [a Ha]. destruct (In_nth_error _ _ Hbrb) as [b Hb].
    apply (Communicate Σ D i j Ki Kj a b bra brb x e s ρ); assumption.
  - unfold cand_exit in Hin. apply in_flat_map in Hin as (i & _ & Hin).
    destruct (nth_error D i) as [[| [| L] Ki] |] eqn:HDi; simpl in Hin; try contradiction.
    destruct (forallb (fun br => negb (evalb Σ s (br_cond br))) Ki) eqn:Hf; [| contradiction].
    destruct Hin as [<- | []]. apply (Loop_Exit Σ D i Ki s ρ); [exact HDi |].
    rewrite forallb_forall in Hf. apply Forall_forall. intros br Hbr. apply negb_true_iff. apply Hf. exact Hbr.
Qed.

Lemma cands_complete : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    Σ ⊳ ‹ fst o, snd o › ⇝ H -> cands Σ o <> [].
Proof.
  intros dim Σ [D [s ρ]] H Hs. simpl in Hs. unfold cands. simpl.
  inversion Hs as [D0 i L K st0 Gl HD Hl
                  | D0 i j Ki Kj a b bra brb x e s0 ρ0 Hij HDi HDj Ha Hb Heff Hsa Hsb
                  | D0 i Ki s0 ρ0 HDi Hfalse]; subst.
  - assert (Hin : In (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) (local_step_fun Σ L [(s, ρ)])))
                     (cand_inter Σ D (s, ρ))).
    { unfold cand_inter. apply in_flat_map. exists i. split.
      - apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HD. discriminate.
      - rewrite HD. left. reflexivity. }
    intro Hnil. destruct (cand_inter Σ D (s, ρ)); [contradiction | discriminate Hnil].
  - assert (Hin : In [(set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki)) j (pr_loop (r_more (br_body brb)) Kj),
                       (s ⟪ x ↦ eval Σ s e ⟫, ρ))] (cand_comm Σ D s ρ)).
    { unfold cand_comm. apply in_flat_map. exists i. split.
      { apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HDi. discriminate. }
      rewrite HDi. apply in_flat_map. exists j. split.
      { apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HDj. discriminate. }
      replace (Nat.eqb i j) with false by (symmetry; apply Nat.eqb_neq; exact Hij).
      rewrite HDj. apply in_flat_map. exists bra. split; [apply (nth_error_In _ _ Ha) |].
      apply in_flat_map. exists brb. split; [apply (nth_error_In _ _ Hb) |].
      rewrite Heff. unfold sat in Hsa, Hsb. rewrite Hsa, Hsb. simpl. left. reflexivity. }
    intro Hnil. apply app_eq_nil in Hnil as [_ Hnil]. apply app_eq_nil in Hnil as [Hnil _].
    rewrite Hnil in Hin. contradiction.
  - assert (Hin : In [(set_nth D i pr_done, (s, ρ))] (cand_exit Σ D s ρ)).
    { unfold cand_exit. apply in_flat_map. exists i. split.
      { apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HDi. discriminate. }
      rewrite HDi.
      replace (forallb (fun br => negb (evalb Σ s (br_cond br))) Ki) with true.
      - left. reflexivity.
      - symmetry. apply forallb_forall. intros br Hbr. apply negb_true_iff.
        rewrite Forall_forall in Hfalse. apply Hfalse. exact Hbr. }
    intro Hnil. apply app_eq_nil in Hnil as [_ Hnil]. apply app_eq_nil in Hnil as [_ Hnil].
    rewrite Hnil in Hin. contradiction.
Qed.

(** The scheduler that fires the first candidate, and its computation. **)
Definition sched_step {dim} (Σ : interp dim) (o : occurrence dim) : option (config dim) :=
  hd_error (cands Σ o).

Lemma sched_some : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    sched_step Σ o = Some H -> Σ ⊳ ‹ fst o, snd o › ⇝ H.
Proof.
  intros dim Σ o H Hs. apply cands_step. unfold sched_step in Hs.
  destruct (cands Σ o); [discriminate | injection Hs as <-; left; reflexivity].
Qed.

Lemma sched_none : forall {dim} (Σ : interp dim) (o : occurrence dim),
    sched_step Σ o = None -> ~ enabled Σ o.
Proof.
  intros dim Σ o Hs [H HH]. unfold sched_step in Hs.
  destruct (cands Σ o) eqn:Hc; [| discriminate].
  apply (cands_complete Σ o H HH). exact Hc.
Qed.

Definition canon_adv {dim} (Σ : interp dim) (o : occurrence dim) : config dim :=
  match sched_step Σ o with Some H => H | None => [o] end.

Definition canon_round {dim} (Σ : interp dim) (G : config dim) : config dim :=
  concat (map (canon_adv Σ) G).

Definition canon {dim} (Σ : interp dim) (o : occurrence dim) (n : nat) : config dim :=
  Nat.iter n (canon_round Σ) [o].

Lemma canon_round_round : forall {dim} (Σ : interp dim) G, Σ ⊳ G ⟹ canon_round Σ G.
Proof.
  intros dim Σ G. exists (map (canon_adv Σ) G). split; [| reflexivity].
  induction G as [| o G IH]; [constructor |]. simpl. constructor; [| exact IH].
  unfold canon_adv. destruct (sched_step Σ o) as [H |] eqn:Hs.
  - apply adv_step. apply sched_some. exact Hs.
  - apply adv_stay. apply sched_none. exact Hs.
Qed.

Lemma canon_comp : forall {dim} (Σ : interp dim) (o : occurrence dim),
    computation_of (occ_step Σ) [o] (canon Σ o).
Proof. intros. split; [reflexivity | intro n; apply canon_round_round]. Qed.

(** ****************************************************************** **)
(** * Part 3 — Prefixes driven by a policy, then continuations          **)
(** ****************************************************************** **)

(** "A computation in which every occurrence first executes a given finite
    sequence of component steps […] and then, from the configuration it
    reaches, follows a computation from that configuration, is a
    computation, since the scheduler chooses independently at every
    occurrence, and its Post_Δ and NT are the sums of those of the
    continuations."  The policy picks the step of the prefix; [mu] bounds
    its length; the leaves are the occurrences where the prefix ends, each
    with its depth. **)
Section Drive.
  Context {dim : nat} (Σ : interp dim).
  Variable policy : occurrence dim -> option (config dim).
  Variable mu : occurrence dim -> nat.
  Variable Inv : occurrence dim -> Prop.
  Variable cont : occurrence dim -> nat -> config dim.
  Hypothesis policy_step : forall o H, policy o = Some H -> Σ ⊳ ‹ fst o, snd o › ⇝ H.
  Hypothesis policy_mu : forall o H o', policy o = Some H -> In o' H -> (mu o' < mu o)%nat.
  Hypothesis policy_live : forall o H, policy o = Some H -> dres_terminated_b (fst o) = false.
  Hypothesis policy_inv : forall o H, Inv o -> policy o = Some H -> Forall Inv H.
  Hypothesis policy_VC : forall o H, Inv o -> policy o = Some H -> Permutation (flat_map (VC Σ) H) (VC Σ o).
  Hypothesis cont_comp : forall o, policy o = None -> computation_of (occ_step Σ) [o] (cont o).

  Fixpoint drive (fuel : nat) (o : occurrence dim) (n : nat) : config dim :=
    match fuel with
    | 0 => cont o n
    | S fuel' =>
        match policy o with
        | None => cont o n
        | Some H => match n with
                    | 0 => [o]
                    | S n' => concat (map (fun o' => drive fuel' o' n') H)
                    end
        end
    end.

  Fixpoint leaves (fuel : nat) (o : occurrence dim) : list (occurrence dim * nat) :=
    match fuel with
    | 0 => [(o, 0%nat)]
    | S fuel' =>
        match policy o with
        | None => [(o, 0%nat)]
        | Some H => concat (map (fun o' => map (fun p => (fst p, S (snd p))) (leaves fuel' o')) H)
        end
    end.

  Lemma drive_0 : forall fuel o, (mu o < fuel)%nat -> drive fuel o 0 = [o].
  Proof.
    intros [| fuel] o Hmu; [lia |]. simpl. destruct (policy o) eqn:Hp; [reflexivity |].
    apply (proj1 (cont_comp o Hp)).
  Qed.

  Lemma Forall2_map_map : forall {A B C} (R : B -> C -> Prop) (f : A -> B) (g : A -> C) (l : list A),
      (forall a, In a l -> R (f a) (g a)) -> Forall2 R (map f l) (map g l).
  Proof.
    intros A B C R f g l H; induction l as [| a l IH]; simpl; constructor.
    - apply H. left. reflexivity.
    - apply IH. intros b Hb. apply H. right. exact Hb.
  Qed.

  Lemma drive_comp : forall fuel o, (mu o < fuel)%nat -> computation_of (occ_step Σ) [o] (drive fuel o).
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o Hmu; [lia |].
    simpl. destruct (policy o) as [H |] eqn:Hp; [| apply cont_comp; exact Hp].
    split; [reflexivity |]. intros [| n].
    - assert (Heq : concat (map (fun o' => drive fuel o' 0) H) = H).
      { transitivity (concat (map (fun o' => [o']) H)).
        - f_equal. apply map_ext_in. intros o' Ho'. apply drive_0.
          pose proof (policy_mu o H o' Hp Ho'). lia.
        - rewrite <- flat_map_concat_map. apply flat_map_singleton. }
      rewrite Heq. exists [H]. split.
      + constructor; [apply adv_step; apply policy_step; exact Hp | constructor].
      + simpl. rewrite app_nil_r. reflexivity.
    - apply round_concat. apply Forall2_map_map. intros o' Ho'.
      pose proof (policy_mu o H o' Hp Ho'). apply (proj2 (IH o' ltac:(lia)) n).
  Qed.

  Lemma leaves_none : forall fuel o o' k,
      (mu o < fuel)%nat -> In (o', k) (leaves fuel o) -> policy o' = None.
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o o' k Hmu Hin; [lia |].
    simpl in Hin. destruct (policy o) as [H |] eqn:Hp.
    - apply in_concat in Hin as (l & Hl & Hin). apply in_map_iff in Hl as (o'' & <- & Ho'').
      apply in_map_iff in Hin as ([o1 k1] & Hp' & Hin'). injection Hp' as <- <-. simpl in *.
      pose proof (policy_mu o H o'' Hp Ho''). apply (IH o'' o1 k1); [lia | exact Hin'].
    - destruct Hin as [Hin | []]. injection Hin as <- <-. exact Hp.
  Qed.

  Lemma leaves_inv : forall fuel o o' k,
      (mu o < fuel)%nat -> Inv o -> In (o', k) (leaves fuel o) -> Inv o'.
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o o' k Hmu Hinv Hin; [lia |].
    simpl in Hin. destruct (policy o) as [H |] eqn:Hp.
    - apply in_concat in Hin as (l & Hl & Hin). apply in_map_iff in Hl as (o'' & <- & Ho'').
      apply in_map_iff in Hin as ([o1 k1] & Hp' & Hin'). injection Hp' as <- <-. simpl in *.
      pose proof (policy_mu o H o'' Hp Ho''). apply (IH o'' o1 k1); [lia | | exact Hin'].
      pose proof (policy_inv o H Hinv Hp) as HF. rewrite Forall_forall in HF. apply HF. exact Ho''.
    - destruct Hin as [Hin | []]. injection Hin as <- <-. exact Hinv.
  Qed.

  Lemma leaves_reach : forall fuel o o' k,
      (mu o < fuel)%nat -> In (o', k) (leaves fuel o) -> reach Σ [o] o'.
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o o' k Hmu Hin; [lia |].
    simpl in Hin. destruct (policy o) as [H |] eqn:Hp.
    - apply in_concat in Hin as (l & Hl & Hin). apply in_map_iff in Hl as (o'' & <- & Ho'').
      apply in_map_iff in Hin as ([o1 k1] & Hp' & Hin'). injection Hp' as <- <-. simpl in *.
      apply (reach_step Σ o H); [apply policy_step; exact Hp |].
      apply (reach_in Σ H o''); [exact Ho'' |].
      pose proof (policy_mu o H o'' Hp Ho''). apply (IH o'' o1 k1); [lia | exact Hin'].
    - destruct Hin as [Hin | []]. injection Hin as <- <-. apply reach_refl.
  Qed.

  Lemma leaves_VC : forall fuel o,
      (mu o < fuel)%nat -> Inv o ->
      Permutation (flat_map (fun p => VC Σ (fst p)) (leaves fuel o)) (VC Σ o).
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o Hmu Hinv; [lia |].
    simpl. destruct (policy o) as [H |] eqn:Hp.
    - rewrite <- flat_map_concat_map, flat_map_flat_map.
      eapply Permutation_trans; [| apply (policy_VC o H Hinv Hp)].
      apply Permutation_flat_map_ext_in. intros o' Ho'. rewrite flat_map_map. simpl.
      pose proof (policy_mu o H o' Hp Ho'). apply (IH o' ltac:(lia)).
      pose proof (policy_inv o H Hinv Hp) as HF. rewrite Forall_forall in HF. apply HF. exact Ho'.
    - simpl. rewrite app_nil_r. apply Permutation_refl.
  Qed.

  (** The terminated part of the whole: the leaves' terminated parts,
      shifted by their depths. **)
  Definition shifted (n : nat) (p : occurrence dim * nat) : ensemble dim :=
    if (snd p <=? n)%nat then term_part (cont (fst p) (n - snd p)) else [].

  Lemma drive_term : forall fuel o n,
      (mu o < fuel)%nat ->
      Permutation (term_part (drive fuel o n)) (flat_map (shifted n) (leaves fuel o)).
  Proof.
    intro fuel; induction fuel as [| fuel IH]; intros o n Hmu; [lia |].
    simpl. destruct (policy o) as [H |] eqn:Hp.
    - destruct n as [| n].
      + rewrite term_part_single, (policy_live o H Hp).
        rewrite <- flat_map_concat_map, flat_map_flat_map.
        rewrite (flat_map_ext_in _ (fun _ => [])); [rewrite flat_map_nil_ext; apply Permutation_refl |].
        intros o' _. rewrite flat_map_map.
        rewrite (flat_map_ext_in _ (fun _ => [])); [apply flat_map_nil_ext |].
        intros p _. unfold shifted. simpl. reflexivity.
      + rewrite term_part_concat, map_map.
        rewrite <- !flat_map_concat_map, flat_map_flat_map.
        apply Permutation_flat_map_ext_in. intros o' Ho'.
        pose proof (policy_mu o H o' Hp Ho'). eapply Permutation_trans; [apply (IH o' n ltac:(lia)) |].
        rewrite flat_map_map. apply Permutation_flat_map_ext_in. intros p _.
        unfold shifted. simpl. reflexivity.
    - simpl. rewrite app_nil_r. unfold shifted. simpl. rewrite Nat.sub_0_r. apply Permutation_refl.
  Qed.
End Drive.

(** ****************************************************************** **)
(** * Part 4 — Limits of shifted sums                                   **)
(** ****************************************************************** **)

Lemma nondecr_le : forall u, nondecr u -> forall n m, (n <= m)%nat -> u n <= u m.
Proof.
  intros u Hu n m Hle; induction Hle; [lra | eapply Rle_trans; [exact IHHle | apply Hu]].
Qed.

Lemma lub_plus : forall u w l l',
    nondecr u -> nondecr w -> seq_limit u l -> seq_limit w l' ->
    seq_limit (fun n => u n + w n) (l + l').
Proof.
  intros u w l l' Hu Hw Hl Hl'. split.
  - intros r [n ->]. pose proof (lub_upper _ _ Hl n). pose proof (lub_upper _ _ Hl' n). lra.
  - intros b Hb.
    assert (Hb' : forall n, u n + w n <= b) by (intro n; apply Hb; exists n; reflexivity).
    assert (H1 : forall m, l <= b - w m).
    { intro m. apply (lub_least _ _ _ Hl). intro n.
      pose proof (Hb' (Nat.max n m)).
      pose proof (nondecr_le u Hu n (Nat.max n m) (Nat.le_max_l n m)).
      pose proof (nondecr_le w Hw m (Nat.max n m) (Nat.le_max_r n m)). lra. }
    assert (H2 : l' <= b - l) by (apply (lub_least _ _ _ Hl'); intro m; pose proof (H1 m); lra).
    lra.
Qed.

Lemma lub_shift : forall g l k,
    nondecr g -> (forall n, 0 <= g n) -> seq_limit g l ->
    seq_limit (fun n => if (k <=? n)%nat then g (n - k)%nat else 0) l.
Proof.
  intros g l k Hg Hpos Hl. split.
  - intros r [n ->]. destruct (k <=? n)%nat; [apply (lub_upper _ _ Hl) |].
    pose proof (lub_upper _ _ Hl 0%nat). pose proof (Hpos 0%nat). lra.
  - intros b Hb. apply (lub_least _ _ _ Hl). intro m. apply Hb. exists (m + k)%nat.
    replace (k <=? m + k)%nat with true by (symmetry; apply Nat.leb_le; lia).
    replace (m + k - k)%nat with m by lia. reflexivity.
Qed.

Lemma lub_const : forall c, seq_limit (fun _ => c) c.
Proof.
  intro c. split; [intros r [n ->]; lra | intros b Hb; apply Hb; exists 0%nat; reflexivity].
Qed.

Lemma nondecr_Rsum : forall {A} (l : list A) (g : A -> nat -> R),
    (forall a, In a l -> nondecr (g a)) -> nondecr (fun n => Rsum (fun a => g a n) l).
Proof. intros A l g H n. apply Rsum_le_in. intros a Ha. apply (H a Ha). Qed.

Lemma lub_sum : forall {A} (l : list A) (g : A -> nat -> R) (lim : A -> R),
    (forall a, In a l -> nondecr (g a) /\ seq_limit (g a) (lim a)) ->
    seq_limit (fun n => Rsum (fun a => g a n) l) (Rsum lim l).
Proof.
  intros A l g lim; induction l as [| a l IH]; intro H.
  - apply (lub_ext (fun _ => 0)); [intro n; reflexivity | apply lub_const].
  - destruct (H a (or_introl eq_refl)) as [Hna Hla].
    specialize (IH (fun b Hb => H b (or_intror Hb))).
    apply (lub_ext (fun n => g a n + Rsum (fun b => g b n) l)); [intro n; reflexivity |].
    rewrite Rsum_cons. apply lub_plus;
      [exact Hna | apply nondecr_Rsum; intros b Hb; apply (H b (or_intror Hb)) | exact Hla | exact IH].
Qed.

Lemma shifted_nondecr : forall g k, nondecr g -> (forall n, 0 <= g n) ->
    nondecr (fun n => if (k <=? n)%nat then g (n - k)%nat else 0).
Proof.
  intros g k Hg Hpos n. destruct (k <=? n)%nat eqn:E1.
  - apply Nat.leb_le in E1. replace (k <=? S n)%nat with true by (symmetry; apply Nat.leb_le; lia).
    replace (S n - k)%nat with (S (n - k))%nat by lia. apply Hg.
  - destruct (k <=? S n)%nat; [apply Hpos | lra].
Qed.

(** ****************************************************************** **)
(** * Part 5 — Main-loop configurations, the policies, the three facts  **)
(** ****************************************************************** **)

(** ** The configurations of condition (ii) (p. 14)
    [mainloop_res] and [mainloop_computation] (Semantics.v). **)

Lemma pend_mainloop : forall P, pend (mainloop_res P) = [].
Proof. intro P; induction P as [| S P IH]; simpl; [reflexivity | exact IH]. Qed.

Lemma VC_mainloop : forall {dim} (Σ : interp dim) P (st : cqstate dim),
    VC Σ (mainloop_res P, st) = [st].
Proof. intros. unfold VC. simpl. rewrite pend_mainloop. reflexivity. Qed.

Lemma mainloop_res_nth : forall P i Si,
    nth_error P i = Some Si -> nth_error (mainloop_res P) i = Some (pr_loop ↓ (p_loop Si)).
Proof. intros. unfold mainloop_res. rewrite nth_error_map, H. reflexivity. Qed.

Lemma mainloop_not_terminated : forall P, P <> [] -> dres_terminated_b (mainloop_res P) = false.
Proof. intros [| S P] H; [contradiction | reflexivity]. Qed.

(** ** Shape: the residual of P, each process with some pending code **)
Definition shape (P : program) (D : dresidual) : Prop :=
  Forall2 (fun T S => exists R, T = pr_loop R (p_loop S)) D P.

Lemma shape_prog_res : forall P, shape P (prog_res P).
Proof.
  intro P; induction P as [| S P IH]; constructor; [exists (r_more (p_init S)); reflexivity | exact IH].
Qed.

Lemma shape_mainloop : forall P, shape P (mainloop_res P).
Proof. intro P; induction P as [| S P IH]; constructor; [exists ↓; reflexivity | exact IH]. Qed.

Lemma shape_set_nth : forall P D i R K R',
    shape P D -> nth_error D i = Some (pr_loop R K) -> shape P (set_nth D i (pr_loop R' K)).
Proof.
  intros P D i R K R' H; revert i; induction H as [| T S D P [R0 HT] HF IH]; intros [| i] Hi;
    simpl in *; try discriminate.
  - subst T. injection Hi as _ <-. constructor; [exists R'; reflexivity | exact HF].
  - constructor; [exists R0; exact HT | apply IH; exact Hi].
Qed.

(** ** The drain policy: Interleave on the first process with pending code **)
Fixpoint first_pending (D : dresidual) : option (nat * lblock * mainloop) :=
  match D with
  | [] => None
  | pr_loop (r_more L) K :: _ => Some (0%nat, L, K)
  | _ :: D' => match first_pending D' with
               | Some (i, L, K) => Some (S i, L, K)
               | None => None
               end
  end.

Lemma first_pending_some : forall D i L K,
    first_pending D = Some (i, L, K) -> nth_error D i = Some (pr_loop (r_more L) K).
Proof.
  intro D; induction D as [| T D IH]; intros i L K H; simpl in H; [discriminate |].
  destruct T as [| [| L0] K0].
  - destruct (first_pending D) as [[[i' L'] K'] |] eqn:E; [| discriminate].
    injection H as <- <- <-. simpl. apply IH. reflexivity.
  - destruct (first_pending D) as [[[i' L'] K'] |] eqn:E; [| discriminate].
    injection H as <- <- <-. simpl. apply IH. reflexivity.
  - injection H as <- <- <-. reflexivity.
Qed.

Lemma first_pending_none : forall D,
    first_pending D = None -> forall i L K, nth_error D i <> Some (pr_loop (r_more L) K).
Proof.
  intro D; induction D as [| T D IH]; intros H i L K; simpl in *; [destruct i; discriminate |].
  destruct T as [| [| L0] K0].
  - destruct (first_pending D) as [[[i' L'] K'] |] eqn:E; [discriminate |].
    destruct i as [| i]; simpl; [discriminate | apply (IH eq_refl)].
  - destruct (first_pending D) as [[[i' L'] K'] |] eqn:E; [discriminate |].
    destruct i as [| i]; simpl; [discriminate | apply (IH eq_refl)].
  - discriminate.
Qed.

Lemma shape_none_mainloop : forall P D, shape P D -> first_pending D = None -> D = mainloop_res P.
Proof.
  intros P D H; induction H as [| T S D P [R ->] HF IH]; intro Hn; [reflexivity |].
  simpl in Hn. destruct R as [| L]; [| discriminate].
  destruct (first_pending D) as [[[i L] K] |] eqn:E; [discriminate |].
  simpl. rewrite (IH eq_refl). reflexivity.
Qed.

Definition drain_step {dim} (Σ : interp dim) (o : occurrence dim) : option (config dim) :=
  match first_pending (fst o) with
  | Some (i, L, K) =>
      Some (ungroup (map (fun c => (set_nth (fst o) i (pr_loop (fst c) K), snd c))
                         (local_step_fun Σ L [snd o])))
  | None => None
  end.

Definition csize (T : proc_res) : nat := match T with pr_loop R _ => rsize R | pr_done => 0%nat end.
Definition pend_size (D : dresidual) : nat := fold_right plus 0%nat (map csize D).
Definition drain_mu {dim} (o : occurrence dim) : nat := pend_size (fst o).

Lemma pend_size_app : forall D1 D2, pend_size (D1 ++ D2) = (pend_size D1 + pend_size D2)%nat.
Proof.
  intros D1 D2. unfold pend_size. rewrite map_app.
  induction (map csize D1) as [| a l IH]; simpl; lia.
Qed.

Lemma pend_size_set : forall D i T T',
    nth_error D i = Some T -> (pend_size (set_nth D i T') + csize T = pend_size D + csize T')%nat.
Proof.
  intros D i T T' H. destruct (nth_error_split_at D i T H) as (D1 & D2 & -> & <-).
  rewrite set_nth_app, !pend_size_app. unfold pend_size at 2 4. simpl. unfold pend_size. lia.
Qed.

Lemma drain_step_step : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    drain_step Σ o = Some H -> Σ ⊳ ‹ fst o, snd o › ⇝ H.
Proof.
  intros dim Σ o H Hd. unfold drain_step in Hd.
  destruct (first_pending (fst o)) as [[[i L] K] |] eqn:E; [| discriminate]. injection Hd as <-.
  apply (Interleave Σ (fst o) i L K (snd o)); [apply first_pending_some; exact E | apply local_step_fun_step].
Qed.

Lemma in_ungroup : forall {dim} D i K (Gl : local_config dim) (o' : occurrence dim),
    In o' (ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) Gl)) ->
    exists R E, In (R, E) Gl /\ In (snd o') E /\ fst o' = set_nth D i (pr_loop R K).
Proof.
  intros dim D i K Gl o' Hin. unfold ungroup in Hin. apply in_flat_map in Hin as (c & Hc & Hin).
  apply in_map_iff in Hc as ([R E] & <- & HRE). simpl in Hin.
  apply in_map_iff in Hin as (st & <- & Hst). exists R, E. simpl. auto.
Qed.

Lemma drain_step_mu : forall {dim} (Σ : interp dim) (o : occurrence dim) H o',
    drain_step Σ o = Some H -> In o' H -> (drain_mu o' < drain_mu o)%nat.
Proof.
  intros dim Σ o H o' Hd Hin. unfold drain_step in Hd.
  destruct (first_pending (fst o)) as [[[i L] K] |] eqn:E; [| discriminate]. injection Hd as <-.
  apply in_ungroup in Hin as (R & E0 & HRE & _ & Hfst).
  pose proof (first_pending_some _ _ _ _ E) as HD.
  pose proof (local_step_rsize Σ L [snd o] _ (local_step_fun_step Σ L [snd o]) (R, E0) HRE) as Hr.
  simpl in Hr. unfold drain_mu. rewrite Hfst.
  pose proof (pend_size_set (fst o) i _ (pr_loop R K) HD) as Hp. simpl in Hp. lia.
Qed.

Lemma drain_step_live : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    drain_step Σ o = Some H -> dres_terminated_b (fst o) = false.
Proof.
  intros dim Σ o H Hd. unfold drain_step in Hd.
  destruct (first_pending (fst o)) as [[[i L] K] |] eqn:E; [| discriminate].
  pose proof (first_pending_some _ _ _ _ E) as HD.
  destruct (dres_terminated_b (fst o)) eqn:Ht; [| reflexivity].
  unfold dres_terminated_b in Ht. rewrite forallb_forall in Ht.
  specialize (Ht _ (nth_error_In _ _ HD)). discriminate.
Qed.

(** ** The exit policy: Loop-Exit on the first process at its main loop **)
Fixpoint first_loop (D : dresidual) : option (nat * mainloop) :=
  match D with
  | [] => None
  | pr_loop ↓ K :: _ => Some (0%nat, K)
  | _ :: D' => match first_loop D' with Some (i, K) => Some (S i, K) | None => None end
  end.

Lemma first_loop_some : forall D i K, first_loop D = Some (i, K) -> nth_error D i = Some (pr_loop ↓ K).
Proof.
  intro D; induction D as [| T D IH]; intros i K H; simpl in H; [discriminate |].
  destruct T as [| [| L0] K0].
  - destruct (first_loop D) as [[i' K'] |] eqn:E; [| discriminate]. injection H as <- <-. simpl. apply IH. reflexivity.
  - injection H as <- <-. reflexivity.
  - destruct (first_loop D) as [[i' K'] |] eqn:E; [| discriminate]. injection H as <- <-. simpl. apply IH. reflexivity.
Qed.

Lemma first_loop_none : forall D, first_loop D = None -> forall i K, nth_error D i <> Some (pr_loop ↓ K).
Proof.
  intro D; induction D as [| T D IH]; intros H i K; simpl in *; [destruct i; discriminate |].
  destruct T as [| [| L0] K0].
  - destruct (first_loop D) as [[i' K'] |] eqn:E; [discriminate |].
    destruct i as [| i]; simpl; [discriminate | apply (IH eq_refl)].
  - discriminate.
  - destruct (first_loop D) as [[i' K'] |] eqn:E; [discriminate |].
    destruct i as [| i]; simpl; [discriminate | apply (IH eq_refl)].
Qed.

Definition exit_step {dim} (Σ : interp dim) (o : occurrence dim) : option (config dim) :=
  match first_loop (fst o) with
  | Some (i, K) =>
      if forallb (fun br => negb (evalb Σ (fst (snd o)) (br_cond br))) K
      then Some [(set_nth (fst o) i pr_done, snd o)] else None
  | None => None
  end.

Definition nloops (D : dresidual) : nat :=
  length (filter (fun T => match T with pr_loop _ _ => true | pr_done => false end) D).
Definition exit_mu {dim} (o : occurrence dim) : nat := nloops (fst o).

Lemma nloops_app : forall D1 D2, nloops (D1 ++ D2) = (nloops D1 + nloops D2)%nat.
Proof. intros. unfold nloops. rewrite filter_app, length_app. reflexivity. Qed.

Lemma nloops_set_done : forall D i R K,
    nth_error D i = Some (pr_loop R K) -> (nloops (set_nth D i pr_done) + 1 = nloops D)%nat.
Proof.
  intros D i R K H. destruct (nth_error_split_at D i _ H) as (D1 & D2 & -> & <-).
  rewrite set_nth_app, !nloops_app. unfold nloops at 2 4. simpl. unfold nloops. lia.
Qed.

Lemma exit_step_step : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    exit_step Σ o = Some H -> Σ ⊳ ‹ fst o, snd o › ⇝ H.
Proof.
  intros dim Σ [D [s ρ]] H Hd. unfold exit_step in Hd. simpl in *.
  destruct (first_loop D) as [[i K] |] eqn:E; [| discriminate].
  destruct (forallb (fun br => negb (evalb Σ s (br_cond br))) K) eqn:Hf; [| discriminate].
  injection Hd as <-. apply (Loop_Exit Σ D i K s ρ); [apply first_loop_some; exact E |].
  rewrite forallb_forall in Hf. apply Forall_forall. intros br Hbr. apply negb_true_iff. apply Hf. exact Hbr.
Qed.

Lemma exit_step_mu : forall {dim} (Σ : interp dim) (o : occurrence dim) H o',
    exit_step Σ o = Some H -> In o' H -> (exit_mu o' < exit_mu o)%nat.
Proof.
  intros dim Σ o H o' Hd Hin. unfold exit_step in Hd.
  destruct (first_loop (fst o)) as [[i K] |] eqn:E; [| discriminate].
  destruct (forallb (fun br => negb (evalb Σ (fst (snd o)) (br_cond br))) K); [| discriminate].
  injection Hd as <-. destruct Hin as [<- | []]. unfold exit_mu. simpl.
  pose proof (nloops_set_done (fst o) i ↓ K (first_loop_some _ _ _ E)). lia.
Qed.

Lemma exit_step_live : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    exit_step Σ o = Some H -> dres_terminated_b (fst o) = false.
Proof.
  intros dim Σ o H Hd. unfold exit_step in Hd.
  destruct (first_loop (fst o)) as [[i K] |] eqn:E; [| discriminate].
  pose proof (first_loop_some _ _ _ E) as HD.
  destruct (dres_terminated_b (fst o)) eqn:Ht; [| reflexivity].
  unfold dres_terminated_b in Ht. rewrite forallb_forall in Ht.
  specialize (Ht _ (nth_error_In _ _ HD)). discriminate.
Qed.

Lemma exit_step_single : forall {dim} (Σ : interp dim) (o : occurrence dim) H,
    exit_step Σ o = Some H -> exists o', H = [o'].
Proof.
  intros dim Σ o H Hd. unfold exit_step in Hd.
  destruct (first_loop (fst o)) as [[i K] |]; [| discriminate].
  destruct (forallb (fun br => negb (evalb Σ (fst (snd o)) (br_cond br))) K); [| discriminate].
  injection Hd as <-. eexists. reflexivity.
Qed.

(** The exit invariant from a main-loop configuration: the state is fixed
    and every process is at its main loop or has exited. **)
Definition exit_inv {dim} (P : program) (st : cqstate dim) (o : occurrence dim) : Prop :=
  snd o = st /\ Forall2 (fun T S => T = pr_done \/ T = pr_loop ↓ (p_loop S)) (fst o) P.

Lemma Forall2_set_done : forall P D i,
    Forall2 (fun T S => T = pr_done \/ T = pr_loop ↓ (p_loop S)) D P ->
    Forall2 (fun T S => T = pr_done \/ T = pr_loop ↓ (p_loop S)) (set_nth D i pr_done) P.
Proof.
  intros P D i H; revert i; induction H as [| T S D P HT HF IH]; intros [| i]; simpl; constructor;
    try (left; reflexivity); try exact HT; try exact HF. apply IH.
Qed.

Lemma exit_step_inv : forall {dim} (Σ : interp dim) P (st : cqstate dim) (o : occurrence dim) H,
    exit_inv P st o -> exit_step Σ o = Some H -> Forall (exit_inv P st) H.
Proof.
  intros dim Σ P st o H [Hst HF] Hd. unfold exit_step in Hd.
  destruct (first_loop (fst o)) as [[i K] |]; [| discriminate].
  destruct (forallb (fun br => negb (evalb Σ (fst (snd o)) (br_cond br))) K); [| discriminate].
  injection Hd as <-. constructor; [| constructor]. split; [exact Hst | simpl; apply Forall2_set_done; exact HF].
Qed.

Lemma Forall2_nth_error_l : forall {A B} (R : A -> B -> Prop) (l : list A) (l' : list B) i a,
    Forall2 R l l' -> nth_error l i = Some a -> exists b, nth_error l' i = Some b /\ R a b.
Proof.
  intros A B R l l' i a H; revert i; induction H as [| x y l l' Hxy HF IH]; intros [| i] Hi;
    simpl in *; try discriminate.
  - injection Hi as <-. exists y. auto.
  - apply IH. exact Hi.
Qed.

Lemma term_formula_guards : forall {dim} (Σ : interp dim) P s,
    formula_holds Σ s (term_formula P) = true ->
    forall i Si, nth_error P i = Some Si ->
      forallb (fun br => negb (evalb Σ s (br_cond br))) (p_loop Si) = true.
Proof.
  intros dim Σ P s H i Si Hi. apply forallb_forall. intros br Hbr.
  unfold term_formula in H.
  pose proof (fconj_holds_in Σ s _ (f_not (f_bexp (br_cond br))) H) as Hc.
  cbn [formula_holds] in Hc. apply Hc.
  apply in_flat_map. exists Si. split; [apply (nth_error_In _ _ Hi) |].
  apply (in_map (fun br => f_not (f_bexp (br_cond br))) _ br). exact Hbr.
Qed.

Lemma forallb_false_in : forall {A} (f : A -> bool) (l : list A),
    forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  intros A f l; induction l as [| a l IH]; simpl; intro H; [discriminate |].
  destruct (f a) eqn:Ha.
  - destruct (IH H) as (x & Hx & Hfx). exists x. auto.
  - exists a. auto.
Qed.

Lemma exit_leaf_terminated : forall {dim} (Σ : interp dim) P τ (η : qstate dim) (o : occurrence dim),
    exit_inv P (τ, η) o -> formula_holds Σ τ (term_formula P) = true ->
    exit_step Σ o = None -> dres_terminated_b (fst o) = true.
Proof.
  intros dim Σ P τ η o [Hst HF] Hterm Hd. unfold exit_step in Hd.
  destruct (first_loop (fst o)) as [[i K] |] eqn:E.
  - exfalso. pose proof (first_loop_some _ _ _ E) as HD.
    destruct (Forall2_nth_error_l _ _ _ _ _ HF HD) as (Si & HSi & [Habs | HK]); [discriminate |].
    injection HK as ->. rewrite Hst in Hd. simpl in Hd.
    rewrite (term_formula_guards Σ P τ Hterm i Si HSi) in Hd. discriminate.
  - destruct (dres_terminated_b (fst o)) eqn:Ht; [reflexivity | exfalso].
    unfold dres_terminated_b in Ht.
    destruct (forallb_false_in _ _ Ht) as (T & HT & HTf).
    destruct (In_nth_error _ _ HT) as [i Hi].
    destruct (Forall2_nth_error_l _ _ _ _ _ HF Hi) as (Si & _ & [-> | ->]); [discriminate |].
    apply (first_loop_none _ E i (p_loop Si) Hi).
Qed.

Lemma leaves_single : forall {dim} (policy : occurrence dim -> option (config dim)),
    (forall o H, policy o = Some H -> exists o', H = [o']) ->
    forall fuel o, exists p, leaves policy fuel o = [p].
Proof.
  intros dim policy Hs fuel; induction fuel as [| fuel IH]; intro o; simpl.
  - eexists. reflexivity.
  - destruct (policy o) as [H |] eqn:Hp; [| eexists; reflexivity].
    destruct (Hs o H Hp) as [o' ->]. destruct (IH o') as [p Hp'].
    simpl. rewrite Hp'. simpl. eexists. reflexivity.
Qed.

(** A terminated occurrence stays put under the canonical scheduler. **)
Lemma canon_terminated : forall {dim} (Σ : interp dim) (o : occurrence dim),
    dres_terminated_b (fst o) = true -> forall n, canon Σ o n = [o].
Proof.
  intros dim Σ o Ht n. induction n as [| n IH]; [reflexivity |].
  unfold canon in *. simpl. rewrite IH. unfold canon_round. simpl. rewrite app_nil_r.
  unfold canon_adv. destruct (sched_step Σ o) as [H |] eqn:Hs; [| reflexivity].
  exfalso. apply (terminated_not_enabled Σ o Ht). exists H. apply sched_some. exact Hs.
Qed.

(** ** The deficit tr(E) − Post_Δ(E), the mass of E not credited to Δ **)

Lemma lub_unique : forall u l l', seq_limit u l -> seq_limit u l' -> l = l'.
Proof.
  intros u l l' [Hu1 Hu2] [Hu1' Hu2']. apply Rle_antisym; [apply Hu2; exact Hu1' | apply Hu2'; exact Hu1].
Qed.

Lemma Rsum_minus : forall {A} (f g : A -> R) (l : list A),
    Rsum (fun x => f x - g x) l = Rsum f l - Rsum g l.
Proof.
  intros A f g l; induction l as [| a l IH]; [rewrite !Rsum_nil; lra | rewrite !Rsum_cons, IH; lra].
Qed.

Lemma exit_inv_mainloop : forall P,
    Forall2 (fun T S => T = pr_done \/ T = pr_loop ↓ (p_loop S)) (mainloop_res P) P.
Proof. intro P; induction P as [| S P IH]; constructor; [right; reflexivity | exact IH]. Qed.

Lemma seq_limit_eq : forall u l l', seq_limit u l -> l = l' -> seq_limit u l'.
Proof. intros u l l' H <-. exact H. Qed.

Section Facts.
  Context {dim : nat} (Σ : interp dim) (P : program) (Γ Δ : assertion dim) (θ : formula) (C : qpred dim).
  Hypothesis Hwf : wf_interp Σ.
  Hypothesis Hwfp : well_formed P.
  Hypothesis Hsep : separated Σ P.
  Hypothesis HΔ : wf_assertion Σ Δ.
  Hypothesis Hvalid : Σ ⊨ₚ {{ Γ }} P {{ Δ }}.
  Hypothesis H36 : forall τ (η : qstate dim), qstate_ok η ->
      forall π, mainloop_computation Σ P (τ, η) π ->
      forall l v, post_limit Σ Δ (fun n => term_part (π n)) l -> nt η (fun n => term_part (π n)) v ->
      expectation Σ (mk_assertion θ C) (τ, η) = l + v.

  Definition deficit (E : ensemble dim) : R := re_trace E - post_ens Σ Δ E.

  Lemma deficit_app : forall E1 E2, deficit (E1 ++ E2) = deficit E1 + deficit E2.
  Proof. intros. unfold deficit. rewrite re_trace_app, post_ens_Rsum, Rsum_app, <- !post_ens_Rsum. lra. Qed.

  Lemma deficit_nil : deficit [] = 0.
  Proof. unfold deficit, re_trace, post_ens. simpl. lra. Qed.

  Lemma deficit_perm : forall E E', Permutation E E' -> deficit E = deficit E'.
  Proof. intros. unfold deficit. rewrite (re_trace_perm _ _ H), (post_ens_perm _ _ _ _ H). reflexivity. Qed.

  Lemma deficit_flat_map : forall {A} (f : A -> ensemble dim) (l : list A),
      deficit (flat_map f l) = Rsum (fun a => deficit (f a)) l.
  Proof.
    intros A f l; induction l as [| a l IH]; simpl; [apply deficit_nil |].
    rewrite deficit_app, IH, Rsum_cons. reflexivity.
  Qed.

  Lemma deficit_nonneg : forall E, ens_ok E -> 0 <= deficit E.
  Proof.
    intros E Hok. unfold deficit. rewrite post_ens_Rsum.
    change (re_trace E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
    rewrite <- Rsum_minus. apply Rsum_nonneg. intros [s ρ] Hin.
    unfold ens_ok in Hok. rewrite Forall_forall in Hok. specialize (Hok (s, ρ) Hin). simpl in Hok.
    pose proof (expectation_le_trace Σ Δ s ρ HΔ Hok). simpl. lra.
  Qed.

  Lemma deficit_nondecr : forall (o : occurrence dim) π,
      occ_inv Σ P o -> computation_of (occ_step Σ) [o] π ->
      nondecr (fun n => deficit (term_part (π n))).
  Proof.
    intros o π Hinv Hc n.
    destruct (computation_of_term_mono Σ _ _ Hc n) as [rest Hp].
    rewrite (deficit_perm _ _ Hp), deficit_app.
    assert (0 <= deficit rest); [| lra].
    apply deficit_nonneg.
    pose proof (term_part_ok _ (cfg_inv_ok Σ P _ (proj1 (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc (S n))))) as Hok.
    unfold ens_ok in *. rewrite Forall_forall in *. intros st Hst. apply Hok.
    eapply Permutation_in; [apply Permutation_sym; exact Hp | apply in_or_app; right; exact Hst].
  Qed.

  Lemma deficit_bound : forall (o : occurrence dim) π,
      occ_inv Σ P o -> computation_of (occ_step Σ) [o] π ->
      forall n, deficit (term_part (π n)) <= fst (trace (snd (snd o))).
  Proof.
    intros o π Hinv Hc n. unfold deficit.
    pose proof (comp_of_trace_bound Σ P o π Hwf Hwfp Hinv Hc n).
    assert (0 <= post_ens Σ Δ (term_part (π n))); [| lra].
    apply post_ens_nonneg; [apply wf_nonneg; exact HΔ |].
    apply term_part_ok. apply (cfg_inv_ok Σ P). apply (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc n).
  Qed.

  Lemma deficit_term_nonneg : forall (o : occurrence dim) π,
      occ_inv Σ P o -> computation_of (occ_step Σ) [o] π ->
      forall n, 0 <= deficit (term_part (π n)).
  Proof.
    intros o π Hinv Hc n. apply deficit_nonneg. apply term_part_ok. apply (cfg_inv_ok Σ P).
    apply (comp_of_inv Σ P o π Hwf Hwfp Hinv Hc n).
  Qed.

  (** Condition (ii) at a main-loop occurrence, read on the deficit: its
      limit is the mass the invariant does not credit. **)
  Lemma leaf_deficit : forall (o' : occurrence dim) π,
      occ_inv Σ P o' -> fst o' = mainloop_res P ->
      computation_of (occ_step Σ) [o'] π ->
      seq_limit (fun n => deficit (term_part (π n)))
                (fst (trace (snd (snd o'))) - expectation Σ (mk_assertion θ C) (snd o')).
  Proof.
    intros o' π Hinv Hml Hc.
    destruct (lub_exists (fun n => post_ens Σ Δ (term_part (π n)))
                (ex_intro _ _ (comp_of_post_bound Σ P Δ o' π Hwf Hwfp Hinv HΔ Hc))) as [l Hl].
    destruct (lub_exists (fun n => re_trace (term_part (π n)))
                (ex_intro _ _ (comp_of_trace_bound Σ P o' π Hwf Hwfp Hinv Hc))) as [t Ht].
    destruct (lub_exists (fun n => deficit (term_part (π n)))
                (ex_intro _ _ (deficit_bound o' π Hinv Hc))) as [d Hd].
    assert (Hsum : seq_limit (fun n => re_trace (term_part (π n))) (l + d)).
    { apply (lub_ext (fun n => post_ens Σ Δ (term_part (π n)) + deficit (term_part (π n))));
        [intro n; unfold deficit; lra |].
      apply lub_plus; [apply (comp_of_post_nondecr Σ P Δ _ π Hwf Hwfp Hinv (wf_nonneg Σ Δ HΔ) Hc)
                      | apply (deficit_nondecr _ π Hinv Hc) | exact Hl | exact Hd]. }
    pose proof (lub_unique _ _ _ Ht Hsum) as Htl.
    destruct o' as [D [τ η]]. simpl in *. subst D.
    pose proof (H36 τ η (proj2 (proj2 Hinv)) π Hc l (fst (trace η) - t) Hl
                    (ex_intro _ t (conj Ht eq_refl))) as H.
    replace (fst (trace η) - expectation Σ (mk_assertion θ C) (τ, η)) with d by lra. exact Hd.
  Qed.

  (** ** The drain policy under the invariant **)
  Definition dinv (o : occurrence dim) : Prop := occ_inv Σ P o /\ shape P (fst o).

  Lemma drain_step_inv : forall o H, dinv o -> drain_step Σ o = Some H -> Forall dinv H.
  Proof.
    intros [D st] H [Hinv Hsh] Hd.
    pose proof (drain_step_step Σ (D, st) H Hd) as Hs. simpl in Hs.
    pose proof (comp_step_inv Σ P D st H Hwf Hwfp Hinv Hs) as Hc. unfold cfg_inv in Hc.
    unfold drain_step in Hd. simpl in Hd, Hsh.
    destruct (first_pending D) as [[[i L] K] |] eqn:E; [| discriminate]. injection Hd as <-.
    apply Forall_forall. intros o' Ho'. split; [rewrite Forall_forall in Hc; apply Hc; exact Ho' |].
    apply in_ungroup in Ho' as (R & E0 & _ & _ & Hfst). rewrite Hfst.
    apply (shape_set_nth P D i (r_more L) K R Hsh). apply first_pending_some. exact E.
  Qed.

  Lemma drain_step_VC : forall o H,
      dinv o -> drain_step Σ o = Some H -> Permutation (flat_map (VC Σ) H) (VC Σ o).
  Proof.
    intros [D st] H [(Hlen & Hinv & Hok) _] Hd. unfold drain_step in Hd. simpl in *.
    destruct (first_pending D) as [[[i L] K] |] eqn:E; [| discriminate]. injection Hd as <-.
    apply Permutation_sym.
    apply (VC_interleave Σ P D i L K st (local_step_fun Σ L [st]) Hwf (proj1 (proj2 Hwfp)) Hsep Hinv
             (first_pending_some _ _ _ _ E) (local_step_fun_step Σ L [st])).
  Qed.

  Lemma drain_leaf_mainloop : forall o, dinv o -> drain_step Σ o = None -> fst o = mainloop_res P.
  Proof.
    intros o [_ Hsh] Hd. unfold drain_step in Hd.
    destruct (first_pending (fst o)) as [[[i L] K] |] eqn:E; [discriminate |].
    apply (shape_none_mainloop P _ Hsh E).
  Qed.

  Definition dfuel (o : occurrence dim) : nat := S (drain_mu o).
  Definition dleaves (o : occurrence dim) := leaves (drain_step Σ) (dfuel o) o.
  Definition ddrive (o : occurrence dim) := drive (drain_step Σ) (canon Σ) (dfuel o) o.

  Lemma ddrive_comp : forall o, computation_of (occ_step Σ) [o] (ddrive o).
  Proof.
    intro o. apply (drive_comp Σ (drain_step Σ) drain_mu (canon Σ) (drain_step_step Σ) (drain_step_mu Σ)
                      (fun o _ => canon_comp Σ o)). unfold dfuel. lia.
  Qed.

  Lemma dleaves_facts : forall o p, dinv o -> In p (dleaves o) ->
      dinv (fst p) /\ fst (fst p) = mainloop_res P /\ reach Σ [o] (fst p).
  Proof.
    intros o [o' k] Hinv Hp. unfold dleaves in Hp. simpl.
    assert (Hfuel : (drain_mu o < dfuel o)%nat) by (unfold dfuel; lia).
    assert (Hi : dinv o')
      by (apply (leaves_inv (drain_step Σ) drain_mu dinv (drain_step_mu Σ) drain_step_inv _ o o' k Hfuel Hinv Hp)).
    assert (Hn : drain_step Σ o' = None)
      by (apply (leaves_none (drain_step Σ) drain_mu (drain_step_mu Σ) _ o o' k Hfuel Hp)).
    split; [exact Hi | split; [apply (drain_leaf_mainloop o' Hi Hn) |]].
    apply (leaves_reach Σ (drain_step Σ) drain_mu (drain_step_step Σ) (drain_step_mu Σ) _ o o' k Hfuel Hp).
  Qed.

  (** The deficit of the whole drive converges to the mass the invariant
      does not credit on the virtual completion of its start. **)
  Lemma drain_accounting : forall o,
      dinv o ->
      seq_limit (fun n => deficit (term_part (ddrive o n)))
                (fst (trace (snd (snd o))) - post_ens Σ (mk_assertion θ C) (VC Σ o)).
  Proof.
    intros o Hinv.
    assert (Hfuel : (drain_mu o < dfuel o)%nat) by (unfold dfuel; lia).
    pose proof (leaves_VC Σ (drain_step Σ) drain_mu dinv (drain_step_mu Σ) drain_step_inv drain_step_VC
                  _ o Hfuel Hinv) as HVC.
    change (leaves (drain_step Σ) (dfuel o) o) with (dleaves o) in HVC.
    (* the leaves' virtual completions are their states *)
    assert (Hstates : flat_map (fun p => VC Σ (fst p)) (dleaves o) = map (fun p => snd (fst p)) (dleaves o)).
    { rewrite <- flat_map_single_map. apply flat_map_ext_in. intros p Hp.
      destruct (dleaves_facts o p Hinv Hp) as (_ & Hml & _).
      transitivity (VC Σ (mainloop_res P, snd (fst p)));
        [f_equal; rewrite <- Hml; apply surjective_pairing | apply VC_mainloop]. }
    rewrite Hstates in HVC.
    (* pointwise: deficit of the drive is the shifted sum *)
    apply (lub_ext (fun n => Rsum (fun p => if (snd p <=? n)%nat
                                            then deficit (term_part (canon Σ (fst p) (n - snd p))) else 0)
                                  (dleaves o))).
    { intro n. unfold ddrive.
      rewrite (deficit_perm _ _ (drive_term (drain_step Σ) drain_mu (canon Σ) (drain_step_mu Σ)
                                   (drain_step_live Σ) _ o n Hfuel)).
      change (leaves (drain_step Σ) (dfuel o) o) with (dleaves o).
      rewrite deficit_flat_map. apply Rsum_ext_in. intros p _. unfold shifted.
      destruct (snd p <=? n)%nat; [reflexivity | symmetry; apply deficit_nil]. }
    eapply seq_limit_eq.
    - apply lub_sum. intros p Hp.
      destruct (dleaves_facts o p Hinv Hp) as (Hi & Hml & _).
      pose proof (leaf_deficit (fst p) (canon Σ (fst p)) (proj1 Hi) Hml (canon_comp Σ (fst p))) as Hd.
      split.
      + apply (shifted_nondecr (fun m => deficit (term_part (canon Σ (fst p) m))) (snd p));
          [apply (deficit_nondecr _ _ (proj1 Hi) (canon_comp Σ (fst p)))
          | apply (deficit_term_nonneg _ _ (proj1 Hi) (canon_comp Σ (fst p)))].
      + apply (lub_shift (fun m => deficit (term_part (canon Σ (fst p) m))) _ (snd p));
          [apply (deficit_nondecr _ _ (proj1 Hi) (canon_comp Σ (fst p)))
          | apply (deficit_term_nonneg _ _ (proj1 Hi) (canon_comp Σ (fst p))) | exact Hd].
    - rewrite Rsum_minus.
      pose proof (run_trace Σ (pend (fst o)) (snd o) Hwf (proj2 (proj2 (proj1 Hinv)))) as Hrt.
      change (run Σ (pend (fst o)) (snd o)) with (VC Σ o) in Hrt.
      rewrite <- Hrt, <- (re_trace_perm _ _ HVC), <- (post_ens_perm _ _ _ _ HVC).
      change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
      rewrite post_ens_Rsum, !Rsum_map. reflexivity.
  Qed.

  (** ** Fact 1: the initialization premise **)
  Lemma init_valid_den : valid_den Σ Γ (init_block P) (mk_assertion θ C).
  Proof.
    intros s ρ Hok Hφ Hdef.
    set (o0 := (prog_res P, (s, ρ)) : occurrence dim).
    assert (Hinv0 : dinv o0) by (split; [apply initial_inv; exact Hok | apply shape_prog_res]).
    pose proof (ddrive_comp o0) as Hcomp.
    pose proof (drain_accounting o0 Hinv0) as Hacc.
    destruct (lub_exists (fun n => post_ens Σ Δ (term_part (ddrive o0 n)))
                (ex_intro _ _ (comp_of_post_bound Σ P Δ o0 _ Hwf Hwfp (proj1 Hinv0) HΔ Hcomp))) as [l Hl].
    destruct (lub_exists (fun n => re_trace (term_part (ddrive o0 n)))
                (ex_intro _ _ (comp_of_trace_bound Σ P o0 _ Hwf Hwfp (proj1 Hinv0) Hcomp))) as [t Ht].
    pose proof (Hvalid s ρ Hok Hφ Hdef (fun n => term_part (ddrive o0 n))
                  (ex_intro _ (ddrive o0) (conj Hcomp (fun n => eq_refl))) l (fst (trace ρ) - t) Hl
                  (ex_intro _ t (conj Ht eq_refl))) as Hle.
    assert (Hsum : seq_limit (fun n => re_trace (term_part (ddrive o0 n)))
                     (l + (fst (trace (snd (snd o0))) - post_ens Σ (mk_assertion θ C) (VC Σ o0)))).
    { apply (lub_ext (fun n => post_ens Σ Δ (term_part (ddrive o0 n)) + deficit (term_part (ddrive o0 n))));
        [intro n; unfold deficit; lra |].
      apply lub_plus; [apply (comp_of_post_nondecr Σ P Δ _ _ Hwf Hwfp (proj1 Hinv0) (wf_nonneg Σ Δ HΔ) Hcomp)
                      | apply (deficit_nondecr _ _ (proj1 Hinv0) Hcomp) | exact Hl | exact Hacc]. }
    pose proof (lub_unique _ _ _ Ht Hsum) as Htl.
    unfold VC in Htl. unfold o0 in Htl. simpl in Htl. rewrite pend_prog_res, run_seq_all in Htl.
    unfold init_block. lra.
  Qed.

  (** ** Fact 2: the communication premises **)
  Lemma mainloop_inv : forall τ (η : qstate dim), qstate_ok η -> occ_inv Σ P (mainloop_res P, (τ, η)).
  Proof.
    intros τ η Hok. split; [unfold mainloop_res; simpl; apply length_map | split; [| exact Hok]].
    intros k T HT. simpl in HT. unfold mainloop_res in HT. rewrite nth_error_map in HT.
    destruct (nth_error P k) as [Sk |] eqn:HSk; [| discriminate]. injection HT as <-.
    exists Sk. split; [exact HSk | split; [reflexivity |]].
    split; [| split]; intros z Hz; simpl in Hz; contradiction.
  Qed.

  Lemma comm_valid_den : forall i j bra brb x e,
      matching_pair P i j bra brb x e ->
      valid_den Σ (mk_assertion (pair_guard θ bra brb) C) (comm_block bra brb x e) (mk_assertion θ C).
  Proof.
    intros i j bra brb x e Hm.
    inversion Hm as [i0 j0 Si Sj a b bra0 brb0 x0 e0 Hij HSi HSj Ha Hb Heff]; subst.
    intros τ η Hok Hg Hdef.
    assert (Hne : P <> []) by apply Hwfp.
    unfold holds, pair_guard in Hg. cbn [classical_part formula_holds] in Hg.
    apply andb_true_iff in Hg as [Hθ Hg]. apply andb_true_iff in Hg as [Hga Hgb].
    set (o := (mainloop_res P, (τ, η)) : occurrence dim).
    set (D1 := set_nth (set_nth (mainloop_res P) i (pr_loop (r_more (br_body bra)) (p_loop Si)))
                       j (pr_loop (r_more (br_body brb)) (p_loop Sj))).
    set (o1 := (D1, (τ ⟪ x ↦ eval Σ τ e ⟫, η)) : occurrence dim).
    assert (Hstep : Σ ⊳ ‹ fst o, snd o › ⇝ [o1]).
    { apply (Communicate Σ (mainloop_res P) i j (p_loop Si) (p_loop Sj) a b bra brb x e τ η);
        try assumption; try (apply mainloop_res_nth; assumption). lia. }
    pose proof (mainloop_inv τ η Hok) as Hinv.
    assert (Hinv1 : dinv o1).
    { split.
      - pose proof (comp_step_inv Σ P _ _ _ Hwf Hwfp Hinv Hstep) as Hc. inversion Hc. assumption.
      - unfold o1, D1. simpl. apply (shape_set_nth P _ j ↓ (p_loop Sj)).
        + apply (shape_set_nth P _ i ↓ (p_loop Si)); [apply shape_mainloop | apply mainloop_res_nth; exact HSi].
        + rewrite nth_error_set_nth_neq by lia. apply mainloop_res_nth. exact HSj. }
    (* the composite computation from o *)
    set (π := fun n => match n with 0%nat => [o] | S n' => ddrive o1 n' end).
    assert (Hcomp : mainloop_computation Σ P (τ, η) π).
    { split; [reflexivity |]. intros [| n].
      - simpl. unfold ddrive.
        rewrite (drive_0 Σ (drain_step Σ) drain_mu (canon Σ) (fun o _ => canon_comp Σ o) _ o1)
          by (unfold dfuel; lia).
        exists [[o1]]. split; [constructor; [apply adv_step; exact Hstep | constructor] | reflexivity].
      - apply (proj2 (ddrive_comp o1) n). }
    pose proof (drain_accounting o1 Hinv1) as Hacc.
    (* limits of the composite *)
    destruct (lub_exists (fun n => post_ens Σ Δ (term_part (π n)))
                (ex_intro _ _ (comp_of_post_bound Σ P Δ o π Hwf Hwfp Hinv HΔ Hcomp))) as [l Hl].
    destruct (lub_exists (fun n => re_trace (term_part (π n)))
                (ex_intro _ _ (comp_of_trace_bound Σ P o π Hwf Hwfp Hinv Hcomp))) as [t Ht].
    pose proof (H36 τ η Hok π Hcomp l (fst (trace η) - t) Hl (ex_intro _ t (conj Ht eq_refl))) as H.
    assert (Hdef_π : seq_limit (fun n => deficit (term_part (π n)))
                       (fst (trace η) - post_ens Σ (mk_assertion θ C) (VC Σ o1))).
    { apply (lub_ext (fun n => if (1 <=? n)%nat then deficit (term_part (ddrive o1 (n - 1))) else 0)).
      - intros [| n]; simpl.
        + unfold o. rewrite term_part_single. simpl. rewrite (mainloop_not_terminated P Hne).
          symmetry. apply deficit_nil.
        + rewrite Nat.sub_0_r. reflexivity.
      - apply (lub_shift (fun m => deficit (term_part (ddrive o1 m))) _ 1%nat);
          [apply (deficit_nondecr _ _ (proj1 Hinv1) (ddrive_comp o1))
          | apply (deficit_term_nonneg _ _ (proj1 Hinv1) (ddrive_comp o1)) | exact Hacc]. }
    assert (Hsum : seq_limit (fun n => re_trace (term_part (π n)))
                     (l + (fst (trace η) - post_ens Σ (mk_assertion θ C) (VC Σ o1)))).
    { apply (lub_ext (fun n => post_ens Σ Δ (term_part (π n)) + deficit (term_part (π n))));
        [intro n; unfold deficit; lra |].
      apply lub_plus; [apply (comp_of_post_nondecr Σ P Δ _ _ Hwf Hwfp Hinv (wf_nonneg Σ Δ HΔ) Hcomp)
                      | apply (deficit_nondecr _ _ Hinv Hcomp) | exact Hl | exact Hdef_π]. }
    pose proof (lub_unique _ _ _ Ht Hsum) as Htl.
    (* VC o1 is the communication block run on (τ, η) *)
    assert (HVC : post_ens Σ (mk_assertion θ C) (VC Σ o1)
                  = post_ens Σ (mk_assertion θ C) (denote1 Σ (comm_block bra brb x e) (τ, η))).
    { apply post_ens_perm.
      eapply Permutation_trans.
      { apply (VC_communicate Σ P (mainloop_res P) i j (p_loop Si) (p_loop Sj) bra brb x e τ η Hwf
                 (proj1 (proj2 Hwfp)) Hsep Hinv ltac:(lia) (mainloop_res_nth P i Si HSi)
                 (mainloop_res_nth P j Sj HSj) (nth_error_In _ _ Ha) (nth_error_In _ _ Hb) Heff). }
      rewrite VC_mainloop. simpl. rewrite app_nil_r. apply Permutation_refl. }
    (* the precondition's expectation is the invariant's *)
    assert (Hpre : expectation Σ (mk_assertion (pair_guard θ bra brb) C) (τ, η)
                   = expectation Σ (mk_assertion θ C) (τ, η)).
    { rewrite !expectation_eq. unfold pair_guard. cbn [classical_part quantum_part formula_holds].
      rewrite Hθ, Hga, Hgb. reflexivity. }
    rewrite Hpre, <- HVC. lra.
  Qed.

  (** ** Fact 3: at TERM the invariant is the postcondition **)
  Lemma term_value : forall τ (η : qstate dim),
      qstate_ok η -> holds Σ τ θ -> formula_holds Σ τ (term_formula P) = true ->
      expectation Σ (mk_assertion θ C) (τ, η) = expectation Σ Δ (τ, η).
  Proof.
    intros τ η Hok Hθ Hterm.
    set (o := (mainloop_res P, (τ, η)) : occurrence dim).
    set (fuel := S (exit_mu o)).
    set (π := drive (exit_step Σ) (canon Σ) fuel o).
    assert (Hfuel : (exit_mu o < fuel)%nat) by (unfold fuel; lia).
    assert (Hcomp : mainloop_computation Σ P (τ, η) π).
    { apply (drive_comp Σ (exit_step Σ) exit_mu (canon Σ) (exit_step_step Σ) (exit_step_mu Σ)
               (fun o _ => canon_comp Σ o) fuel o Hfuel). }
    assert (Hinv0 : exit_inv P (τ, η) o) by (split; [reflexivity | apply exit_inv_mainloop]).
    destruct (leaves_single (exit_step Σ) (exit_step_single Σ) fuel o) as [[oT k] Hlv].
    assert (HinT : In (oT, k) (leaves (exit_step Σ) fuel o)) by (rewrite Hlv; left; reflexivity).
    assert (HinvT : exit_inv P (τ, η) oT)
      by (apply (leaves_inv (exit_step Σ) exit_mu (exit_inv P (τ, η)) (exit_step_mu Σ) (exit_step_inv Σ P (τ, η))
                  fuel o oT k Hfuel Hinv0 HinT)).
    assert (HT : dres_terminated_b (fst oT) = true).
    { apply (exit_leaf_terminated Σ P τ η oT HinvT Hterm).
      apply (leaves_none (exit_step Σ) exit_mu (exit_step_mu Σ) fuel o oT k Hfuel HinT). }
    assert (Hterm_n : forall n, term_part (π n) = if (k <=? n)%nat then [(τ, η)] else []).
    { intro n.
      pose proof (drive_term (exit_step Σ) exit_mu (canon Σ) (exit_step_mu Σ) (exit_step_live Σ) fuel o n Hfuel) as Hp.
      rewrite Hlv in Hp. simpl in Hp. rewrite app_nil_r in Hp. unfold shifted in Hp. simpl in Hp.
      rewrite (canon_terminated Σ oT HT) in Hp. rewrite term_part_single, HT, (proj1 HinvT) in Hp.
      destruct (k <=? n)%nat.
      - apply Permutation_length_1_inv. apply Permutation_sym. exact Hp.
      - apply Permutation_nil. apply Permutation_sym. exact Hp. }
    pose proof (H36 τ η Hok π Hcomp (expectation Σ Δ (τ, η)) 0) as H.
    rewrite H; [lra | |].
    - unfold post_limit.
      apply (lub_ext (fun n => if (k <=? n)%nat then expectation Σ Δ (τ, η) else 0)).
      + intro n. rewrite Hterm_n. destruct (k <=? n)%nat; [rewrite post_ens_single; reflexivity | reflexivity].
      + apply (lub_shift (fun _ => expectation Σ Δ (τ, η)));
          [intro; lra | intro; apply (wf_nonneg Σ Δ HΔ τ η Hok) | apply lub_const].
    - exists (fst (trace η)). split; [| lra].
      apply (lub_ext (fun n => if (k <=? n)%nat then fst (trace η) else 0)).
      + intro n. rewrite Hterm_n. destruct (k <=? n)%nat; [unfold re_trace; simpl; lra | reflexivity].
      + apply (lub_shift (fun _ => fst (trace η)));
          [intro; lra | intro; apply trace_nonneg_ok; exact Hok | apply lub_const].
  Qed.
End Facts.
