(** * Soundness — Theorem 5.1: every derivable triple is valid.

    "Theorem 5.1 (Soundness).  For every well-formed LocQHL program P and
    cq-assertions Γ, Δ, the following hold.
      (1) If ⊢ {Γ} P {Δ} then ⊨par {Γ} P {Δ}.
      (2) If ⊢tot {Γ} P {Δ} then ⊨tot {Γ} P {Δ}."

    The proof is by induction on the derivation, one induction for each
    judgment of Rules.v.  For a sequential quantum program the induction
    establishes the denotational form (4) of validity (SoundnessFacts.v),
    which Appendix A.1 turns into Definition 4.1 in both senses; for a
    program it establishes Definition 4.1 directly, the auxiliary rules
    through Configurations.v and the distributed rules through
    Distributed.v and DistributedTot.v, whose sequential premises come from
    the first induction. **)

From Stdlib Require Import Lists.List Reals.Reals Lra Lia Bool.Bool.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts
                                Configurations Distributed DistributedTot.
Import ListNotations.

Local Open Scope R_scope.

(** ** Every derivable postcondition has nonnegative expectation **)

Lemma fdisj_true_in : forall {dim} (Σ : interp dim) s (ps : list formula),
    formula_holds Σ s (fdisj ps) = true -> exists p, In p ps /\ formula_holds Σ s p = true.
Proof.
  intros dim Σ s ps; induction ps as [| p ps IH]; simpl; intro H; [discriminate |].
  apply orb_true_iff in H as [H | H].
  - exists p. auto.
  - destruct (IH H) as (q & Hq & Hq'). exists q. auto.
Qed.

Lemma seq_derives_post_nonneg : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> Σ ⊢ {{ Γ }} L {{ Δ }} -> nonneg_assertion Σ Δ.
Proof.
  intros dim Σ Γ L Δ Hwf H.
  induction H as [Γ x e HwfΓ | Γ U ts qs HwfΓ | Γ x M qs y HwfΓ Hy Hyx | Γ q HwfΓ | Γ HwfΓ
                  | Γ Δ Θ L1 L2 H1 IH1 H2 IH2 | Γ Δ b L1 L0 H1 IH1 H0 IH0
                  | Γ' Γ Δ Δ' L HwfΔ' Hpre H IH Hpost
                  | Γ Γ' Δ Δ' L H IH HΓ HΔ
                  | φ B L fam Hprem IHprem Hex Hq
                  | Γ Δ L y v Hy H IH].
  - apply wf_nonneg; exact HwfΓ.
  - apply wf_nonneg; exact HwfΓ.
  - apply wf_nonneg; exact HwfΓ.
  - apply wf_nonneg; exact HwfΓ.
  - apply wf_nonneg; exact HwfΓ.
  - exact IH2.
  - exact IH1.
  - apply wf_nonneg; exact HwfΔ'.
  - apply (nonneg_equiv Σ Δ Δ' HΔ IH).
  - intros s ρ Hok. rewrite expectation_eq. simpl.
    destruct (formula_holds Σ s (fdisj (map snd fam))) eqn:Hd; [| lra].
    destruct (fdisj_true_in Σ s _ Hd) as (ψ & Hin & Hψ).
    apply in_map_iff in Hin as ([Ai ψi] & <- & Hin). simpl in Hψ.
    pose proof (IHprem Ai ψi Hin s ρ Hok) as HV. rewrite expectation_eq in HV. simpl in HV.
    rewrite Hψ in HV. exact HV.
  - intros s ρ Hok. rewrite expectation_subst. apply IH. exact Hok.
Qed.

Lemma derives_post_nonneg : forall {dim} (Σ : interp dim) m Γ P Δ,
    wf_interp Σ -> Σ ⊢ m {{ Γ }} P {{ Δ }} -> nonneg_assertion Σ Δ.
Proof.
  intros dim Σ m Γ P Δ Hwf H.
  induction H as [Γ θ C P HwfΘ Hinit Hcomm
                  | Γ θ C P t ξ HwfΘ Hξ Ht Hterm Hinit Hcomm Hbnd
                  | m Γ' Γ Δ Δ' P HwfΔ' Hpre H IH Hpost
                  | m Γ Γ' Δ Δ' P H IH HΓ HΔ
                  | m Γ Δ P y v Hy H IH].
  - apply wf_nonneg; exact HwfΘ.
  - apply wf_nonneg; exact HwfΘ.
  - apply wf_nonneg; exact HwfΔ'.
  - apply (nonneg_equiv Σ Δ Δ' HΔ IH).
  - intros s ρ Hok. rewrite expectation_subst. apply IH. exact Hok.
Qed.

(** ** The two inductions **)

(** Sequential quantum programs: a derivation establishes the denotational
    form (4), V_Γ(σ, ρ) ≤ Post_Δ(⟦S⟧(σ, ρ)). **)
Lemma seq_derives_sound : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> standard_rels Σ ->
    Σ ⊢ {{ Γ }} L {{ Δ }} -> valid_den Σ Γ L Δ.
Proof.
  intros dim Σ Γ L Δ Hwf Hstd H.
  induction H as [Γ x e HwfΓ | Γ U ts qs HwfΓ | Γ x M qs y HwfΓ Hy Hyx | Γ q HwfΓ | Γ HwfΓ
                  | Γ Δ Θ L1 L2 H1 IH1 H2 IH2 | Γ Δ b L1 L0 H1 IH1 H0 IH0
                  | Γ' Γ Δ Δ' L HwfΔ' Hpre H IH Hpost
                  | Γ Γ' Δ Δ' L H IH HΓ HΔ
                  | φ B L fam Hprem IHprem Hex Hq
                  | Γ Δ L y v Hy H IH].
  - apply assign_den.
  - apply unitary_den.
  - apply meas_den; assumption.
  - apply init_den.
  - apply skip_den.
  - apply (seq_den Σ Γ Δ Θ L1 L2 Hwf); [| exact IH1 | exact IH2].
    exact (seq_derives_post_nonneg Σ Δ L2 Θ Hwf H2).
  - apply if_den; [exact IH1 | exact IH0].
  - exact (conseq_den Σ Γ' Γ Δ Δ' L Hwf (wf_nonneg Σ Δ' HwfΔ') Hpre IH Hpost).
  - exact (asserteq_den Σ Γ Γ' Δ Δ' L Hwf (seq_derives_post_nonneg Σ Γ L Δ Hwf H) IH HΓ HΔ).
  - apply (branch_den Σ φ B L fam Hwf); [| exact Hex].
    intros Ai ψi Hin. exact (IHprem Ai ψi Hin).
  - exact (auxsubst_den Σ Γ Δ L y v Hy IH).
Qed.

(** Programs: a derivation in the mode m establishes Definition 4.1 in the
    sense of m. **)
Lemma derives_sound : forall {dim} (Σ : interp dim) m Γ P Δ,
    wf_interp Σ -> standard_rels Σ ->
    Σ ⊢ m {{ Γ }} P {{ Δ }} -> well_formed P -> separated Σ P ->
    match m with
    | Par => Σ ⊨ₚ {{ Γ }} P {{ Δ }}
    | Tot => Σ ⊨ₜ {{ Γ }} P {{ Δ }}
    end.
Proof.
  intros dim Σ m Γ P Δ Hwf Hstd H.
  induction H as [Γ θ C P HwfΘ Hinit Hcomm
                  | Γ θ C P t ξ HwfΘ Hξ Ht Hterm Hinit Hcomm Hbnd
                  | m Γ' Γ Δ Δ' P HwfΔ' Hpre H IH Hpost
                  | m Γ Γ' Δ Δ' P H IH HΓ HΔ
                  | m Γ Δ P y v Hy H IH]; intros Hwfp Hsep.
  - exact (distributed_sound Σ P Γ θ C Hwf Hwfp Hsep HwfΘ
             (seq_derives_sound Σ _ _ _ Hwf Hstd Hinit)
             (fun i j bra brb x e Hm => seq_derives_sound Σ _ _ _ Hwf Hstd (Hcomm i j bra brb x e Hm))).
  - exact (distributed_tot_sound Σ P Γ θ C t ξ Hwf Hstd Hwfp Hsep HwfΘ Hξ Ht Hterm
             (seq_derives_sound Σ _ _ _ Hwf Hstd Hinit)
             (fun i j bra brb x e Hm => seq_derives_sound Σ _ _ _ Hwf Hstd (Hcomm i j bra brb x e Hm))
             (fun i j bra brb x e Hm => seq_derives_sound Σ _ _ _ Hwf Hstd (Hbnd i j bra brb x e Hm))).
  - destruct m.
    + exact (conseq_prog_par Σ P Γ' Γ Δ Δ' Hwf Hwfp (wf_nonneg Σ Δ' HwfΔ') Hpre (IH Hwfp Hsep) Hpost).
    + exact (conseq_prog_tot Σ P Γ' Γ Δ Δ' Hwf Hwfp (wf_nonneg Σ Δ' HwfΔ') Hpre (IH Hwfp Hsep) Hpost).
  - destruct m.
    + exact (asserteq_prog_par Σ P Γ Γ' Δ Δ' Hwf Hwfp (derives_post_nonneg Σ Par Γ P Δ Hwf H)
               (IH Hwfp Hsep) HΓ HΔ).
    + exact (asserteq_prog_tot Σ P Γ Γ' Δ Δ' Hwf Hwfp (derives_post_nonneg Σ Tot Γ P Δ Hwf H)
               (IH Hwfp Hsep) HΓ HΔ).
  - destruct m.
    + exact (auxsubst_prog_par Σ P Γ Δ y v Hwf Hwfp Hy (IH Hwfp Hsep)).
    + exact (auxsubst_prog_tot Σ P Γ Δ y v Hwf Hwfp Hy (IH Hwfp Hsep)).
Qed.

(** ** Theorem 5.1 **)

(** All four statements assume the structure Σ is as the paper describes
    it ([wf_interp]: unitaries, complete measurements, local operators) and
    that it reads the comparison symbols standardly ([standard_rels]): the
    postcondition x = y of Meas and the bound t = ξ, t < ξ of
    Distributed-tot are comparisons of integers.  For a program, Σ places
    the quantum variables of distinct processes at distinct positions
    ([separated]), as the paper assumes of every program. **)

(** Theorem 5.1 (1), sequential quantum programs **)
Theorem soundness_seq_par :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      Σ ⊢ {{ Γ }} L {{ Δ }} ->
      seq_valid_par Σ Γ L Δ.
Proof.
  intros dim Σ Hwf Hstd Γ Δ L H.
  apply valid_den_par; [exact Hwf | exact (seq_derives_sound Σ Γ L Δ Hwf Hstd H)].
Qed.

(** Theorem 5.1 (2), sequential quantum programs **)
Theorem soundness_seq_tot :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      Σ ⊢ {{ Γ }} L {{ Δ }} ->
      seq_valid_tot Σ Γ L Δ.
Proof.
  intros dim Σ Hwf Hstd Γ Δ L H.
  apply valid_den_tot; [exact Hwf | exact (seq_derives_sound Σ Γ L Δ Hwf Hstd H)].
Qed.

(** Theorem 5.1 (1), programs **)
Theorem soundness_par :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }} ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }}.
Proof.
  intros dim Σ Hwf Hstd Γ Δ P Hwfp Hsep H.
  exact (derives_sound Σ Par Γ P Δ Hwf Hstd H Hwfp Hsep).
Qed.

(** Theorem 5.1 (2), programs **)
Theorem soundness_tot :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P ->
      Σ ⊢ Tot {{ Γ }} P {{ Δ }} ->
      Σ ⊨ₜ {{ Γ }} P {{ Δ }}.
Proof.
  intros dim Σ Hwf Hstd Γ Δ P Hwfp Hsep H.
  exact (derives_sound Σ Tot Γ P Δ Hwf Hstd H Hwfp Hsep).
Qed.
