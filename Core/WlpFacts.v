(** * WlpFacts — weakest preconditions of sequential quantum programs and
      Lemma A.15, completeness for sequential quantum programs (Section
      5.5, Appendix A.7: Lemmas A.14 and A.15).

    Part 1 holds the matrix facts behind Lemma A.14: the Löwner order is a
    preorder compatible with sums, and it is recovered from traces against
    quantum states.  Part 2 shows that the predicate transformers of
    Figure 4 carry effects to effects, so every precondition the
    sequential rules produce is a cq-assertion.  Part 3 constructs the
    (unique) computation of a sequential quantum program and turns
    Definition 4.1 back into the denotational inequality (4) of Appendix
    A.1, the converse of [valid_den_par].  Part 4 defines wlp(S, Δ)
    syntactically, from the formers of the assertion language, and proves
    both claims of Lemma A.15 from it, so that condition (i) of an
    expressive cq-assertion language is not needed. **)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Reals.Reals Lra Lia Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum CauchySchwarz.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts.
Import ListNotations.

Local Open Scope R_scope.

(* The hypothesis [fixed_outcomes] (one outcome set per measurement
   symbol) is defined in Semantics.v. *)

(** ****************************************************************** **)
(** * Part 1 — The Löwner order                                         **)
(** ****************************************************************** **)

Lemma lowner_refl : forall {n} (X : Square n), X ⊑ X.
Proof.
  intros n X. unfold lowner.
  replace (X .+ (- C1) .* X) with (@Zero n n)
    by (prep_matrix_equality; unfold Mplus, scale, Zero; lca).
  apply psd_zero.
Qed.

Lemma lowner_trans : forall {n} (X Y Z : Square n), X ⊑ Y -> Y ⊑ Z -> X ⊑ Z.
Proof.
  intros n X Y Z H1 H2. unfold lowner in *.
  replace (Z .+ (- C1) .* X) with ((Z .+ (- C1) .* Y) .+ (Y .+ (- C1) .* X))
    by (prep_matrix_equality; unfold Mplus, scale; lca).
  apply psd_plus; assumption.
Qed.

Lemma lowner_plus : forall {n} (A B C D : Square n), A ⊑ B -> C ⊑ D -> A .+ C ⊑ B .+ D.
Proof.
  intros n A B C D H1 H2. unfold lowner in *.
  replace ((B .+ D) .+ (- C1) .* (A .+ C)) with ((B .+ (- C1) .* A) .+ (D .+ (- C1) .* C))
    by (prep_matrix_equality; unfold Mplus, scale; lca).
  apply psd_plus; assumption.
Qed.

Lemma lowner_zero_l : forall {n} (B : Square n), positive_semidefinite B -> Zero ⊑ B.
Proof. intros n B HB. unfold lowner. rewrite Mscale_0_r, Mplus_0_r. exact HB. Qed.

Lemma psd_I : forall n, positive_semidefinite (I n).
Proof.
  intros n z Hz. rewrite Mmult_1_r by (apply WF_adjoint; exact Hz).
  apply Rle_ge. exact (inner_product_ge_0 z).
Qed.

Lemma is_effect_zero : forall dim, @is_effect dim Zero.
Proof. intro dim. split; [apply psd_zero | apply lowner_zero_l; apply psd_I]. Qed.

Lemma psd_congr : forall {n} (K X : Square n),
    WF_Matrix K -> positive_semidefinite X -> positive_semidefinite (K† × X × K).
Proof.
  intros n K X HK HX.
  pose proof (super_psd (K†) X (WF_adjoint _ HK) HX) as H. unfold super in H.
  rewrite adjoint_involutive in H. exact H.
Qed.

Lemma lowner_congr : forall {n} (K X Y : Square n),
    WF_Matrix K -> X ⊑ Y -> K† × X × K ⊑ K† × Y × K.
Proof.
  intros n K X Y HK H. unfold lowner in *.
  replace (K† × Y × K .+ (- C1) .* (K† × X × K)) with (K† × (Y .+ (- C1) .* X) × K).
  - apply psd_congr; assumption.
  - rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, Mscale_mult_dist_r, Mscale_mult_dist_l.
    reflexivity.
Qed.

(** A Kraus operator with K†K ≤ I carries effects to effects. **)
Lemma effect_dual : forall {dim} (K X : Square (2 ^ dim)),
    WF_Matrix K -> K† × K ⊑ I (2 ^ dim) -> is_effect X -> is_effect (dual K X).
Proof.
  intros dim K X HK HKI [HX1 HX2]. unfold dual. split.
  - apply psd_congr; assumption.
  - apply (lowner_trans _ (K† × I (2 ^ dim) × K)).
    + apply lowner_congr; assumption.
    + rewrite Mmult_1_r by (apply WF_adjoint; exact HK). exact HKI.
Qed.

Lemma effect_plus_zero_r : forall {dim} (X : Square (2 ^ dim)), is_effect X -> is_effect (X .+ Zero).
Proof. intros dim X H. rewrite Mplus_0_r. exact H. Qed.

Lemma effect_plus_zero_l : forall {dim} (X : Square (2 ^ dim)), is_effect X -> is_effect (Zero .+ X).
Proof. intros dim X H. rewrite Mplus_0_l. exact H. Qed.

(** ** Lemma A.14, the matrix core: the Löwner order from traces
    "For σ ⊨ φ both σ(A) and σ(W) are well-defined and tr(⟦A⟧_σ ρ) ≤
    tr(⟦W⟧_σ ρ) for every ρ ≥ 0, which is ⟦A⟧_σ ≤ ⟦W⟧_σ."  The quantum
    state used for a vector z is zz†/(1 + z†z), a state of trace at most
    one whatever the norm of z. **)

Lemma trace_vec : forall {n} (X : Square n) (z : Vector n),
    trace (X × (z × z†)) = (z† × X × z) O O.
Proof.
  intros n X z. rewrite <- Mmult_assoc, trace_mmult_comm. unfold trace. simpl.
  rewrite Mmult_assoc. lca.
Qed.

Lemma fst_real_mult : forall (c : R) (w : C), fst (RtoC c * w)%C = c * fst w.
Proof. intros c [a b]. simpl. lra. Qed.

Lemma vec_state_ok : forall {dim} (z : Vector (2 ^ dim)),
    WF_Matrix z ->
    qstate_ok (RtoC (/ (1 + fst (⟨ z, z ⟩))) .* (z × z†)).
Proof.
  intros dim z Hz.
  pose proof (inner_product_ge_0 z) as Hpos.
  set (t := fst (⟨ z, z ⟩)) in *.
  assert (Hc : 0 < / (1 + t)) by (apply Rinv_0_lt_compat; lra).
  split; [| split; [| split]].
  - apply WF_scale. apply WF_mult; [exact Hz | apply WF_adjoint; exact Hz].
  - rewrite Mscale_adj, Mmult_adjoint, adjoint_involutive. f_equal. unfold Cconj. simpl.
    apply c_proj_eq; simpl; lra.
  - intros w Hw. rewrite Mscale_mult_dist_r, Mscale_mult_dist_l.
    unfold scale. rewrite fst_real_mult.
    apply Rle_ge. apply Rmult_le_pos; [lra |].
    apply Rge_le. apply (positive_semidefinite_AAadjoint z w Hw).
  - rewrite trace_mult_dist, fst_real_mult, trace_mmult_comm.
    unfold trace. simpl. unfold t, inner_product in *.
    set (u := fst ((z† × z) 0%nat 0%nat)) in *.
    apply Rmult_le_reg_l with (r := 1 + u); [lra |].
    rewrite <- Rmult_assoc, Rinv_r by lra. lra.
Qed.

Lemma lowner_of_traces : forall {dim} (X Y : Square (2 ^ dim)),
    (forall ρ : qstate dim, qstate_ok ρ -> fst (trace (X × ρ)) <= fst (trace (Y × ρ))) ->
    X ⊑ Y.
Proof.
  intros dim X Y H. unfold lowner. intros z Hz.
  pose proof (vec_state_ok z Hz) as Hok.
  specialize (H _ Hok).
  rewrite !Mscale_mult_dist_r, !trace_mult_dist, !fst_real_mult, !trace_vec in H.
  pose proof (inner_product_ge_0 z) as Hpos.
  set (t := fst (⟨ z, z ⟩)) in *.
  assert (Hc : 0 < / (1 + t)) by (apply Rinv_0_lt_compat; lra).
  assert (Hle : fst ((z† × X × z) O O) <= fst ((z† × Y × z) O O)).
  { apply Rmult_le_reg_l with (r := / (1 + t)); [exact Hc | exact H]. }
  replace (z† × (Y .+ (- C1) .* X) × z) with (z† × Y × z .+ (- C1) .* (z† × X × z))
    by (rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, Mscale_mult_dist_r, Mscale_mult_dist_l;
        reflexivity).
  unfold Mplus, scale. rewrite fst_Cplus, fst_Cn1_mult. lra.
Qed.

(** ****************************************************************** **)
(** * Part 2 — The transformers of Figure 4 preserve effects            **)
(** ****************************************************************** **)

Lemma is_qpred_cond : forall {dim} (Σ : interp dim) p (A : qpred dim),
    is_qpred Σ A -> is_qpred Σ (q_cond p A).
Proof.
  intros dim Σ p A HA s X HX. simpl in HX.
  destruct (formula_holds Σ s p).
  - destruct (qpred_denote Σ s A) as [Y |] eqn:HY; injection HX as <-;
      [apply (HA s Y HY) | apply is_effect_zero].
  - injection HX as <-. apply is_effect_zero.
Qed.

Lemma is_qpred_gate : forall {dim} (Σ : interp dim) U ts qs (A : qpred dim),
    wf_interp Σ -> is_qpred Σ A -> is_qpred Σ (q_gate U ts qs A).
Proof.
  intros dim Σ U ts qs A Hwf HA s X HX. simpl in HX.
  destruct (qpred_denote Σ s A) as [Y |] eqn:HY; [| discriminate].
  injection HX as <-.
  pose proof (wf_interp_unitary Σ Hwf U (map (eval Σ s) ts) (resolve_regs Σ s qs)) as HU.
  apply effect_dual; [apply HU | apply unitary_le_I; exact HU | apply (HA s Y HY)].
Qed.

Lemma is_qpred_init : forall {dim} (Σ : interp dim) q (A : qpred dim),
    wf_interp Σ -> is_qpred Σ A -> is_qpred Σ (q_init q A).
Proof.
  intros dim Σ q A Hwf HA s X HX. simpl in HX.
  destruct (qpred_denote Σ s A) as [Y |] eqn:HY; [| discriminate].
  injection HX as <-. destruct (HA s Y HY) as [HY1 HY2].
  pose proof (wf_interp_pos Σ Hwf (resolve_reg Σ s q)) as Hp.
  unfold init_dual, dual. split.
  - apply psd_plus; apply psd_congr; try apply WF_init_kraus; assumption.
  - rewrite <- (init_kraus_complete dim (reg_pos Σ s q) Hp).
    apply lowner_plus;
      (eapply lowner_trans;
       [apply lowner_congr; [apply WF_init_kraus | exact HY2]
       | rewrite Mmult_1_r by (apply WF_adjoint, WF_init_kraus); apply lowner_refl]).
Qed.

Lemma outcome_index_lt : forall v k m, outcome_index v k = Some m -> (m < k)%nat.
Proof.
  intros [b | z | r] k m H; simpl in H; try discriminate.
  destruct (andb (Z.leb 0 z) (Z.ltb z (Z.of_nat k))) eqn:E; [| discriminate].
  injection H as <-. apply andb_true_iff in E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma is_qpred_meas : forall {dim} (Σ : interp dim) M y qs (A : qpred dim),
    wf_interp Σ -> is_qpred Σ A -> is_qpred Σ (q_meas M y qs A).
Proof.
  intros dim Σ M y qs A Hwf HA s X HX. simpl in HX.
  destruct (qpred_denote Σ s A) as [Y |] eqn:HY; [| discriminate].
  destruct (outcome_index (eval Σ s y) (m_count (meas_of Σ s M qs))) as [m |] eqn:Hm; [| discriminate].
  injection HX as <-.
  destruct (wf_interp_meas Σ Hwf M (resolve_regs Σ s qs)) as [Hcomp HWF].
  apply effect_dual; [apply HWF | | apply (HA s Y HY)].
  apply meas_op_le_I; [exact Hcomp |]. unfold m_outcomes. apply in_seq.
  pose proof (outcome_index_lt _ _ _ Hm). unfold meas_of in *. lia.
Qed.

(** ****************************************************************** **)
(** * Part 3 — The computation of a sequential quantum program, and Definition 4.1    **)
(** ****************************************************************** **)

(** "The sequential rules of Figure 2(a) are functions on ensembles" (Appendix
    A.1): the function. **)
Fixpoint local_step_fun {dim} (Σ : interp dim) (L : lblock) (E : ensemble dim) : local_config dim :=
  match L with
  | l_skip          => {|| ↓, E ||}
  | l_assign x e    => {|| ↓, map (fun '(s, ρ) => (s ⟪ x ↦ eval Σ s e ⟫, ρ)) E ||}
  | l_init q        => {|| ↓, map (fun '(s, ρ) => (s, apply_init (reg_pos Σ s q) ρ)) E ||}
  | l_ugate U ts qs => {|| ↓, map (fun '(s, ρ) => (s, apply_unitary (gate_op Σ s U ts qs) ρ)) E ||}
  | l_meas x M qs   =>
      {|| ↓, flat_map (fun '(s, ρ) =>
                map (fun m => (s ⟪ x ↦ outcome_val m ⟫, apply_meas (meas_of Σ s M qs) m ρ))
                    (m_outcomes (meas_of Σ s M qs))) E ||}
  | l_seq L1 L2     => map (fun c => (residual_seq (fst c) L2, snd c)) (local_step_fun Σ L1 E)
  | l_if b L1 L0    =>
      {|| r_more L1, ensemble_filter (fun s => evalb Σ s b) E ||}
      ⊎ {|| r_more L0, ensemble_filter (fun s => negb (evalb Σ s b)) E ||}
  end.

Lemma local_step_fun_step : forall {dim} (Σ : interp dim) L E,
    Σ ⊳ ‹ L, E › →ₗ local_step_fun Σ L E.
Proof.
  intros dim Σ L; induction L; intro E; simpl.
  - apply Semantics.Skip.
  - apply Semantics.Assign.
  - apply Semantics.Init.
  - apply Semantics.Unitary.
  - apply Semantics.Meas.
  - apply Semantics.Seq. apply IHL1.
  - apply Semantics.Cond.
Qed.

(** One round of the computation of a block, and the computation. **)
Definition locc_adv {dim} (Σ : interp dim) (o : loccurrence dim) : list (loccurrence dim) :=
  match fst o with
  | r_done   => [o]
  | r_more L => lungroup (local_step_fun Σ L [snd o])
  end.

Definition lround {dim} (Σ : interp dim) (G : list (loccurrence dim)) : list (loccurrence dim) :=
  concat (map (locc_adv Σ) G).

Definition lcomp {dim} (Σ : interp dim) (L : lblock) (st : cqstate dim) (n : nat)
  : list (loccurrence dim) :=
  Nat.iter n (lround Σ) [(r_more L, st)].

Lemma lround_round : forall {dim} (Σ : interp dim) G, round_of (locc_step Σ) G (lround Σ G).
Proof.
  intros dim Σ G. exists (map (locc_adv Σ) G). split; [| reflexivity].
  induction G as [| o G IH]; [constructor |]. simpl. constructor; [| exact IH].
  unfold locc_adv. destruct o as [[| L] st]; simpl.
  - apply adv_stay. intros (H & L & Gl & HL & _). discriminate HL.
  - apply adv_step. exists L, (local_step_fun Σ L [st]). split; [reflexivity |].
    split; [apply local_step_fun_step | reflexivity].
Qed.

Lemma lcomp_computation : forall {dim} (Σ : interp dim) L st, lcomputation Σ L st (lcomp Σ L st).
Proof.
  intros dim Σ L st. split; [reflexivity |]. intro n. apply lround_round.
Qed.

(** Definition 4.1 for a sequential quantum program, read back as Eq. (4) of Appendix
    A.1: the converse of [valid_den_par]. **)
Lemma re_trace_perm : forall {dim} (E E' : ensemble dim), Permutation E E' -> re_trace E = re_trace E'.
Proof.
  intros dim E E' H. change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  apply Rsum_perm. exact H.
Qed.

Lemma valid_par_den : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> nonneg_assertion Σ Δ ->
    seq_valid_par Σ Γ L Δ -> valid_den Σ Γ L Δ.
Proof.
  intros dim Σ Γ L Δ Hwf Hnn H s ρ Hok Hφ Hdef.
  pose proof (lcomp_computation Σ L (s, ρ)) as Hc.
  set (π := lcomp Σ L (s, ρ)) in *.
  set (c := post_ens Σ Δ (denote1 Σ L (s, ρ))).
  pose proof (denote1_ok Σ L (s, ρ) Hwf Hok) as HE. unfold ens_ok in HE.
  (* every partial terminated part is bounded by the final one *)
  assert (Hbound : forall n, post_ens Σ Δ (lterm_part (π n)) <= c).
  { intro n. destruct (lterm_part_sub Σ (π n)) as [rest Hp].
    pose proof (lcomputation_denote Σ L (s, ρ) π Hc n) as Hd.
    unfold c. rewrite !post_ens_Rsum. rewrite <- (Rsum_perm _ _ _ Hd).
    apply (Rsum_sub_le _ _ rest _ Hp). intros [s' ρ'] Hst'. apply Hnn.
    rewrite Forall_forall in HE. apply (HE (s', ρ')). eapply Permutation_in; [exact Hd | exact Hst']. }
  destruct (lub_exists (fun n => post_ens Σ Δ (lterm_part (π n))) (ex_intro _ c Hbound)) as [l Hl].
  destruct (lub_exists (fun n => re_trace (lterm_part (π n)))
              (ex_intro _ (fst (trace ρ)) (block_terms_trace_le Σ L (s, ρ) π Hwf Hok Hc))) as [t Ht].
  specialize (H s ρ Hok Hφ Hdef (fun n => lterm_part (π n))
                (ex_intro _ π (conj Hc (fun n => eq_refl))) l (fst (trace ρ) - t) Hl
                (ex_intro _ t (conj Ht eq_refl))).
  assert (Hl_le : l <= c) by (apply (lub_least _ _ _ Hl); exact Hbound).
  assert (Ht_ge : fst (trace ρ) <= t).
  { pose proof (lub_upper _ _ Ht (lsize L)) as Hup. cbv beta in Hup.
    rewrite (re_trace_perm _ _ (block_terms_final Σ L (s, ρ) π Hc)) in Hup.
    rewrite (denote1_trace Σ L (s, ρ) Hwf Hok) in Hup. exact Hup. }
  unfold c in *. lra.
Qed.

(** ****************************************************************** **)
(** * Part 4 — wlp(L, Δ), Lemma A.15, and completeness for sequential quantum programs            **)
(** ****************************************************************** **)

(** ** The weakest precondition, from the formers of the assertion language
    Condition (i) of Section 5.5 asks for a quantum predicate formula W
    with V_(true,W)(σ, ρ) = Post_Δ(⟦L⟧(σ, ρ)).  The proof of Lemma A.15
    builds one from Δ with the transformers of Figure 4, [φ]·B, and sums,
    which are all formers of [qpred], so W exists here outright. **)

(** "well-defined in every state" **)
Definition qdefined {dim} (Σ : interp dim) (A : qpred dim) : Prop :=
  forall s, exists X, qpred_denote Σ s A = Some X.

(** T_M as a list, m written as the expression m **)
Definition n_out {dim} (Σ : interp dim) (M : msym) : nat := m_count (i_mm Σ M []).
Definition outs {dim} (Σ : interp dim) (M : msym) : list nat := seq 0 (n_out Σ M).
Definition out_val (m : nat) : expr := e_val (outcome_val m).

(** W_m = [ψ[m/x]] · F_M(m)[q̄](B[m/x]) **)
Definition wlp_meas1 {dim} (Δ : assertion dim) (x : var) (M : msym) (qs : list reg) (m : nat)
  : qpred dim :=
  q_cond (formula_subst (classical_part Δ) x (out_val m))
         (q_meas M (out_val m) qs (qpred_subst (quantum_part Δ) x (out_val m))).

Fixpoint wlp {dim} (Σ : interp dim) (L : lblock) (Δ : assertion dim) : qpred dim :=
  match L with
  | l_skip          => q_cond (classical_part Δ) (quantum_part Δ)
  | l_assign x e    => q_cond (formula_subst (classical_part Δ) x e)
                              (qpred_subst (quantum_part Δ) x e)
  | l_init q        => q_cond (classical_part Δ) (q_init q (quantum_part Δ))
  | l_ugate U ts qs => q_cond (classical_part Δ) (q_gate U ts qs (quantum_part Δ))
  | l_meas x M qs   => qsum (map (wlp_meas1 Δ x M qs) (outs Σ M))
  | l_seq L1 L2     => wlp Σ L1 (mk_assertion f_true (wlp Σ L2 Δ))
  | l_if b L1 L0    => q_add (q_cond (f_bexp b) (wlp Σ L1 Δ))
                             (q_cond (f_not (f_bexp b)) (wlp Σ L0 Δ))
  end.

(** ** Expectations of the formers **)

Lemma expectation_true : forall {dim} (Σ : interp dim) (W : qpred dim) s (ρ : qstate dim),
    expectation Σ (mk_assertion f_true W) (s, ρ)
    = match qpred_denote Σ s W with Some X => fst (trace (X × ρ)) | None => 0 end.
Proof. intros. rewrite expectation_eq. reflexivity. Qed.

Lemma trace_zero_l : forall {n} (ρ : Square n), fst (trace (@Zero n n × ρ)) = 0.
Proof. intros. rewrite Mmult_0_l, trace_0_r. reflexivity. Qed.

(** (33): (φ, B) ≡_V (true, [φ]·B) **)
Lemma expectation_cond : forall {dim} (Σ : interp dim) p (A : qpred dim) s (ρ : qstate dim),
    expectation Σ (mk_assertion f_true (q_cond p A)) (s, ρ) = expectation Σ (mk_assertion p A) (s, ρ).
Proof.
  intros. rewrite expectation_true, expectation_eq. cbn [classical_part quantum_part qpred_denote].
  destruct (formula_holds Σ s p).
  - destruct (qpred_denote Σ s A); [reflexivity | apply trace_zero_l].
  - apply trace_zero_l.
Qed.

Lemma qcond_defined : forall {dim} (Σ : interp dim) p (A : qpred dim) s,
    exists X, qpred_denote Σ s (q_cond p A) = Some X.
Proof.
  intros. cbn [qpred_denote]. destruct (formula_holds Σ s p).
  - destruct (qpred_denote Σ s A); eexists; reflexivity.
  - eexists; reflexivity.
Qed.

Lemma trace_init_dual : forall {dim} p (X : Square (2 ^ dim)) (ρ : qstate dim),
    trace (init_dual p X × ρ) = trace (X × apply_init p ρ).
Proof.
  intros. unfold init_dual, apply_init.
  rewrite Mmult_plus_distr_r, trace_plus_dist, !trace_dual, Mmult_plus_distr_l, trace_plus_dist.
  reflexivity.
Qed.

Lemma outcome_index_val : forall m k, (m < k)%nat -> outcome_index (outcome_val m) k = Some m.
Proof.
  intros m k H. unfold outcome_index, outcome_val.
  replace (andb (Z.leb 0 (Z.of_nat m)) (Z.ltb (Z.of_nat m) (Z.of_nat k))) with true.
  - rewrite Nat2Z.id. reflexivity.
  - symmetry. apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia].
Qed.

Lemma qsum_denote_map : forall {dim} (Σ : interp dim) s {A : Type} (f : A -> qpred dim) (l : list A),
    (forall a, In a l -> exists X, qpred_denote Σ s (f a) = Some X) ->
    exists Xs, Forall2 (fun a Xi => qpred_denote Σ s (f a) = Some Xi) l Xs
               /\ qpred_denote Σ s (qsum (map f l)) = Some (fold_right Mplus Zero Xs).
Proof.
  intros dim Σ s A f l; induction l as [| a l IH]; intro H.
  - exists []. split; [constructor | reflexivity].
  - destruct (H a (or_introl eq_refl)) as [X HX].
    destruct IH as (Xs & HF & HS); [intros b Hb; apply H; right; exact Hb |].
    exists (X :: Xs). split; [constructor; assumption |].
    unfold qsum in *. simpl. rewrite HX, HS. reflexivity.
Qed.

Lemma Rsum_Forall2 : forall {A B} (f : A -> R) (g : B -> R) (l : list A) (l' : list B),
    Forall2 (fun a b => f a = g b) l l' -> Rsum f l = Rsum g l'.
Proof.
  intros A B f g l l' H; induction H; [reflexivity |]. rewrite !Rsum_cons, H, IHForall2. reflexivity.
Qed.

Lemma Forall2_impl_in : forall {A B} (R R' : A -> B -> Prop) (l : list A) (l' : list B),
    Forall2 R l l' -> (forall a b, In a l -> In b l' -> R a b -> R' a b) -> Forall2 R' l l'.
Proof.
  intros A B R R' l l' H; induction H; intro HI; constructor.
  - apply HI; [left; reflexivity | left; reflexivity | assumption].
  - apply IHForall2. intros a b Ha Hb. apply HI; right; assumption.
Qed.

Lemma Forall2_flip_map : forall {A B C} (P : A -> B -> Prop) (Q : B -> C -> Prop) (g : A -> C)
    (l : list A) (Xs : list B),
    Forall2 P l Xs -> (forall a X, In a l -> P a X -> Q X (g a)) -> Forall2 Q Xs (map g l).
Proof.
  intros A B C P Q g l Xs H; induction H; intro HQ; simpl; constructor.
  - apply HQ; [left; reflexivity | assumption].
  - apply IHForall2. intros a X Ha. apply HQ. right. exact Ha.
Qed.

Lemma Forall2_fst : forall {A B} (P : A -> Prop) (Q : A -> B -> Prop) (l : list A) (l' : list B),
    Forall2 (fun a b => P a /\ Q a b) l l' -> Forall P l.
Proof. intros A B P Q l l' H; induction H; constructor; [apply H | exact IHForall2]. Qed.

Lemma Forall2_snd : forall {A B} (P : A -> Prop) (Q : A -> B -> Prop) (l : list A) (l' : list B),
    Forall2 (fun a b => P a /\ Q a b) l l' -> Forall2 Q l l'.
Proof. intros A B P Q l l' H; induction H; constructor; [apply H | exact IHForall2]. Qed.

Lemma outs_outcomes : forall {dim} (Σ : interp dim) M s qs,
    fixed_outcomes Σ -> m_outcomes (meas_of Σ s M qs) = outs Σ M.
Proof.
  intros dim Σ M s qs Hfix. unfold m_outcomes, outs, n_out, meas_of.
  rewrite (Hfix M (resolve_regs Σ s qs) []). reflexivity.
Qed.

(** V_(true, W_m)(σ, ρ) = V_Δ(σ[x ↦ m], M_m ρ M_m†) **)
Lemma wlp_meas1_value : forall {dim} (Σ : interp dim) (Δ : assertion dim) x M qs m s (ρ : qstate dim) Xi,
    (m < m_count (meas_of Σ s M qs))%nat ->
    qpred_denote Σ s (wlp_meas1 Δ x M qs m) = Some Xi ->
    fst (trace (Xi × ρ))
    = expectation Σ Δ (s ⟪ x ↦ outcome_val m ⟫, apply_meas (meas_of Σ s M qs) m ρ).
Proof.
  intros dim Σ Δ x M qs m s ρ Xi Hlt HXi.
  unfold wlp_meas1 in HXi. cbn [qpred_denote] in HXi.
  rewrite formula_holds_subst, qpred_denote_subst in HXi.
  change (eval Σ s (out_val m)) with (outcome_val m) in HXi.
  rewrite (outcome_index_val m _ Hlt) in HXi.
  rewrite expectation_eq.
  destruct (formula_holds Σ (s ⟪ x ↦ outcome_val m ⟫) (classical_part Δ)).
  - destruct (qpred_denote Σ (s ⟪ x ↦ outcome_val m ⟫) (quantum_part Δ)) as [B' |];
      injection HXi as <-; [| apply trace_zero_l].
    unfold apply_meas. rewrite trace_dual. reflexivity.
  - injection HXi as <-. apply trace_zero_l.
Qed.

(** ** wlp is the weakest precondition: V_(true, wlp(L,Δ))(σ, ρ) = Post_Δ(⟦L⟧(σ, ρ)) **)
Lemma wlp_sound : forall {dim} (Σ : interp dim) L Δ s (ρ : qstate dim),
    fixed_outcomes Σ ->
    expectation Σ (mk_assertion f_true (wlp Σ L Δ)) (s, ρ) = post_ens Σ Δ (denote1 Σ L (s, ρ)).
Proof.
  intros dim Σ L; induction L as [| x e | q | U ts qs | x M qs | L1 IH1 L2 IH2 | b L1 IH1 L0 IH0];
    intros Δ s ρ Hfix; cbn [wlp denote1 fst snd].
  - rewrite expectation_cond, post_ens_single. destruct Δ; reflexivity.
  - rewrite expectation_cond, post_ens_single.
    change (mk_assertion (formula_subst (classical_part Δ) x e) (qpred_subst (quantum_part Δ) x e))
      with (assertion_subst Δ x e).
    rewrite expectation_subst. reflexivity.
  - rewrite expectation_cond, post_ens_single, !expectation_eq.
    cbn [classical_part quantum_part qpred_denote].
    destruct (formula_holds Σ s (classical_part Δ)); [| reflexivity].
    destruct (qpred_denote Σ s (quantum_part Δ)) as [X |]; [| reflexivity].
    rewrite trace_init_dual. reflexivity.
  - rewrite expectation_cond, post_ens_single, !expectation_eq.
    cbn [classical_part quantum_part qpred_denote].
    destruct (formula_holds Σ s (classical_part Δ)); [| reflexivity].
    destruct (qpred_denote Σ s (quantum_part Δ)) as [X |]; [| reflexivity].
    unfold apply_unitary. rewrite trace_dual. reflexivity.
  - rewrite (outs_outcomes Σ M s qs Hfix), expectation_true.
    destruct (qsum_denote_map Σ s (wlp_meas1 Δ x M qs) (outs Σ M)) as (Xs & HF & HS);
      [intros m _; apply qcond_defined |].
    rewrite HS, trace_fold_plus, post_ens_Rsum, Rsum_map. symmetry.
    apply Rsum_Forall2.
    apply (Forall2_impl_in _ _ _ _ HF). intros m Xi Hm _ HXi.
    symmetry. apply wlp_meas1_value; [| exact HXi].
    rewrite <- (outs_outcomes Σ M s qs Hfix) in Hm. unfold m_outcomes in Hm. apply in_seq in Hm. lia.
  - rewrite IH1 by exact Hfix. rewrite !post_ens_Rsum, Rsum_flat_map.
    apply Rsum_ext_in. intros [s' ρ'] _. rewrite <- post_ens_Rsum. apply IH2. exact Hfix.
  - rewrite expectation_true. cbn [qpred_denote formula_holds].
    specialize (IH1 Δ s ρ Hfix). specialize (IH0 Δ s ρ Hfix).
    rewrite expectation_true in IH1, IH0.
    destruct (evalb Σ s b); cbn [negb].
    + destruct (qpred_denote Σ s (wlp Σ L1 Δ)) as [X |].
      * rewrite Mplus_0_r. exact IH1.
      * rewrite Mplus_0_r, trace_zero_l. exact IH1.
    + destruct (qpred_denote Σ s (wlp Σ L0 Δ)) as [X |].
      * rewrite Mplus_0_l. exact IH0.
      * rewrite Mplus_0_l, trace_zero_l. exact IH0.
Qed.

(** ** wlp is a quantum predicate formula, well-defined in every state **)

Lemma fold_lowner : forall {n} (Xs Ys : list (Square n)),
    Forall2 (fun X Y => X ⊑ Y) Xs Ys -> fold_right Mplus Zero Xs ⊑ fold_right Mplus Zero Ys.
Proof.
  intros n Xs Ys H; induction H; simpl; [apply lowner_refl | apply lowner_plus; assumption].
Qed.

Lemma fold_psd : forall {n} (Xs : list (Square n)),
    Forall positive_semidefinite Xs -> positive_semidefinite (fold_right Mplus Zero Xs).
Proof.
  intros n Xs H; induction H; simpl; [apply psd_zero | apply psd_plus; assumption].
Qed.

Lemma meas_sum_fold : forall {dim} (M : measurement dim) l,
    meas_sum M l = fold_right Mplus Zero (map (fun m => (m_op M m)† × m_op M m) l).
Proof.
  intros dim M l. unfold meas_sum. induction l as [| m l IH]; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma is_qpred_meas_sum : forall {dim} (Σ : interp dim) (Δ : assertion dim) x M qs,
    wf_interp Σ -> fixed_outcomes Σ -> is_qpred Σ (quantum_part Δ) ->
    is_qpred Σ (qsum (map (wlp_meas1 Δ x M qs) (outs Σ M))).
Proof.
  intros dim Σ Δ x M qs Hwf Hfix HΔ s X HX.
  destruct (qsum_denote_map Σ s (wlp_meas1 Δ x M qs) (outs Σ M)) as (Xs & HF & HS);
    [intros m _; apply qcond_defined |].
  rewrite HS in HX. injection HX as <-.
  destruct (wf_interp_meas Σ Hwf M (resolve_regs Σ s qs)) as [Hcomp HWF].
  change (i_mm Σ M (resolve_regs Σ s qs)) with (meas_of Σ s M qs) in Hcomp, HWF.
  pose proof (outs_outcomes Σ M s qs Hfix) as Houts.
  assert (Hpair : Forall2 (fun Xi Y => positive_semidefinite Xi /\ Xi ⊑ Y) Xs
                    (map (fun m => (m_op (meas_of Σ s M qs) m)† × m_op (meas_of Σ s M qs) m) (outs Σ M))).
  { apply (Forall2_flip_map _ _ _ _ _ HF). intros m Xi Hm HXi.
    assert (Hlt : (m < m_count (meas_of Σ s M qs))%nat)
      by (rewrite <- Houts in Hm; unfold m_outcomes in Hm; apply in_seq in Hm; lia).
    unfold wlp_meas1 in HXi. cbn [qpred_denote] in HXi.
    rewrite qpred_denote_subst in HXi.
    change (eval Σ s (out_val m)) with (outcome_val m) in HXi.
    rewrite (outcome_index_val m _ Hlt) in HXi.
    destruct (formula_holds Σ s (formula_subst (classical_part Δ) x (out_val m))).
    - destruct (qpred_denote Σ (s ⟪ x ↦ outcome_val m ⟫) (quantum_part Δ)) as [B' |] eqn:HB;
        injection HXi as <-.
      + destruct (HΔ _ _ HB) as [HB1 HB2]. unfold dual. split; [apply psd_congr; [apply HWF | exact HB1] |].
        eapply lowner_trans; [apply lowner_congr; [apply HWF | exact HB2] |].
        rewrite Mmult_1_r by (apply WF_adjoint, HWF). apply lowner_refl.
      + split; [apply psd_zero | apply lowner_zero_l; apply psd_adjoint_mult].
    - injection HXi as <-. split; [apply psd_zero | apply lowner_zero_l; apply psd_adjoint_mult]. }
  split.
  - apply fold_psd. apply (Forall2_fst _ _ _ _ Hpair).
  - eapply lowner_trans; [apply fold_lowner; apply (Forall2_snd _ _ _ _ Hpair) |].
    rewrite <- meas_sum_fold, <- Houts. unfold meas_complete in Hcomp. unfold meas_sum.
    rewrite Hcomp. apply lowner_refl.
Qed.

Lemma wlp_effect : forall {dim} (Σ : interp dim) L Δ,
    wf_interp Σ -> fixed_outcomes Σ -> is_qpred Σ (quantum_part Δ) -> is_qpred Σ (wlp Σ L Δ).
Proof.
  intros dim Σ L; induction L as [| x e | q | U ts qs | x M qs | L1 IH1 L2 IH2 | b L1 IH1 L0 IH0];
    intros Δ Hwf Hfix HΔ; cbn [wlp].
  - apply is_qpred_cond. exact HΔ.
  - apply is_qpred_cond. intros s X HX. rewrite qpred_denote_subst in HX. apply (HΔ _ _ HX).
  - apply is_qpred_cond. apply is_qpred_init; assumption.
  - apply is_qpred_cond. apply is_qpred_gate; assumption.
  - apply is_qpred_meas_sum; assumption.
  - apply IH1; [assumption | assumption |]. apply IH2; assumption.
  - intros s X HX. cbn [qpred_denote formula_holds] in HX.
    destruct (evalb Σ s b); cbn [negb] in HX.
    + destruct (qpred_denote Σ s (wlp Σ L1 Δ)) as [X1 |] eqn:H1; injection HX as <-.
      * apply effect_plus_zero_r. apply (IH1 Δ Hwf Hfix HΔ s X1 H1).
      * apply effect_plus_zero_r. apply is_effect_zero.
    + destruct (qpred_denote Σ s (wlp Σ L0 Δ)) as [X0 |] eqn:H0; injection HX as <-.
      * apply effect_plus_zero_l. apply (IH0 Δ Hwf Hfix HΔ s X0 H0).
      * apply effect_plus_zero_l. apply is_effect_zero.
Qed.

Lemma wlp_defined : forall {dim} (Σ : interp dim) L Δ, qdefined Σ (wlp Σ L Δ).
Proof.
  intros dim Σ L; induction L as [| x e | q | U ts qs | x M qs | L1 IH1 L2 IH2 | b L1 IH1 L0 IH0];
    intros Δ s; cbn [wlp]; try apply qcond_defined.
  - destruct (qsum_denote_map Σ s (wlp_meas1 Δ x M qs) (outs Σ M)) as (Xs & _ & HS);
      [intros m _; apply qcond_defined |]. eexists. exact HS.
  - apply IH1.
  - cbn [qpred_denote].
    destruct (qcond_defined Σ (f_bexp b) (wlp Σ L1 Δ) s) as [X1 H1].
    destruct (qcond_defined Σ (f_not (f_bexp b)) (wlp Σ L0 Δ) s) as [X0 H0].
    cbn [qpred_denote] in H1, H0. rewrite H1, H0. eexists. reflexivity.
Qed.

(** ** Helpers for the derivations **)

Lemma quant_equiv_refl : forall {dim} (Σ : interp dim) Γ, Γ ≡V[Σ] Γ.
Proof. intros dim Σ Γ s ρ _. reflexivity. Qed.

Lemma quant_equiv_sym : forall {dim} (Σ : interp dim) Γ Δ, Γ ≡V[Σ] Δ -> Δ ≡V[Σ] Γ.
Proof. intros dim Σ Γ Δ H s ρ Hok. symmetry. apply H. exact Hok. Qed.

Lemma entails_refl : forall {dim} (Σ : interp dim) Γ, Γ ⊨[Σ] Γ.
Proof.
  intros dim Σ Γ. split; [tauto | split; [tauto |]].
  intros s X Y _ HX HY. rewrite HX in HY. injection HY as <-. apply lowner_refl.
Qed.

(** (φ, A) ≡_V (true, [φ]·A) **)
Lemma cond_equiv : forall {dim} (Σ : interp dim) p (A : qpred dim),
    mk_assertion p A ≡V[Σ] mk_assertion f_true (q_cond p A).
Proof. intros dim Σ p A s ρ _. symmetry. apply expectation_cond. Qed.

Lemma fold_max_bound : forall (l : list nat) x, In x l -> (x <= fold_right Nat.max 0%nat l)%nat.
Proof.
  intro l; induction l as [| a l IH]; intros x Hx; simpl in *; [contradiction |].
  destruct Hx as [-> | Hx]; [lia | specialize (IH x Hx); lia].
Qed.

Lemma fresh_var : forall (l : list var), exists y, ~ In y l.
Proof.
  intro l. exists (S (fold_right Nat.max 0%nat l)). intro H.
  pose proof (fold_max_bound l _ H). lia.
Qed.

Lemma fconj_all : forall {dim} (Σ : interp dim) s (ps : list formula),
    (forall p, In p ps -> formula_holds Σ s p = true) -> formula_holds Σ s (fconj ps) = true.
Proof.
  intros dim Σ s ps H; induction ps as [| p ps IH]; simpl; [reflexivity |].
  apply andb_true_iff. split; [apply H; left; reflexivity | apply IH; intros q Hq; apply H; right; exact Hq].
Qed.

Lemma fconj_holds_in : forall {dim} (Σ : interp dim) s (ps : list formula) p,
    formula_holds Σ s (fconj ps) = true -> In p ps -> formula_holds Σ s p = true.
Proof.
  intros dim Σ s ps p H Hp; induction ps as [| q ps IH]; simpl in *; [contradiction |].
  apply andb_true_iff in H as [Hq Hps]. destruct Hp as [-> | Hp]; [exact Hq | apply IH; assumption].
Qed.

Lemma fdisj_holds_in : forall {dim} (Σ : interp dim) s (ps : list formula),
    formula_holds Σ s (fdisj ps) = true -> exists p, In p ps /\ formula_holds Σ s p = true.
Proof.
  intros dim Σ s ps; induction ps as [| p ps IH]; simpl; intro H; [discriminate |].
  apply orb_true_iff in H as [H | H].
  - exists p. auto.
  - destruct (IH H) as (q & Hq & Hq'). exists q. auto.
Qed.

(** ** The Meas case of Lemma A.15
    Meas with a fresh y and Aux-Subst with v = m give, for each outcome m,
      ⊢ {(ψ[m/x], F_M(m)[q̄](B[m/x]))} x := M[q̄] {(ψ ∧ x = m, B)},
    and the postconditions must be mutually exclusive for Branch-Accum.
    Σ decides x = m standardly on integers only, and a state may hold a
    non-integer in x, so the classical part fed to Meas carries the
    conjuncts ¬(x = m') for the other outcomes m': they are true after the
    measurement, since x then holds the integer m, and they make the
    postconditions exclusive outright. **)

Definition x_is (x : var) (m : nat) : formula := f_eq (e_var x) (out_val m).

Definition others_not (x : var) (m : nat) (ms : list nat) : formula :=
  fconj (map (fun m' => f_not (x_is x m')) (filter (fun m' => negb (Nat.eqb m' m)) ms)).

Definition meas_phi {dim} (Δ : assertion dim) (x : var) (m : nat) (ms : list nat) : formula :=
  f_and (classical_part Δ) (others_not x m ms).

Definition meas_psi {dim} (Δ : assertion dim) (x : var) (m : nat) (ms : list nat) : formula :=
  f_and (meas_phi Δ x m ms) (x_is x m).

Lemma evalb_var_int : forall {dim} (Σ : interp dim) s x a b,
    standard_rels Σ -> s x = v_int a ->
    evalb Σ s (b_eq (e_var x) (e_val (v_int b))) = Z.eqb a b.
Proof. intros dim Σ s x a b (Heq & _) Hx. simpl. rewrite Hx. apply Heq. Qed.

Lemma others_not_holds : forall {dim} (Σ : interp dim) s x m ms,
    standard_rels Σ -> s x = outcome_val m -> formula_holds Σ s (others_not x m ms) = true.
Proof.
  intros dim Σ s x m ms Hstd Hx. unfold others_not. apply fconj_all.
  intros p Hp. apply in_map_iff in Hp as (m' & <- & Hm'). apply filter_In in Hm' as [_ Hne].
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  unfold x_is, f_eq, out_val, outcome_val in *. cbn [formula_holds].
  rewrite (evalb_var_int Σ s x (Z.of_nat m) (Z.of_nat m') Hstd Hx).
  apply negb_true_iff. apply Z.eqb_neq. lia.
Qed.

Lemma others_not_vars : forall x m ms z, In z (formula_vars (others_not x m ms)) -> z = x.
Proof.
  intros x m ms z H. unfold others_not in H.
  induction (filter (fun m' => negb (Nat.eqb m' m)) ms) as [| m' l IH]; simpl in H; [contradiction |].
  destruct H as [<- | H]; [reflexivity | apply IH; exact H].
Qed.

Lemma meas_psi_exclusive : forall {dim} (Σ : interp dim) (Δ : assertion dim) x m m' ms,
    In m' ms -> m <> m' -> exclusive Σ (meas_psi Δ x m ms) (meas_psi Δ x m' ms).
Proof.
  intros dim Σ Δ x m m' ms Hin Hne s [H1 H2]. unfold holds, meas_psi, meas_phi in *.
  cbn [formula_holds] in H1, H2.
  apply andb_true_iff in H1 as [H1 _]. apply andb_true_iff in H1 as [_ Hoth].
  apply andb_true_iff in H2 as [_ Hxm'].
  assert (Hc : formula_holds Σ s (f_not (x_is x m')) = true).
  { apply (fconj_holds_in Σ s _ _ Hoth).
    apply (in_map (fun m'' => f_not (x_is x m'')) _ m'). apply filter_In.
    split; [exact Hin | apply negb_true_iff; apply Nat.eqb_neq; auto]. }
  cbn [formula_holds] in Hc. rewrite Hxm' in Hc. discriminate.
Qed.

(** The two Assert-Eq steps around Meas and Aux-Subst, for a fresh y. **)
Lemma meas_pre_equiv : forall {dim} (Σ : interp dim) (Δ : assertion dim) x M qs y m ms,
    standard_rels Σ ->
    ~ In y (assertion_vars Δ) -> y <> x -> ~ In y (regs_vars qs) ->
    assertion_subst (pre_meas (mk_assertion (meas_phi Δ x m ms) (quantum_part Δ)) x y M qs)
                    y (e_val (outcome_val m))
    ≡V[Σ] mk_assertion f_true (wlp_meas1 Δ x M qs m).
Proof.
  intros dim Σ Δ x M qs y m ms Hstd Hy Hyx Hyq s ρ _.
  rewrite expectation_subst. unfold wlp_meas1. rewrite expectation_cond.
  change (eval Σ s (e_val (outcome_val m))) with (outcome_val m).
  set (s1 := s ⟪ y ↦ outcome_val m ⟫).
  assert (Hy1 : ~ In y (formula_vars (classical_part Δ)))
    by (intro H; apply Hy; unfold assertion_vars; apply in_or_app; auto).
  assert (Hy2 : ~ In y (qpred_vars (quantum_part Δ)))
    by (intro H; apply Hy; unfold assertion_vars; apply in_or_app; auto).
  rewrite !expectation_eq. cbn [classical_part quantum_part pre_meas qpred_denote].
  rewrite !formula_holds_subst, !qpred_denote_subst.
  change (eval Σ s1 (e_var y)) with (s1 y).
  assert (Hs1y : s1 y = outcome_val m) by (unfold s1; apply store_update_eq).
  rewrite !Hs1y.
  change (eval Σ s (out_val m)) with (outcome_val m).
  (* the stores s1[x ↦ m] and s[x ↦ m] agree away from y *)
  assert (Hagree : forall z, z <> y -> (s1 ⟪ x ↦ outcome_val m ⟫) z = (s ⟪ x ↦ outcome_val m ⟫) z).
  { intros z Hz. unfold s1, store_update. destruct (Nat.eqb x z); [reflexivity |].
    destruct (Nat.eqb y z) eqn:E; [apply Nat.eqb_eq in E; congruence | reflexivity]. }
  cbn [formula_holds]. unfold meas_phi. cbn [formula_holds].
  rewrite (formula_holds_agree Σ (s1 ⟪ x ↦ outcome_val m ⟫) (s ⟪ x ↦ outcome_val m ⟫) (classical_part Δ))
    by (intros z Hz; apply Hagree; congruence).
  rewrite (others_not_holds Σ _ x m ms Hstd) by (unfold s1; apply store_update_eq).
  rewrite andb_true_r.
  rewrite (qpred_denote_agree Σ (s1 ⟪ x ↦ outcome_val m ⟫) (s ⟪ x ↦ outcome_val m ⟫) (quantum_part Δ))
    by (intros z Hz; apply Hagree; congruence).
  rewrite (meas_of_agree Σ s1 s M qs)
    by (intros z Hz; unfold s1; apply store_update_neq; congruence).
  reflexivity.
Qed.

Lemma meas_post_equiv : forall {dim} (Σ : interp dim) (Δ : assertion dim) x y m ms,
    ~ In y (assertion_vars Δ) -> y <> x ->
    assertion_subst (post_meas (mk_assertion (meas_phi Δ x m ms) (quantum_part Δ)) x y)
                    y (e_val (outcome_val m))
    ≡V[Σ] mk_assertion (meas_psi Δ x m ms) (quantum_part Δ).
Proof.
  intros dim Σ Δ x y m ms Hy Hyx s ρ _.
  rewrite expectation_subst.
  change (eval Σ s (e_val (outcome_val m))) with (outcome_val m).
  set (s1 := s ⟪ y ↦ outcome_val m ⟫).
  assert (Hy1 : ~ In y (formula_vars (classical_part Δ)))
    by (intro H; apply Hy; unfold assertion_vars; apply in_or_app; auto).
  assert (Hy2 : ~ In y (qpred_vars (quantum_part Δ)))
    by (intro H; apply Hy; unfold assertion_vars; apply in_or_app; auto).
  assert (Hagree : forall z, z <> y -> s1 z = s z)
    by (intros z Hz; unfold s1; apply store_update_neq; congruence).
  rewrite !expectation_eq. cbn [classical_part quantum_part post_meas].
  unfold meas_psi, meas_phi. cbn [formula_holds].
  rewrite (formula_holds_agree Σ s1 s (classical_part Δ)) by (intros z Hz; apply Hagree; congruence).
  rewrite (formula_holds_agree Σ s1 s (others_not x m ms))
    by (intros z Hz; apply Hagree; intro E; subst z; apply Hyx; apply (others_not_vars x m ms y Hz)).
  rewrite (qpred_denote_agree Σ s1 s (quantum_part Δ)) by (intros z Hz; apply Hagree; congruence).
  unfold x_is, f_eq, out_val. cbn [formula_holds].
  replace (evalb Σ s1 (b_eq (e_var x) (e_var y)))
    with (evalb Σ s (b_eq (e_var x) (e_val (outcome_val m)))); [reflexivity |].
  unfold evalb, b_eq. simpl. unfold s1. rewrite store_update_eq, store_update_neq by congruence.
  reflexivity.
Qed.

(** ** Lemma A.15, first claim:  ⊢ {wlp(S, Δ)} S {Δ} **)
Lemma wlp_derives : forall {dim} (Σ : interp dim) L Δ,
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ -> wf_assertion Σ Δ ->
    Σ ⊢ {{ mk_assertion f_true (wlp Σ L Δ) }} L {{ Δ }}.
Proof.
  intros dim Σ L; induction L as [| x e | q | U ts qs | x M qs | L1 IH1 L2 IH2 | b L1 IH1 L0 IH0];
    intros Δ Hwf Hstd Hfix HΔ; cbn [wlp].
  - (* skip *)
    apply (Assert_Eq Σ Δ _ Δ Δ); [apply Rules.Skip; exact HΔ | | apply quant_equiv_refl].
    destruct Δ. apply cond_equiv.
  - (* assign *)
    apply (Assert_Eq Σ (assertion_subst Δ x e) _ Δ Δ);
      [apply Rules.Assign; exact HΔ | | apply quant_equiv_refl].
    destruct Δ. apply cond_equiv.
  - (* init *)
    apply (Assert_Eq Σ (pre_init Δ q) _ Δ Δ); [apply Rules.Init; exact HΔ | | apply quant_equiv_refl].
    destruct Δ. apply cond_equiv.
  - (* unitary *)
    apply (Assert_Eq Σ (pre_unitary Δ U ts qs) _ Δ Δ);
      [apply Rules.Unitary; exact HΔ | | apply quant_equiv_refl].
    destruct Δ. apply cond_equiv.
  - (* meas *)
    destruct (fresh_var (assertion_vars Δ ++ x :: regs_vars qs)) as [y Hy].
    assert (Hy1 : ~ In y (assertion_vars Δ)) by (intro H; apply Hy; apply in_or_app; auto).
    assert (Hyx : y <> x) by (intro H; apply Hy; apply in_or_app; right; left; auto).
    assert (Hyq : ~ In y (regs_vars qs)) by (intro H; apply Hy; apply in_or_app; right; right; auto).
    set (ms := outs Σ M).
    set (fam := map (fun m => (wlp_meas1 Δ x M qs m, meas_psi Δ x m ms)) ms).
    assert (Hfst : map fst fam = map (wlp_meas1 Δ x M qs) ms) by (unfold fam; rewrite map_map; reflexivity).
    assert (Hprem : forall Ai ψi, In (Ai, ψi) fam ->
              Σ ⊢ {{ mk_assertion f_true Ai }} (l_meas x M qs)
                     {{ mk_assertion ψi (quantum_part Δ) }}).
    { intros Ai ψi Hin. unfold fam in Hin. apply in_map_iff in Hin as (m & Heq & Hm).
      injection Heq as <- <-.
      eapply Assert_Eq.
      - apply (Aux_Subst Σ
                 (pre_meas (mk_assertion (meas_phi Δ x m ms) (quantum_part Δ)) x y M qs)
                 (post_meas (mk_assertion (meas_phi Δ x m ms) (quantum_part Δ)) x y)
                 ((l_meas x M qs)) y (outcome_val m)).
        + simpl. intro H. apply in_app_or in H as [H | [H | []]]; [apply Hyq; exact H | auto].
        + apply Rules.Meas; [exact HΔ | | exact Hyx].
          intro H. unfold assertion_vars in H. cbn [classical_part quantum_part] in H.
          apply in_app_or in H as [H | H]; [| apply Hy1; unfold assertion_vars; apply in_or_app; auto].
          unfold meas_phi in H. cbn [formula_vars] in H. apply in_app_or in H as [H | H];
            [apply Hy1; unfold assertion_vars; apply in_or_app; auto | apply Hyx; apply (others_not_vars x m ms y H)].
      - apply meas_pre_equiv; assumption.
      - apply meas_post_equiv; assumption. }
    assert (Hexcl : forall i j Ai ψi Aj ψj, i <> j ->
              nth_error fam i = Some (Ai, ψi) -> nth_error fam j = Some (Aj, ψj) -> exclusive Σ ψi ψj).
    { intros i j Ai ψi Aj ψj Hij Hi Hj. unfold fam in Hi, Hj.
      rewrite nth_error_map in Hi, Hj.
      destruct (nth_error ms i) as [mi |] eqn:Hmi; [| discriminate].
      destruct (nth_error ms j) as [mj |] eqn:Hmj; [| discriminate].
      simpl in Hi, Hj. injection Hi as _ <-. injection Hj as _ <-.
      apply meas_psi_exclusive; [apply (nth_error_In ms j Hmj) |].
      intro E. subst mj. apply Hij.
      apply (proj1 (NoDup_nth_error ms) (seq_NoDup _ _) i j); [| congruence].
      apply nth_error_Some. rewrite Hmi. discriminate. }
    pose proof (Branch_Accum Σ f_true (quantum_part Δ) (l_meas x M qs) fam Hprem Hexcl) as Hba.
    rewrite Hfst in Hba. specialize (Hba (is_qpred_meas_sum Σ Δ x M qs Hwf Hfix HΔ)).
    apply (Conseq Σ _ (mk_assertion f_true (qsum (map (wlp_meas1 Δ x M qs) ms)))
                  (mk_assertion (fdisj (map snd fam)) (quantum_part Δ)) Δ _ HΔ);
      [apply entails_refl | exact Hba |].
    split; [| split].
    + intros s Hs. unfold holds in *. cbn [classical_part] in *.
      apply fdisj_holds_in in Hs as (p & Hp & Hp'). unfold fam in Hp. rewrite map_map in Hp.
      apply in_map_iff in Hp as (m & <- & _). unfold meas_psi, meas_phi in Hp'.
      cbn [formula_holds] in Hp'. apply andb_true_iff in Hp' as [Hp' _].
      apply andb_true_iff in Hp' as [Hp' _]. exact Hp'.
    + intros s _. unfold defined_in. cbn [quantum_part]. tauto.
    + intros s X Y _ HX HY. cbn [quantum_part] in *. rewrite HX in HY. injection HY as <-.
      apply lowner_refl.
  - (* seq *)
    apply (Seq Σ _ (mk_assertion f_true (wlp Σ L2 Δ)) Δ L1 L2).
    + apply IH1; [assumption | assumption | assumption |]. apply (wlp_effect Σ L2 Δ Hwf Hfix HΔ).
    + apply IH2; assumption.
  - (* if *)
    apply If.
    + apply (Conseq Σ _ (mk_assertion f_true (wlp Σ L1 Δ)) Δ Δ _ HΔ);
        [| apply IH1; assumption | apply entails_refl].
      split; [intros; reflexivity | split].
      * intros s _. unfold defined_in. cbn [quantum_part]. split; intros _; [apply wlp_defined |].
        destruct (qcond_defined Σ (f_bexp b) (wlp Σ L1 Δ) s) as [X1 H1].
        destruct (qcond_defined Σ (f_not (f_bexp b)) (wlp Σ L0 Δ) s) as [X0 H0].
        cbn [assertion_restrict quantum_part qpred_denote]. cbn [qpred_denote] in H1, H0.
        rewrite H1, H0. eexists. reflexivity.
      * intros s X Y Hs HX HY. cbn [assertion_restrict quantum_part classical_part] in *. unfold holds in Hs.
        cbn [formula_holds] in Hs. apply andb_true_iff in Hs as [_ Hb].
        change (evalb Σ s b = true) in Hb.
        cbn [qpred_denote formula_holds] in HX. rewrite Hb in HX. cbn [negb] in HX.
        rewrite HY in HX. injection HX as <-. rewrite Mplus_0_r. apply lowner_refl.
    + apply (Conseq Σ _ (mk_assertion f_true (wlp Σ L0 Δ)) Δ Δ _ HΔ);
        [| apply IH0; assumption | apply entails_refl].
      split; [intros; reflexivity | split].
      * intros s _. unfold defined_in. cbn [quantum_part]. split; intros _; [apply wlp_defined |].
        destruct (qcond_defined Σ (f_bexp b) (wlp Σ L1 Δ) s) as [X1 H1].
        destruct (qcond_defined Σ (f_not (f_bexp b)) (wlp Σ L0 Δ) s) as [X0 H0].
        cbn [assertion_restrict quantum_part qpred_denote]. cbn [qpred_denote] in H1, H0.
        rewrite H1, H0. eexists. reflexivity.
      * intros s X Y Hs HX HY. cbn [assertion_restrict quantum_part classical_part] in *. unfold holds in Hs.
        cbn [formula_holds] in Hs. apply andb_true_iff in Hs as [_ Hb].
        change (negb (evalb Σ s b) = true) in Hb. apply negb_true_iff in Hb.
        cbn [qpred_denote formula_holds] in HX. rewrite Hb in HX. cbn [negb] in HX.
        rewrite HY in HX. injection HX as <-. rewrite Mplus_0_l. apply lowner_refl.
Qed.

(** ** Lemma A.15, second claim, from the denotational inequality (4)
    "By (4), V_Γδ = V_Γ ≤ V_wlp(S,Δ) pointwise, so Γ^δ ⊨ wlp(S, Δ) by
    Lemma A.14.  Conseq with the first claim gives ⊢ {Γ^δ} S {Δ}, and
    Assert-Eq gives ⊢ {Γ} S {Δ}."  Here Γ^δ is (true, [φ]·A), which is
    defined in every state, so the formula δ_A of condition (iii) is not
    needed. **)
Lemma complete_block_den : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    wf_assertion Σ Δ -> valid_den Σ Γ L Δ ->
    Σ ⊢ {{ Γ }} L {{ Δ }}.
Proof.
  intros dim Σ Γ L Δ Hwf Hstd Hfix HΔ Hv.
  destruct Γ as [φ A].
  apply (Assert_Eq Σ (mk_assertion f_true (q_cond φ A)) (mk_assertion φ A) Δ Δ);
    [| apply quant_equiv_sym; apply cond_equiv | apply quant_equiv_refl].
  apply (Conseq Σ _ (mk_assertion f_true (wlp Σ L Δ)) Δ Δ _ HΔ);
    [| apply wlp_derives; assumption | apply entails_refl].
  split; [intros; reflexivity | split].
  - intros s _. unfold defined_in. cbn [quantum_part]. split; intros _;
      [apply wlp_defined | apply qcond_defined].
  - intros s X Y _ HX HY. cbn [quantum_part classical_part] in *.
    apply lowner_of_traces. intros ρ Hok.
    rewrite <- (expectation_defined Σ (mk_assertion f_true (q_cond φ A)) s ρ X eq_refl HX).
    rewrite <- (expectation_defined Σ (mk_assertion f_true (wlp Σ L Δ)) s ρ Y eq_refl HY).
    rewrite expectation_cond, (wlp_sound Σ L Δ s ρ Hfix).
    destruct (expectation_cases Σ (mk_assertion φ A) s ρ) as [[Hφ Hdef] | H0].
    + apply Hv; assumption.
    + rewrite H0. apply post_ens_nonneg; [apply wf_nonneg; exact HΔ | apply denote1_ok; assumption].
Qed.

(** Lemma A.15, second claim, as the paper states it: "Consequently,
    ⊨par {Γ} S {Δ} implies ⊢ {Γ} S {Δ} for every cq-assertion Γ."
    Definition 4.1 for a sequential quantum program is read back as (4) by
    [valid_par_den]; Δ is effect-valued as every cq-assertion of the paper
    is. **)
Theorem completeness_block : forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      wf_assertion Σ Δ ->
      seq_valid_par Σ Γ L Δ ->
      Σ ⊢ {{ Γ }} L {{ Δ }}.
Proof.
  intros dim Σ Hwf Hstd Hfix Γ Δ L HΔ Hv.
  apply complete_block_den; try assumption.
  apply valid_par_den; [exact Hwf | apply wf_nonneg; exact HΔ | exact Hv].
Qed.
