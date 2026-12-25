(** * SoundnessFacts — the assertion layer of the soundness proof.

    Part 1: what expectations depend on and how substitution acts on them
    (Appendix A.2), the bridge from entailment and the Löwner order to
    expectations, and the few facts about least upper bounds that the
    limits of Section 4.2 need.

    Part 2: validity of a triple over a sequential quantum program in denotational form,
      V_Γ(σ, ρ) ≤ Post_Δ(⟦L⟧(σ, ρ)),
    the soundness of the sequential rules and of the auxiliary rules for
    sequential quantum programs
    in that form (the soundness of QHL⁺ the paper appeals to), and the
    passage to Definition 4.1 through the computations of Appendix A.1. **)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From Stdlib Require Import Reals.Reals Lra ZArith Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation.
Import ListNotations.

Local Open Scope R_scope.
Local Open Scope matrix_scope.

(* [expectation] is unfolded only through [expectation_eq] below. *)
Arguments expectation {dim} Σ Γ st : simpl never.

(** ****************************************************************** **)
(** * Part 1 — Expectations                                             **)
(** ****************************************************************** **)

Lemma expectation_eq : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim),
    expectation Σ Γ (s, ρ)
    = if formula_holds Σ s (classical_part Γ)
      then match qpred_denote Σ s (quantum_part Γ) with
           | Some X => fst (trace (X × ρ))
           | None   => 0
           end
      else 0.
Proof. reflexivity. Qed.

(** ** Expectations depend only on the variables mentioned **)

Lemma formula_holds_agree : forall {dim} (Σ : interp dim) s s' p,
    (forall x, In x (formula_vars p) -> s x = s' x) ->
    formula_holds Σ s p = formula_holds Σ s' p.
Proof.
  intros dim Σ s s' p; induction p; intro H; simpl in *.
  - apply evalb_agree. exact H.
  - rewrite IHp; [reflexivity | exact H].
  - rewrite IHp1, IHp2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
  - rewrite IHp1, IHp2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
  - rewrite IHp1, IHp2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
Qed.

Lemma qpred_denote_agree : forall {dim} (Σ : interp dim) s s' (A : qpred dim),
    (forall x, In x (qpred_vars A) -> s x = s' x) ->
    qpred_denote Σ s A = qpred_denote Σ s' A.
Proof.
  intros dim Σ s s' A;
    induction A as [f es | | | A1 IH1 A2 IH2 | U ts qs A IH | q A IH | M y qs A IH | p A IH];
    intro H; simpl in *.
  - f_equal. apply map_ext_in. intros e He. apply eval_agree.
    intros x Hx. apply H. apply in_flat_map. exists e. auto.
  - reflexivity.
  - reflexivity.
  - rewrite IH1, IH2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
  - rewrite IH by (intros x Hx; apply H; apply in_or_app; right; apply in_or_app; auto).
    rewrite (gate_op_agree Σ s s' U ts qs); [reflexivity |].
    intros x Hx. apply H. apply in_app_or in Hx as [Hx | Hx]; apply in_or_app; auto.
    right; apply in_or_app; auto.
  - rewrite IH by (intros x Hx; apply H; apply in_or_app; auto).
    rewrite (reg_pos_agree Σ s s' q); [reflexivity |].
    intros x Hx. apply H. apply in_or_app. auto.
  - rewrite IH by (intros x Hx; apply H; apply in_or_app; right; apply in_or_app; auto).
    rewrite (meas_of_agree Σ s s' M qs)
      by (intros x Hx; apply H; apply in_or_app; right; apply in_or_app; auto).
    rewrite (eval_agree Σ s s' y) by (intros x Hx; apply H; apply in_or_app; auto).
    reflexivity.
  - rewrite IH by (intros x Hx; apply H; apply in_or_app; auto).
    rewrite (formula_holds_agree Σ s s' p) by (intros x Hx; apply H; apply in_or_app; auto).
    reflexivity.
Qed.

Lemma expectation_agree : forall {dim} (Σ : interp dim) Γ s s' (ρ : qstate dim),
    (forall x, In x (assertion_vars Γ) -> s x = s' x) ->
    expectation Σ Γ (s, ρ) = expectation Σ Γ (s', ρ).
Proof.
  intros dim Σ Γ s s' ρ H. rewrite !expectation_eq.
  rewrite (formula_holds_agree Σ s s' (classical_part Γ))
    by (intros x Hx; apply H; unfold assertion_vars; apply in_or_app; auto).
  rewrite (qpred_denote_agree Σ s s' (quantum_part Γ))
    by (intros x Hx; apply H; unfold assertion_vars; apply in_or_app; auto).
  reflexivity.
Qed.

Lemma formula_holds_update_notin : forall {dim} (Σ : interp dim) s y v p,
    ~ In y (formula_vars p) -> formula_holds Σ (s ⟪ y ↦ v ⟫) p = formula_holds Σ s p.
Proof. intros. symmetry. apply formula_holds_agree. apply update_agree. exact H. Qed.

Lemma qpred_denote_update_notin : forall {dim} (Σ : interp dim) s y v (A : qpred dim),
    ~ In y (qpred_vars A) -> qpred_denote Σ (s ⟪ y ↦ v ⟫) A = qpred_denote Σ s A.
Proof. intros. symmetry. apply qpred_denote_agree. apply update_agree. exact H. Qed.

Lemma expectation_update_notin : forall {dim} (Σ : interp dim) Γ s y v (ρ : qstate dim),
    ~ In y (assertion_vars Γ) -> expectation Σ Γ (s ⟪ y ↦ v ⟫, ρ) = expectation Σ Γ (s, ρ).
Proof. intros. symmetry. apply expectation_agree. apply update_agree. exact H. Qed.

(** ** Substitution (Appendix A.2): evaluating φ[t/x] at σ is evaluating φ
    at σ[x ↦ ⟦t⟧σ] **)

Fixpoint eval_expr_subst (fn : funsym -> list val -> val) (s : store) (x : var) (t e : expr)
    {struct e} :
    eval_expr fn s (expr_subst e x t) = eval_expr fn (s ⟪ x ↦ eval_expr fn s t ⟫) e.
Proof.
  destruct e as [v | y | f es]; simpl.
  - reflexivity.
  - unfold store_update. destruct (Nat.eqb x y); reflexivity.
  - f_equal. induction es as [| e0 es' IHes]; simpl; [reflexivity |].
    f_equal; [apply eval_expr_subst | exact IHes].
Qed.

Lemma eval_subst : forall {dim} (Σ : interp dim) s x t e,
    eval Σ s (expr_subst e x t) = eval Σ (s ⟪ x ↦ eval Σ s t ⟫) e.
Proof. intros. unfold eval. apply eval_expr_subst. Qed.

Lemma evalb_subst : forall {dim} (Σ : interp dim) s x t b,
    evalb Σ s (bexpr_subst b x t) = evalb Σ (s ⟪ x ↦ eval Σ s t ⟫) b.
Proof.
  intros dim Σ s x t b; induction b; simpl; try reflexivity.
  - f_equal. rewrite map_map. apply map_ext. intro e. apply eval_expr_subst.
  - rewrite IHb. reflexivity.
  - rewrite IHb1, IHb2. reflexivity.
  - rewrite IHb1, IHb2. reflexivity.
Qed.

Lemma formula_holds_subst : forall {dim} (Σ : interp dim) s x t p,
    formula_holds Σ s (formula_subst p x t) = formula_holds Σ (s ⟪ x ↦ eval Σ s t ⟫) p.
Proof.
  intros dim Σ s x t p; induction p; simpl.
  - apply evalb_subst.
  - rewrite IHp. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
  - rewrite IHp1, IHp2. reflexivity.
Qed.

Lemma resolve_reg_subst : forall {dim} (Σ : interp dim) s x t q,
    resolve_reg Σ s (reg_subst q x t) = resolve_reg Σ (s ⟪ x ↦ eval Σ s t ⟫) q.
Proof.
  intros dim Σ s x t [u | a e]; simpl; [reflexivity |].
  rewrite eval_subst. reflexivity.
Qed.

Lemma resolve_regs_subst : forall {dim} (Σ : interp dim) s x t qs,
    resolve_regs Σ s (map (fun q => reg_subst q x t) qs) = resolve_regs Σ (s ⟪ x ↦ eval Σ s t ⟫) qs.
Proof.
  intros. unfold resolve_regs. rewrite map_map. apply map_ext. intro q. apply resolve_reg_subst.
Qed.

Lemma gate_op_subst : forall {dim} (Σ : interp dim) s x t U ts qs,
    gate_op Σ s U (map (fun e => expr_subst e x t) ts) (map (fun q => reg_subst q x t) qs)
    = gate_op Σ (s ⟪ x ↦ eval Σ s t ⟫) U ts qs.
Proof.
  intros. unfold gate_op. rewrite resolve_regs_subst, map_map. f_equal.
  apply map_ext. intro e. apply eval_subst.
Qed.

Lemma meas_of_subst : forall {dim} (Σ : interp dim) s x t M qs,
    meas_of Σ s M (map (fun q => reg_subst q x t) qs) = meas_of Σ (s ⟪ x ↦ eval Σ s t ⟫) M qs.
Proof. intros. unfold meas_of. rewrite resolve_regs_subst. reflexivity. Qed.

Lemma reg_pos_subst : forall {dim} (Σ : interp dim) s x t q,
    reg_pos Σ s (reg_subst q x t) = reg_pos Σ (s ⟪ x ↦ eval Σ s t ⟫) q.
Proof. intros. unfold reg_pos. rewrite resolve_reg_subst. reflexivity. Qed.

Lemma qpred_denote_subst : forall {dim} (Σ : interp dim) s x t (A : qpred dim),
    qpred_denote Σ s (qpred_subst A x t) = qpred_denote Σ (s ⟪ x ↦ eval Σ s t ⟫) A.
Proof.
  intros dim Σ s x t A;
    induction A as [f es | | | A1 IH1 A2 IH2 | U ts qs A IH | q A IH | M y qs A IH | p A IH]; simpl.
  - f_equal. rewrite map_map. apply map_ext. intro e. apply eval_subst.
  - reflexivity.
  - reflexivity.
  - rewrite IH1, IH2. reflexivity.
  - rewrite IH, gate_op_subst. reflexivity.
  - rewrite IH, reg_pos_subst. reflexivity.
  - rewrite IH, meas_of_subst, eval_subst. reflexivity.
  - rewrite IH, formula_holds_subst. reflexivity.
Qed.

Lemma expectation_subst : forall {dim} (Σ : interp dim) Γ x t s (ρ : qstate dim),
    expectation Σ (assertion_subst Γ x t) (s, ρ) = expectation Σ Γ (s ⟪ x ↦ eval Σ s t ⟫, ρ).
Proof.
  intros. rewrite !expectation_eq. unfold assertion_subst. simpl.
  rewrite formula_holds_subst, qpred_denote_subst. reflexivity.
Qed.

Lemma holds_subst : forall {dim} (Σ : interp dim) s x t p,
    holds Σ s (formula_subst p x t) <-> holds Σ (s ⟪ x ↦ eval Σ s t ⟫) p.
Proof. intros. unfold holds. rewrite formula_holds_subst. reflexivity. Qed.

Lemma defined_in_subst : forall {dim} (Σ : interp dim) Γ x t s,
    defined_in Σ (assertion_subst Γ x t) s <-> defined_in Σ Γ (s ⟪ x ↦ eval Σ s t ⟫).
Proof. intros. unfold defined_in, assertion_subst. simpl. rewrite qpred_denote_subst. reflexivity. Qed.

(** ** Sign and size of expectations **)

Lemma expectation_defined : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim) X,
    holds Σ s (classical_part Γ) -> qpred_denote Σ s (quantum_part Γ) = Some X ->
    expectation Σ Γ (s, ρ) = fst (trace (X × ρ)).
Proof. intros. rewrite expectation_eq. unfold holds in H. rewrite H, H0. reflexivity. Qed.

Lemma expectation_not_holds : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim),
    formula_holds Σ s (classical_part Γ) = false -> expectation Σ Γ (s, ρ) = 0.
Proof. intros. rewrite expectation_eq, H. reflexivity. Qed.

Lemma expectation_undefined : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim),
    qpred_denote Σ s (quantum_part Γ) = None -> expectation Σ Γ (s, ρ) = 0.
Proof.
  intros. rewrite expectation_eq, H. destruct (formula_holds Σ s (classical_part Γ)); reflexivity.
Qed.

(** Either both guards pass and V is a trace, or V = 0. **)
Lemma expectation_cases : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim),
    (holds Σ s (classical_part Γ) /\ defined_in Σ Γ s)
    \/ expectation Σ Γ (s, ρ) = 0.
Proof.
  intros dim Σ Γ s ρ.
  destruct (formula_holds Σ s (classical_part Γ)) eqn:Hφ.
  - destruct (qpred_denote Σ s (quantum_part Γ)) as [X |] eqn:HX.
    + left. split; [exact Hφ | exists X; exact HX].
    + right. apply expectation_undefined. exact HX.
  - right. apply expectation_not_holds. exact Hφ.
Qed.

Lemma wf_nonneg : forall {dim} (Σ : interp dim) Γ, wf_assertion Σ Γ -> nonneg_assertion Σ Γ.
Proof.
  intros dim Σ Γ Hwf s ρ Hok. rewrite expectation_eq.
  destruct (formula_holds Σ s (classical_part Γ)); [| lra].
  destruct (qpred_denote Σ s (quantum_part Γ)) as [X |] eqn:HX; [| lra].
  apply psd_trace_nonneg_ok; [| exact Hok]. apply (Hwf s X HX).
Qed.

Lemma expectation_le_trace : forall {dim} (Σ : interp dim) Γ s (ρ : qstate dim),
    wf_assertion Σ Γ -> qstate_ok ρ -> expectation Σ Γ (s, ρ) <= fst (trace ρ).
Proof.
  intros dim Σ Γ s ρ Hwf Hok. pose proof (trace_nonneg_ok ρ Hok). rewrite expectation_eq.
  destruct (formula_holds Σ s (classical_part Γ)); [| lra].
  destruct (qpred_denote Σ s (quantum_part Γ)) as [X |] eqn:HX; [| lra].
  apply (effect_trace_bounds X ρ (Hwf s X HX) Hok).
Qed.

(** ** Sums of expectations over ensembles **)

Lemma post_ens_Rsum : forall {dim} (Σ : interp dim) Δ E, post_ens Σ Δ E = Rsum (expectation Σ Δ) E.
Proof. reflexivity. Qed.

Lemma post_ens_single : forall {dim} (Σ : interp dim) Δ st, post_ens Σ Δ [st] = expectation Σ Δ st.
Proof. intros. rewrite post_ens_Rsum. apply Rsum_single. Qed.

Lemma post_ens_perm : forall {dim} (Σ : interp dim) Δ E E',
    Permutation E E' -> post_ens Σ Δ E = post_ens Σ Δ E'.
Proof. intros. rewrite !post_ens_Rsum. apply Rsum_perm. exact H. Qed.

Lemma post_ens_nonneg : forall {dim} (Σ : interp dim) Δ E,
    nonneg_assertion Σ Δ -> ens_ok E -> 0 <= post_ens Σ Δ E.
Proof.
  intros dim Σ Δ E Hnn Hok. rewrite post_ens_Rsum. apply Rsum_nonneg.
  intros [s ρ] Hst. apply Hnn. unfold ens_ok in Hok. rewrite Forall_forall in Hok.
  apply (Hok (s, ρ) Hst).
Qed.

Lemma post_ens_le_trace : forall {dim} (Σ : interp dim) Δ E,
    wf_assertion Σ Δ -> ens_ok E -> post_ens Σ Δ E <= re_trace E.
Proof.
  intros dim Σ Δ E Hwf Hok. rewrite post_ens_Rsum.
  change (re_trace E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  apply Rsum_le_in. intros [s ρ] Hst. simpl. apply expectation_le_trace; [exact Hwf |].
  unfold ens_ok in Hok. rewrite Forall_forall in Hok. apply (Hok (s, ρ) Hst).
Qed.

(** ** Entailment and equivalence, pointwise and summed **)

Lemma expectation_entails_defined : forall {dim} (Σ : interp dim) Γ Δ s (ρ : qstate dim),
    Γ ⊨[Σ] Δ -> holds Σ s (classical_part Γ) -> defined_in Σ Γ s -> qstate_ok ρ ->
    expectation Σ Γ (s, ρ) <= expectation Σ Δ (s, ρ).
Proof.
  intros dim Σ Γ Δ s ρ (Hcl & Hdef & Hlow) Hh Hd Hok.
  destruct (Hdef s Hh) as [Hfwd _]. destruct (Hfwd Hd) as [Y HY]. destruct Hd as [X HX].
  rewrite (expectation_defined Σ Γ s ρ X Hh HX).
  rewrite (expectation_defined Σ Δ s ρ Y (Hcl s Hh) HY).
  apply lowner_trace_mono_ok; [| exact Hok]. apply (Hlow s X Y Hh HX HY).
Qed.

Lemma expectation_entails_nonneg : forall {dim} (Σ : interp dim) Γ Δ s (ρ : qstate dim),
    Γ ⊨[Σ] Δ -> nonneg_assertion Σ Δ -> qstate_ok ρ ->
    expectation Σ Γ (s, ρ) <= expectation Σ Δ (s, ρ).
Proof.
  intros dim Σ Γ Δ s ρ Hent Hnn Hok.
  destruct (expectation_cases Σ Γ s ρ) as [[Hh Hd] | H0].
  - apply expectation_entails_defined; assumption.
  - rewrite H0. apply Hnn. exact Hok.
Qed.

Lemma post_ens_entails : forall {dim} (Σ : interp dim) Γ Δ E,
    Γ ⊨[Σ] Δ -> nonneg_assertion Σ Δ -> ens_ok E -> post_ens Σ Γ E <= post_ens Σ Δ E.
Proof.
  intros dim Σ Γ Δ E Hent Hnn Hok. rewrite !post_ens_Rsum. apply Rsum_le_in.
  intros [s ρ] Hst. apply expectation_entails_nonneg; [exact Hent | exact Hnn |].
  unfold ens_ok in Hok. rewrite Forall_forall in Hok. apply (Hok (s, ρ) Hst).
Qed.

Lemma post_ens_equiv : forall {dim} (Σ : interp dim) Γ Δ E,
    Γ ≡V[Σ] Δ -> ens_ok E -> post_ens Σ Γ E = post_ens Σ Δ E.
Proof.
  intros dim Σ Γ Δ E Heq Hok. rewrite !post_ens_Rsum. apply Rsum_ext_in.
  intros [s ρ] Hst. apply Heq. unfold ens_ok in Hok. rewrite Forall_forall in Hok.
  apply (Hok (s, ρ) Hst).
Qed.

Lemma nonneg_equiv : forall {dim} (Σ : interp dim) Γ Δ,
    Γ ≡V[Σ] Δ -> nonneg_assertion Σ Γ -> nonneg_assertion Σ Δ.
Proof. intros dim Σ Γ Δ Heq Hnn s ρ Hok. rewrite <- (Heq s ρ Hok). apply Hnn. exact Hok. Qed.

(** ** Restriction Γ↾b **)

Lemma expectation_restrict_true : forall {dim} (Σ : interp dim) Γ b s (ρ : qstate dim),
    evalb Σ s b = true -> expectation Σ (assertion_restrict Γ b) (s, ρ) = expectation Σ Γ (s, ρ).
Proof.
  intros. rewrite !expectation_eq. unfold assertion_restrict. simpl. rewrite H, andb_true_r.
  reflexivity.
Qed.

Lemma expectation_restrict_false : forall {dim} (Σ : interp dim) Γ b s (ρ : qstate dim),
    evalb Σ s b = false -> expectation Σ (assertion_restrict Γ (b_not b)) (s, ρ) = expectation Σ Γ (s, ρ).
Proof.
  intros. rewrite !expectation_eq. unfold assertion_restrict. simpl. rewrite H. simpl.
  rewrite andb_true_r. reflexivity.
Qed.

(** ** Least upper bounds (the limits of Section 4.2) **)

Lemma lub_upper : forall u l, seq_limit u l -> forall n, u n <= l.
Proof. intros u l [Hub _] n. apply Hub. exists n. reflexivity. Qed.

Lemma lub_least : forall u l b, seq_limit u l -> (forall n, u n <= b) -> l <= b.
Proof. intros u l b [_ Hl] H. apply Hl. intros r [n ->]. apply H. Qed.

Lemma lub_mono : forall u w l l',
    (forall n, u n <= w n) -> seq_limit u l -> seq_limit w l' -> l <= l'.
Proof.
  intros u w l l' H Hu Hw. apply (lub_least u l l' Hu). intro n.
  apply Rle_trans with (w n); [apply H | apply (lub_upper w l' Hw)].
Qed.

Lemma lub_exists : forall u, (exists b, forall n, u n <= b) -> exists l, seq_limit u l.
Proof.
  intros u [b Hb].
  destruct (completeness (fun r => exists n, r = u n)) as [l Hl].
  - exists b. intros r [n ->]. apply Hb.
  - exists (u 0%nat), 0%nat. reflexivity.
  - exists l. exact Hl.
Qed.

Lemma lub_ext : forall u w l, (forall n, u n = w n) -> seq_limit u l -> seq_limit w l.
Proof.
  intros u w l H Hu. assert (u = w) by (apply functional_extensionality; exact H).
  subst. exact Hu.
Qed.

(** The inequality behind partial correctness: if a ≤ Post_n + tr(ρ) − tr_n
    for every n, then a ≤ Post_∞ + (tr(ρ) − tr_∞). **)
Lemma par_limit_bound : forall u w l t a c,
    (forall n, a <= u n + c - w n) -> seq_limit u l -> seq_limit w t -> a <= l + c - t.
Proof.
  intros u w l t a c H Hu Hw.
  assert (t <= l + c - a).
  { apply (lub_least w t _ Hw). intro n.
    pose proof (lub_upper u l Hu n). pose proof (H n). lra. }
  lra.
Qed.

(** ****************************************************************** **)
(** * Part 2 — Validity over sequential quantum programs, denotationally                **)
(** ****************************************************************** **)

(** Validity in the form (4), V_Γ(σ, ρ) ≤ Post_Δ(⟦L⟧(σ, ρ)), is
    [valid_den] (Assertions.v). **)

(** ** Sequential rules **)

Lemma skip_den : forall {dim} (Σ : interp dim) Γ, valid_den Σ Γ l_skip Γ.
Proof. intros dim Σ Γ s ρ _ _ _. simpl. rewrite post_ens_single. lra. Qed.

Lemma assign_den : forall {dim} (Σ : interp dim) Γ x e,
    valid_den Σ (assertion_subst Γ x e) (l_assign x e) Γ.
Proof.
  intros dim Σ Γ x e s ρ _ _ _. simpl. rewrite post_ens_single, expectation_subst. simpl. lra.
Qed.

Lemma unitary_den : forall {dim} (Σ : interp dim) Γ U ts qs,
    valid_den Σ (pre_unitary Γ U ts qs) (l_ugate U ts qs) Γ.
Proof.
  intros dim Σ Γ U ts qs s ρ _ Hφ [Y HY]. simpl in *.
  rewrite post_ens_single. simpl.
  destruct (qpred_denote Σ s (quantum_part Γ)) as [X |] eqn:HX; [| discriminate].
  injection HY as <-.
  rewrite (expectation_defined Σ (pre_unitary Γ U ts qs) s ρ (dual (gate_op Σ s U ts qs) X) Hφ);
    [| simpl; rewrite HX; reflexivity].
  rewrite (expectation_defined Σ Γ s _ X Hφ HX).
  unfold apply_unitary. rewrite trace_dual. lra.
Qed.

Lemma init_den : forall {dim} (Σ : interp dim) Γ q,
    valid_den Σ (pre_init Γ q) (l_init q) Γ.
Proof.
  intros dim Σ Γ q s ρ _ Hφ [Y HY]. simpl in *.
  rewrite post_ens_single. simpl.
  destruct (qpred_denote Σ s (quantum_part Γ)) as [X |] eqn:HX; [| discriminate].
  injection HY as <-.
  rewrite (expectation_defined Σ (pre_init Γ q) s ρ (init_dual (reg_pos Σ s q) X) Hφ);
    [| simpl; rewrite HX; reflexivity].
  rewrite (expectation_defined Σ Γ s _ X Hφ HX).
  unfold init_dual, apply_init.
  rewrite Mmult_plus_distr_r, Mmult_plus_distr_l, !trace_plus_dist, !trace_dual. lra.
Qed.

Lemma Rsum_single_nonzero : forall {A} (f : A -> R) (l : list A) (a : A),
    NoDup l -> In a l -> (forall b, In b l -> b <> a -> f b = 0) -> Rsum f l = f a.
Proof.
  intros A f l a Hnd Hin H0. induction l as [| b l IH]; [contradiction |].
  inversion Hnd as [| ? ? Hnb Hnd']; subst. rewrite Rsum_cons.
  destruct Hin as [-> | Hin].
  - rewrite (Rsum_ext_in f (fun _ => 0) l).
    + rewrite Rsum_const0. lra.
    + intros c Hc. apply H0; [right; exact Hc |]. intro E; subst. contradiction.
  - rewrite (H0 b); [| left; reflexivity | intro E; subst; contradiction].
    rewrite IH; [lra | exact Hnd' | exact Hin |]. intros c Hc Hca. apply H0; [right; exact Hc | exact Hca].
Qed.

Lemma standard_eq_int : forall {dim} (Σ : interp dim) s a b,
    standard_rels Σ -> evalb Σ s (b_eq (e_val (v_int a)) (e_val (v_int b))) = Z.eqb a b.
Proof. intros dim Σ s a b (Heq & _). simpl. apply Heq. Qed.

Lemma meas_den : forall {dim} (Σ : interp dim) Γ x M qs y,
    standard_rels Σ -> y <> x ->
    valid_den Σ (pre_meas Γ x y M qs) (l_meas x M qs) (post_meas Γ x y).
Proof.
  intros dim Σ Γ x M qs y Hstd Hyx s ρ Hok Hφ [Y HY].
  simpl in HY. simpl in Hφ.
  set (Mq := meas_of Σ s M qs) in *.
  destruct (qpred_denote Σ s (qpred_subst (quantum_part Γ) x (e_var y))) as [X |] eqn:HX; [| discriminate].
  destruct (outcome_index (s y) (m_count Mq)) as [m0 |] eqn:Hm0; [| discriminate].
  injection HY as <-.
  (* the value of y *)
  assert (Hsy : exists z, s y = v_int z /\ (0 <= z)%Z /\ (z < Z.of_nat (m_count Mq))%Z /\ m0 = Z.to_nat z).
  { unfold outcome_index in Hm0.
    destruct (s y) as [| z |]; simpl in Hm0; try discriminate.
    destruct (andb (Z.leb 0 z) (Z.ltb z (Z.of_nat (m_count Mq)))) eqn:Hr; [| discriminate].
    injection Hm0 as <-. apply andb_true_iff in Hr as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. exists z. auto. }
  destruct Hsy as (z & Hsy & Hz0 & Hzk & ->).
  assert (Hval : outcome_val (Z.to_nat z) = v_int z).
  { unfold outcome_val. rewrite Z2Nat.id; [reflexivity | exact Hz0]. }
  assert (Hupd : s ⟪ x ↦ eval Σ s (e_var y) ⟫ = s ⟪ x ↦ v_int z ⟫).
  { unfold eval. simpl. rewrite Hsy. reflexivity. }
  (* the precondition's expectation *)
  rewrite (expectation_defined Σ (pre_meas Γ x y M qs) s ρ (dual (m_op Mq (Z.to_nat z)) X) Hφ).
  2:{ simpl. rewrite HX. fold Mq. rewrite Hm0. reflexivity. }
  rewrite trace_dual.
  (* the postcondition's: only the outcome m0 = z survives x = y *)
  change (denote1 Σ (l_meas x M qs) (s, ρ))
    with (map (fun m => (s ⟪ x ↦ outcome_val m ⟫, apply_meas Mq m ρ)) (m_outcomes Mq)).
  rewrite post_ens_Rsum, Rsum_map.
  rewrite (Rsum_single_nonzero _ (m_outcomes Mq) (Z.to_nat z)).
  - cbv beta. unfold post_meas. rewrite expectation_eq. simpl.
    rewrite Hval. unfold holds in Hφ. rewrite formula_holds_subst, Hupd in Hφ. rewrite Hφ.
    rewrite qpred_denote_subst, Hupd in HX. rewrite HX.
    unfold f_eq, b_eq. simpl. rewrite store_update_eq, store_update_neq by (intro E; apply Hyx; symmetry; exact E).
    rewrite Hsy. destruct Hstd as (Heq & _). rewrite Heq, Z.eqb_refl. simpl.
    unfold apply_meas. lra.
  - apply seq_NoDup.
  - unfold m_outcomes. apply in_seq. split; [lia |].
    apply Nat2Z.inj_lt. rewrite Z2Nat.id; [| exact Hz0]. simpl. lia.
  - intros m Hm Hne. cbv beta. unfold post_meas. rewrite expectation_eq. simpl.
    unfold f_eq, b_eq. simpl.
    rewrite store_update_eq, store_update_neq by (intro E; apply Hyx; symmetry; exact E).
    rewrite Hsy. destruct Hstd as (Heq & _). unfold outcome_val. rewrite Heq.
    replace (Z.of_nat m =? z)%Z with false.
    + rewrite andb_false_r. reflexivity.
    + symmetry. apply Z.eqb_neq. intro E. apply Hne. rewrite <- E, Nat2Z.id. reflexivity.
Qed.

Lemma seq_den : forall {dim} (Σ : interp dim) Γ Δ Θ L1 L2,
    wf_interp Σ -> nonneg_assertion Σ Θ ->
    valid_den Σ Γ L1 Δ -> valid_den Σ Δ L2 Θ -> valid_den Σ Γ (l_seq L1 L2) Θ.
Proof.
  intros dim Σ Γ Δ Θ L1 L2 Hwf Hnn H1 H2 s ρ Hok Hφ Hdef. simpl.
  apply Rle_trans with (post_ens Σ Δ (denote1 Σ L1 (s, ρ))); [apply H1; assumption |].
  rewrite !post_ens_Rsum, Rsum_flat_map.
  pose proof (denote1_ok Σ L1 (s, ρ) Hwf Hok) as HE. unfold ens_ok in HE. rewrite Forall_forall in HE.
  apply Rsum_le_in. intros [s1 ρ1] Hst1.
  specialize (HE _ Hst1). simpl in HE.
  destruct (expectation_cases Σ Δ s1 ρ1) as [[Hh Hd] | H0].
  - apply H2; assumption.
  - rewrite H0. rewrite <- post_ens_Rsum. apply post_ens_nonneg; [exact Hnn |].
    apply denote1_ok; assumption.
Qed.

Lemma if_den : forall {dim} (Σ : interp dim) Γ Δ b L1 L0,
    valid_den Σ (assertion_restrict Γ b) L1 Δ ->
    valid_den Σ (assertion_restrict Γ (b_not b)) L0 Δ ->
    valid_den Σ Γ (l_if b L1 L0) Δ.
Proof.
  intros dim Σ Γ Δ b L1 L0 H1 H0 s ρ Hok Hφ Hdef. simpl.
  destruct (evalb Σ s b) eqn:Hb.
  - rewrite <- (expectation_restrict_true Σ Γ b s ρ Hb). apply H1; [exact Hok | | exact Hdef].
    unfold holds in *. simpl. rewrite Hφ, Hb. reflexivity.
  - rewrite <- (expectation_restrict_false Σ Γ b s ρ Hb). apply H0; [exact Hok | | exact Hdef].
    unfold holds in *. simpl. rewrite Hφ, Hb. reflexivity.
Qed.

(** ** Auxiliary rules, for blocks **)

Lemma conseq_den : forall {dim} (Σ : interp dim) Γ' Γ Δ Δ' L,
    wf_interp Σ -> nonneg_assertion Σ Δ' ->
    Γ' ⊨[Σ] Γ -> valid_den Σ Γ L Δ -> Δ ⊨[Σ] Δ' -> valid_den Σ Γ' L Δ'.
Proof.
  intros dim Σ Γ' Γ Δ Δ' L Hwf Hnn Hpre H Hpost s ρ Hok Hφ Hdef.
  apply Rle_trans with (expectation Σ Γ (s, ρ)); [apply expectation_entails_defined; assumption |].
  apply Rle_trans with (post_ens Σ Δ (denote1 Σ L (s, ρ))).
  - apply H; [exact Hok | apply Hpre; exact Hφ | apply Hpre; assumption].
  - apply post_ens_entails; [exact Hpost | exact Hnn | apply denote1_ok; assumption].
Qed.

Lemma asserteq_den : forall {dim} (Σ : interp dim) Γ Γ' Δ Δ' L,
    wf_interp Σ -> nonneg_assertion Σ Δ ->
    valid_den Σ Γ L Δ -> Γ ≡V[Σ] Γ' -> Δ ≡V[Σ] Δ' -> valid_den Σ Γ' L Δ'.
Proof.
  intros dim Σ Γ Γ' Δ Δ' L Hwf Hnn H HΓ HΔ s ρ Hok Hφ' Hdef'.
  rewrite <- (HΓ s ρ Hok).
  rewrite <- (post_ens_equiv Σ Δ Δ' _ HΔ (denote1_ok Σ L (s, ρ) Hwf Hok)).
  destruct (expectation_cases Σ Γ s ρ) as [[Hh Hd] | H0].
  - apply H; assumption.
  - rewrite H0. apply post_ens_nonneg; [exact Hnn | apply denote1_ok; assumption].
Qed.

Lemma auxsubst_den : forall {dim} (Σ : interp dim) Γ Δ L y (v : val),
    ~ In y (lblock_read L ++ lblock_change L) ->
    valid_den Σ Γ L Δ -> valid_den Σ (assertion_subst Γ y (e_val v)) L (assertion_subst Δ y (e_val v)).
Proof.
  intros dim Σ Γ Δ L y v Hy H s ρ Hok Hφ Hdef.
  rewrite expectation_subst. change (eval Σ s (e_val v)) with v.
  apply holds_subst in Hφ. apply defined_in_subst in Hdef.
  change (eval Σ s (e_val v)) with v in Hφ, Hdef.
  apply Rle_trans with (post_ens Σ Δ (denote1 Σ L (s ⟪ y ↦ v ⟫, ρ))); [apply H; assumption |].
  rewrite denote1_upd.
  2:{ intro Hc. apply Hy. unfold lblock_cv in Hc. apply in_app_or in Hc as [Hc | Hc];
        apply in_or_app; auto. }
  rewrite !post_ens_Rsum, Rsum_map.
  apply Req_le. apply Rsum_ext_in. intros [s1 ρ1] _. unfold upd_st. simpl.
  rewrite expectation_subst. reflexivity.
Qed.

(** Branch-Accum: the sum decomposes, and exclusive classical parts make the
    sum of the postconditions the postcondition of the disjunction. **)

Lemma qsum_denote : forall {dim} (Σ : interp dim) s (As : list (qpred dim)) X,
    qpred_denote Σ s (qsum As) = Some X ->
    exists Xs, Forall2 (fun A Xi => qpred_denote Σ s A = Some Xi) As Xs
               /\ X = fold_right Mplus Zero Xs.
Proof.
  intros dim Σ s As; induction As as [| A As IH]; intros X HX; simpl in HX.
  - injection HX as <-. exists []. split; [constructor | reflexivity].
  - destruct (qpred_denote Σ s A) as [X1 |] eqn:H1; [| discriminate].
    destruct (qpred_denote Σ s (qsum As)) as [X2 |] eqn:H2; [| discriminate].
    injection HX as <-. destruct (IH X2 eq_refl) as (Xs & HF & ->).
    exists (X1 :: Xs). split; [constructor; assumption | reflexivity].
Qed.

Lemma trace_fold_plus : forall {n} (Xs : list (Square n)) (ρ : Square n),
    fst (trace (fold_right Mplus Zero Xs × ρ)) = Rsum (fun Xi => fst (trace (Xi × ρ))) Xs.
Proof.
  intros n Xs ρ; induction Xs as [| X Xs IH]; simpl.
  - rewrite Mmult_0_l, trace_0_r. reflexivity.
  - rewrite Rsum_cons, Mmult_plus_distr_r, trace_plus_dist, fst_Cplus, IH. reflexivity.
Qed.

Lemma qsum_expectation : forall {dim} (Σ : interp dim) φ (fam : list (qpred dim * formula)) s (ρ : qstate dim) Xs,
    holds Σ s φ ->
    Forall2 (fun A Xi => qpred_denote Σ s A = Some Xi) (map fst fam) Xs ->
    Rsum (fun Xi => fst (trace (Xi × ρ))) Xs
    = Rsum (fun p => expectation Σ (mk_assertion φ (fst p)) (s, ρ)) fam.
Proof.
  intros dim Σ φ fam; induction fam as [| [A ψ] fam IH]; intros s ρ Xs Hφ HF; simpl in HF.
  - inversion HF; subst. reflexivity.
  - inversion HF as [| ? Xi ? Xs' HA HF']; subst. rewrite !Rsum_cons.
    rewrite (IH s ρ Xs' Hφ HF'). f_equal.
    cbn [fst]. rewrite (expectation_defined Σ (mk_assertion φ A) s ρ Xi Hφ HA). reflexivity.
Qed.

Lemma Rsum_swap : forall {A B} (f : A -> B -> R) (la : list A) (lb : list B),
    Rsum (fun a => Rsum (f a) lb) la = Rsum (fun b => Rsum (fun a => f a b) la) lb.
Proof.
  intros A B f la; induction la as [| a la IH]; intro lb; simpl.
  - rewrite Rsum_nil. symmetry. apply Rsum_const0.
  - rewrite Rsum_cons, IH, <- Rsum_plus. apply Rsum_ext_in. intros b _. rewrite Rsum_cons. reflexivity.
Qed.

Lemma fdisj_false : forall {dim} (Σ : interp dim) s (ps : list formula),
    (forall p, In p ps -> formula_holds Σ s p = false) -> formula_holds Σ s (fdisj ps) = false.
Proof.
  intros dim Σ s ps H; induction ps as [| p ps IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). simpl. apply IH. intros q Hq. apply H. right. exact Hq.
Qed.

Lemma exclusive_sum : forall {dim} (Σ : interp dim) (B : qpred dim) (fam : list (qpred dim * formula)) s (ρ : qstate dim),
    (forall i j Ai ψi Aj ψj, i <> j ->
       nth_error fam i = Some (Ai, ψi) -> nth_error fam j = Some (Aj, ψj) -> exclusive Σ ψi ψj) ->
    Rsum (fun p => expectation Σ (mk_assertion (snd p) B) (s, ρ)) fam
    = expectation Σ (mk_assertion (fdisj (map snd fam)) B) (s, ρ).
Proof.
  intros dim Σ B fam; induction fam as [| [A ψ] fam IH]; intros s ρ Hex.
  - rewrite Rsum_nil. rewrite expectation_eq. simpl. reflexivity.
  - rewrite Rsum_cons. simpl.
    assert (Hex' : forall i j Ai ψi Aj ψj, i <> j ->
              nth_error fam i = Some (Ai, ψi) -> nth_error fam j = Some (Aj, ψj) -> exclusive Σ ψi ψj).
    { intros i j Ai ψi Aj ψj Hij Hi Hj. apply (Hex (S i) (S j) Ai ψi Aj ψj); [lia | exact Hi | exact Hj]. }
    rewrite (IH s ρ Hex'). rewrite !expectation_eq. simpl.
    destruct (formula_holds Σ s ψ) eqn:Hψ.
    + (* ψ holds: every other ψ_j fails *)
      assert (Hrest : formula_holds Σ s (fdisj (map snd fam)) = false).
      { apply fdisj_false. intros ψ' Hin.
        apply in_map_iff in Hin as ([A' ψ''] & <- & Hin). simpl.
        destruct (In_nth_error _ _ Hin) as [j Hj].
        apply not_true_is_false. intro Hψ'.
        apply (Hex 0%nat (S j) A ψ A' ψ'' ltac:(lia) eq_refl Hj s). split; assumption. }
      rewrite Hrest. simpl. lra.
    + simpl. lra.
Qed.

Lemma qsum_defined : forall {dim} (Σ : interp dim) s (As : list (qpred dim)) X,
    qpred_denote Σ s (qsum As) = Some X -> forall A, In A As -> exists Xi, qpred_denote Σ s A = Some Xi.
Proof.
  intros dim Σ s As X HX A HA. destruct (qsum_denote Σ s As X HX) as (Xs & HF & _).
  clear HX. induction HF as [| A' Xi As' Xs' HA' HF' IH]; [contradiction |].
  destruct HA as [-> | HA]; [exists Xi; exact HA' | apply IH; exact HA].
Qed.

Lemma branch_den : forall {dim} (Σ : interp dim) φ (B : qpred dim) L (fam : list (qpred dim * formula)),
    wf_interp Σ ->
    (forall Ai ψi, In (Ai, ψi) fam -> valid_den Σ (mk_assertion φ Ai) L (mk_assertion ψi B)) ->
    (forall i j Ai ψi Aj ψj, i <> j ->
       nth_error fam i = Some (Ai, ψi) -> nth_error fam j = Some (Aj, ψj) -> exclusive Σ ψi ψj) ->
    valid_den Σ (mk_assertion φ (qsum (map fst fam))) L (mk_assertion (fdisj (map snd fam)) B).
Proof.
  intros dim Σ φ B L fam Hwf Hprem Hex s ρ Hok Hφ [X HX]. simpl in *.
  rewrite (expectation_defined Σ (mk_assertion φ (qsum (map fst fam))) s ρ X Hφ HX).
  destruct (qsum_denote Σ s _ X HX) as (Xs & HF & Heq).
  rewrite Heq, trace_fold_plus.
  rewrite (qsum_expectation Σ φ fam s ρ Xs Hφ HF).
  apply Rle_trans with (Rsum (fun p => post_ens Σ (mk_assertion (snd p) B) (denote1 Σ L (s, ρ))) fam).
  - apply Rsum_le_in. intros [Ai ψi] Hin. simpl.
    apply (Hprem Ai ψi Hin s ρ Hok Hφ).
    destruct (qsum_defined Σ s _ X HX Ai) as [Xi HXi].
    + apply in_map_iff. exists (Ai, ψi). auto.
    + exists Xi. exact HXi.
  - rewrite post_ens_Rsum.
    erewrite Rsum_ext_in with (g := fun p => Rsum (fun st => expectation Σ (mk_assertion (snd p) B) st) (denote1 Σ L (s, ρ)))
      by (intros p _; apply post_ens_Rsum).
    rewrite Rsum_swap. apply Req_le. apply Rsum_ext_in. intros [s1 ρ1] _.
    apply (exclusive_sum Σ B fam s1 ρ1 Hex).
Qed.

(** ** From the denotational form to Definition 4.1 (Appendix A.1) **)

Lemma block_terms_final : forall {dim} (Σ : interp dim) L st π,
    lcomputation Σ L st π -> Permutation (lterm_part (π (lsize L))) (denote1 Σ L st).
Proof.
  intros dim Σ L st π Hc.
  pose proof (lcomputation_done Σ L st π Hc) as Hdone.
  rewrite (lterm_part_done _ Hdone). rewrite <- (lVC_done Σ _ Hdone).
  apply lcomputation_denote. exact Hc.
Qed.

Lemma block_terms_trace_le : forall {dim} (Σ : interp dim) L st π,
    wf_interp Σ -> qstate_ok (snd st) -> lcomputation Σ L st π ->
    forall n, re_trace (lterm_part (π n)) <= fst (trace (snd st)).
Proof.
  intros dim Σ L st π Hwf Hok Hc n.
  destruct (lterm_part_sub Σ (π n)) as [rest Hp].
  pose proof (lcomputation_denote Σ L st π Hc n) as Hd.
  pose proof (denote1_ok Σ L st Hwf Hok) as HE. unfold ens_ok in HE.
  rewrite <- (denote1_trace Σ L st Hwf Hok).
  change (re_trace ?E) with (Rsum (fun st : cqstate dim => fst (trace (snd st))) E).
  rewrite <- (Rsum_perm _ _ _ Hd).
  apply (Rsum_sub_le _ _ rest _ Hp).
  intros st' Hst'. apply trace_nonneg_ok.
  rewrite Forall_forall in HE. apply HE. eapply Permutation_in; [exact Hd | exact Hst'].
Qed.

Lemma valid_den_par : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> valid_den Σ Γ L Δ -> seq_valid_par Σ Γ L Δ.
Proof.
  intros dim Σ Γ L Δ Hwf H s ρ Hok Hφ Hdef terms (π & Hc & Hterms) l v Hl (t & Ht & ->).
  assert (Hfin : post_ens Σ Δ (terms (lsize L)) = post_ens Σ Δ (denote1 Σ L (s, ρ))).
  { rewrite Hterms. apply post_ens_perm. apply block_terms_final. exact Hc. }
  pose proof (lub_upper _ _ Hl (lsize L)) as Hup. cbv beta in Hup. rewrite Hfin in Hup.
  assert (Ht_le : t <= fst (trace ρ)).
  { apply (lub_least _ _ _ Ht). intro n. rewrite Hterms.
    apply (block_terms_trace_le Σ L (s, ρ) π Hwf Hok Hc n). }
  pose proof (H s ρ Hok Hφ Hdef). lra.
Qed.

Lemma valid_den_tot : forall {dim} (Σ : interp dim) Γ L Δ,
    wf_interp Σ -> valid_den Σ Γ L Δ -> seq_valid_tot Σ Γ L Δ.
Proof.
  intros dim Σ Γ L Δ Hwf H s ρ Hok Hφ Hdef terms (π & Hc & Hterms) l Hl.
  assert (Hfin : post_ens Σ Δ (terms (lsize L)) = post_ens Σ Δ (denote1 Σ L (s, ρ))).
  { rewrite Hterms. apply post_ens_perm. apply block_terms_final. exact Hc. }
  pose proof (lub_upper _ _ Hl (lsize L)) as Hup. cbv beta in Hup. rewrite Hfin in Hup.
  pose proof (H s ρ Hok Hφ Hdef). lra.
Qed.
