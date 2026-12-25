(** * Completeness — Theorem 5.4: relative completeness for partial
      correctness (Section 5.5, Appendix A.7).

    "Theorem 5.4 (Relative completeness).  Assume that the cq-assertion
    language is expressive.  For every well-formed LocQHL program P with
    compatible branches and cq-assertions Γ, Δ, with P, Γ, and Δ over a
    fixed finite set of registers,
          ⊨par {Γ} P {Δ}  ⟹  ⊢ {Γ} P {Δ}."

    Part 1 defines, in the paper's order, what the statement refers to:

      ch(i,a), rv(i,a), cv(i,a), change(i,a)  (p. 13)   [branch_chan], [branch_rv],
                                                         [branch_cv_ab], [branch_change]
      Definition 5.2 (compatible branches)    (p. 13)   [compatible_branches]
      clause (ii) of expressiveness           (p. 14)   [expressive_ii]

    The configurations of condition (ii), [mainloop_res] and
    [mainloop_computation], are in Semantics.v.

    Part 2 shows that the premises of the theorem about P, Γ and Δ can hold
    together, for a one-process program, so that the theorem is not
    vacuous.  Part 3 restates Lemma A.15 for sequential quantum programs
    ([completeness_seq]) and proves the theorem from ProgCompleteness.v
    (the computations and the three facts about the invariant) and
    WlpFacts.v (Lemma A.15, which derives the initialization and
    communication premises); Theorem 5.4 is the last item of the file.

    ** Registers.  Everything here lives over the register of [dim] qubits,
    so "P, Γ, and Δ over a fixed finite set of registers" holds by
    construction and is not a hypothesis.

    ** cq-assertions.  The paper's cq-assertions have effects as quantum
    parts; the semi-deep [qpred] may not, so Γ and Δ carry [wf_assertion],
    exactly as the rules that introduce assertions do.  (Δ's is essential:
    every derivable postcondition has expectation at most tr ρ, while
    ⊨par {(true, I)} skip {(true, 2·I)} holds.)

    ** Outcome sets.  The paper's measurement symbol M has one outcome set
    T_M.  Here [i_mm Σ M q̄] may give a different number of outcomes for
    different registers, which no derivation can follow, since
    Branch-Accum sums a fixed finite family; [fixed_outcomes] (Semantics.v)
    restores the paper's reading and is a hypothesis of the theorem.

    ** What the proof uses of expressiveness.  Only clause (ii), and only
    for the P and Δ of the theorem, so the theorem assumes exactly that
    ([expressive_ii]).  The weakest precondition of clause (i) is built
    from the formers of the assertion language (WlpFacts.v, [wlp]).
    Clause (iii) is not needed either: [φ]·B is the constructor [q_cond],
    whose value is exactly the paper's, a finite sum is [qsum], a quantum
    predicate formula whenever its value is an effect ([is_qpred]), which
    is what Branch-Accum asks, and the precondition Γ^δ of Appendix A.7 is
    (true, [φ]·A), which needs no δ_A. **)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Sorting.Permutation.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Reals.Reals Lra.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics
                                WellFormed Assertions Rules SoundnessFacts TraceFacts
                                WlpFacts ProgCompleteness.
Import ListNotations.

Local Open Scope R_scope.

(** ****************************************************************** **)
(** * Part 1 — Section 5.5, in the paper's order                        **)
(** ****************************************************************** **)

(** ** The footprints of a branch (p. 13)
    "For a branch (i, a) of P with action α_{i,a} and body L_{i,a}, write
    rv(i, a) ≜ change(α_{i,a}) for the set of variables received by α_{i,a}.
    Let cv(i, a) ≜ cv(α_{i,a}) ∪ cv(L_{i,a}) and change(i, a) ≜
    change(α_{i,a}) ∪ change(L_{i,a})."  As in Section 3, cv(c!e) = read(e)
    and cv(c?x) = {x}.  change(i, a) is [branch_change] of WellFormed.v;
    cv(i, a) covers the action and the body but not the guard, unlike
    [branch_cv]; channel(α_{i,a}) is [branch_chan]. **)

Definition branch_chan (br : branch) : chan := act_chan (br_act br).

Definition branch_rv (br : branch) : list var := caction_change (br_act br).

Definition branch_cv_ab (br : branch) : list var :=
  caction_cv (br_act br) ++ lblock_cv (br_body br).

(** The variables of the expression a branch sends: read(e) for c!e, none
    for c?x. **)
Definition branch_sent_vars (br : branch) : list var := caction_read (br_act br).

(** ** Conjuncts
    "b_join is a conjunction with f_a and f_a' among its conjuncts, ¬f_a is
    a conjunct of b_{i,a} …": the conjuncts of a condition, read through its
    top-level ∧. **)
Fixpoint conjuncts (b : bexpr) : list bexpr :=
  match b with
  | b_and b1 b2 => conjuncts b1 ++ conjuncts b2
  | _           => [b]
  end.

(** "… have no other occurrence in …": every conjunct of b is one of the
    designated conjuncts cs, or mentions no variable of X. **)
Definition only_as_conjuncts (X : list var) (cs : list bexpr) (b : bexpr) : Prop :=
  forall c, In c (conjuncts b) -> In c cs \/ disjoint (bexpr_vars c) X.

(** ** Definition 5.2 (Compatible branches)
    "Let a ≠ a' be two branches of a process S_i of P." **)

(** (1) "They are exclusive if ⊨ ¬(b_{i,a} ∧ b_{i,a'})." **)
Definition exclusive_branches {dim} (Σ : interp dim) (br br' : branch) : Prop :=
  exclusive Σ (f_bexp (br_cond br)) (f_bexp (br_cond br')).

(** (2) "They are independent if channel(α_{i,a}) ≠ channel(α_{i,a'}),
    cv(i, a) ∩ cv(i, a') = ∅, qv(L_{i,a}) ∩ qv(L_{i,a'}) = ∅,
    change(i, a) ∩ read(b_{i,a'}) = ∅, and change(i, a') ∩ read(b_{i,a}) = ∅." **)
Definition independent_branches (br br' : branch) : Prop :=
  branch_chan br <> branch_chan br'
  /\ disjoint (branch_cv_ab br) (branch_cv_ab br')
  /\ qv_disjoint (lblock_qv (br_body br)) (lblock_qv (br_body br'))
  /\ disjoint (branch_change br) (bexpr_vars (br_cond br'))
  /\ disjoint (branch_change br') (bexpr_vars (br_cond br)).

(** (3) "They are joined if channel(α_{i,a}) ≠ channel(α_{i,a'}),
    rv(i, a) ∩ rv(i, a') = ∅, and there are distinct Boolean variables
    f_a, f_a' ∉ rv(i, a) ∪ rv(i, a'), a Boolean condition b_join, and a
    sequential quantum program L_join such that
      L_{i,a}  ≡ f_a  := true; if b_join then L_join else skip fi,
      L_{i,a'} ≡ f_a' := true; if b_join then L_join else skip fi,
    b_join is a conjunction with f_a and f_a' among its conjuncts, ¬f_a is a
    conjunct of b_{i,a} and ¬f_a' a conjunct of b_{i,a'}, and the variables
    in {f_a, f_a'} ∪ rv(i, a) ∪ rv(i, a') have no other occurrence in b_join,
    b_{i,a}, b_{i,a'}, or the expressions sent by α_{i,a} and α_{i,a'}."
    A Boolean variable f is tested as the condition [b_var f] (f = true)
    and set by [l_assign f e_true], the reading Syntax.v fixes. **)
Definition joined_branches (br br' : branch) : Prop :=
  branch_chan br <> branch_chan br'
  /\ disjoint (branch_rv br) (branch_rv br')
  /\ exists (f f' : var) (bj : bexpr) (Lj : lblock),
       f <> f'
       /\ ~ In f  (branch_rv br ++ branch_rv br')
       /\ ~ In f' (branch_rv br ++ branch_rv br')
       /\ br_body br  = l_seq (l_assign f  e_true) (l_if bj Lj l_skip)
       /\ br_body br' = l_seq (l_assign f' e_true) (l_if bj Lj l_skip)
       /\ In (b_var f) (conjuncts bj) /\ In (b_var f') (conjuncts bj)
       /\ In (b_not (b_var f))  (conjuncts (br_cond br))
       /\ In (b_not (b_var f')) (conjuncts (br_cond br'))
       /\ let X := f :: f' :: branch_rv br ++ branch_rv br' in
          only_as_conjuncts X [b_var f; b_var f'] bj
          /\ only_as_conjuncts X [b_not (b_var f)]  (br_cond br)
          /\ only_as_conjuncts X [b_not (b_var f')] (br_cond br')
          /\ disjoint (branch_sent_vars br)  X
          /\ disjoint (branch_sent_vars br') X.

(** "P has compatible branches if every two distinct branches of every
    process of P are exclusive, independent, or joined." **)
Definition compatible_branches {dim} (Σ : interp dim) (P : program) : Prop :=
  forall i Si a a' br br',
    nth_error P i = Some Si ->
    a <> a' ->
    nth_error (p_loop Si) a = Some br ->
    nth_error (p_loop Si) a' = Some br' ->
    exclusive_branches Σ br br' \/ independent_branches br br' \/ joined_branches br br'.

(** ** Clause (ii) of expressiveness (p. 14)

    "We call the cq-assertion language expressive if it satisfies the
    following three conditions: …

    (ii) Invariants.  For every P with compatible branches and cq-assertion Δ, with P
    and Δ over a finite register set, there is a cq-assertion
    Inv(P, Δ) = (true, C) with C well-defined in every state such that the
    following holds.  For all τ and η, every computation π that starts
    with classical state τ, quantum state η, and every process at the
    start of its do … od loop satisfies
    V_(true,C)(τ, η) = Post_Δ(π) + NT(π)."

    [expressive_ii Σ P Δ] states clause (ii) for one P and Δ: the
    assertion Inv(P, Δ) = (true, C) exists.  An interpretation that is
    expressive in the paper's sense satisfies it for every P and Δ that
    Theorem 5.4 speaks of, so the theorem below implies the paper's.

    The clause is not stated for every P and Δ at once, because over this
    embedding that form cannot hold.  The register has [dim] positions, so
    two branches of one process can use distinct quantum variables at the
    same position.  Such branches are independent in the sense of
    Definition 5.2, yet they need not commute, and then
    Post_Δ(π) + NT(π) depends on π.  When the branches of P act on
    disjoint positions ([branch_positions]), Post_Δ(π) + NT(π) is the same
    for every π (SchedulerIndependence.v, [expressive_ii_well_posed]), so
    the clause asks only that C exists. **)
Definition expressive_ii {dim} (Σ : interp dim) (P : program) (Δ : assertion dim) : Prop :=
  exists (C : qpred dim),
    is_qpred Σ C /\ qdefined Σ C
    /\ (forall τ η, qstate_ok η ->
          forall π, mainloop_computation Σ P (τ, η) π ->
          forall l v, post_limit Σ Δ (fun n => term_part (π n)) l ->
                      nt η (fun n => term_part (π n)) v ->
          expectation Σ (mk_assertion f_true C) (τ, η) = l + v).

(** ****************************************************************** **)
(** * Part 2 — The premise [expressive_ii] can hold                     **)
(** ****************************************************************** **)

(** Every premise of Theorem 5.4 about P, Γ and Δ holds together for one
    program, in every interpretation, so the theorem is not vacuous. **)

(** One process whose initialization is skip and whose main loop has no
    branches, with Γ = Δ = (true, I). **)
Definition skip_program : program := [mk_gproc l_skip []].

Definition true_id {dim} : assertion dim := mk_assertion f_true q_id.

Lemma is_qpred_id : forall dim (Σ : interp dim), is_qpred Σ q_id.
Proof.
  intros dim Σ s X HX. cbn in HX. injection HX as <-.
  split; [apply psd_I | apply lowner_refl].
Qed.

Lemma seq_limit_after_zero : forall (u : nat -> R) e,
    0 <= e -> u 0%nat = 0 -> (forall n, u (S n) = e) -> seq_limit u e.
Proof.
  intros u e He H0 HS. split.
  - intros r [n ->]. destruct n as [| n]; [rewrite H0; exact He | rewrite HS; lra].
  - intros b Hb. rewrite <- (HS 0%nat). apply Hb. exists 1%nat. reflexivity.
Qed.

(** The only step from the main loop of [skip_program] is Loop-Exit, and
    the terminated configuration takes none. **)
Lemma skip_program_steps : forall dim (Σ : interp dim) st H,
    Σ ⊳ ‹ [pr_loop ↓ []], st › ⇝ H -> H = [([pr_done], st)].
Proof.
  intros dim Σ st H Hs. inversion Hs; subst.
  - destruct i as [| [| i]]; discriminate.
  - destruct i as [| [| i]]; destruct j as [| [| j]]; try discriminate; congruence.
  - destruct i as [| [| i]]; [reflexivity | discriminate | discriminate].
Qed.

Lemma done_no_step : forall dim (Σ : interp dim) st H,
    ~ Σ ⊳ ‹ [pr_done], st › ⇝ H.
Proof.
  intros dim Σ st H Hs. inversion Hs; subst; destruct i as [| [| i]]; discriminate.
Qed.

Lemma skip_program_computation : forall dim (Σ : interp dim) st π,
    mainloop_computation Σ skip_program st π ->
    π 0%nat = [([pr_loop ↓ []], st)] /\ forall n, π (S n) = [([pr_done], st)].
Proof.
  intros dim Σ st π [H0 Hr]. split; [exact H0 |].
  assert (Hstep1 : π 1%nat = [([pr_done], st)]).
  { destruct (Hr 0%nat) as (Hs & HF & ->). rewrite H0 in HF.
    inversion HF as [| o H' l Hs' Ha HF' Ho Hl]; subst. inversion HF'; subst.
    inversion Ha as [o' H'' Hst | o' Hne]; subst.
    - unfold occ_step in Hst. cbn in Hst. apply skip_program_steps in Hst. subst. reflexivity.
    - exfalso. apply Hne. exists [([pr_done], st)].
      unfold occ_step. cbn. destruct st as [s ρ].
      apply (Loop_Exit Σ [pr_loop ↓ []] 0 [] s ρ); [reflexivity | constructor]. }
  intro n; induction n as [| n IH]; [exact Hstep1 |].
  destruct (Hr (S n)) as (Hs & HF & ->). rewrite IH in HF.
  inversion HF as [| o H' l Hs' Ha HF' Ho Hl]; subst. inversion HF'; subst.
  inversion Ha as [o' H'' Hst | o' Hne]; subst.
  - exfalso. exact (done_no_step dim Σ st H' Hst).
  - reflexivity.
Qed.

(** Clause (ii) holds for [skip_program] and (true, I), with
    Inv = (true, I), in every interpretation. **)
Lemma expressive_ii_skip_program : forall dim (Σ : interp dim),
    expressive_ii Σ skip_program true_id.
Proof.
  intros dim Σ. exists q_id.
  split; [apply is_qpred_id |]. split; [intro s; eexists; reflexivity |].
  intros τ η Hok π Hπ l v Hl Hv.
  destruct (skip_program_computation dim Σ (τ, η) π Hπ) as [H0 HS].
  set (e := expectation Σ (mk_assertion f_true q_id) (τ, η)).
  assert (He : e = fst (trace η)).
  { unfold e. rewrite expectation_eq.
    cbn [classical_part quantum_part formula_holds qpred_denote f_true evalb eval_bool].
    rewrite Mmult_1_l by (apply qstate_ok_WF; exact Hok).
    reflexivity. }
  assert (Hpost : l = e).
  { apply (lub_unique _ _ _ Hl). apply seq_limit_after_zero.
    - rewrite He. apply trace_nonneg_ok. exact Hok.
    - rewrite H0. reflexivity.
    - intro n. rewrite HS. exact (post_ens_single Σ _ (τ, η)). }
  destruct Hv as (t & Ht & ->).
  assert (Htr : t = fst (trace η)).
  { apply (lub_unique _ _ _ Ht). apply seq_limit_after_zero.
    - apply trace_nonneg_ok. exact Hok.
    - rewrite H0. reflexivity.
    - intro n. rewrite HS. unfold re_trace, term_part.
      cbn [filter map fst snd dres_terminated_b forallb proc_res_done_b andb fold_right]. lra. }
  rewrite Hpost, Htr, <- He. lra.
Qed.

(** So every premise of Theorem 5.4 about P, Γ and Δ holds for
    [skip_program] and (true, I). **)
Lemma theorem_5_4_premises_skip_program : forall dim (Σ : interp dim),
    well_formed skip_program /\ separated Σ skip_program /\ compatible_branches Σ skip_program
    /\ wf_assertion Σ (@true_id dim) /\ expressive_ii Σ skip_program true_id.
Proof.
  intros dim Σ. split; [| split; [| split; [| split]]].
  - split; [discriminate |]. split.
    + intros [| [| i]] [| [| j]] Si Sj Hij Hi Hj; try discriminate; congruence.
    + intros c Hc. cbn in Hc. contradiction.
  - intros [| [| i]] [| [| j]] Si Sj u u' Hij Hi Hj; try discriminate; congruence.
  - intros [| [| i]] Si a a' br br' Hi Ha Hbr; try discriminate.
    injection Hi as <-. destruct a; discriminate.
  - apply is_qpred_id.
  - apply expressive_ii_skip_program.
Qed.

(** ****************************************************************** **)
(** * Part 3 — Theorem 5.4                                              **)
(** ****************************************************************** **)

(** The theorem assumes of Σ what Theorem 5.1 does ([wf_interp],
    [standard_rels]), that its measurement symbols have fixed outcome sets
    ([fixed_outcomes]), and clause (ii) of expressiveness for the given P
    and Δ ([expressive_ii]).  The proof is [relative_completeness_inv]
    with the invariant (true, C) of the clause.  Its premises about
    sequential quantum programs are discharged by Lemma A.15
    ([complete_block_den] and [completeness_block], WlpFacts.v), which
    is restated first. **)

(** Lemma A.15 for sequential quantum programs, as the paper states it
    ("Consequently, ⊨par {Γ} S {Δ} implies ⊢ {Γ} S {Δ} for every
    cq-assertion Γ"), proved in WlpFacts.v ([completeness_block]) through
    the syntactic weakest precondition wlp(S, Δ). **)
Theorem completeness_seq :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      wf_assertion Σ Δ ->
      seq_valid_par Σ Γ L Δ ->
      Σ ⊢ {{ Γ }} L {{ Δ }}.
Proof. exact completeness_block. Qed.

(** Theorem 5.4: for a well-formed P with compatible branches,
      ⊨par {Γ} P {Δ}  ⟹  ⊢ {Γ} P {Δ}. **)
Lemma relative_completeness_inv :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (P : program) (θ : formula) (C : qpred dim),
      well_formed P -> separated Σ P -> compatible_branches Σ P ->
      wf_assertion Σ Γ -> wf_assertion Σ Δ ->
      is_qpred Σ C -> qdefined Σ C ->
      (forall τ η, qstate_ok η ->
          forall π, mainloop_computation Σ P (τ, η) π ->
          forall l v, post_limit Σ Δ (fun n => term_part (π n)) l ->
                      nt η (fun n => term_part (π n)) v ->
          expectation Σ (mk_assertion θ C) (τ, η) = l + v) ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }} ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }}.
Proof.
  intros dim Σ Hwf Hstd Hfix Γ Δ P θ C Hwfp Hsep Hcomp HΓ HΔ HC Hdef H36 Hv.
  (* Distributed, its premises derived by completeness for sequential quantum programs *)
  assert (Hd : Σ ⊢ Par {{ Γ }} P {{ mk_assertion (f_and θ (term_formula P)) C }}).
  { apply Distributed.
    - exact HC.
    - apply complete_block_den; try assumption.
      apply (init_valid_den Σ P Γ Δ θ C Hwf Hwfp Hsep HΔ Hv H36).
    - intros i j bra brb x e Hm. apply complete_block_den; try assumption.
      apply (comm_valid_den Σ P Δ θ C Hwf Hwfp Hsep HΔ H36 i j bra brb x e Hm). }
  destruct Δ as [ψ B].
  (* Assert-Eq: (θ ∧ TERM, C) ≡_V (θ ∧ TERM ∧ ψ, B), then Conseq to (ψ, B) *)
  apply (Conseq_prog Σ Par Γ Γ (mk_assertion (f_and (f_and θ (term_formula P)) ψ) B) (mk_assertion ψ B)
                _ HΔ (entails_refl Σ Γ)).
  - apply (Assert_Eq_prog Σ Par Γ Γ (mk_assertion (f_and θ (term_formula P)) C) _ _ Hd (quant_equiv_refl Σ Γ)).
    intros s ρ Hok. rewrite !expectation_eq. cbn [classical_part quantum_part formula_holds].
    destruct (formula_holds Σ s θ) eqn:Hθ; [| reflexivity].
    destruct (formula_holds Σ s (term_formula P)) eqn:Hterm; [| reflexivity].
    cbn [andb]. destruct (Hdef s) as [X HX]. rewrite HX.
    pose proof (term_value Σ P (mk_assertion ψ B) θ C HΔ H36 s ρ Hok Hθ Hterm) as Ht.
    rewrite (expectation_defined Σ (mk_assertion θ C) s ρ X Hθ HX) in Ht. rewrite Ht.
    rewrite expectation_eq. reflexivity.
  - split; [| split].
    + intros s Hs. unfold holds in *. cbn [classical_part formula_holds] in *.
      apply andb_true_iff in Hs as [_ Hs]. exact Hs.
    + intros s _. unfold defined_in. cbn [quantum_part]. tauto.
    + intros s X Y _ HX HY. cbn [quantum_part] in *. rewrite HX in HY. injection HY as <-.
      apply lowner_refl.
Qed.

Theorem relative_completeness :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P -> compatible_branches Σ P ->
      wf_assertion Σ Γ -> wf_assertion Σ Δ ->
      expressive_ii Σ P Δ ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }} ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }}.
Proof.
  intros dim Σ Hwf Hstd Hfix Γ Δ P Hwfp Hsep Hcomp HΓ HΔ (C & HC & Hdef & H36) Hv.
  exact (relative_completeness_inv dim Σ Hwf Hstd Hfix Γ Δ P f_true C Hwfp Hsep Hcomp HΓ HΔ HC Hdef H36 Hv).
Qed.
