(** * Main — the paper's results, in one place.

    This file restates the main theorems of the mechanization under the
    paper's numbering, so that a reader can check each statement against
    the paper without opening the proof files.  Every statement below is
    the exported theorem of its module, repeated verbatim; the proofs are
    one-line references.

    Where to read the definitions:

      Figure 1, residuals, Eff              Syntax.v
      stores, cq-states, configurations     SemanticDomain.v
      U ρ U†, q := |0⟩, measurements        QuantumActions.v
      Σ, Figure 2, ⇝*, computations, ⟦S⟧    Semantics.v
      Definition 3.1, footprints, positions WellFormed.v
      cq-assertions, Post, NT, Def. 4.1     Assertions.v
      Figure 4 (the two judgments)          Rules.v
      Definition 5.2, expressiveness        Completeness.v (Part 1)

    Hypotheses that the paper leaves implicit, and where each is stated:

      [wf_interp Σ]         Σ interprets gates by unitaries, measurements
                            by complete finite families, places every
                            quantum variable in the register, and its
                            operators on disjoint positions commute
                            (Semantics.v; the paper's "each quantum
                            variable represents a qubit").
      [standard_rels Σ]     Σ reads =, <, > on integers and Booleans
                            standardly (Semantics.v).
      [separated Σ P]       the quantum variables of distinct processes
                            sit at distinct positions (WellFormed.v).
      [branch_positions Σ P] so do the footprint-disjoint bodies of two
                            branches of one process (WellFormed.v);
                            Lemma 5.3 only.
      [fixed_outcomes Σ]    one outcome set per measurement symbol
                            (Semantics.v); completeness only.
      [wf_assertion Σ Γ]    the quantum part of Γ denotes an effect in
                            every state, which the paper's quantum
                            predicate formulas do by construction
                            (Assertions.v); a premise of the rules that
                            introduce an assertion, and of completeness.
      [expressive_ii Σ P Δ]
                            clause (ii) of expressiveness for the P and Δ
                            of Theorem 5.4, which is all its proof uses
                            (Completeness.v).

    The lemmas of Appendix A, and where each is proved:

      Lemma 3.2             [lemma_3_2] below, from Distributed.v [blocks_disjoint]
      Lemma A.1             SoundnessFacts.v [skip_den] … [if_den], put together
                            in Soundness.v [seq_derives_sound]
      Lemma A.2             SoundnessFacts.v [branch_den]
      Lemmas A.3–A.5        SoundnessFacts.v [conseq_den], [asserteq_den],
                            [auxsubst_den] for sequential quantum programs;
                            Configurations.v [conseq_prog_par], [conseq_prog_tot],
                            [asserteq_prog_par], [asserteq_prog_tot],
                            [auxsubst_prog_par], [auxsubst_prog_tot] for programs
      Lemmas A.6–A.8        not mechanized: the soundness of the distributed
                            rules is proved without reordering computations,
                            by the potential of Distributed.v and the shadows
                            of DistributedTot.v
      Lemma A.9             Distributed.v [distributed_sound]
      Lemma A.10            DistributedTot.v [distributed_tot_sound]
      Lemma A.11            Denotation.v [comm2]
      Lemma A.12            SchedulerIndependence.v [rdv_commute]
      Lemma A.13            SchedulerIndependence.v [T_choice]
      Lemma A.14            WlpFacts.v [lowner_of_traces]
      Lemma A.15            WlpFacts.v [wlp_derives], [completeness_block];
                            restated below as [lemma_A_15]

    Theorem 6.1 and the other case studies are the last theorems of the
    files in CaseStudies/. **)

From Stdlib Require Import Lists.List.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules Configurations Distributed Soundness
                                Completeness SchedulerIndependence.

(** ****************************************************************** **)
(** * Lemma 3.2 (Disjoint sequential quantum programs)                   **)
(** ****************************************************************** **)

(** "Let P ≡ S_1 ∥ ⋯ ∥ S_N be well formed and let L_i be a sequential
    quantum program occurring in S_i, or skip, for each i.  Then for all
    i ≠ j, L_i and L_j change disjoint classical variables, neither changes
    a variable the other reads, and they act on disjoint quantum
    registers."  "Occurring in S_i" is read as: the footprints of L_i lie
    within those of S_i ([res_sub], Configurations.v), which holds of
    every sequential quantum program of S_i and of skip. **)
Theorem lemma_3_2 :
  forall (P : program) i j Si Sj (L L' : lblock),
    well_formed P -> i <> j ->
    nth_error P i = Some Si -> nth_error P j = Some Sj ->
    res_sub (r_more L) Si -> res_sub (r_more L') Sj ->
    disjoint (lblock_change L) (lblock_cv L')
    /\ disjoint (lblock_change L') (lblock_cv L)
    /\ qv_disjoint (lblock_qv L) (lblock_qv L').
Proof.
  intros P i j Si Sj L L' (_ & Hown & _). exact (blocks_disjoint P i j Si Sj L L' Hown).
Qed.

(** ****************************************************************** **)
(** * Theorem 5.1 (Soundness)                                            **)
(** ****************************************************************** **)

(** "For every well-formed LocQHL program P and cq-assertions Γ, Δ, the
    following hold.  (1) If ⊢ {Γ} P {Δ} then ⊨par {Γ} P {Δ}.  (2) If
    ⊢tot {Γ} P {Δ} then ⊨tot {Γ} P {Δ}."

    "Every sequential quantum program is a well-formed LocQHL program with
    one process" (Section 3), so the theorem covers them; the mechanization
    also states it directly for sequential quantum programs, under the
    sequential judgment of Rules.v, as Lemma A.1 and (4) of Appendix A.1
    do. **)

(** (1), programs. **)
Theorem theorem_5_1_par :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }} ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }}.
Proof. exact soundness_par. Qed.

(** (2), programs. **)
Theorem theorem_5_1_tot :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P ->
      Σ ⊢ Tot {{ Γ }} P {{ Δ }} ->
      Σ ⊨ₜ {{ Γ }} P {{ Δ }}.
Proof. exact soundness_tot. Qed.

(** (1), sequential quantum programs. **)
Theorem theorem_5_1_seq_par :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      Σ ⊢ {{ Γ }} L {{ Δ }} ->
      seq_valid_par Σ Γ L Δ.
Proof. exact soundness_seq_par. Qed.

(** (2), sequential quantum programs. **)
Theorem theorem_5_1_seq_tot :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      Σ ⊢ {{ Γ }} L {{ Δ }} ->
      seq_valid_tot Σ Γ L Δ.
Proof. exact soundness_seq_tot. Qed.

(** ****************************************************************** **)
(** * Lemma 5.3 (Scheduler independence)                                 **)
(** ****************************************************************** **)

(** "Let P have compatible branches.  All computations from the same input
    cq-state (σ, ρ) have the same terminated part ⋃_n term(G_n).  The same
    holds for computations that start with classical state τ, quantum
    state η, and every process at the start of its do … od loop."  Two
    computations have the same terminated part when their terminated parts
    are mutually cofinal ([same_terminated], Semantics.v). **)
Theorem lemma_5_3 :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall s (ρ : qstate dim) π π',
      qstate_ok ρ -> computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      same_terminated π π'.
Proof. exact scheduler_independence_prog. Qed.

Theorem lemma_5_3_mainloop :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall τ (η : qstate dim) π π',
      qstate_ok η -> mainloop_computation Σ P (τ, η) π -> mainloop_computation Σ P (τ, η) π' ->
      same_terminated π π'.
Proof. exact scheduler_independence_mainloop. Qed.

(** "For such a program Post_Δ(π) and NT(π) do not depend on π." **)
Corollary lemma_5_3_post :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall (Δ : assertion dim) s (ρ : qstate dim) π π' l l',
      nonneg_assertion Σ Δ -> qstate_ok ρ ->
      computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      post_limit Σ Δ (fun n => term_part (π n)) l -> post_limit Σ Δ (fun n => term_part (π' n)) l' ->
      l = l'.
Proof. exact post_limit_sched_indep. Qed.

Corollary lemma_5_3_nt :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall s (ρ : qstate dim) π π' v v',
      qstate_ok ρ ->
      computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      nt ρ (fun n => term_part (π n)) v -> nt ρ (fun n => term_part (π' n)) v' ->
      v = v'.
Proof. exact nt_sched_indep. Qed.

(** ****************************************************************** **)
(** * Theorem 5.4 (Relative completeness) and Lemma A.15                 **)
(** ****************************************************************** **)

(** "Assume that the cq-assertion language is expressive.  For every
    well-formed LocQHL program P with compatible branches and cq-assertions
    Γ, Δ, with P, Γ, and Δ over a fixed finite set of registers,
    ⊨par {Γ} P {Δ} ⟹ ⊢ {Γ} P {Δ}."
    Expressiveness enters as clause (ii) for this P and Δ, and
    [theorem_5_4_premises_skip_program] (Completeness.v) shows that the
    premises about P, Γ and Δ can hold together. **)
Theorem theorem_5_4 :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (P : program),
      well_formed P -> separated Σ P -> compatible_branches Σ P ->
      wf_assertion Σ Γ -> wf_assertion Σ Δ ->
      expressive_ii Σ P Δ ->
      Σ ⊨ₚ {{ Γ }} P {{ Δ }} ->
      Σ ⊢ Par {{ Γ }} P {{ Δ }}.
Proof. exact relative_completeness. Qed.

(** Lemma A.15: "⊨par {Γ} S {Δ} implies ⊢ {Γ} S {Δ} for every cq-assertion
    Γ", for sequential quantum programs. **)
Theorem lemma_A_15 :
  forall dim (Σ : interp dim),
    wf_interp Σ -> standard_rels Σ -> fixed_outcomes Σ ->
    forall (Γ Δ : assertion dim) (L : lblock),
      wf_assertion Σ Δ ->
      seq_valid_par Σ Γ L Δ ->
      Σ ⊢ {{ Γ }} L {{ Δ }}.
Proof. exact completeness_seq. Qed.
