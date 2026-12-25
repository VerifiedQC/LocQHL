# Architecture

This file describes every file of the mechanization and lists the points
where the mechanized statements differ from the paper's text.  The theorem,
figure, section and equation numbers are the paper's.
[`Core/Main.v`](Core/Main.v) restates the results of Sections 3 and 5 under
the paper's numbering (`lemma_3_2`, `theorem_5_1_par`, `theorem_5_1_tot`,
`lemma_5_3`, `theorem_5_4`, `lemma_A_15`) and is the file to read first.

## Correspondence with the paper's statements

The syntax (Fig. 1), the operational semantics (Fig. 2), computations and
Definition 4.1, the cq-assertion language, Definition 3.1 and the proof system
(Fig. 4) are mechanized as the paper states them.  The mechanized theorems
differ from the paper's text in the following points.

- **Sequential quantum programs.**  Definition 4.1 and Theorem 5.1 concern
  well-formed LocQHL programs, and every sequential quantum program is a
  well-formed LocQHL program with one process (Section 3).  The mechanization
  keeps a separate judgment and validity notion for sequential quantum programs
  and proves soundness for them directly.
- **Hypotheses of Theorem 5.1.**  Two hypotheses are explicit where the paper
  leaves them implicit: the structure Σ reads the comparison symbols standardly
  (`standard_rels`), and Σ places the quantum variables of distinct processes
  at distinct positions (`separated`).  The rules that introduce an assertion
  out of nothing (the sequential axioms and Conseq) carry the paper's formation
  condition that quantum parts are effects (`wf_assertion`), which the
  semi-deep assertion syntax does not enforce by construction.
- **Hypotheses of Theorem 5.4.**  The theorem is proved from Definition 5.2
  (compatible branches) and clause (ii) of the expressiveness conditions of
  Section 5.5 for the given P and Δ (`expressive_ii`).  Only clause (ii) is
  used, and only for the P and Δ of the theorem: the weakest precondition of
  clause (i) is built from the formers of the assertion language
  (`Core/WlpFacts.v`), and the precondition Γ^δ of Appendix A.7 is
  `(true, [φ]·A)`, which needs no δ_A.  Clause (ii) is not assumed for every
  program at once, because over a register of `dim` qubits that form cannot
  hold (`Core/Completeness.v` explains why).  Two more hypotheses are explicit:
  Γ and Δ are effect-valued (`wf_assertion`, essential for Δ), and each
  measurement symbol has one outcome set (`fixed_outcomes`).  All premises of
  the theorem about P, Γ and Δ hold together for a one-process program
  (`theorem_5_4_premises_skip_program`), so the theorem is not vacuous.
- **Lemma 5.3.**  The corollary that `Post_Δ(π)` and `NT(π)` do not depend on
  the computation is proved as `post_limit_sched_indep`, `nt_sched_indep` and
  `expressive_ii_well_posed`.  The proof does not use the checkpoint normal
  form of Lemma A.8 but compares every computation with a canonical multiset of
  final checkpoints, and it needs one more placement hypothesis,
  `branch_positions`.

## `Core/`, in dependency order

The files are arranged for a reader who wants to check the statements
against the paper.  The definition files (Syntax.v through Rules.v, and
Part 1 of Completeness.v) contain no proofs and follow the paper's order;
every notion a main statement mentions is defined in one of them.  The
proof files keep their internal definitions (potentials, invariants,
weakest preconditions) next to the lemmas that use them, and each main
theorem is the last item of its file.  `Core/Main.v` collects the main
statements.

| File | Contents |
| --- | --- |
| `Syntax.v` | Figure 1: values, expressions, registers, sequential quantum programs, actions, sequential quantum processes, distributed programs; residuals, footprint variables, substitution, notation |
| `ListFacts.v` | lists as multisets (`flat_map` and `filter` up to permutation) and real-valued sums `Rsum` |
| `QuantumActions.v` | the quantum primitives (`U`, `q := \|0⟩`, measurement) on density matrices and their dual (Heisenberg) action |
| `SemanticDomain.v` | stores, cq-states, cq-ensembles, local configurations, occurrences, mixed configurations, `term(G)`, traces |
| `Semantics.v` | the structure `Σ` and `wf_interp`, Figure 2 (`→ₗ`, `⇝`), computations and rounds `⟹` of Section 4.2; then `standard_rels`, `fixed_outcomes`, the function `⟦S⟧` (`denote1`), main-loop configurations and the multiset `⋃ term(G_n)` of Lemma 5.3 (`same_terminated`) |
| `WellFormed.v` | footprints of program phrases, Definition 3.1 (`well_formed`), and the placement hypotheses `separated` and `branch_positions` |
| `Assertions.v` | cq-assertions, `V_Γ`, `≡_V`, entailment `⊨[Σ]`, `Post`, `NT`, Definition 4.1 for programs (`⊨ₚ`, `⊨ₜ`) and for sequential quantum programs (`seq_valid_par`, `seq_valid_tot`), and equation (4) (`valid_den`) |
| `Rules.v` | Figure 4 as two judgments: `seq_derives` (`Σ ⊢ {{Γ}} S {{Δ}}`, sequential quantum programs, no mode) and `derives` (`Σ ⊢ m {{Γ}} P {{Δ}}`, programs, indexed by the mode `Par`/`Tot`); Conseq, Assert-Eq and Aux-Subst appear in both |
| `TraceFacts.v` | the Löwner-order/trace bridge, Kraus completeness, closure of state legitimacy under the actions |
| `Denotation.v` | `⟦S⟧` of sequential quantum programs, adequacy of `→ₗ`, termination of their computations, independence of blocks with disjoint footprints (Lemma 3.2) |
| `SoundnessFacts.v` | substitution and agreement lemmas, limits, the sequential rules and the auxiliary rules for sequential quantum programs (soundness of QHL⁺), Appendix A.1 |
| `Configurations.v` | the invariant of reachable configurations, trace preservation, and the auxiliary rules for programs (Aux-Subst by transport) |
| `Distributed.v` | soundness of Distributed through a potential on occurrences (no reordering of computations) |
| `DistributedTot.v` | soundness of Distributed-tot through θ-lineage shadows and a decreasing measure |
| `Soundness.v` | the two inductions over derivations and Theorem 5.1 |
| `WlpFacts.v` | Lemma A.14, the syntactic weakest precondition of a sequential quantum program, Lemma A.15 (`wlp_derives`, `completeness_block`); proof material only |
| `ProgCompleteness.v` | computations composed from a prefix and continuations, the canonical scheduler, main-loop configurations, and the three facts Theorem 5.4 needs of an invariant |
| `Completeness.v` | Definition 5.2 and clause (ii) of expressiveness (Part 1); a program for which all premises of Theorem 5.4 hold (Part 2); Lemma A.15 restated (`completeness_seq`) and Theorem 5.4 (`relative_completeness`), the last item of the file (Part 3) |
| `SchedulerIndependence.v` | the proof of Lemma 5.3: rendezvous at checkpoints, Lemmas A.12 and A.13 (enabled rendezvous commute), the canonical multiset, lineages; the statements (`scheduler_independence_prog`, `scheduler_independence_mainloop`, `post_limit_sched_indep`, `nt_sched_indep`, `expressive_ii_well_posed`) are at the end of the file |
| `Main.v` | **start here**: Lemma 3.2, Theorem 5.1, Lemma 5.3, Theorem 5.4 and Lemma A.15 restated under the paper's numbering, with a table of the hypotheses the paper leaves implicit and where each is defined, and a table of the lemmas of Appendix A and where each is proved |

The paper's sequential quantum program S is the type `lblock`, ranged over
by `L` in the Rocq text, and its
sequential quantum process is `gproc`.  The paper's "P a sequential quantum
program or a well-formed LocQHL program" (Definition 4.1, Theorem 5.1) is
rendered as two judgments and two validity relations, one per kind of
subject, since the triple premises of the distributed rules are always
sequential and the mode plays no role for them.

## `CaseStudies/`

Each case study derives its ⊢tot triple in the proof system and obtains the
valid triple from Theorem 5.1.  The matrix facts behind the derivations
(completeness of the Bell measurements, Lemma C.2, the Kraus identities of one
distillation attempt) are in separate files that depend on QuantumLib only.

Every case study has the same shape, in numbered parts: (1) the protocol
as a LocQHL program whose definition reads like the paper's figure (gate
symbols, measurements, guarded loops); (2) a concrete structure Σ with the
proof that it is as the paper assumes; (3) the matrices, the specification
and the loop invariant; (4) the assertions of the derivation, written out
and named, and every side condition of the rules (formation of assertions,
fresh variables, the entailments of the Conseq steps, the conditions of
Distributed-tot) as a named lemma; (5) the derivation itself, which
consists of rule applications only and follows the steps of the
paper's derivation figure (Steps I–V of Figs. 5, 9 and 11 and of
Appendix C; Steps I–III of Fig. 8 for distillation), each step preceded
by its derivation tree in a comment; (6) the valid triple obtained
from the derivation by Theorem 5.1, the last theorem of the file.  To
compare a proof with the paper's figure, read Part 5: `step_I` is the
initialization block, `step_II` the local corrections, `step_III` the
communication premises, `step_III'` the bound-function premises,
`step_IV` Distributed / Distributed-tot and `step_V` the final Conseq.
Distillation follows the three steps of Fig. 8 instead: `step_I` the
initialization block, `step_II` the communication premises (with
`step_II'` the bound-function premises of Distributed-tot, from the
paragraph Termination of Appendix B.3) and `step_III` Distributed-tot,
followed by the Conseq of `derivable_tot`.

| File | Contents |
| --- | --- |
| `Common.v` | what every case study shares: the standard reading of =, <, >, Boolean flags and completion bits as pending-correction bits, the bound function pending(…), the computational-basis measurement, locality of padded gates (`wf_interp_of`), projectors as effects, and tactics for well-formedness, separation and the enumeration of matching pairs |
| `BellComplete.v` | the matrix fact behind teleportation: ρψ ⊗ Φ⁺ is below the sum of the four Bell-branch preconditions (QuantumLib only) |
| `Teleportation.v` | Theorem 6.1: two processes, two channels; the valid triples `teleportation_par` and `teleportation` |
| `SwapComplete.v` | the matrix fact behind entanglement swapping: the two pre-shared pairs are below the sum of Charlie's four branch preconditions (QuantumLib only) |
| `EntanglementSwapping.v` | Theorem 6.2 (Figs. 6 and 9): three processes, two channels; `entanglement_swapping` |
| `NonlocalCNOTComplete.v` | Lemma C.2 and the matrix fact behind the non-local CNOT, for an arbitrary normalized input α\|00⟩ + β\|01⟩ + γ\|10⟩ + δ\|11⟩ (QuantumLib only) |
| `NonlocalCNOT.v` | Theorem C.1 (Figs. 10 and 11): a measurement in each process, two channels in opposite directions; `nonlocal_cnot` |
| `RSP.v` | Theorem C.3: a gate R(α) parameterized by a real classical variable, a triple over a continuum of target states; `remote_state_preparation` |
| `PhaseChoice.v` | Theorem C.4: the scheduler selects which of two sends fires, the postcondition relates the record s of the choice to the state; the program has no compatible branches; `phase_choice_correct` |
| `DiagPred.v` | operators diagonal in the computational basis on a register of d qubits, given by a function of bit strings (`dg`), and how conjugation by CNOT and by the outcome projectors acts on them (QuantumLib only) |
| `Derived.v` | rules derived from Figure 4 for backward reasoning: the precondition of a two-outcome measurement (Meas, Aux-Subst, Branch-Accum), of a conditional (If, Conseq), and the precondition function `wp` with its rule `wp_rule`; not used by the case studies |
| `Distillation.v` | Theorem 6.3, first triple (Figs. 7 and 8): quantum arrays indexed by the attempt counters, measurements inside the communication bodies, the structure Σ_n on the 4(n + 1) qubits of attempts 0, …, n, for every n ≥ 1; the Bell projectors of Section 6.3 (Part 2), the assertions and the derivation (Parts 5 and 6) for any predicate symbol C of the invariant, then their side conditions for C = Distill; `distillation_pass` |
| `Blocks.v` | the operators of one attempt as blocks I ⊗ A ⊗ I of a 16 × 16 operator at a symbolic position: the operators of the Core are blocks, blocks multiply and conjugate locally, and blocks of different attempts commute (QuantumLib only) |
| `GoodLocal.v` | the 16 × 16 identities of one attempt: the Kraus identities (61), Good_k, Rej_k and \|β00⟩⟨β00\| ⊗ I as projectors, and Pass_k both as the paper's Bell-projector sum and as the parity projector of the first triple (`Pass16_diag`) (QuantumLib only) |
| `DistillGood.v` | Theorem 6.3, second triple: E_n^good, Distill^good and \|β00⟩ on the retained pair, and the side conditions of the shared derivation for C = Distill^good; `distillation_good` |

Entanglement distillation follows the layout above, with two
particularities.  Its derivation is parametric in the number of attempts
n, and the two triples of Theorem 6.3 share it ("the same θ, the same
bound function and the same rule steps", Appendix B.3): Parts 5 and 6 of
`Distillation.v` are stated in a section parametrized by the predicate
symbol C of the invariant (θ, C(k_A, k_B, m_A, m_B)), whose quantum side
conditions (the branch sums of Step I and of the retries, Assert-Eq at
k_A = n, and the exit) are its hypotheses.  `Distillation.v` discharges
them for C = Distill, whose predicates are diagonal in the computational
basis so that each is an identity between functions of bit strings
(`DiagPred.v`), and `DistillGood.v` for C = Distill^good, with the
Bell-basis operators of `GoodLocal.v` through the blocks of `Blocks.v`.
The invariant's θ is the paper's in the form it takes at k_A = k_B.  The
derivation is named after the three steps of Fig. 8, whose Step II is the
communication premises, since the processes have no local blocks after
initialization.
