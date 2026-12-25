(** * Rules — the proof system for LOCC protocols (Section 5, Figure 4).

    Part 1 is Figure 4, one constructor per rule and per kind of subject,
    named as in the figure, with the rule quoted above it:

      Sequential rules    Assign, Unitary, Meas, Init, Skip, Seq, If
      Distributed rules   Distributed, Distributed-tot
      Auxiliary rules     Conseq, Assert-Eq, Branch-Accum, Aux-Subst

    "We write ⊢ {(φ, A)} P {(ψ, B)} when a triple can be derived using the
    proof rules, and ⊢tot when it can be derived in the system in which
    Distributed-tot replaces Distributed and every other rule is read with
    ⊢tot in place of ⊢."  The paper's P is a well-formed LocQHL program, and
    "every sequential quantum program is a well-formed LocQHL program with
    one process" (Section 3); the mechanization keeps the two kinds of
    subject apart, so there are two judgments.  [seq_derives], written Σ ⊢ {{Γ}} S {{Δ}}, is the judgment
    on sequential quantum programs; it carries no mode, since "all triple
    premises concern sequential quantum programs, for which ⊢ and ⊢tot
    coincide" (Figure 4).  [derives], written Σ ⊢ m {{Γ}} P {{Δ}}, is the
    judgment on programs, indexed by the [mode] m: ⊢ is [Par], ⊢tot is
    [Tot].  Conseq, Assert-Eq and Aux-Subst apply to both kinds of subject
    and so appear in both judgments, in the second with the suffix [_prog].

    The paper's Γ, Δ range over cq-assertions, whose quantum parts are
    quantum predicate formulas and so denote effects by construction.  The
    semi-deep [qpred] of Assertions.v need not, so the rules that introduce
    an assertion from nothing — the sequential axioms and the conclusions
    of Conseq — carry that formation condition as the premise
    [wf_assertion]; every other assertion in a derivation inherits it.

    Part 2 holds the assertion transformers F_U, F_init, F_M(y) and the
    bookkeeping of the distributed rules (S_init, TERM, matching pairs),
    defined before Part 1 because the rules mention them. **)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import ZArith.BinInt.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics
                                WellFormed Assertions.
Import ListNotations.

Inductive mode : Type := Par | Tot.   (* ⊢ and ⊢tot *)

(** ****************************************************************** **)
(** * Part 2 (first) — What the rules refer to                          **)
(** ****************************************************************** **)

(** ** The Kraus predicate transformers of Section 5.1
      F_U(t)[q̄](A),  F_init[q](A),  F_M(y)[q̄](A),
    applied to the quantum part of an assertion, its classical part kept. **)
Definition pre_unitary {dim} (Γ : assertion dim) (U : usym) (ts : list expr) (qs : list reg)
  : assertion dim :=
  mk_assertion (classical_part Γ) (q_gate U ts qs (quantum_part Γ)).

Definition pre_init {dim} (Γ : assertion dim) (q : reg) : assertion dim :=
  mk_assertion (classical_part Γ) (q_init q (quantum_part Γ)).

(** (φ[y/x], F_M(y)[q̄](A[y/x])) and (φ ∧ x = y, A), the pre- and
    postcondition of Meas. **)
Definition pre_meas {dim} (Γ : assertion dim) (x y : var) (M : msym) (qs : list reg)
  : assertion dim :=
  mk_assertion (formula_subst (classical_part Γ) x (e_var y))
               (q_meas M (e_var y) qs (qpred_subst (quantum_part Γ) x (e_var y))).

Definition post_meas {dim} (Γ : assertion dim) (x y : var) : assertion dim :=
  mk_assertion (f_and (classical_part Γ) (f_eq (e_var x) (e_var y))) (quantum_part Γ).

(** ** Bookkeeping of the distributed rules (Fig. 4, Section 5.2) **)

(** S_init ≜ S_{1,0}; ⋯; S_{N,0}, the initialization blocks in sequence. **)
Fixpoint seq_all (Ls : list lblock) : lblock :=
  match Ls with
  | []        => l_skip
  | [L]       => L
  | L :: rest => l_seq L (seq_all rest)
  end.

Definition init_block (P : program) : lblock := seq_all (map p_init P).

(** TERM ≡ ⋀_{i=1}^{N} ⋀_{a=1}^{m_i} ¬b_{i,a}: every Boolean guard is false. **)
Definition term_formula (P : program) : formula :=
  fconj (flat_map (fun S => map (fun br => f_not (f_bexp (br_cond br))) (p_loop S)) P).

(** "The communication premises range over all pairs of branches (i, a),
    (j, b) with i < j and matching α_{i,a}, α_{j,b}", with
    Eff(α_{i,a}, α_{j,b}) ≡ x := e. **)
Inductive matching_pair (P : program) : nat -> nat -> branch -> branch -> var -> expr -> Prop :=
| mk_matching_pair : forall i j Si Sj a b bra brb x e,
    (i < j)%nat ->
    nth_error P i = Some Si ->
    nth_error P j = Some Sj ->
    nth_error (p_loop Si) a = Some bra ->
    nth_error (p_loop Sj) b = Some brb ->
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
    matching_pair P i j bra brb x e.

(** θ ∧ b_{i,a} ∧ b_{j,b} **)
Definition pair_guard (θ : formula) (bra brb : branch) : formula :=
  f_and θ (f_and (f_bexp (br_cond bra)) (f_bexp (br_cond brb))).

(** Eff(α_{i,a}, α_{j,b}); S_{i,a}; S_{j,b} **)
Definition comm_block (bra brb : branch) (x : var) (e : expr) : lblock :=
  l_seq (l_assign x e) (l_seq (br_body bra) (br_body brb)).

(** ⋀ ¬(b_{i,a} ∧ b_{j,b}) over the matching pairs, at a state σ. **)
Definition no_pair_enabled {dim} (Σ : interp dim) (P : program) (s : store) : Prop :=
  forall i j bra brb x e, matching_pair P i j bra brb x e ->
    ~ (holds Σ s (f_bexp (br_cond bra)) /\ holds Σ s (f_bexp (br_cond brb))).

(** ****************************************************************** **)
(** * Part 1 — Figure 4                                                 **)
(** ****************************************************************** **)

#[local] Set Warnings "-postfix-notation-not-level-1".
Reserved Notation "Σ '⊢' '{{' Γ '}}' S '{{' Δ '}}'"
  (at level 70, Γ at level 99, S at level 99, Δ at level 99).
Reserved Notation "Σ '⊢' m '{{' Γ '}}' P '{{' Δ '}}'"
  (at level 70, m at level 0, Γ at level 99, P at level 99, Δ at level 99).

(** ** The judgment on sequential quantum programs:  ⊢ {Γ} S {Δ} **)

Inductive seq_derives {dim} (Σ : interp dim)
    : assertion dim -> lblock -> assertion dim -> Prop :=

(** *** Sequential rules **)

(** (Assign)   ⊢ {(φ[e/x], A[e/x])} x := e {(φ, A)} **)
| Assign : forall Γ x e,
    wf_assertion Σ Γ ->
    Σ ⊢ {{ assertion_subst Γ x e }} <{ x := e }> {{ Γ }}

(** (Unitary)  ⊢ {(φ, F_U(t)[q̄](A))} U(t)[q̄] {(φ, A)} **)
| Unitary : forall Γ U ts qs,
    wf_assertion Σ Γ ->
    Σ ⊢ {{ pre_unitary Γ U ts qs }} <{ U @ ts @ qs }> {{ Γ }}

(** (Meas)     y ∉ free(φ) ∪ cv(A) ∪ {x}
               ──────────────────────────────────────────────────────────
               ⊢ {(φ[y/x], F_M(y)[q̄](A[y/x]))} x := M[q̄] {(φ ∧ x = y, A)} **)
| Meas : forall Γ x M qs y,
    wf_assertion Σ Γ ->
    ~ In y (assertion_vars Γ) -> y <> x ->
    Σ ⊢ {{ pre_meas Γ x y M qs }} <{ x <- M @ qs }> {{ post_meas Γ x y }}

(** (Init)     ⊢ {(φ, F_init[q](A))} q := |0⟩ {(φ, A)} **)
| Init : forall Γ q,
    wf_assertion Σ Γ ->
    Σ ⊢ {{ pre_init Γ q }} <{ init q }> {{ Γ }}

(** (Skip)     ⊢ {(φ, A)} skip {(φ, A)} **)
| Skip : forall Γ,
    wf_assertion Σ Γ ->
    Σ ⊢ {{ Γ }} <{ skip }> {{ Γ }}

(** (Seq)      ⊢ {(φ, A)} S_1 {(ψ, B)}    ⊢ {(ψ, B)} S_2 {(θ, C)}
               ─────────────────────────────────────────────────
               ⊢ {(φ, A)} S_1; S_2 {(θ, C)} **)
| Seq : forall Γ Δ Θ L1 L2,
    Σ ⊢ {{ Γ }} L1 {{ Δ }} ->
    Σ ⊢ {{ Δ }} L2 {{ Θ }} ->
    Σ ⊢ {{ Γ }} <{ L1 ; L2 }> {{ Θ }}

(** (If)       ⊢ {(φ ∧ b, A)} S_1 {(ψ, B)}    ⊢ {(φ ∧ ¬b, A)} S_0 {(ψ, B)}
               ───────────────────────────────────────────────────────────
               ⊢ {(φ, A)} if b then S_1 else S_0 fi {(ψ, B)} **)
| If : forall Γ Δ b L1 L0,
    Σ ⊢ {{ assertion_restrict Γ b }} L1 {{ Δ }} ->
    Σ ⊢ {{ assertion_restrict Γ (b_not b) }} L0 {{ Δ }} ->
    Σ ⊢ {{ Γ }} <{ if b then L1 else L0 fi }> {{ Δ }}

(** *** Auxiliary rules, for sequential quantum programs **)

(** (Conseq)   (φ', A') ⊨ (φ, A)    ⊢ {(φ, A)} P {(ψ, B)}    (ψ, B) ⊨ (ψ', B')
               ──────────────────────────────────────────────────────────────
               ⊢ {(φ', A')} P {(ψ', B')} **)
| Conseq : forall Γ' Γ Δ Δ' L,
    wf_assertion Σ Δ' ->
    Γ' ⊨[Σ] Γ ->
    Σ ⊢ {{ Γ }} L {{ Δ }} ->
    Δ ⊨[Σ] Δ' ->
    Σ ⊢ {{ Γ' }} L {{ Δ' }}

(** (Assert-Eq)   ⊢ {Γ} P {Δ}    Γ ≡_V Γ'    Δ ≡_V Δ'
                  ───────────────────────────────────
                  ⊢ {Γ'} P {Δ'} **)
| Assert_Eq : forall Γ Γ' Δ Δ' L,
    Σ ⊢ {{ Γ }} L {{ Δ }} ->
    Γ ≡V[Σ] Γ' ->
    Δ ≡V[Σ] Δ' ->
    Σ ⊢ {{ Γ' }} L {{ Δ' }}

(** (Branch-Accum)   ⊢ {(φ, A_i)} S {(ψ_i, B)} (i ∈ J)    ⊨ ¬(ψ_i ∧ ψ_j) for every i ≠ j
                     ∑_{i ∈ J} A_i a quantum predicate formula
                     ────────────────────────────────────────────────────────────
                     ⊢ {(φ, ∑_{i ∈ J} A_i)} S {(⋁_{i ∈ J} ψ_i, B)}
    The finite family J is the list [fam] of pairs (A_i, ψ_i). **)
| Branch_Accum : forall φ B L (fam : list (qpred dim * formula)),
    (forall Ai ψi, In (Ai, ψi) fam ->
       Σ ⊢ {{ mk_assertion φ Ai }} L {{ mk_assertion ψi B }}) ->
    (forall i j Ai ψi Aj ψj, i <> j ->
       nth_error fam i = Some (Ai, ψi) -> nth_error fam j = Some (Aj, ψj) ->
       exclusive Σ ψi ψj) ->
    is_qpred Σ (qsum (map fst fam)) ->
    Σ ⊢ {{ mk_assertion φ (qsum (map fst fam)) }} L
        {{ mk_assertion (fdisj (map snd fam)) B }}

(** (Aux-Subst)   ⊢ {Γ} P {Δ}    y ∉ read(P) ∪ change(P)
                  ─────────────────────────────────────
                  ⊢ {Γ[v/y]} P {Δ[v/y]} **)
| Aux_Subst : forall Γ Δ L y (v : val),
    ~ In y (lblock_read L ++ lblock_change L) ->
    Σ ⊢ {{ Γ }} L {{ Δ }} ->
    Σ ⊢ {{ assertion_subst Γ y (e_val v) }} L {{ assertion_subst Δ y (e_val v) }}

where "Σ '⊢' '{{' Γ '}}' S '{{' Δ '}}'" := (seq_derives Σ Γ S Δ).

(** ** The judgment on programs:  ⊢ {Γ} P {Δ}  and  ⊢tot {Γ} P {Δ} **)

Inductive derives {dim} (Σ : interp dim)
    : mode -> assertion dim -> program -> assertion dim -> Prop :=

(** *** Distributed rule
    P ≡ S_1 ∥ ⋯ ∥ S_N,  S_i ≡ S_{i,0}; do □_{a=1}^{m_i} b_{i,a}; α_{i,a} → S_{i,a} od.

    (Distributed)
        ⊢ {Γ} S_{1,0}; ⋯; S_{N,0} {(θ, C)}
        ⊢ {(θ ∧ b_{i,a} ∧ b_{j,b}, C)} Eff(α_{i,a}, α_{j,b}); S_{i,a}; S_{j,b} {(θ, C)}
        ─────────────────────────────────────────────────────────────────────
        ⊢ {Γ} P {(θ ∧ TERM, C)}
    The invariant (θ, C) is a cq-assertion, i.e. C is a quantum predicate
    formula; the semi-deep [qpred] makes that an explicit premise. **)
| Distributed : forall Γ θ C P,
    wf_assertion Σ (mk_assertion θ C) ->
    Σ ⊢ {{ Γ }} init_block P {{ mk_assertion θ C }} ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       Σ ⊢ {{ mk_assertion (pair_guard θ bra brb) C }}
           comm_block bra brb x e
           {{ mk_assertion θ C }}) ->
    Σ ⊢ Par {{ Γ }} P {{ mk_assertion (f_and θ (term_formula P)) C }}

(** (Distributed-tot)
        ⊢ {Γ} S_{1,0}; ⋯; S_{N,0} {(θ, C)}     θ → t ≥ 0     θ ∧ ⋀ ¬(b_{i,a} ∧ b_{j,b}) → TERM
        ⊢ {(θ ∧ b_{i,a} ∧ b_{j,b}, C)} Eff(α_{i,a}, α_{j,b}); S_{i,a}; S_{j,b} {(θ, C)}
        ⊢ {(θ ∧ b_{i,a} ∧ b_{j,b} ∧ t = ξ, I)} Eff(α_{i,a}, α_{j,b}); S_{i,a}; S_{j,b} {(t < ξ, I)}
        ─────────────────────────────────────────────────────────────────────────────
        ⊢tot {Γ} P {(θ ∧ TERM, C)}
    "t is an integer expression, ξ is an integer variable with
    ξ ∉ free(θ) ∪ read(t) ∪ cv(P), and the two implications must be valid."
    The implications are stated semantically; "t is an integer expression"
    is the typing assumption that t has an integer value under θ. **)
| Distributed_tot : forall Γ θ C P t ξ,
    wf_assertion Σ (mk_assertion θ C) ->
    ~ In ξ (formula_vars θ ++ expr_vars t ++ program_cv P) ->
    (forall s, holds Σ s θ -> exists z, eval Σ s t = v_int z /\ (0 <= z)%Z) ->
    (forall s, holds Σ s θ -> no_pair_enabled Σ P s -> holds Σ s (term_formula P)) ->
    Σ ⊢ {{ Γ }} init_block P {{ mk_assertion θ C }} ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       Σ ⊢ {{ mk_assertion (pair_guard θ bra brb) C }}
           comm_block bra brb x e
           {{ mk_assertion θ C }}) ->
    (forall i j bra brb x e, matching_pair P i j bra brb x e ->
       Σ ⊢ {{ mk_assertion (f_and (pair_guard θ bra brb) (f_eq t (e_var ξ))) q_id }}
           comm_block bra brb x e
           {{ mk_assertion (f_bexp (b_lt t (e_var ξ))) q_id }}) ->
    Σ ⊢ Tot {{ Γ }} P {{ mk_assertion (f_and θ (term_formula P)) C }}

(** *** Auxiliary rules, for programs **)

(** (Conseq) **)
| Conseq_prog : forall m Γ' Γ Δ Δ' P,
    wf_assertion Σ Δ' ->
    Γ' ⊨[Σ] Γ ->
    Σ ⊢ m {{ Γ }} P {{ Δ }} ->
    Δ ⊨[Σ] Δ' ->
    Σ ⊢ m {{ Γ' }} P {{ Δ' }}

(** (Assert-Eq) **)
| Assert_Eq_prog : forall m Γ Γ' Δ Δ' P,
    Σ ⊢ m {{ Γ }} P {{ Δ }} ->
    Γ ≡V[Σ] Γ' ->
    Δ ≡V[Σ] Δ' ->
    Σ ⊢ m {{ Γ' }} P {{ Δ' }}

(** (Aux-Subst)   y ∉ read(P) ∪ change(P) **)
| Aux_Subst_prog : forall m Γ Δ P y (v : val),
    ~ In y (program_read P ++ program_change P) ->
    Σ ⊢ m {{ Γ }} P {{ Δ }} ->
    Σ ⊢ m {{ assertion_subst Γ y (e_val v) }} P {{ assertion_subst Δ y (e_val v) }}

where "Σ '⊢' m '{{' Γ '}}' P '{{' Δ '}}'" := (derives Σ m Γ P Δ).
