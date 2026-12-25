(** * Assertions — cq-assertions, expectation, entailment, and the validity
      of correctness formulas (Section 4).

    Part 1 follows Section 4 in order, so it can be checked against the
    paper line by line:

      (φ, A)                      cq-assertion (4.1)                  [assertion]
      σ(A), ⟦A⟧_σ                 interpretation of A in σ (4.1)      [qpred_denote]
      V_Γ(σ, ρ)                   expectation (4.1)                   [expectation]
      Γ ≡_V Δ                     quantitative equivalence (4.1)      [quant_equiv]
      (φ, A) ⊨ (ψ, B)             entailment (4.1)                    [entails]
      Post_Δ(E), Post_Δ(π), NT(π) (4.2)                               [post_ens], [post_limit], [nt]
      ⊨tot, ⊨par                  Definition 4.1                      [valid_tot], [valid_par],
                                                                      [seq_valid_tot], [seq_valid_par]

    Part 2 holds what the proof rules need of assertions as syntax:
    free(φ), cv(A), substitution, Γ↾b, the Löwner order, well-formedness,
    sums and disjunctions.

    ** Representation.  A cq-assertion is a pair (φ, A) of a classical
    first-order formula and a quantum predicate formula parameterised by
    classical variables (4.1, after QHL⁺).  Here φ is a quantifier-free
    formula over the program's Boolean conditions, decided in a state by
    Σ, and A is "semi-deep": its operators are semantic (functions to
    effects), but its classical parameters, registers, and the Kraus
    transformers F_U, F_init, F_M(y) of Figure 4 are syntax.  That is the
    level the paper's side conditions need: they only ask which classical
    variables an assertion mentions and how substitution acts on it.
    [None] models "σ(A) is not well-defined". **)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import ZArith.BinInt.
From Stdlib Require Import Reals.Reals.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics.
Import ListNotations.

Local Open Scope R_scope.

(** ****************************************************************** **)
(** * Part 1 — Section 4, in the paper's order                          **)
(** ****************************************************************** **)

(** ** Classical formulas φ **)

Inductive formula : Type :=
| f_bexp : bexpr -> formula                (* a Boolean condition of the program *)
| f_not  : formula -> formula
| f_and  : formula -> formula -> formula
| f_or   : formula -> formula -> formula
| f_imp  : formula -> formula -> formula.

Definition f_true  : formula := f_bexp b_true.
Definition f_false : formula := f_bexp b_false.
Definition f_eq (e1 e2 : expr) : formula := f_bexp (b_eq e1 e2).
Definition f_iff (p q : formula) : formula := f_and (f_imp p q) (f_imp q p).

(** σ ⊨ φ, decided in the structure Σ. **)
Fixpoint formula_holds {dim} (Σ : interp dim) (s : store) (p : formula) : bool :=
  match p with
  | f_bexp b    => evalb Σ s b
  | f_not p1    => negb (formula_holds Σ s p1)
  | f_and p1 p2 => andb (formula_holds Σ s p1) (formula_holds Σ s p2)
  | f_or  p1 p2 => orb  (formula_holds Σ s p1) (formula_holds Σ s p2)
  | f_imp p1 p2 => implb (formula_holds Σ s p1) (formula_holds Σ s p2)
  end.

Definition holds {dim} (Σ : interp dim) (s : store) (p : formula) : Prop :=
  formula_holds Σ s p = true.

(** ** Quantum predicate formulas A
    The constructors are the formula formers Figure 4 and Section 5 use:
      K(t̄)                 a predicate symbol with classical parameters
      I, 0, A + B           identity, zero, sum (Branch-Accum)
      F_U(t)[q̄](A)         Unitary        U_σ† ⟦A⟧_σ U_σ
      F_init[q](A)         Init           ∑_n |n⟩_q⟨0| ⟦A⟧_σ |0⟩_q⟨n|
      F_M(y)[q̄](A)         Meas           M_m† ⟦A⟧_σ M_m,  m = σ(y) ∈ T_M
      [φ]·A                Section 5.5    ⟦A⟧_σ if σ ⊨ φ, else 0
    Kets as projectors, Bell projectors, and the case studies' parameterised
    symbols K_n(k_A, m_A, m_B)[q̄_n] are all instances of [q_sym]. **)
Inductive qpred (dim : nat) : Type :=
| q_sym  : (list val -> option (Square (2 ^ dim))) -> list expr -> qpred dim
| q_id   : qpred dim
| q_zero : qpred dim
| q_add  : qpred dim -> qpred dim -> qpred dim
| q_gate : usym -> list expr -> list reg -> qpred dim -> qpred dim
| q_init : reg -> qpred dim -> qpred dim
| q_meas : msym -> expr -> list reg -> qpred dim -> qpred dim
| q_cond : formula -> qpred dim -> qpred dim.

Arguments q_sym  {dim} _ _.
Arguments q_id   {dim}.
Arguments q_zero {dim}.
Arguments q_add  {dim} _ _.
Arguments q_gate {dim} _ _ _ _.
Arguments q_init {dim} _ _.
Arguments q_meas {dim} _ _ _ _.
Arguments q_cond {dim} _ _.

(** σ(A), lifted to the global register: ⟦A⟧_σ = σ(A) ⊗ I.  [None] when
    not well-defined: a symbol outside its domain, an outcome variable whose
    value is not in T_M, or a sum with an undefined summand. **)
Fixpoint qpred_denote {dim} (Σ : interp dim) (s : store) (A : qpred dim)
  : option (Square (2 ^ dim)) :=
  match A with
  | q_sym f es        => f (map (eval Σ s) es)
  | q_id              => Some (I (2 ^ dim))
  | q_zero            => Some (@Zero (2 ^ dim) (2 ^ dim))
  | q_add A1 A2       =>
      match qpred_denote Σ s A1, qpred_denote Σ s A2 with
      | Some X1, Some X2 => Some (X1 .+ X2)%M
      | _, _             => None
      end
  | q_gate U ts qs A' =>
      match qpred_denote Σ s A' with
      | Some X => Some (dual (gate_op Σ s U ts qs) X)
      | None   => None
      end
  | q_init q A'       =>
      match qpred_denote Σ s A' with
      | Some X => Some (init_dual (reg_pos Σ s q) X)
      | None   => None
      end
  | q_meas Ms y qs A' =>
      match qpred_denote Σ s A' with
      | Some X =>
          let Mq := meas_of Σ s Ms qs in
          match outcome_index (eval Σ s y) (m_count Mq) with
          | Some m => Some (dual (m_op Mq m) X)
          | None   => None
          end
      | None   => None
      end
  | q_cond p A'       =>
      if formula_holds Σ s p
      then match qpred_denote Σ s A' with
           | Some X => Some X
           | None   => Some (@Zero (2 ^ dim) (2 ^ dim))
           end
      else Some (@Zero (2 ^ dim) (2 ^ dim))
  end.

(** ** cq-assertions Γ = (φ, A) **)

Record assertion (dim : nat) : Type := mk_assertion {
  classical_part : formula;      (* φ *)
  quantum_part   : qpred dim     (* A *)
}.
Arguments mk_assertion {dim} _ _.
Arguments classical_part {dim} _.
Arguments quantum_part {dim} _.

(** "σ(A) well-defined" **)
Definition defined_in {dim} (Σ : interp dim) (Γ : assertion dim) (s : store) : Prop :=
  exists X, qpred_denote Σ s (quantum_part Γ) = Some X.

(** ** Expectation (4.1)
      V_Γ(σ, ρ) ≜ tr(⟦A⟧_σ ρ)  if σ ⊨ φ and σ(A) well-defined,  0 otherwise. **)
Definition expectation {dim} (Σ : interp dim) (Γ : assertion dim) (st : cqstate dim) : R :=
  let (s, ρ) := st in
  if formula_holds Σ s (classical_part Γ) then
    match qpred_denote Σ s (quantum_part Γ) with
    | Some X => fst (trace (X × ρ)%M)
    | None   => 0
    end
  else 0.

(** ** Quantitative equivalence (4.1)
      Γ ≡_V Δ  when  ∀σ ρ, V_Γ(σ, ρ) = V_Δ(σ, ρ),  ρ ranging over quantum states. **)
Definition quant_equiv {dim} (Σ : interp dim) (Γ Δ : assertion dim) : Prop :=
  forall s ρ, qstate_ok ρ -> expectation Σ Γ (s, ρ) = expectation Σ Δ (s, ρ).

Notation "Γ '≡V[' Σ ']' Δ" := (quant_equiv Σ Γ Δ)
  (at level 70, Σ at level 99, Δ at level 69).

(** ** Entailment (4.1)
    "(φ, A) ⊨ (ψ, B) iff φ ⊨ ψ and φ ⊨ A ≤ B, where φ ⊨ A ≤ B means that for
    every state σ ⊨ φ the interpretations σ(A) and σ(B) are either both
    undefined or both defined with ⟦A⟧_σ ≤ ⟦B⟧_σ." **)
Definition lowner {n} (X Y : Square n) : Prop :=
  positive_semidefinite (Y .+ (- C1) .* X)%M.
Notation "X ⊑ Y" := (lowner X Y) (at level 70).

Definition entails {dim} (Σ : interp dim) (Γ Δ : assertion dim) : Prop :=
  (forall s, holds Σ s (classical_part Γ) -> holds Σ s (classical_part Δ))
  /\ (forall s, holds Σ s (classical_part Γ) -> (defined_in Σ Γ s <-> defined_in Σ Δ s))
  /\ (forall s X Y, holds Σ s (classical_part Γ) ->
        qpred_denote Σ s (quantum_part Γ) = Some X ->
        qpred_denote Σ s (quantum_part Δ) = Some Y -> X ⊑ Y).

Notation "Γ '⊨[' Σ ']' Δ" := (entails Σ Γ Δ)
  (at level 70, Σ at level 99, Δ at level 69, format "Γ  ⊨[ Σ ]  Δ").

(** ** Post and NT (4.2) **)

(** Post_Δ(E) ≜ ∑_{(σ', ρ') ∈ E} V_Δ(σ', ρ') **)
Definition post_ens {dim} (Σ : interp dim) (Δ : assertion dim) (E : ensemble dim) : R :=
  fold_right Rplus 0 (map (expectation Σ Δ) E).

(** tr(E), as a real: the total trace of an ensemble. **)
Definition re_trace {dim} (E : ensemble dim) : R :=
  fold_right Rplus 0 (map (fun st => fst (trace (snd st))) E).

(** The limit of a nondecreasing bounded sequence is its least upper bound.
    Post_Δ(term(G_n)) and tr(term(G_n)) are such sequences along a
    computation, "because the sequence is nondecreasing and bounded by
    tr(ρ)". **)
Definition seq_limit (u : nat -> R) (l : R) : Prop :=
  is_lub (fun r => exists n, r = u n) l.

(** Post_Δ(π) ≜ lim_{n→∞} Post_Δ(term(G_n)), given the sequence of
    terminated parts term(G_n) of π. **)
Definition post_limit {dim} (Σ : interp dim) (Δ : assertion dim)
    (terms : nat -> ensemble dim) (l : R) : Prop :=
  seq_limit (fun n => post_ens Σ Δ (terms n)) l.

(** NT(π) ≜ tr(ρ) − lim_{n→∞} tr(term(G_n)), the probability that π does
    not terminate. **)
Definition nt {dim} (ρ : qstate dim) (terms : nat -> ensemble dim) (v : R) : Prop :=
  exists t, seq_limit (fun n => re_trace (terms n)) t /\ v = fst (trace ρ) - t.

(** ** Subjects of correctness formulas
    "Let P be a well-formed LocQHL program" (Definition 4.1), where "every
    sequential quantum program is a well-formed LocQHL program with one
    process" (Section 3).  The terminated parts of a computation of P from
    (σ, ρ) are the sequence term(G_n), with ⇝ for programs and →ℓ for
    sequential quantum programs ("For a sequential quantum program, ⇝ is
    replaced by →ℓ", Section 4.2).  The two kinds of subject are kept
    apart: [prog_terms] and [block_terms] relate an input to the terminated
    parts of its computations, and Definition 4.1 is stated once over such
    a relation and then instantiated to each kind. **)

Definition prog_terms {dim} (Σ : interp dim) (P : program) (st : cqstate dim)
    (terms : nat -> ensemble dim) : Prop :=
  exists π, computation Σ P st π /\ forall n, terms n = term_part (π n).

Definition block_terms {dim} (Σ : interp dim) (L : lblock) (st : cqstate dim)
    (terms : nat -> ensemble dim) : Prop :=
  exists π, lcomputation Σ L st π /\ forall n, terms n = lterm_part (π n).

(** ** Definition 4.1 (Partial and total correctness)
    For a subject with terminated parts [terms_of]. **)

(** (1) ⊨tot {Γ} P {Δ}: for every input (σ, ρ) with σ ⊨ φ and σ(A)
    well-defined, every computation π ∈ Comp(P, σ, ρ) satisfies
      tr(⟦A⟧_σ ρ) ≤ Post_Δ(π).                                        (1) **)
Definition valid_tot_of {dim} (Σ : interp dim)
    (terms_of : cqstate dim -> (nat -> ensemble dim) -> Prop)
    (Γ Δ : assertion dim) : Prop :=
  forall s ρ, qstate_ok ρ -> holds Σ s (classical_part Γ) -> defined_in Σ Γ s ->
  forall terms, terms_of (s, ρ) terms ->
  forall l, post_limit Σ Δ terms l ->
  expectation Σ Γ (s, ρ) <= l.

(** (2) ⊨par {Γ} P {Δ}: under the same hypotheses every computation satisfies
      tr(⟦A⟧_σ ρ) ≤ Post_Δ(π) + NT(π).                                (2) **)
Definition valid_par_of {dim} (Σ : interp dim)
    (terms_of : cqstate dim -> (nat -> ensemble dim) -> Prop)
    (Γ Δ : assertion dim) : Prop :=
  forall s ρ, qstate_ok ρ -> holds Σ s (classical_part Γ) -> defined_in Σ Γ s ->
  forall terms, terms_of (s, ρ) terms ->
  forall l v, post_limit Σ Δ terms l -> nt ρ terms v ->
  expectation Σ Γ (s, ρ) <= l + v.

(** For a well-formed LocQHL program P … **)
Definition valid_tot {dim} (Σ : interp dim) (Γ : assertion dim) (P : program) (Δ : assertion dim) : Prop :=
  valid_tot_of Σ (prog_terms Σ P) Γ Δ.

Definition valid_par {dim} (Σ : interp dim) (Γ : assertion dim) (P : program) (Δ : assertion dim) : Prop :=
  valid_par_of Σ (prog_terms Σ P) Γ Δ.

(** … and for a sequential quantum program S, whose computations all
    terminate, so that the two senses coincide (Appendix A.1;
    [valid_den_par] and [valid_den_tot] in SoundnessFacts.v). **)
Definition seq_valid_tot {dim} (Σ : interp dim) (Γ : assertion dim) (L : lblock) (Δ : assertion dim) : Prop :=
  valid_tot_of Σ (block_terms Σ L) Γ Δ.

Definition seq_valid_par {dim} (Σ : interp dim) (Γ : assertion dim) (L : lblock) (Δ : assertion dim) : Prop :=
  valid_par_of Σ (block_terms Σ L) Γ Δ.

(** ** Equation (4): validity over a sequential quantum program, denotationally
      V_Γ(σ, ρ) ≤ Post_Δ(⟦S⟧(σ, ρ))  on every legitimate input satisfying Γ.
    Theorem 5.1 for sequential quantum programs is proved in this form
    (Soundness.v, [seq_derives_sound]); SoundnessFacts.v shows that it is
    Definition 4.1 for a sequential quantum program ([valid_den_par],
    [valid_den_tot], [valid_par_den]). **)
Definition valid_den {dim} (Σ : interp dim) (Γ : assertion dim) (L : lblock) (Δ : assertion dim) : Prop :=
  forall s (ρ : qstate dim), qstate_ok ρ ->
    holds Σ s (classical_part Γ) -> defined_in Σ Γ s ->
    expectation Σ Γ (s, ρ) <= post_ens Σ Δ (denote1 Σ L (s, ρ)).

(* The judgment notations start with a term and end with a bracket, which
   recent Rocq versions flag as a postfix notation that "should" be at
   level 1; they are relations, so they stay at level 70 like ⊨ and ⊢. *)
#[local] Set Warnings "-postfix-notation-not-level-1".
Notation "Σ '⊨ₜ' '{{' Γ '}}' P '{{' Δ '}}'" := (valid_tot Σ Γ P Δ)
  (at level 70, Γ at level 99, P at level 99, Δ at level 99).
Notation "Σ '⊨ₚ' '{{' Γ '}}' P '{{' Δ '}}'" := (valid_par Σ Γ P Δ)
  (at level 70, Γ at level 99, P at level 99, Δ at level 99).

(** ****************************************************************** **)
(** * Part 2 — Assertions as syntax, for the proof rules                **)
(** ****************************************************************** **)

(** ** free(φ) and φ[e/x] **)

Fixpoint formula_vars (p : formula) : list var :=
  match p with
  | f_bexp b    => bexpr_vars b
  | f_not p1    => formula_vars p1
  | f_and p1 p2 => formula_vars p1 ++ formula_vars p2
  | f_or  p1 p2 => formula_vars p1 ++ formula_vars p2
  | f_imp p1 p2 => formula_vars p1 ++ formula_vars p2
  end.

Fixpoint formula_subst (p : formula) (x : var) (t : expr) : formula :=
  match p with
  | f_bexp b    => f_bexp (bexpr_subst b x t)
  | f_not p1    => f_not (formula_subst p1 x t)
  | f_and p1 p2 => f_and (formula_subst p1 x t) (formula_subst p2 x t)
  | f_or  p1 p2 => f_or  (formula_subst p1 x t) (formula_subst p2 x t)
  | f_imp p1 p2 => f_imp (formula_subst p1 x t) (formula_subst p2 x t)
  end.

(** ** cv(A) and A[e/x]
    A mentions a classical variable through a symbol parameter, a gate
    parameter, a register index, an outcome variable, or a condition. **)

Fixpoint qpred_vars {dim} (A : qpred dim) : list var :=
  match A with
  | q_sym _ es        => flat_map expr_vars es
  | q_id              => []
  | q_zero            => []
  | q_add A1 A2       => qpred_vars A1 ++ qpred_vars A2
  | q_gate _ ts qs A' => flat_map expr_vars ts ++ regs_vars qs ++ qpred_vars A'
  | q_init q A'       => reg_vars q ++ qpred_vars A'
  | q_meas _ y qs A'  => expr_vars y ++ regs_vars qs ++ qpred_vars A'
  | q_cond p A'       => formula_vars p ++ qpred_vars A'
  end.

Fixpoint qpred_subst {dim} (A : qpred dim) (x : var) (t : expr) : qpred dim :=
  match A with
  | q_sym f es        => q_sym f (map (fun e => expr_subst e x t) es)
  | q_id              => q_id
  | q_zero            => q_zero
  | q_add A1 A2       => q_add (qpred_subst A1 x t) (qpred_subst A2 x t)
  | q_gate U ts qs A' => q_gate U (map (fun e => expr_subst e x t) ts)
                                (map (fun q => reg_subst q x t) qs) (qpred_subst A' x t)
  | q_init q A'       => q_init (reg_subst q x t) (qpred_subst A' x t)
  | q_meas M y qs A'  => q_meas M (expr_subst y x t)
                                (map (fun q => reg_subst q x t) qs) (qpred_subst A' x t)
  | q_cond p A'       => q_cond (formula_subst p x t) (qpred_subst A' x t)
  end.

(** free(φ) ∪ cv(A) **)
Definition assertion_vars {dim} (Γ : assertion dim) : list var :=
  formula_vars (classical_part Γ) ++ qpred_vars (quantum_part Γ).

(** Γ[e/x] = (φ[e/x], A[e/x]) **)
Definition assertion_subst {dim} (Γ : assertion dim) (x : var) (t : expr) : assertion dim :=
  mk_assertion (formula_subst (classical_part Γ) x t) (qpred_subst (quantum_part Γ) x t).

(** Γ↾b = (φ ∧ b, A) **)
Definition assertion_restrict {dim} (Γ : assertion dim) (b : bexpr) : assertion dim :=
  mk_assertion (f_and (classical_part Γ) (f_bexp b)) (quantum_part Γ).

(** ** Effects and well-formed assertions
    σ(A), when well-defined, is an effect: 0 ≤ σ(A) ≤ I.  A quantum
    predicate formula of the paper has this property by construction; the
    semi-deep [qpred] may not, so [is_qpred] states it. **)
Definition is_effect {dim} (X : Square (2 ^ dim)) : Prop :=
  positive_semidefinite X /\ X ⊑ I (2 ^ dim).

Definition is_qpred {dim} (Σ : interp dim) (A : qpred dim) : Prop :=
  forall s X, qpred_denote Σ s A = Some X -> is_effect X.

Definition wf_assertion {dim} (Σ : interp dim) (Γ : assertion dim) : Prop :=
  is_qpred Σ (quantum_part Γ).

(** An assertion whose expectation is never negative on legitimate states.
    Every well-formed assertion and every derivable postcondition has this
    property (Soundness.v). **)
Definition nonneg_assertion {dim} (Σ : interp dim) (Γ : assertion dim) : Prop :=
  forall s (ρ : qstate dim), qstate_ok ρ -> 0 <= expectation Σ Γ (s, ρ).

(** ** Sums, disjunctions, exclusivity (Branch-Accum) **)

(** ∑_{i ∈ J} A_i, with 0 as the unit, so the empty family is allowed. **)
Definition qsum {dim} (As : list (qpred dim)) : qpred dim :=
  fold_right q_add q_zero As.

(** ⋁_{i ∈ J} ψ_i, and ⋀ **)
Definition fdisj (ps : list formula) : formula := fold_right f_or f_false ps.
Definition fconj (ps : list formula) : formula := fold_right f_and f_true ps.

(** ⊨ ¬(ψ_i ∧ ψ_j) **)
Definition exclusive {dim} (Σ : interp dim) (p q : formula) : Prop :=
  forall s, ~ (holds Σ s p /\ holds Σ s q).
