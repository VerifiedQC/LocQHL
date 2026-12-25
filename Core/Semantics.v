(** * Semantics — the operational semantics of LocQHL (Figure 2) and the
      computations of Section 4.2.

    Part 1 follows the paper in order, so it can be checked against it line
    by line.  Each rule of Figure 2 is one constructor, named as in the
    figure, with the paper's statement of the rule quoted above it:

      Σ                                 the fixed structure (p. 4)         [interp]
      ⟦e⟧σ, ⟦b⟧σ, σ ⊨ b                 evaluation against Σ               [eval], [evalb], [sat]
      a[⟦e⟧σ], U_σ                      registers and gates in σ (pp. 4–5) [resolve_reg], [gate_op]
      (S, E) →ℓ ⊎_r (S'_r, E_r)         Fig. 2(a)                          [local_step]
      (D, {|(σ,ρ)|}) ⇝ ⊎_r (D'_r, E_r)  Fig. 2(b), component steps         [comp_step]
      G ⊎ (D, {|(σ,ρ)|}) ⇝ …            Fig. 2(b), Occurrence              [mixed_step]
      ⇝*,  ⟦P⟧(σ, ρ)                    denotational semantics (p. 8)      [step_star], [Term]
      enabled,  G ⟹ G',  Comp(P, σ, ρ)  computations (Section 4.2)         [enabled], [round], [computation]

    Part 2 holds the supporting material: the convention on the comparison
    symbols, the semantics ⟦L⟧(σ, ρ) of a sequential quantum program on its own
    (Appendix A.1), and the trace of the terminated part. **)

From QuantumLib Require Import Matrix Quantum.
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import ZArith.BinInt.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Sorting.Permutation.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain.
Import ListNotations.

Local Open Scope matrix_scope.

(** ****************************************************************** **)
(** * Part 1 — The paper's semantics, in the paper's order              **)
(** ****************************************************************** **)

(** ** The fixed structure Σ (p. 4)

    "The fixed classical structure interprets function symbols f ∈ F and
    relation symbols R ∈ R.  Each n-qubit gate symbol U ∈ U has classical
    parameter types T_1, …, T_k and is interpreted as a family of unitary
    operators U(v_1, …, v_k) on H_2^{⊗n}, one for each correctly typed
    parameter tuple.  […]  Each n-qubit measurement symbol M ∈ M is
    interpreted as a finite-outcome measurement {M_m}_{m ∈ T_M} satisfying
    ∑_{m ∈ T_M} M_m† M_m = I."

    The global space is a register of [dim] qubits (see QuantumActions.v);
    [i_pos] places each quantum variable in it, and the operators Σ returns
    are already "tensored with the identity on all other registers". **)
Record interp (dim : nat) : Type := mk_interp {
  i_fn  : funsym -> list val -> val;                          (* f ∈ F *)
  i_rl  : relsym -> list val -> bool;                         (* R ∈ R *)
  i_pos : qvar -> nat;                                        (* position of u ∈ qVar *)
  i_uu  : usym -> list val -> list qvar -> Square (2 ^ dim);  (* U(v_1..v_k) on q̄ *)
  i_mm  : msym -> list qvar -> measurement dim                (* {M_m}_{m ∈ T_M} on q̄ *)
}.
Arguments i_fn  {dim} _. Arguments i_rl {dim} _. Arguments i_pos {dim} _.
Arguments i_uu  {dim} _. Arguments i_mm {dim} _.

(** The operators Σ supplies, each with the list of register positions it
    acts on: the gate U(v̄) on q̄, the operator M_m of the measurement M on
    q̄, and the Kraus operators of q := |0⟩ at position p. **)
Inductive sigma_op {dim} (Σ : interp dim) : Square (2 ^ dim) -> list nat -> Prop :=
| op_gate : forall U vs qs, sigma_op Σ (i_uu Σ U vs qs) (map (i_pos Σ) qs)
| op_meas : forall M qs m, sigma_op Σ (m_op (i_mm Σ M qs) m) (map (i_pos Σ) qs)
| op_init : forall p n, sigma_op Σ (init_kraus p n) [p].

(** "Every quantum operation is implicitly tensored with the identity on all
    other registers" (p. 5): an operator on q̄ is K ⊗ I.  What the
    metatheory uses of this is that operators on disjoint registers
    commute, which is how locality is recorded here. **)
Definition ops_commute {dim} (Σ : interp dim) : Prop :=
  forall K S K' S',
    sigma_op Σ K S -> sigma_op Σ K' S' -> disjoint S S' ->
    K × K' = K' × K.

(** What the paper assumes of Σ: gate symbols denote unitaries, measurement
    symbols denote complete measurements, quantum variables sit inside the
    register, and operators act locally on their registers.  No rule below
    needs this; the metatheory does.  (The paper also places distinct
    variables at distinct positions; for the finitely many variables of a
    program that is [separated] in WellFormed.v.) **)
Definition wf_interp {dim} (Σ : interp dim) : Prop :=
  (forall U vs qs, WF_Unitary (i_uu Σ U vs qs))
  /\ (forall M qs, meas_complete (i_mm Σ M qs)
                   /\ forall m, WF_Matrix (m_op (i_mm Σ M qs) m))
  /\ (forall u, (i_pos Σ u < dim)%nat)
  /\ ops_commute Σ.

(** ** Evaluation against Σ (pp. 4–5) **)

(** ⟦e⟧σ **)
Definition eval {dim} (Σ : interp dim) (s : store) (e : expr) : val :=
  eval_expr (i_fn Σ) s e.

(** ⟦b⟧σ **)
Definition evalb {dim} (Σ : interp dim) (s : store) (b : bexpr) : bool :=
  eval_bool (i_fn Σ) (i_rl Σ) s b.

(** σ ⊨ b **)
Definition sat {dim} (Σ : interp dim) (s : store) (b : bexpr) : Prop :=
  evalb Σ s b = true.

(** "In a state σ, the register a[e] denotes the cell a[⟦e⟧σ]" (p. 5). **)
Definition resolve_reg {dim} (Σ : interp dim) (s : store) (q : reg) : qvar :=
  match q with
  | r_qvar u   => u
  | r_cell a e => qv_cell a (val_index (eval Σ s e))
  end.

Definition resolve_regs {dim} (Σ : interp dim) (s : store) (qs : list reg) : list qvar :=
  map (resolve_reg Σ s) qs.

(** "The command U(t)[q̄] uses the operator U_σ ≜ U(⟦t_1⟧σ, …, ⟦t_k⟧σ)
    evaluated in the current classical state σ" (p. 5). **)
Definition gate_op {dim} (Σ : interp dim) (s : store)
    (U : usym) (ts : list expr) (qs : list reg) : Square (2 ^ dim) :=
  i_uu Σ U (map (eval Σ s) ts) (resolve_regs Σ s qs).

(** The measurement M[q̄] with q̄ resolved in σ. **)
Definition meas_of {dim} (Σ : interp dim) (s : store)
    (M : msym) (qs : list reg) : measurement dim :=
  i_mm Σ M (resolve_regs Σ s qs).

(** The global position of a register in σ, for q := |0⟩. **)
Definition reg_pos {dim} (Σ : interp dim) (s : store) (q : reg) : nat :=
  i_pos Σ (resolve_reg Σ s q).

Reserved Notation "Σ '⊳' '‹' L ',' E '›' '→ₗ' G"
  (at level 70, L at level 99, E at level 99).
Reserved Notation "Σ '⊳' '‹' D ',' st '›' '⇝' H"
  (at level 70, D at level 99, st at level 99).
Reserved Notation "Σ '⊳' G '⇝' G'"
  (at level 70, G at level 69).
Reserved Notation "Σ '⊳' G '⇝*' G'"
  (at level 70, G at level 69).
Reserved Notation "Σ '⊳' G '⟹' G'"
  (at level 70, G at level 69).

(** ** Figure 2(a): Sequential computation steps

    "(S, E) →ℓ ⊎_r (S'_r, E_r)" maps a command/ensemble pair to a finite
    multiset of residual/ensemble pairs.  The display {|…|} on the right of
    each rule is the paper's; here it is a [map] or [flat_map] over E. **)
Inductive local_step {dim} (Σ : interp dim)
    : lblock -> ensemble dim -> local_config dim -> Prop :=

(** (Skip)      (skip, E) →ℓ (↓, E) **)
| Skip : forall E,
    Σ ⊳ ‹ <{ skip }>, E › →ₗ {|| ↓, E ||}

(** (Assign)    (x := e, E) →ℓ (↓, {|(σ[x ↦ ⟦e⟧σ], ρ) | (σ, ρ) ∈ E|}) **)
| Assign : forall x e E,
    Σ ⊳ ‹ <{ x := e }>, E › →ₗ
      {|| ↓, map (fun '(s, ρ) => (s ⟪ x ↦ eval Σ s e ⟫, ρ)) E ||}

(** (Init)      (q := |0⟩, E) →ℓ
                  (↓, {|(σ, |0⟩_q⟨0| ρ |0⟩_q⟨0| + |0⟩_q⟨1| ρ |1⟩_q⟨0|) | (σ, ρ) ∈ E|}) **)
| Init : forall q E,
    Σ ⊳ ‹ <{ init q }>, E › →ₗ
      {|| ↓, map (fun '(s, ρ) => (s, apply_init (reg_pos Σ s q) ρ)) E ||}

(** (Unitary)   (U(t)[q̄], E) →ℓ (↓, {|(σ, U_σ ρ U_σ†) | (σ, ρ) ∈ E|}) **)
| Unitary : forall U ts qs E,
    Σ ⊳ ‹ <{ U @ ts @ qs }>, E › →ₗ
      {|| ↓, map (fun '(s, ρ) => (s, apply_unitary (gate_op Σ s U ts qs) ρ)) E ||}

(** (Meas)      (x := M[q̄], E) →ℓ
                  (↓, {|(σ[x ↦ m], M_m ρ M_m†) | (σ, ρ) ∈ E, m ∈ T_M|}) **)
| Meas : forall x M qs E,
    Σ ⊳ ‹ <{ x <- M @ qs }>, E › →ₗ
      {|| ↓, flat_map (fun '(s, ρ) =>
                map (fun m => (s ⟪ x ↦ outcome_val m ⟫, apply_meas (meas_of Σ s M qs) m ρ))
                    (m_outcomes (meas_of Σ s M qs))) E ||}

(** (Seq)       (S_1, E) →ℓ ⊎_r (S'_{1,r}, E_r)
                ─────────────────────────────────────
                (S_1; S_2, E) →ℓ ⊎_r (S'_{1,r}; S_2, E_r)
    read with the structural congruence ↓; S ≡ S (p. 7), which is
    [residual_seq].  When what follows S_1 is a main loop rather than a
    sequential quantum program, the step is Interleave's. **)
| Seq : forall L S E G,
    Σ ⊳ ‹ L, E › →ₗ G ->
    Σ ⊳ ‹ <{ L ; S }>, E › →ₗ
      map (fun c => (residual_seq (fst c) S, snd c)) G

(** (Cond)      (if b then S_1 else S_0 fi, E) →ℓ (S_1, E↾b) ⊎ (S_0, E↾¬b) **)
| Cond : forall b L1 L0 E,
    Σ ⊳ ‹ <{ if b then L1 else L0 fi }>, E › →ₗ
        {|| r_more L1, ensemble_filter (fun s => evalb Σ s b) E ||}
      ⊎ {|| r_more L0, ensemble_filter (fun s => negb (evalb Σ s b)) E ||}

where "Σ '⊳' '‹' L ',' E '›' '→ₗ' G" := (local_step Σ L E G).

(** ** Figure 2(b): Distributed steps

    The first three rules move a single occurrence (D, {|(σ, ρ)|}) to a
    mixed configuration ⊎_r (D'_r, E_r); the paper calls such a step a
    component step.  Occurrence, whose conclusion is a whole configuration,
    is the separate relation [mixed_step] below.  Processes are addressed
    by their index in D, the paper's S_1 ∥ ⋯ ∥ S_i ∥ ⋯ ∥ S_N.

    "where, in Communicate and Loop-Exit, selected processes have the form
       S_i ≡ do □_{a=1}^{m_i} b_{i,a}; α_{i,a} → L_{i,a} od."
    Such a process is [pr_loop ↓ K_i] with K_i its list of branches. **)
Inductive comp_step {dim} (Σ : interp dim)
    : dresidual -> cqstate dim -> config dim -> Prop :=

(** (Interleave)   (S_i, {|(σ, ρ)|}) →ℓ ⊎_r (S'_r, E_r)
                   ─────────────────────────────────────────────────────────────
                   (S_1 ∥ ⋯ ∥ S_i ∥ ⋯ ∥ S_N, {|(σ, ρ)|}) ⇝ ⊎_r (S_1 ∥ ⋯ ∥ S'_r ∥ ⋯ ∥ S_N, E_r)
    S_i = S; do … od has the sequential quantum program S pending; →ℓ steps
    S, and S'_r is the residual R_r; do … od. **)
| Interleave : forall D i L K st Gl,
    nth_error D i = Some (pr_loop (r_more L) K) ->
    Σ ⊳ ‹ L, [st] › →ₗ Gl ->
    Σ ⊳ ‹ D, st › ⇝
      ungroup (map (fun c => (set_nth D i (pr_loop (fst c) K), snd c)) Gl)

(** (Communicate)  (S_1 ∥ ⋯ ∥ S_N, {|(σ, ρ)|}) ⇝ (S'_1 ∥ ⋯ ∥ S'_N, {|(τ, ρ)|})
    "In Communicate, i ≠ j, 1 ≤ a ≤ m_i, 1 ≤ b ≤ m_j, the actions match, and
       σ ⊨ b_{i,a} ∧ b_{j,b},   τ = σ[x ↦ ⟦e⟧σ] for Eff(α_{i,a}, α_{j,b}) ≡ x := e,
       S'_i = L_{i,a}; S_i,   S'_j = L_{j,b}; S_j,   S'_k = S_k (k ∉ {i, j})." **)
| Communicate : forall D i j Ki Kj a b bra brb x e s ρ,
    i <> j ->
    nth_error D i = Some (pr_loop ↓ Ki) ->               (* S_i at its main loop *)
    nth_error D j = Some (pr_loop ↓ Kj) ->               (* S_j at its main loop *)
    nth_error Ki a = Some bra ->                         (* branch a of S_i *)
    nth_error Kj b = Some brb ->                         (* branch b of S_j *)
    eff (br_act bra) (br_act brb) = Some (l_assign x e) ->  (* the actions match *)
    sat Σ s (br_cond bra) ->                             (* σ ⊨ b_{i,a} *)
    sat Σ s (br_cond brb) ->                             (* σ ⊨ b_{j,b} *)
    Σ ⊳ ‹ D, (s, ρ) › ⇝
      [( set_nth (set_nth D i (pr_loop (r_more (br_body bra)) Ki))
                 j (pr_loop (r_more (br_body brb)) Kj),   (* S'_i, S'_j *)
         (s ⟪ x ↦ eval Σ s e ⟫, ρ) )]                   (* (τ, ρ) *)

(** (Loop-Exit)    (S_1 ∥ ⋯ ∥ S_i ∥ ⋯ ∥ S_N, {|(σ, ρ)|}) ⇝ (S_1 ∥ ⋯ ∥ ↓ ∥ ⋯ ∥ S_N, {|(σ, ρ)|})
    "In Loop-Exit, σ ⊨ ⋀_{a=1}^{m_i} ¬b_{i,a}." **)
| Loop_Exit : forall D i Ki s ρ,
    nth_error D i = Some (pr_loop ↓ Ki) ->
    Forall (fun br => evalb Σ s (br_cond br) = false) Ki ->
    Σ ⊳ ‹ D, (s, ρ) › ⇝ [(set_nth D i pr_done, (s, ρ))]

where "Σ '⊳' '‹' D ',' st '›' '⇝' H" := (comp_step Σ D st H).

(** (Occurrence)   (D, {|(σ, ρ)|}) ⇝ ⊎_r (D'_r, E_r)
                   ─────────────────────────────────────────────
                   G ⊎ (D, {|(σ, ρ)|}) ⇝ G ⊎ ⊎_r (D'_r, E_r)
    "In Occurrence, the premise is a step of one of the three preceding
    rules on a single occurrence, and G is any mixed configuration."  ⊎ is
    an unordered multiset union, hence the [Permutation] premise.  The
    operational semantics ⇝ on mixed configurations is generated by the
    component steps and Occurrence. **)
Inductive mixed_step {dim} (Σ : interp dim) : config dim -> config dim -> Prop :=
| Occurrence : forall G o G0 H,
    Permutation G (o :: G0) ->
    Σ ⊳ ‹ fst o, snd o › ⇝ H ->
    Σ ⊳ G ⇝ H ⊎ G0
where "Σ '⊳' G '⇝' G'" := (mixed_step Σ G G').

(** ** Denotational semantics (p. 8) **)

(** ⇝* **)
Inductive step_star {dim} (Σ : interp dim) : config dim -> config dim -> Prop :=
| star_refl : forall G, Σ ⊳ G ⇝* G
| star_step : forall G1 G2 G3, Σ ⊳ G1 ⇝ G2 -> Σ ⊳ G2 ⇝* G3 -> Σ ⊳ G1 ⇝* G3
where "Σ '⊳' G '⇝*' G'" := (step_star Σ G G').

(** ⟦P⟧(σ, ρ) ≜ { ⊎_r E_r | (P, E_0) ⇝* ⊎_r (↓, E_r) },  E_0 = {|(σ, ρ)|}.
    "This set may be empty, for instance when every schedule deadlocks or
    iterates a main loop forever, and it may have several elements when
    enabled communication choices lead to different terminal ensembles." **)
Definition Term {dim} (Σ : interp dim) (P : program) (st : cqstate dim)
    (E : ensemble dim) : Prop :=
  exists G, Σ ⊳ initial P st ⇝* G /\ terminal G /\ E = term_part G.

(** ** Computations (Section 4.2)
    "For a sequential quantum program, ⇝ is replaced by →ℓ", so the three definitions are
    stated once for an arbitrary component step on occurrences, then
    instantiated for programs (with ⇝) and for sequential quantum programs (with →ℓ). **)
Section Computations.
  Context {O : Type} (step : O -> list O -> Prop).

  (** "An occurrence r is enabled if (D_r, {|(σ_r, ρ_r)|}) ⇝ H for some H.
      Otherwise it is terminated, with D_r = ↓, or blocked." **)
  Definition enabled_of (o : O) : Prop := exists H, step o H.

  (** "The relation ⟹ advances every enabled occurrence by one component
      step and leaves every other occurrence unchanged":
        G ⟹ G'  iff  G' = ⊎_{r ∈ J} H_r,  with  (D_r, {|(σ_r, ρ_r)|}) ⇝ H_r
        if r is enabled, and  H_r = (D_r, {|(σ_r, ρ_r)|})  otherwise. **)
  Inductive advance_of : O -> list O -> Prop :=
  | adv_step : forall o H, step o H -> advance_of o H
  | adv_stay : forall o, ~ enabled_of o -> advance_of o [o].

  Definition round_of (G G' : list O) : Prop :=
    exists Hs, Forall2 advance_of G Hs /\ G' = concat Hs.

  (** "A computation of P from (σ, ρ) is an infinite sequence π = (G_n)_{n ∈ ℕ}
      with G_0 = (P, {|(σ, ρ)|}) and G_n ⟹ G_{n+1} for every n."  Which step
      an enabled occurrence takes is chosen freely at every stage, so these
      are the computations of every scheduler, with no fairness
      assumption. **)
  Definition computation_of (G0 : list O) (π : nat -> list O) : Prop :=
    π 0%nat = G0 /\ forall n, round_of (π n) (π (S n)).
End Computations.

(** For programs, the component step is ⇝ on occurrences (D, (σ, ρ)). **)
Definition occ_step {dim} (Σ : interp dim) (o : occurrence dim) (H : config dim) : Prop :=
  Σ ⊳ ‹ fst o, snd o › ⇝ H.

Definition enabled {dim} (Σ : interp dim) : occurrence dim -> Prop :=
  enabled_of (occ_step Σ).

Definition round {dim} (Σ : interp dim) : config dim -> config dim -> Prop :=
  round_of (occ_step Σ).
Notation "Σ '⊳' G '⟹' G'" := (round Σ G G').

(** Comp(P, σ, ρ) **)
Definition computation {dim} (Σ : interp dim) (P : program) (st : cqstate dim)
    (π : nat -> config dim) : Prop :=
  computation_of (occ_step Σ) (initial P st) π.

(** For a sequential quantum program, an occurrence is (R, (σ, ρ)) and the component step
    is →ₗ on the pending code, its result read as occurrences. **)
Definition locc_step {dim} (Σ : interp dim) (o : loccurrence dim)
    (H : list (loccurrence dim)) : Prop :=
  exists L Gl, fst o = r_more L /\ Σ ⊳ ‹ L, [snd o] › →ₗ Gl /\ H = lungroup Gl.

(** Comp(S, σ, ρ) **)
Definition lcomputation {dim} (Σ : interp dim) (L : lblock) (st : cqstate dim)
    (π : nat -> list (loccurrence dim)) : Prop :=
  computation_of (locc_step Σ) [(r_more L, st)] π.

(** ****************************************************************** **)
(** * Part 2 — Supporting material                                      **)
(** ****************************************************************** **)

(** ** The comparison symbols
    Σ is standard on the canonical symbols of Syntax.v when it reads them
    the way their names promise, on integers and on Booleans.  A case study
    that evaluates a guard assumes this and nothing else about R. **)
Definition standard_rels {dim} (Σ : interp dim) : Prop :=
  (forall a b : Z,    i_rl Σ r_eq [v_int a; v_int b]   = Z.eqb a b)
  /\ (forall a b : bool, i_rl Σ r_eq [v_bool a; v_bool b] = Bool.eqb a b)
  /\ (forall a b : Z,    i_rl Σ r_lt [v_int a; v_int b]   = Z.ltb a b)
  /\ (forall a b : Z,    i_rl Σ r_gt [v_int a; v_int b]   = Z.ltb b a).

(** ** One outcome set per measurement symbol (p. 5)
    "Each n-qubit measurement symbol M ∈ M is interpreted as a
    finite-outcome measurement {M_m}_{m ∈ T_M}": T_M depends on M alone.
    [interp] lets the outcome count vary with the registers; the sums that
    Branch-Accum takes range over a fixed finite family, so completeness
    (Theorem 5.4) assumes the paper's reading. **)
Definition fixed_outcomes {dim} (Σ : interp dim) : Prop :=
  forall M qs qs', m_count (i_mm Σ M qs) = m_count (i_mm Σ M qs').

(** ** Sequential quantum programs on their own (Appendix A.1)
    "The sequential rules of Figure 2(a) are functions on ensembles, so a
    sequential quantum program S has exactly one computation and one
    terminal ensemble from each input (σ, ρ), which we write ⟦S⟧(σ, ρ)."
    Its computation lifts →ℓ to
    local configurations exactly as Occurrence lifts ⇝. **)
Inductive local_mixed_step {dim} (Σ : interp dim)
    : local_config dim -> local_config dim -> Prop :=
| lms_occurrence : forall G L E G0 G1,
    Permutation G ((r_more L, E) :: G0) ->
    Σ ⊳ ‹ L, E › →ₗ G1 ->
    local_mixed_step Σ G (G1 ⊎ G0).

Inductive local_star {dim} (Σ : interp dim)
    : local_config dim -> local_config dim -> Prop :=
| lstar_refl : forall G, local_star Σ G G
| lstar_step : forall G1 G2 G3,
    local_mixed_step Σ G1 G2 -> local_star Σ G2 G3 -> local_star Σ G1 G3.

(** ⟦L⟧(σ, ρ) = E **)
Definition LTerm {dim} (Σ : interp dim) (L : lblock) (st : cqstate dim)
    (E : ensemble dim) : Prop :=
  exists G, local_star Σ {|| r_more L, [st] ||} G
            /\ local_terminal G /\ E = local_collapse G.

(** ⟦S⟧ as a function: the ensemble a sequential quantum program produces
    from one cq-state, by recursion on S, and its extension to ensembles.
    Denotation.v proves that it is the terminal ensemble of →ℓ
    ([LTerm]), and the soundness of the sequential rules is stated over
    it (equation (4), [valid_den] in Assertions.v). **)
Fixpoint denote1 {dim} (Σ : interp dim) (L : lblock) (st : cqstate dim) : ensemble dim :=
  match L with
  | l_skip          => [st]
  | l_assign x e    => [((fst st) ⟪ x ↦ eval Σ (fst st) e ⟫, snd st)]
  | l_init q        => [(fst st, apply_init (reg_pos Σ (fst st) q) (snd st))]
  | l_ugate U ts qs => [(fst st, apply_unitary (gate_op Σ (fst st) U ts qs) (snd st))]
  | l_meas x M qs   =>
      map (fun m => ((fst st) ⟪ x ↦ outcome_val m ⟫,
                     apply_meas (meas_of Σ (fst st) M qs) m (snd st)))
          (m_outcomes (meas_of Σ (fst st) M qs))
  | l_seq L1 L2     => flat_map (denote1 Σ L2) (denote1 Σ L1 st)
  | l_if b L1 L0    => if evalb Σ (fst st) b then denote1 Σ L1 st else denote1 Σ L0 st
  end.

(** ⟦S⟧(E), on an ensemble. **)
Definition denote {dim} (Σ : interp dim) (L : lblock) (E : ensemble dim) : ensemble dim :=
  flat_map (denote1 Σ L) E.

(** ** The terminated part along a computation
    A terminated occurrence is never changed again, so term(G_n) grows along
    a computation and tr(term(G_n)) is nondecreasing and bounded by tr(ρ).
    The limits Post_Δ(π) and NT(π) of Section 4.2 need the assertion
    language and are defined in Assertions.v. **)
Definition term_trace {dim} (G : config dim) : C := ens_trace (term_part G).

(** ** Main-loop configurations (Section 5.5, Lemma 5.3)
    Condition (ii) of expressiveness and Lemma 5.3 speak of configurations
    "in which every process is at the start of its do … od loop" and of
    computations "starting with classical state τ, quantum state η, and
    every process at that loop position".  Along a computation the
    branches of a process never change, so that residual is
    [mainloop_res P]. **)
Definition mainloop_res (P : program) : dresidual :=
  map (fun S => pr_loop ↓ (p_loop S)) P.

Definition mainloop_computation {dim} (Σ : interp dim) (P : program) (st : cqstate dim)
    (π : nat -> config dim) : Prop :=
  computation_of (occ_step Σ) [(mainloop_res P, st)] π.

(** ** The terminated part ⋃_n term(G_n) of a computation (Lemma 5.3)
    "All computations from the same input cq-state (σ, ρ) have the same
    terminated part ⋃_n term(G_n)."  Two computations have the
    same such multiset when their terminated parts are mutually cofinal:
    every term(G_n) of one is a sub-multiset of some term(G'_m) of the
    other, and conversely. **)
Definition submset {A : Type} (E F : list A) : Prop := exists rest, Permutation F (E ++ rest).

Definition same_terminated {dim} (π π' : nat -> config dim) : Prop :=
  (forall n, exists m, submset (term_part (π n)) (term_part (π' m)))
  /\ (forall m, exists n, submset (term_part (π' m)) (term_part (π n))).
