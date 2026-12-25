(** * WellFormed — footprints of program phrases and well-formed programs
      (Section 3.2, Definition 3.1).

    Part 1 follows the paper's list of footprints (pp. 6–7) and Definition 3.1:

      change(P)        classical variables assigned by assignment,
                       measurement, or input                       [*_change]
      read(P)          classical variables read by expressions, guards,
                       conditionals, gate parameters, register indices [*_read]
      cv(P)            classical variables occurring in P          [*_cv]
      qv(P)            quantum variables, including every cell of every
                       array named in P                            [*_qv]
      channel(P)       channels occurring in P                     [*_chan]
      parties_P(c)     { i | c ∈ channel(S_i) }                    [parties]
      Definition 3.1   ownership and point-to-point channels       [well_formed]
      distinct positions for the variables of P                   [separated]
**)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics.
Import ListNotations.

(** ****************************************************************** **)
(** * Part 1 — Footprints and Definition 3.1                            **)
(** ****************************************************************** **)

(** ** Classical footprints of sequential quantum programs (p. 7)
    read(U(t)[q̄]) = ⋃ read(t_j) ∪ cv(q̄),  read(x := M[q̄]) = cv(q̄),
    read(q := |0⟩) = cv(q̄), and a gate changes no classical variable. **)

Fixpoint lblock_change (L : lblock) : list var :=
  match L with
  | l_skip          => []
  | l_assign x _    => [x]
  | l_init _        => []
  | l_ugate _ _ _   => []
  | l_meas x _ _    => [x]
  | l_seq L1 L2     => lblock_change L1 ++ lblock_change L2
  | l_if _ L1 L0    => lblock_change L1 ++ lblock_change L0
  end.

Fixpoint lblock_read (L : lblock) : list var :=
  match L with
  | l_skip          => []
  | l_assign _ e    => expr_vars e
  | l_init q        => reg_vars q
  | l_ugate _ ts qs => flat_map expr_vars ts ++ regs_vars qs
  | l_meas _ _ qs   => regs_vars qs
  | l_seq L1 L2     => lblock_read L1 ++ lblock_read L2
  | l_if b L1 L0    => bexpr_vars b ++ lblock_read L1 ++ lblock_read L0
  end.

Definition lblock_cv (L : lblock) : list var := lblock_change L ++ lblock_read L.

(** ** Classical footprints of actions, branches, processes, programs
    cv(c!e) = read(e), cv(c?x) = {x} (p. 13); an input command assigns x. **)

Definition caction_change (α : caction) : list var :=
  match α with c_send _ _ => [] | c_recv _ x => [x] end.

Definition caction_read (α : caction) : list var :=
  match α with c_send _ e => expr_vars e | c_recv _ _ => [] end.

Definition caction_cv (α : caction) : list var := caction_change α ++ caction_read α.

Definition branch_change (br : branch) : list var :=
  caction_change (br_act br) ++ lblock_change (br_body br).

Definition branch_read (br : branch) : list var :=
  bexpr_vars (br_cond br) ++ caction_read (br_act br) ++ lblock_read (br_body br).

Definition branch_cv (br : branch) : list var := branch_change br ++ branch_read br.

Definition gproc_change (S : gproc) : list var :=
  lblock_change (p_init S) ++ flat_map branch_change (p_loop S).

Definition gproc_read (S : gproc) : list var :=
  lblock_read (p_init S) ++ flat_map branch_read (p_loop S).

Definition gproc_cv (S : gproc) : list var := gproc_change S ++ gproc_read S.

Definition program_change (P : program) : list var := flat_map gproc_change P.
Definition program_read   (P : program) : list var := flat_map gproc_read P.
Definition program_cv     (P : program) : list var := flat_map gproc_cv P.

(** ** Quantum footprints (p. 7)
    "For every program phrase P, qv(P) contains every cell of every array
    named in P, so an array belongs to one process."  A footprint is thus a
    finite list of claims, each a single qubit or a whole array, and the
    quantum variables it contains are given by [claims]. **)

Inductive qclaim : Type :=
| qc_var   : qvar -> qclaim    (* one qubit *)
| qc_array : qarr -> qclaim.   (* every cell a[0], a[1], … of an array *)

Definition reg_claims (q : reg) : list qclaim :=
  match q with
  | r_qvar (qv_name n)   => [qc_var (qv_name n)]
  | r_qvar (qv_cell a i) => [qc_var (qv_cell a i); qc_array a]
  | r_cell a _           => [qc_array a]
  end.

Fixpoint lblock_qv (L : lblock) : list qclaim :=
  match L with
  | l_skip          => []
  | l_assign _ _    => []
  | l_init q        => reg_claims q
  | l_ugate _ _ qs  => flat_map reg_claims qs
  | l_meas _ _ qs   => flat_map reg_claims qs
  | l_seq L1 L2     => lblock_qv L1 ++ lblock_qv L2
  | l_if _ L1 L0    => lblock_qv L1 ++ lblock_qv L0
  end.

Definition gproc_qv (S : gproc) : list qclaim :=
  lblock_qv (p_init S) ++ flat_map (fun br => lblock_qv (br_body br)) (p_loop S).

Definition program_qv (P : program) : list qclaim := flat_map gproc_qv P.

(** u ∈ qv(P), for the footprint F = qv(P). **)
Definition claims (u : qvar) (F : list qclaim) : Prop :=
  In (qc_var u) F \/ (exists a i, u = qv_cell a i /\ In (qc_array a) F).

(** qv(S_i) ∩ qv(S_j) = ∅ **)
Definition qv_disjoint (F G : list qclaim) : Prop :=
  forall u, claims u F -> ~ claims u G.

(** ** Channels (p. 7) **)

Definition gproc_chan (S : gproc) : list chan :=
  map (fun br => act_chan (br_act br)) (p_loop S).

Definition program_chan (P : program) : list chan := flat_map gproc_chan P.

(** parties_P(c) ≜ { i | c ∈ channel(S_i) }, as the list of such indices. **)
Definition parties (P : program) (c : chan) : list nat :=
  filter (fun i => match nth_error P i with
                   | Some Si => existsb (Nat.eqb c) (gproc_chan Si)
                   | None    => false
                   end)
         (seq 0 (length P)).

(** ** Definition 3.1 (Well-formed LocQHL program) **)

(** (1) Ownership.  For any i ≠ j,
      change(S_i) ∩ cv(S_j) = ∅   and   qv(S_i) ∩ qv(S_j) = ∅. **)
Definition ownership (P : program) : Prop :=
  forall i j Si Sj,
    i <> j -> nth_error P i = Some Si -> nth_error P j = Some Sj ->
    disjoint (gproc_change Si) (gproc_cv Sj) /\ qv_disjoint (gproc_qv Si) (gproc_qv Sj).

(** (2) Point-to-point channels.  |parties_P(c)| ≤ 2 for every c ∈ channel(P). **)
Definition point_to_point (P : program) : Prop :=
  forall c, In c (program_chan P) -> (length (parties P c) <= 2)%nat.

(** A program is well formed when both conditions hold.  N ≥ 1 is the side
    condition of the grammar (Fig. 1), recorded here as well. **)
Definition well_formed (P : program) : Prop :=
  program_nonempty P /\ ownership P /\ point_to_point P.

(** ** Positions of the variables of P
    The structure Σ places distinct quantum variables at distinct positions
    of the register (p. 4).  For the variables of a program what this gives,
    together with qv(S_i) ∩ qv(S_j) = ∅, is that the variables of distinct
    processes occupy distinct positions; that consequence is what the
    metatheory uses, and it is stated for Σ and P together. **)
Definition separated {dim} (Σ : interp dim) (P : program) : Prop :=
  forall i j Si Sj u u',
    i <> j -> nth_error P i = Some Si -> nth_error P j = Some Sj ->
    claims u (gproc_qv Si) -> claims u' (gproc_qv Sj) ->
    i_pos Σ u <> i_pos Σ u'.

(** Two sequential quantum programs whose quantum variables sit at disjoint
    positions. **)
Definition qpos_disjoint {dim} (Σ : interp dim) (L L' : lblock) : Prop :=
  forall u u', claims u (lblock_qv L) -> claims u' (lblock_qv L') -> i_pos Σ u <> i_pos Σ u'.

(** The same consequence of "distinct quantum variables at distinct
    positions" within one process: the bodies of two footprint-disjoint
    branches act on disjoint positions of the register.  Lemma 5.3
    (SchedulerIndependence.v) assumes it. **)
Definition branch_positions {dim} (Σ : interp dim) (P : program) : Prop :=
  forall i Si a a' bra bra',
    nth_error P i = Some Si ->
    nth_error (p_loop Si) a = Some bra -> nth_error (p_loop Si) a' = Some bra' ->
    qv_disjoint (lblock_qv (br_body bra)) (lblock_qv (br_body bra')) ->
    qpos_disjoint Σ (br_body bra) (br_body bra').
