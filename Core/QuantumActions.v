(** * QuantumActions — meaning of the quantum primitives (Fig. 2a, Section 3).

      U(t)[q̄]    :  ρ ↦ U_σ ρ U_σ†
      q := |0⟩   :  ρ ↦ |0⟩_q⟨0| ρ |0⟩_q⟨0| + |0⟩_q⟨1| ρ |1⟩_q⟨0|
      x := M[q̄]  :  outcome m ∈ T_M gives (σ[x ↦ m], M_m ρ M_m†)

    and, for the proof rules of Figure 4, the dual (Heisenberg) action of
    the same operators on predicates:  F_U(A) = U† A U,  F_init(A),  F_M(m)(A).

    The paper's global Hilbert space H_all is an infinite tensor product over
    the countable set qVar (p. 4).  The mechanization fixes a finite global
    register of [dim] qubits, as the previous development did: a quantum
    state is a density matrix on 2^dim dimensions, and the structure Σ (in
    Semantics.v) places each quantum variable at a position below [dim].
    Every quantum operation is "implicitly tensored with the identity on all
    other registers" (p. 5); the operators handled here are already lifted
    to the global register. **)

From QuantumLib Require Import Matrix Quantum Pad.
From Stdlib Require Import Lists.List.
From Stdlib Require Import ZArith.BinInt.
From Locqhl.Core Require Import Syntax.
Import ListNotations.

Local Open Scope matrix_scope.

(** ** State carrier **)

(** A quantum state is a partial density operator: a positive operator with
    tr(ρ) ≤ 1 (pp. 4–5), i.e. Hermitian, positive semidefinite, and of trace
    at most one.  [qstate] is the carrier; [qstate_ok] is the legitimacy
    condition, which the steps preserve (shown in TraceFacts.v, not assumed
    here).

    [qstate] is a notation, not a definition: QuantumLib infers the
    dimensions of [trace], [WF_Matrix], … from a type that is syntactically
    [Matrix m n], and a definition would hide that shape. **)
Notation "'qstate' dim" := (Density (2 ^ dim)) (at level 10, dim at level 9).

Definition qstate_ok {dim} (ρ : qstate dim) : Prop :=
  WF_Matrix ρ /\ ρ † = ρ /\ positive_semidefinite ρ /\ (fst (trace ρ) <= 1)%R.

(** ** The dual action of an operator on a predicate:  K† A K **)
Definition dual {dim} (K A : Square (2 ^ dim)) : Square (2 ^ dim) := K † × A × K.

(** ** Unitary evolution:  ρ ↦ U ρ U†,  and  F_U(A) = U† A U **)
Definition apply_unitary {dim} (U : Square (2 ^ dim)) : qstate dim -> qstate dim :=
  super U.

(** ** Initialization:  q := |0⟩, for the qubit at global position [p].
    The two Kraus operators are E_0 = |0⟩⟨0|_q and E_1 = |0⟩⟨1|_q, so
      ρ ↦ E_0 ρ E_0† + E_1 ρ E_1† = |0⟩_q⟨0| ρ |0⟩_q⟨0| + |0⟩_q⟨1| ρ |1⟩_q⟨0|
    and the dual F_init[q](A) = ∑_n E_n† A E_n = ∑_{n ∈ {0,1}} |n⟩_q⟨0| A |0⟩_q⟨n|
    (Section 4.1). **)
Definition init_kraus {dim} (p : nat) (n : nat) : Square (2 ^ dim) :=
  match n with
  | 0 => pad_u dim p ∣0⟩⟨0∣
  | _ => pad_u dim p ∣0⟩⟨1∣
  end.

Definition apply_init {dim} (p : nat) : qstate dim -> qstate dim :=
  fun ρ => super (init_kraus p 0) ρ .+ super (init_kraus p 1) ρ.

Definition init_dual {dim} (p : nat) (A : Square (2 ^ dim)) : Square (2 ^ dim) :=
  dual (init_kraus p 0) A .+ dual (init_kraus p 1) A.

(** ** Measurement
    A finite-outcome measurement {M_m}_{m ∈ T_M} (p. 5).  The outcomes are
    indexed 0, …, |T_M| − 1; the value stored by x := M[q̄] is the integer
    m, and the paper's "m ∈ T_M" for a logical variable's value is decided
    by [outcome_index].  The completeness condition ∑_m M_m† M_m = I is a
    property of the structure ([meas_complete], assumed by [wf_interp] in
    Semantics.v), not of the carrier. **)
Record measurement (dim : nat) : Type := mk_measurement {
  m_count : nat;                        (* |T_M| *)
  m_op    : nat -> Square (2 ^ dim)     (* m ↦ M_m *)
}.
Arguments m_count {dim} _.
Arguments m_op {dim} _ _.

(** T_M **)
Definition m_outcomes {dim} (M : measurement dim) : list nat := seq 0 (m_count M).

(** The classical value recorded for outcome m. **)
Definition outcome_val (m : nat) : val := v_int (Z.of_nat m).

(** v ∈ T_M, for a measurement with k outcomes: v is the integer m with
    0 ≤ m < k. **)
Definition outcome_index (v : val) (k : nat) : option nat :=
  match v with
  | v_int z => if andb (Z.leb 0 z) (Z.ltb z (Z.of_nat k)) then Some (Z.to_nat z) else None
  | _       => None
  end.

Definition apply_meas {dim} (M : measurement dim) (m : nat) : qstate dim -> qstate dim :=
  super (m_op M m).

(** ∑_{m ∈ T_M} M_m† M_m = I **)
Definition meas_complete {dim} (M : measurement dim) : Prop :=
  fold_right (fun m acc => (m_op M m) † × m_op M m .+ acc) Zero (m_outcomes M)
  = I (2 ^ dim).

(** ** Mass **)

(** The mass of a state is its trace.  Occurrences of zero mass contribute
    nothing to any trace or expectation, and the paper omits them (p. 7). **)
Definition zero_mass {dim} (ρ : qstate dim) : Prop := trace ρ = C0.
