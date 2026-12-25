(** * Syntax — the LocQHL language (Section 3, Figure 1).

    Part 1 of this file is Figure 1 of the paper, production by production
    and in the paper's order, with nothing else in between, so that it can
    be checked against the figure line by line:

      metavariables   v ∈ Val   x ∈ Var   u ∈ qVar   a ∈ qArr   c ∈ Chan
                      f ∈ F     R ∈ R     U ∈ U      M ∈ M
      expression      e, t_i ::= v | x | f(e_1, …, e_k)
      Boolean condition  b ::= ⊤ | ⊥ | R(e_1, …, e_k) | ¬b | b_1 ∧ b_2 | b_1 ∨ b_2
      register        q ::= u | a[e]
      sequential quantum program
                      S ::= skip | x := e | q := |0⟩ | U(t)[q_1, …, q_n]
                          | x := M[q_1, …, q_n] | S_1; S_2 | if b then S_1 else S_0 fi
      communication action   α ::= c!e | c?x
      generalized guard      g ::= b; α
      sequential quantum process
                      S ::= S_0; do □_{j=1}^{m} g_j → S_j od           (m ≥ 0)
      distributed quantum program
                      P ::= S_1 ∥ ⋯ ∥ S_N                                (N ≥ 1)

    The paper writes S both for a sequential quantum program and for a
    sequential quantum process.  Here the former is the type [lblock],
    ranged over by L in the Rocq text, and the latter is [gproc].

    Part 2 holds everything built on the grammar: side conditions, decidable
    equality, the canonical relation symbols, the communication effect Eff,
    residuals (Section 3.2), variables and substitution, and notation.
    Design notes are at the start of Part 2. **)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import ZArith.BinInt.
From Stdlib Require Import Reals.Rdefinitions.
Import ListNotations.

(* [expr] below nests [list]; Rocq ≥ 9.3 notes that it cannot derive a
   combined induction scheme for the nested occurrence.  The derived
   [expr_ind] is the same on every supported version, so the note is
   silenced. *)
#[local] Set Warnings "-register-all".

(** ****************************************************************** **)
(** * Part 1 — Figure 1                                                 **)
(** ****************************************************************** **)

(** ** Metavariables **)

(** v ∈ Val.  Boolean, integer, and real values (p. 4). **)
Inductive val : Type :=
| v_bool : bool -> val
| v_int  : Z -> val
| v_real : R -> val.

(** x ∈ Var.  Classical variables. **)
Definition var : Type := nat.

(** a ∈ qArr.  Quantum array names (defined before qVar, whose cells name
    an array). **)
Definition qarr : Type := nat.

(** u ∈ qVar.  Quantum variables, each a qubit: the simple qubit names and,
    for every array a, its cells a[0], a[1], …, which are distinct elements
    of qVar (p. 5). **)
Definition qname : Type := nat.

Inductive qvar : Type :=
| qv_name : qname -> qvar          (* a simple qubit variable *)
| qv_cell : qarr -> nat -> qvar.   (* the cell a[i] of array a *)

(** c ∈ Chan.  Classical channel names. **)
Definition chan : Type := nat.

(** f ∈ F, R ∈ R, U ∈ U, M ∈ M.  Function, relation, gate, and measurement
    symbols, interpreted by the fixed structure Σ (Semantics.v). **)
Definition funsym : Type := nat.
Definition relsym : Type := nat.
Definition usym   : Type := nat.
Definition msym   : Type := nat.

(** ** Expressions and Boolean conditions **)

(** e ::= v | x | f(e_1, …, e_k) **)
Inductive expr : Type :=
| e_val : val -> expr
| e_var : var -> expr
| e_app : funsym -> list expr -> expr.

(** b ::= ⊤ | ⊥ | R(e_1, …, e_k) | ¬b | b ∧ b | b ∨ b **)
Inductive bexpr : Type :=
| b_true  : bexpr
| b_false : bexpr
| b_rel   : relsym -> list expr -> bexpr
| b_not   : bexpr -> bexpr
| b_and   : bexpr -> bexpr -> bexpr
| b_or    : bexpr -> bexpr -> bexpr.

(** ** Registers **)

(** q ::= u | a[e] **)
Inductive reg : Type :=
| r_qvar : qvar -> reg
| r_cell : qarr -> expr -> reg.

(** ** Sequential quantum programs **)

(** S ::= skip | x := e | q := |0⟩ | U(t_1, …, t_k)[q_1, …, q_n]
        | x := M[q_1, …, q_n] | S_1; S_2 | if b then S_1 else S_0 fi
    "A sequential quantum program contains the computation that a single
    party can perform without communicating" (Section 3.1), the loop-free
    fragment of QHL⁺.  A gate carries its classical parameters t_1, …, t_k;
    for k = 0 the list is empty. **)
Inductive lblock : Type :=
| l_skip   : lblock
| l_assign : var -> expr -> lblock
| l_init   : reg -> lblock
| l_ugate  : usym -> list expr -> list reg -> lblock
| l_meas   : var -> msym -> list reg -> lblock
| l_seq    : lblock -> lblock -> lblock
| l_if     : bexpr -> lblock -> lblock -> lblock.

(** ** Communication actions **)

(** α ::= c!e | c?x **)
Inductive caction : Type :=
| c_send : chan -> expr -> caction
| c_recv : chan -> var -> caction.

(** ** Guards, sequential quantum processes, and distributed programs **)

(** g ::= b ; α **)
Record guard : Type := mk_guard {
  g_cond : bexpr;
  g_act  : caction
}.

(** One branch g → S of a main loop. **)
Record branch : Type := mk_branch {
  br_guard : guard;
  br_body  : lblock
}.

(** do □_{j=1}^{m} g_j → L_j od,  m ≥ 0.  The branches, indexed by j. **)
Definition mainloop : Type := list branch.

(** S ::= S_0; do … od **)
Record gproc : Type := mk_gproc {
  p_init : lblock;
  p_loop : mainloop
}.

(** P ::= S_1 ∥ ⋯ ∥ S_N,  N ≥ 1.  The processes, indexed by i. **)
Definition program : Type := list gproc.

(** ****************************************************************** **)
(** * Part 2 — Everything built on the grammar                          **)
(** ****************************************************************** **)

(** ** Design notes

    - Values carry reals because parameterized gates take continuous
      classical inputs (the RSP angle of p. 4), so a literal must be able
      to denote one.  Equality on [val] is therefore not decidable; nothing
      in the syntax needs it.

    - Quantum variables have a constructor for array cells because the
      cells a[0], a[1], … are elements of qVar (p. 5).  A register a[e] is
      syntax; the semantics resolves it to the cell [qv_cell a ⟦e⟧σ].

    - A program is the list S_1, …, S_N rather than a tree of parallel
      compositions.  The semantics addresses processes by index
      (Communicate picks i ≠ j, Distributed ranges over i < j, parties_P(c)
      is a set of indices), so a positional list is the natural carrier.
      N ≥ 1 and m ≥ 0 are side conditions, not types.

    - Residuals (Section 3.2), what is left of a block, a process, or a
      program as it executes, are syntax too (↓, or code that remains), so
      they live here rather than in the semantic domain. **)

(** ** Side conditions stated by the figure **)

Definition program_nonempty (P : program) : Prop := P <> [].

(** ** Projections **)

Definition br_cond (br : branch) : bexpr   := g_cond (br_guard br).
Definition br_act  (br : branch) : caction := g_act  (br_guard br).

Definition act_chan (α : caction) : chan :=
  match α with c_send c _ => c | c_recv c _ => c end.

(** ** Decidable equality on quantum variables
    Footprints are lists of quantum variables, and their disjointness
    (Definition 3.1) needs to compare them. **)

Definition qvar_eqb (u u' : qvar) : bool :=
  match u, u' with
  | qv_name n,   qv_name n'    => Nat.eqb n n'
  | qv_cell a i, qv_cell a' i' => andb (Nat.eqb a a') (Nat.eqb i i')
  | _, _                       => false
  end.

Lemma qvar_eqb_eq : forall u u', qvar_eqb u u' = true <-> u = u'.
Proof.
  intros [n | a i] [n' | a' i']; simpl; split; intro H;
    try discriminate; try congruence.
  - apply Nat.eqb_eq in H; subst; reflexivity.
  - injection H as ->; apply Nat.eqb_refl.
  - apply Bool.andb_true_iff in H as [Ha Hi].
    apply Nat.eqb_eq in Ha; apply Nat.eqb_eq in Hi; subst; reflexivity.
  - injection H as -> ->; rewrite !Nat.eqb_refl; reflexivity.
Qed.

Lemma qvar_eq_dec : forall u u' : qvar, {u = u'} + {u <> u'}.
Proof.
  intros u u'; destruct (qvar_eqb u u') eqn:E.
  - left; apply qvar_eqb_eq; exact E.
  - right; intro H; apply qvar_eqb_eq in H; congruence.
Qed.

(** ** Canonical relation symbols and literals
    The relation alphabet R is arbitrary, but the guards the case studies
    write are comparisons of classical values (p_A = 0, j = 1, k_A < n, …).
    Fix canonical symbols for them so guards are readable; what they MEAN is
    a property of the structure Σ, not of the syntax. **)

Definition r_eq : relsym := 0.   (* e₁ = e₂ *)
Definition r_lt : relsym := 1.   (* e₁ < e₂ *)
Definition r_gt : relsym := 2.   (* e₁ > e₂ *)

Definition b_eq (e1 e2 : expr) : bexpr := b_rel r_eq [e1; e2].
Definition b_lt (e1 e2 : expr) : bexpr := b_rel r_lt [e1; e2].
Definition b_gt (e1 e2 : expr) : bexpr := b_rel r_gt [e1; e2].

(** Boolean literals, and the Boolean variables the case studies test
    directly (d_Az, sent_A, done_A, …), read as  x = true. **)
Definition e_true  : expr := e_val (v_bool true).
Definition e_false : expr := e_val (v_bool false).
Definition b_var (x : var) : bexpr := b_eq (e_var x) e_true.

(** Integer literals, the constants the case studies write (p_A := 0,
    k_A + 1, k_A < n).  [e_nat] spares the [%Z] annotation for the common
    nonnegative case. **)
Definition e_int (z : Z) : expr := e_val (v_int z).
Definition e_nat (n : nat) : expr := e_val (v_int (Z.of_nat n)).

(** ** Communication effect (p. 5)
    Actions match when they use the same channel and have opposite
    polarities, and then
      Eff(c!e, c?x) ≡ Eff(c?x, c!e) ≡ x := e.
    The paper also asks for compatible classical types; values are untyped
    here, so that clause is vacuous.  [None] means the actions do not
    match. **)

Definition eff (α β : caction) : option lblock :=
  match α, β with
  | c_send c e, c_recv c' x => if Nat.eqb c c' then Some (l_assign x e) else None
  | c_recv c' x, c_send c e => if Nat.eqb c c' then Some (l_assign x e) else None
  | _, _                    => None
  end.

Lemma eff_sym : forall α β, eff α β = eff β α.
Proof.
  intros [c e | c x] [c' e' | c' x']; simpl; try reflexivity;
    rewrite Nat.eqb_sym; reflexivity.
Qed.

Lemma eff_chan : forall α β L, eff α β = Some L -> act_chan α = act_chan β.
Proof.
  intros [c e | c x] [c' e' | c' x'] L H; simpl in H; try discriminate H.
  - destruct (Nat.eqb c c') eqn:E; [apply Nat.eqb_eq in E; exact E | discriminate H].
  - destruct (Nat.eqb c' c) eqn:E; [apply Nat.eqb_eq in E; symmetry; exact E | discriminate H].
Qed.

(** ** Residuals (Section 3.2) — what is left as execution proceeds **)

(** Local residual: ↓, or a sequential quantum program that still remains. **)
Inductive residual : Type :=
| r_done : residual              (* ↓ *)
| r_more : lblock -> residual.   (* a command remains *)

Notation "'↓'" := r_done (at level 0).

(** Reading a residual as the sequential quantum program it still owes (↓ ≡ skip). **)
Definition residual_lblock (R : residual) : lblock :=
  match R with r_done => l_skip | r_more L => L end.

(** The structural congruence ↓; S ≡ S (p. 7): prefix a residual onto the
    remaining sequential code.  Every place that rebuilds a sequence after a
    step goes through this, so the convention holds by construction. **)
Definition residual_seq (R : residual) (S : lblock) : residual :=
  match R with
  | r_done   => r_more S
  | r_more L => r_more (l_seq L S)
  end.

(** Process residual (p. 7): "a guarded loop, a sequential quantum program
    followed by its loop, or ↓".  The first two are [pr_loop R K] with R = ↓,
    respectively R = L, by the convention ↓ ; S ≡ S. **)
Inductive proc_res : Type :=
| pr_done : proc_res                            (* ↓ *)
| pr_loop : residual -> mainloop -> proc_res.   (* R ; do … od *)

(** A process at its start is its initialization block followed by its
    main loop. **)
Definition gproc_res (S : gproc) : proc_res :=
  pr_loop (r_more (p_init S)) (p_loop S).

(** A process is "at the start of its do … od loop" (p. 14) when no
    sequential code is pending. **)
Definition at_mainloop (T : proc_res) : Prop :=
  match T with
  | pr_loop r_done _ => True
  | _                => False
  end.

(** Distributed residual D (p. 7): ↓ or a finite parallel composition of
    process residuals, kept positionally so that process i of D is process
    i of the program it came from.  The congruences ↓ ∥ S ≡ S, S ∥ ↓ ≡ S,
    ↓ ∥ ↓ ≡ ↓ are not applied to the list: a terminated component stays in
    place as [pr_done], and D is ↓ exactly when every component is. **)
Definition dresidual : Type := list proc_res.

Definition prog_res (P : program) : dresidual := map gproc_res P.

Definition dres_terminated (D : dresidual) : Prop :=
  Forall (fun T => T = pr_done) D.

Lemma prog_res_length : forall P, length (prog_res P) = length P.
Proof. intro P; unfold prog_res; apply length_map. Qed.

(** ** Variables of, and substitution into, expressions and registers **)

Fixpoint expr_vars (e : expr) : list var :=
  match e with
  | e_val _    => []
  | e_var x    => [x]
  | e_app _ es => (fix go (l : list expr) : list var :=
                     match l with
                     | []       => []
                     | e' :: l' => expr_vars e' ++ go l'
                     end) es
  end.

Fixpoint expr_subst (e : expr) (x : var) (t : expr) : expr :=
  match e with
  | e_val v    => e_val v
  | e_var y    => if Nat.eqb x y then t else e_var y
  | e_app f es => e_app f ((fix go (l : list expr) : list expr :=
                              match l with
                              | []       => []
                              | e' :: l' => expr_subst e' x t :: go l'
                              end) es)
  end.

Fixpoint bexpr_vars (b : bexpr) : list var :=
  match b with
  | b_true       => []
  | b_false      => []
  | b_rel _ es   => flat_map expr_vars es
  | b_not b1     => bexpr_vars b1
  | b_and b1 b2  => bexpr_vars b1 ++ bexpr_vars b2
  | b_or  b1 b2  => bexpr_vars b1 ++ bexpr_vars b2
  end.

Fixpoint bexpr_subst (b : bexpr) (x : var) (t : expr) : bexpr :=
  match b with
  | b_true       => b_true
  | b_false      => b_false
  | b_rel R es   => b_rel R (map (fun e => expr_subst e x t) es)
  | b_not b1     => b_not (bexpr_subst b1 x t)
  | b_and b1 b2  => b_and (bexpr_subst b1 x t) (bexpr_subst b2 x t)
  | b_or  b1 b2  => b_or  (bexpr_subst b1 x t) (bexpr_subst b2 x t)
  end.

(** cv(q): the classical variables in the index of a register (p. 7).  A
    register's index is READ by the command that mentions it. **)
Definition reg_vars (q : reg) : list var :=
  match q with
  | r_qvar _   => []
  | r_cell _ e => expr_vars e
  end.

Definition regs_vars (qs : list reg) : list var := flat_map reg_vars qs.

Definition reg_subst (q : reg) (x : var) (t : expr) : reg :=
  match q with
  | r_qvar u   => r_qvar u
  | r_cell a e => r_cell a (expr_subst e x t)
  end.

(** The array an indexed register belongs to, if any.  Every cell of every
    array named in a phrase is in its quantum footprint (p. 7), so a
    footprint is computed from array NAMES, not from resolved cells. **)
Definition reg_array (q : reg) : option qarr :=
  match q with
  | r_qvar (qv_cell a _) => Some a
  | r_cell a _           => Some a
  | r_qvar (qv_name _)   => None
  end.

(** ** Notation approximating the paper's syntax table **)

(* Every rule that begins with a [constr at level 0] sits at level 0 of the
   custom entry, next to the bare-identifier rule "x": the parser then
   left-factors them into one rule with optional continuations.  At any
   other level the continuation becomes mandatory and a plain [skip] fails
   to parse after [if … then].  This is the Software Foundations layout;
   recent Rocq versions flag it as a style issue, which we silence here. *)
#[local] Set Warnings "-level-0-notation-not-closed,-closed-notation-not-level-0,-postfix-notation-not-level-1".

Declare Custom Entry com.
Declare Scope com_scope.
Delimit Scope com_scope with com.
Open Scope com_scope.

Notation "<{ L }>" := L (L custom com at level 99) : com_scope.
Notation "( L )" := L (in custom com, L at level 99) : com_scope.
Notation "x" := x (in custom com at level 0, x constr at level 0) : com_scope.

Notation "'skip'" := l_skip
  (in custom com at level 0) : com_scope.
Notation "x := e" := (l_assign x e)
  (in custom com at level 0, x constr at level 0, e constr at level 0) : com_scope.
Notation "'init' q" := (l_init q)
  (in custom com at level 0, q constr at level 0) : com_scope.
Notation "U @ qs" := (l_ugate U [] qs)
  (in custom com at level 0, U constr at level 0, qs constr at level 0) : com_scope.
Notation "U @ ts @ qs" := (l_ugate U ts qs)
  (in custom com at level 0, U constr at level 0, ts constr at level 0,
      qs constr at level 0) : com_scope.
Notation "x <- M @ qs" := (l_meas x M qs)
  (in custom com at level 0, x constr at level 0, M constr at level 0,
      qs constr at level 0) : com_scope.
Notation "c1 ; c2" := (l_seq c1 c2)
  (in custom com at level 90, right associativity) : com_scope.
Notation "'if' b 'then' c1 'else' c0 'fi'" := (l_if b c1 c0)
  (in custom com at level 0, b constr at level 0,
      c1 custom com at level 99, c0 custom com at level 99) : com_scope.

(** Registers: a bare qubit variable, or an array cell  a .[ e ]. **)
Declare Scope reg_scope.
Delimit Scope reg_scope with reg.
Notation "a .[ e ]" := (r_cell a e)
  (at level 1, e at level 99, format "a .[ e ]") : reg_scope.
Open Scope reg_scope.

(** The distributed layer (α, g, branches, S).

      c ‼ e          communication output  c!e
      c ⁇ x          communication input   c?x
      b ;; α         generalized guard     b ; α
      g ⟶ S          a branch              g → S
      S_0 ⨾ K        a sequential quantum process  S_0; do K od  (K a list of branches)

    The paper writes c!e and c?x.  A bare "!" is unusable: Corelib's
    Program utilities declare a nullary "!" and notation grammar is global,
    so once any dependency pulls in Program (QuantumLib does) the parser
    reads "c !" as an application.  The doubled forms U+203C / U+2047 are
    free and keep the pair symmetric. **)
Declare Scope proc_scope.
Delimit Scope proc_scope with proc.

Notation "c '‼' e" := (c_send c e)
  (at level 60, no associativity) : proc_scope.
Notation "c '⁇' x" := (c_recv c x)
  (at level 60, no associativity) : proc_scope.
Notation "b ';;' α" := (mk_guard b α)
  (at level 65, no associativity) : proc_scope.
Notation "g '⟶' L" := (mk_branch g L)
  (at level 70, no associativity) : proc_scope.
Notation "L '⨾' K" := (mk_gproc L K)
  (at level 100, no associativity) : proc_scope.

Open Scope proc_scope.
