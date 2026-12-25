(** * Entanglement distillation — Theorem 6.3, first triple.

    BBPSSW distillation with unbounded retries, the program DistillProgram
    of Figure 7.  Attempt k uses the control pair a_c[k], b_c[k] and the
    target pair a_t[k], b_t[k].  Alice and Bob apply local CNOTs from
    control to target, measure the targets, and exchange the outcomes.  They
    accept when the outcomes agree and otherwise test the next pair.

      Alice   k_A := 0; r_A := 0; done_A := false;
              CNOT[a_c[k_A], a_t[k_A]]; m_A := M[a_t[k_A]];
              sent_A := false; recv_A := false;
              do (¬done_A ∧ ¬sent_A); c_AB!m_A → sent_A := true; Body_A
               □ (¬done_A ∧ ¬recv_A); c_BA?r_A → recv_A := true; Body_A
              od
      Bob     symmetric, with c_BA!m_B and c_AB?r_B
      Body_A  if sent_A ∧ recv_A then
                if m_A = r_A then done_A := true else Retry_A fi
              else skip fi
      Retry_A k_A := k_A + 1; CNOT[a_c[k_A], a_t[k_A]]; m_A := M[a_t[k_A]];
              sent_A := false; recv_A := false

    For every proof parameter n ≥ 1 the file proves, in the proof system
    of Figure 4,
        ⊢tot {(true, E_n^pass)} DistillProgram {(Acc_n, I)}
    in a structure Σ_n whose register holds the 4(n + 1) qubits of attempts
    0, …, n, and obtains its validity from Theorem 5.1, the last theorem
    of the file.

    Shape of the derivation (Figure 8 and Appendix B.3).  The invariant of
    the main loops is (θ, Distill(k_A, k_B, m_A, m_B)[q̄]).  Every predicate
    of the derivation is diagonal in the computational basis
    (CaseStudies/DiagPred.v): Pass_k, Rej_k, E_n^pass, Pass_{>k}, the outcome
    projectors and Distill.  CNOT and the measurements keep them diagonal,
    so every matrix entailment is an identity between functions of bit
    strings.  Pass_k is the projector onto the inputs of attempt k whose
    control and target pairs have the same parity, the sum of Bell
    projectors of Section 6.3 (Part 2 and GoodLocal.v).  θ is the paper's
    θ = Sync ∧ k_A < n ∧ (sent_A ↔ recv_B) ∧ (sent_B ↔ recv_A) in the form
    it takes at k_A = k_B, which θ implies, together with the typing
    assumptions of Appendix B (the counters are naturals, the outcomes
    and received values are bits).  The second triple is in
    DistillGood.v. **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia Lra Reals.Reals.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum Pad VectorStates.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
From Locqhl.CaseStudies Require Import Common DiagPred.
Import ListNotations.
Open Scope com_scope.
Open Scope proc_scope.
Open Scope reg_scope.
Local Open Scope nat_scope.

(** ****************************************************************** **)
(** * Part 1 — The protocol                                            **)
(** ****************************************************************** **)

(** ** Names **)

(** Quantum arrays: Alice's a_c, a_t and Bob's b_c, b_t. **)
Definition aC : qarr := 0.
Definition aT : qarr := 1.
Definition bC : qarr := 2.
Definition bT : qarr := 3.

(** Classical variables of Alice and of Bob: the attempt counter k, the
    received outcome r, the acceptance flag done, the current outcome m,
    and the flags sent and recv of the current attempt. **)
Definition kA    : var := 0.
Definition rA    : var := 1.
Definition doneA : var := 2.
Definition mA    : var := 3.
Definition sentA : var := 4.
Definition recvA : var := 5.
Definition kB    : var := 6.
Definition rB    : var := 7.
Definition doneB : var := 8.
Definition mB    : var := 9.
Definition sentB : var := 10.
Definition recvB : var := 11.

(** Channels c_AB (Alice to Bob) and c_BA. **)
Definition cAB : chan := 0.
Definition cBA : chan := 1.

(** Gate and measurement symbols. **)
Definition CNOT : usym := 0.
Definition Mz   : msym := 0.

(** Function symbols: integer addition, and the bound 2(n − k) − sent − recv
    of Appendix B.3. **)
Definition fplus : funsym := 0.
Definition frank : funsym := 1.

Definition incr (k : var) : expr := e_app fplus [e_var k; e_int 1].

(** ** The program **)

(** The test of the current attempt: the local CNOT and the measurement of
    the target. **)
Definition testA : lblock := <{ CNOT @ [aC.[e_var kA]; aT.[e_var kA]] ; mA <- Mz @ [aT.[e_var kA]] }>.
Definition testB : lblock := <{ CNOT @ [bC.[e_var kB]; bT.[e_var kB]] ; mB <- Mz @ [bT.[e_var kB]] }>.

(** Retry: advance the counter, test the next pair, clear the flags. **)
Definition retryA : lblock := <{ kA := (incr kA) ; testA ; sentA := e_false ; recvA := e_false }>.
Definition retryB : lblock := <{ kB := (incr kB) ; testB ; sentB := e_false ; recvB := e_false }>.

(** Body_i: once both messages of the attempt have been exchanged, accept
    on equal outcomes and retry otherwise. **)
Definition bodyA : lblock :=
  <{ if (b_and (b_var sentA) (b_var recvA))
     then if (b_eq (e_var mA) (e_var rA)) then doneA := e_true else retryA fi
     else skip fi }>.
Definition bodyB : lblock :=
  <{ if (b_and (b_var sentB) (b_var recvB))
     then if (b_eq (e_var mB) (e_var rB)) then doneB := e_true else retryB fi
     else skip fi }>.

Definition initA : lblock :=
  <{ kA := (e_int 0) ; rA := (e_int 0) ; doneA := e_false ; testA ; sentA := e_false ; recvA := e_false }>.
Definition initB : lblock :=
  <{ kB := (e_int 0) ; rB := (e_int 0) ; doneB := e_false ; testB ; sentB := e_false ; recvB := e_false }>.

(** The guards (¬done ∧ ¬sent), (¬done ∧ ¬recv) of the four branches. **)
Definition guardS (done sent : var) : bexpr := b_and (b_not (b_var done)) (b_not (b_var sent)).

Definition alice : gproc :=
  initA
  ⨾ [ guardS doneA sentA ;; cAB ‼ e_var mA ⟶ <{ sentA := e_true ; bodyA }> ;
      guardS doneA recvA ;; cBA ⁇ rA ⟶ <{ recvA := e_true ; bodyA }> ].

Definition bob : gproc :=
  initB
  ⨾ [ guardS doneB sentB ;; cBA ‼ e_var mB ⟶ <{ sentB := e_true ; bodyB }> ;
      guardS doneB recvB ;; cAB ⁇ rB ⟶ <{ recvB := e_true ; bodyB }> ].

Definition distill : program := [alice; bob].

(** Named pieces of [distill], definitionally equal to its subterms. **)
Definition sendAB : branch := guardS doneA sentA ;; cAB ‼ e_var mA ⟶ <{ sentA := e_true ; bodyA }>.
Definition recvBA : branch := guardS doneA recvA ;; cBA ⁇ rA ⟶ <{ recvA := e_true ; bodyA }>.
Definition sendBA : branch := guardS doneB sentB ;; cBA ‼ e_var mB ⟶ <{ sentB := e_true ; bodyB }>.
Definition recvAB : branch := guardS doneB recvB ;; cAB ⁇ rB ⟶ <{ recvB := e_true ; bodyB }>.

(** The position of qubit c ∈ {0, 1, 2, 3} of attempt i: a_c[i], b_c[i],
    a_t[i], b_t[i]. **)
Definition cellpos (i c : nat) : nat := 4 * i + c.
Arguments cellpos : simpl never.

(** ****************************************************************** **)
(** * Part 2 — Pass_k and the Bell projectors of Section 6.3            **)
(** ****************************************************************** **)

(** The paper defines Pass_k on the four qubits a_c, b_c, a_t, b_t of an
    attempt as ∑_{x,z,z'} |β_xz⟩⟨β_xz| ⊗ |β_xz'⟩⟨β_xz'|, with
    |β_xz⟩ = (|0x⟩ + (−1)^z |1(1⊕x)⟩)/√2 on (a_c, b_c) and on (a_t, b_t).
    Grouped by x, this is ∑_x Par_x ⊗ Par_x, where Par_x = ∑_z |β_xz⟩⟨β_xz|
    is the projector onto the two-qubit states of parity x
    ([bell_pair_sum]).  ∑_x Par_x ⊗ Par_x is diagonal with value 1 exactly
    when the two pairs have equal parity, which is [Pass]: this last step,
    an identity of 16 × 16 matrices, is [GoodLocal.Pass16_diag], which
    identifies the Bell-projector sum [GoodLocal.Pass16] of the second
    triple with [dg 4 (Pass 0)], and [GoodLocal.Rej16_diag] does the same
    for Rej. **)

Local Open Scope matrix_scope.

Definition ket (b : bool) : Vector 2 := if b then ∣1⟩ else ∣0⟩.

Definition bell (x z : bool) : Vector 4 :=
  (/ √ 2)%C .* (ket false ⊗ ket x .+ (if z then (- C1)%C else C1) .* (ket true ⊗ ket (negb x))).

Definition bellP (x z : bool) : Square 4 := bell x z × (bell x z) †.

(** The projector onto the two-qubit states of parity x. **)
Definition par (x : bool) : Square 4 :=
  (ket false ⊗ ket x) × (ket false ⊗ ket x) † .+ (ket true ⊗ ket (negb x)) × (ket true ⊗ ket (negb x)) †.

Lemma bell_pair_sum : forall x, bellP x false .+ bellP x true = par x.
Proof. intros []; unfold bellP, bell, par, ket; cbn; solve_matrix. Qed.

Local Close Scope matrix_scope.

Section Distill.

  (** ** The proof parameter **)
  Variable n : nat.
  Hypothesis Hn : 1 <= n.

  (** ****************************************************************** **)
  (** * Part 3 — The structure Σ_n                                       **)
  (** ****************************************************************** **)

  (** The register holds the four qubits a_c[k], b_c[k], a_t[k], b_t[k] of
      every attempt k ≤ n, in this order.  Cells beyond attempt n, which
      no state of the invariant touches, share a qubit of their owner. **)
  Definition d : nat := 4 * (n + 1).

  Definition pos (u : qvar) : nat :=
    match u with
    | qv_cell a i =>
        if a =? aC then (if i <=? n then cellpos i 0 else 0)
        else if a =? bC then (if i <=? n then cellpos i 1 else 1)
        else if a =? aT then (if i <=? n then cellpos i 2 else 0)
        else if a =? bT then (if i <=? n then cellpos i 3 else 1)
        else 0
    | qv_name _ => 0
    end.

  Lemma pos_lt : forall u, pos u < d.
  Proof.
    intros [m | a i]; unfold pos, d, cellpos; [lia |].
    destruct (a =? aC); [| destruct (a =? bC); [| destruct (a =? aT); [| destruct (a =? bT)]]];
      destruct (i <=? n) eqn:E; try (apply Nat.leb_le in E); lia.
  Qed.

  Local Open Scope matrix_scope.

  Definition gates (U : usym) (vs : list val) (qs : list qvar) : Square (2 ^ d) :=
    match U, qs with
    | 0, [a; b] => if pos a =? pos b then I (2 ^ d) else pad_ctrl d (pos a) (pos b) σx
    | _, _ => I (2 ^ d)
    end.

  Definition flagZ (v : val) : Z := if flag v then 1%Z else 0%Z.

  (** The value of the bound at counter k and flags s, r. **)
  Definition rankZ (k : Z) (s r : val) : Z := (2 * (Z.of_nat n - k) - flagZ s - flagZ r)%Z.

  Definition fns (f : funsym) (vs : list val) : val :=
    match f, vs with
    | 0, [v_int a; v_int b] => v_int (a + b)
    | 1, [v_int k; s; r] => v_int (rankZ k s r)
    | _, _ => v_int 0
    end.

  Local Arguments rankZ : simpl never.

  Definition Sig : interp d :=
    {| i_fn := fns; i_rl := std_rl; i_pos := pos; i_uu := gates; i_mm := std_mm d pos |}.

  Lemma dist_standard_rels : standard_rels Sig.
  Proof. apply (std_rl_standard d Sig). reflexivity. Qed.

  Lemma gates_padded : forall U vs qs, padded d (gates U vs qs) (map pos qs).
  Proof.
    intros U vs qs. unfold gates.
    destruct U as [| U]; [| apply pd_I].
    destruct qs as [| a [| b [| c qs]]]; try apply pd_I.
    destruct (pos a =? pos b) eqn:E; [apply pd_I |].
    apply pd_ctrl; [auto with wf_db | apply Nat.eqb_neq; exact E | left; reflexivity | right; left; reflexivity].
  Qed.

  Lemma dist_wf_interp : wf_interp Sig.
  Proof.
    apply (wf_interp_of d Sig); [| exact pos_lt | reflexivity | exact gates_padded].
    intros U vs qs. cbn [i_uu Sig]. unfold gates.
    destruct U as [| U]; [| apply id_unitary].
    destruct qs as [| a [| b [| c qs]]]; try apply id_unitary.
    destruct (pos a =? pos b) eqn:E; [apply id_unitary |].
    apply pad_ctrl_unitary; [apply Nat.eqb_neq; exact E | apply pos_lt | apply pos_lt | apply σx_unitary].
  Qed.

  (** ** The program is well formed, and Σ_n separates its processes **)

  Lemma dist_well_formed : well_formed distill.
  Proof. prove_well_formed distill. Qed.

  Lemma claims_alice : forall u, claims u (gproc_qv alice) -> exists a i, u = qv_cell a i /\ (a = aC \/ a = aT).
  Proof.
    intros u [H | (a & i & -> & H)]; vm_compute in H.
    - repeat (destruct H as [H | H]; [discriminate |]). contradiction.
    - exists a, i. split; [reflexivity |].
      repeat (destruct H as [H | H]; [injection H as <-; auto |]). contradiction.
  Qed.

  Lemma claims_bob : forall u, claims u (gproc_qv bob) -> exists a i, u = qv_cell a i /\ (a = bC \/ a = bT).
  Proof.
    intros u [H | (a & i & -> & H)]; vm_compute in H.
    - repeat (destruct H as [H | H]; [discriminate |]). contradiction.
    - exists a, i. split; [reflexivity |].
      repeat (destruct H as [H | H]; [injection H as <-; auto |]). contradiction.
  Qed.

  Lemma pos_even_alice : forall a i, a = aC \/ a = aT -> Nat.even (pos (qv_cell a i)) = true.
  Proof.
    intros a i [-> | ->]; cbn [pos aC aT bC bT Nat.eqb]; destruct (i <=? n); try reflexivity; unfold cellpos.
    - replace (4 * i + 0) with (2 * (2 * i)) by lia. apply Nat.even_mul.
    - replace (4 * i + 2) with (2 * (2 * i + 1)) by lia. apply Nat.even_mul.
  Qed.

  Lemma pos_odd_bob : forall a i, a = bC \/ a = bT -> Nat.even (pos (qv_cell a i)) = false.
  Proof.
    intros a i [-> | ->]; cbn [pos aC aT bC bT Nat.eqb]; destruct (i <=? n); try reflexivity; unfold cellpos.
    - replace (4 * i + 1) with (S (2 * (2 * i))) by lia. rewrite Nat.even_succ, Nat.odd_mul. reflexivity.
    - replace (4 * i + 3) with (S (2 * (2 * i + 1))) by lia. rewrite Nat.even_succ, Nat.odd_mul. reflexivity.
  Qed.

  Lemma dist_separated : separated Sig distill.
  Proof.
    intros k l Sk Sl u u' Hkl Hk Hl Hu Hu'.
    destruct k as [| [| k]]; destruct l as [| [| l]]; cbn in Hk, Hl;
      try rewrite nth_error_nil in Hk; try rewrite nth_error_nil in Hl; try discriminate; try lia;
      injection Hk as <-; injection Hl as <-; cbn [i_pos Sig].
    - destruct (claims_alice u Hu) as (a & i & -> & Ha). destruct (claims_bob u' Hu') as (a' & i' & -> & Ha').
      intro E. pose proof (pos_even_alice a i Ha) as E1. pose proof (pos_odd_bob a' i' Ha') as E2. congruence.
    - destruct (claims_bob u Hu) as (a & i & -> & Ha). destruct (claims_alice u' Hu') as (a' & i' & -> & Ha').
      intro E. pose proof (pos_odd_bob a i Ha) as E1. pose proof (pos_even_alice a' i' Ha') as E2. congruence.
  Qed.

  (** ****************************************************************** **)
  (** * Part 4 — The predicates, the specification and the invariant    **)
  (** ****************************************************************** **)

  (** ** Bit-string predicates
      For a bit string x on the register, the four bits of attempt k. **)
  Definition xac (x : nat -> bool) (k : nat) := x (cellpos k 0).
  Definition xbc (x : nat -> bool) (k : nat) := x (cellpos k 1).
  Definition xat (x : nat -> bool) (k : nat) := x (cellpos k 2).
  Definition xbt (x : nat -> bool) (k : nat) := x (cellpos k 3).

  Definition ind (b : bool) : R := if b then 1%R else 0%R.

  (** Pass_k: the control and target pairs of attempt k have the same
      parity, so the two target outcomes agree after the bilateral CNOT;
      Rej_k = I − Pass_k. **)
  Definition passb (x : nat -> bool) (k : nat) : bool :=
    Bool.eqb (xorb (xac x k) (xbc x k)) (xorb (xat x k) (xbt x k)).
  Definition Pass (k : nat) (x : nat -> bool) : R := ind (passb x k).
  Definition Rej  (k : nat) (x : nat -> bool) : R := ind (negb (passb x k)).

  (** The first-acceptance effect of attempts j, …, j + m − 1. **)
  Fixpoint tailP (m j : nat) (x : nat -> bool) : R :=
    match m with
    | O => 0%R
    | S m' => (Pass j x + Rej j x * tailP m' (S j) x)%R
    end.

  (** E_n^pass = ∑_{k<n} (⊗_{j<k} Rej_j) ⊗ Pass_k, and Pass_{>k}. **)
  Definition En (x : nat -> bool) : R := tailP n 0 x.
  Definition Pgt (k : nat) (x : nat -> bool) : R := tailP (n - S k) (S k) x.

  (** Π^A_u(k) and Π^B_u(k): Alice's and Bob's tests of attempt k give u. **)
  Definition PiA (u : bool) (k : nat) (x : nat -> bool) : R := ind (Bool.eqb (xorb (xac x k) (xat x k)) u).
  Definition PiB (u : bool) (k : nat) (x : nat -> bool) : R := ind (Bool.eqb (xorb (xbc x k) (xbt x k)) u).

  Definition zb (u : Z) : bool := (u =? 1)%Z.

  (** Distill(k, k', u, v) of Figure 8. **)
  Definition Distill (k k' u v : Z) (x : nat -> bool) : R :=
    if ((k =? k') && (0 <=? k) && (k <? Z.of_nat n))%Z then
      (if (u =? v)%Z then 1%R else Pgt (Z.to_nat k) x)
    else if ((k =? k' + 1) && (1 <=? k) && (k <? Z.of_nat n))%Z then
      (PiB (zb u) (Z.to_nat k) x + PiB (negb (zb u)) (Z.to_nat k) x * Pgt (Z.to_nat k) x)%R
    else 0%R.

  (** ** Every predicate takes the values 0 and 1 **)

  Lemma ind_01 : forall b, ind b = 0%R \/ ind b = 1%R.
  Proof. intros []; [right | left]; reflexivity. Qed.

  Lemma tailP_01 : forall m j x, tailP m j x = 0%R \/ tailP m j x = 1%R.
  Proof.
    induction m; intros j x; cbn [tailP]; [left; reflexivity |].
    unfold Pass, Rej. destruct (passb x j); cbn [negb ind].
    - right. lra.
    - destruct (IHm (S j) x) as [-> | ->]; [left | right]; lra.
  Qed.

  Lemma Distill_01 : forall k k' u v, zero_one (Distill k k' u v).
  Proof.
    intros k k' u v x. unfold Distill.
    destruct ((k =? k') && (0 <=? k) && (k <? Z.of_nat n))%Z.
    - destruct (u =? v)%Z; [right; reflexivity | apply tailP_01].
    - destruct ((k =? k' + 1) && (1 <=? k) && (k <? Z.of_nat n))%Z; [| left; reflexivity].
      unfold PiB. destruct (Bool.eqb (xorb (xbc x (Z.to_nat k)) (xbt x (Z.to_nat k))) (zb u)) eqn:E.
      + replace (Bool.eqb (xorb (xbc x (Z.to_nat k)) (xbt x (Z.to_nat k))) (negb (zb u))) with false.
        * cbn [ind]. right. lra.
        * apply Bool.eqb_prop in E. rewrite E. destruct (zb u); reflexivity.
      + replace (Bool.eqb (xorb (xbc x (Z.to_nat k)) (xbt x (Z.to_nat k))) (negb (zb u))) with true.
        * cbn [ind]. destruct (tailP_01 (n - S (Z.to_nat k)) (S (Z.to_nat k)) x) as [H | H];
            unfold Pgt; rewrite H; [left | right]; lra.
        * destruct (xorb (xbc x (Z.to_nat k)) (xbt x (Z.to_nat k))), (zb u); cbn in E |- *; congruence.
  Qed.

  Lemma En_01 : zero_one En.
  Proof. intro x. apply tailP_01. Qed.

  (** ** Pre- and postcondition, and the invariant **)

  Definition toZ (v : val) : Z := match v with v_int z => z | _ => (-1)%Z end.

  Definition distill_op (vs : list val) : option (Square (2 ^ d)) :=
    Some (dg d (Distill (toZ (nth 0 vs dflt)) (toZ (nth 1 vs dflt)) (toZ (nth 2 vs dflt)) (toZ (nth 3 vs dflt)))).

  (** C = Distill(k_A, k_B, m_A, m_B)[q̄]. **)
  Definition qC : qpred d := q_sym distill_op [e_var kA; e_var kB; e_var mA; e_var mB].

  Lemma distill_sym_effect : forall es, is_qpred Sig (q_sym distill_op es).
  Proof. intros es s M HM. cbn in HM. injection HM as <-. apply dg_effect. apply Distill_01. Qed.

  Lemma qC_effect : is_qpred Sig qC.
  Proof. apply distill_sym_effect. Qed.

  Definition pre_op (_ : list val) : option (Square (2 ^ d)) := Some (dg d En).

  (** (true, E_n^pass). **)
  Definition dist_pre : assertion d := mk_assertion f_true (q_sym pre_op []).

  (** ** Classical formulas **)

  (** x (a Boolean variable), ¬x, x = y, x ≠ y, x = y + 1, x < n. **)
  Definition bv (x : var) : formula := f_bexp (b_var x).
  Definition nbv (x : var) : formula := f_not (bv x).
  Definition fe (x y : var) : formula := f_eq (e_var x) (e_var y).
  Definition fne (x y : var) : formula := f_not (fe x y).
  Definition fsucc (x y : var) : formula := f_eq (e_var x) (incr y).
  Definition ltn (x : var) : formula := f_bexp (b_lt (e_var x) (e_nat n)).

  (** The typing assumptions of Appendix B: a counter is a natural number
      (an integer with −1 < x), an outcome or a received value is a bit. **)
  Definition isint (x : var) : formula := f_bexp (b_lt (e_int (-1)) (e_var x)).
  Definition isbit (x : var) : formula := f_or (f_eq (e_var x) (e_int 0)) (f_eq (e_var x) (e_int 1)).
  Definition Typed : formula := fconj [isint kA; isint kB; isbit mA; isbit mB; isbit rA; isbit rB].

  (** Acc_n ≡ done_A ∧ done_B ∧ k_A = k_B ∧ k_A < n. **)
  Definition Acc : formula := fconj [bv doneA; bv doneB; fe kA kB; ltn kA].

  (** (Acc_n, I). **)
  Definition dist_post : assertion d := mk_assertion Acc q_id.

  (** θ, the classical part of the invariant (Appendix B.3), in the form it
      takes at k_A = k_B: both counters agree and lie below n, each send
      flag equals the peer's receive flag, a party has accepted exactly
      when it has sent and received, a received value is the peer's
      current outcome, and acceptance means agreement. **)
  Definition theta : formula :=
    fconj [ Typed; fe kA kB; ltn kA;
            f_iff (bv sentA) (bv recvB); f_iff (bv sentB) (bv recvA);
            f_iff (bv doneA) (f_and (bv sentA) (bv recvA)); f_iff (bv doneB) (f_and (bv sentB) (bv recvB));
            f_imp (bv sentA) (fe rB mA); f_imp (bv sentB) (fe rA mB); f_imp (bv doneA) (fe mA mB) ].

  (** ** Facts about the bit-string predicates **)

  Lemma update_neq' : forall (x : nat -> bool) p q b, p <> q -> update x p b q = x q.
  Proof. intros x p q b H. apply update_index_neq. exact H. Qed.

  (** The predicates of attempts j, … do not read the bits of earlier
      attempts. **)
  Lemma tailP_upd : forall m j x p b, p < 4 * j -> tailP m j (update x p b) = tailP m j x.
  Proof.
    induction m; intros j x p b Hp; cbn [tailP]; [reflexivity |].
    rewrite IHm by lia. unfold Pass, Rej, passb, xac, xbc, xat, xbt.
    rewrite !update_neq' by (unfold cellpos; lia). reflexivity.
  Qed.

  Lemma Distill_upd : forall k u v x p b, (0 <= k)%Z -> p < 4 * (Z.to_nat k + 1) ->
      Distill k k u v (update x p b) = Distill k k u v x.
  Proof.
    intros k u v x p b Hk Hp. unfold Distill.
    destruct ((k =? k) && (0 <=? k) && (k <? Z.of_nat n))%Z; [| destruct ((k =? k + 1))%Z eqn:E;
      [apply Z.eqb_eq in E; lia | reflexivity]].
    destruct (u =? v)%Z; [reflexivity |]. unfold Pgt. apply tailP_upd. lia.
  Qed.

  (** The four outcomes of the bilateral test of attempt k < n add up to
      the first-acceptance effect from attempt k on (Appendix B.3). **)
  Lemma accum : forall k x, k < n ->
      (ind (Bool.eqb (xorb (xat x k) (xac x k)) false) *
         (ind (Bool.eqb (xorb (xbt x k) (xbc x k)) false) * Distill (Z.of_nat k) (Z.of_nat k) 0 0 x
          + ind (Bool.eqb (xorb (xbt x k) (xbc x k)) true) * Distill (Z.of_nat k) (Z.of_nat k) 0 1 x)
       + ind (Bool.eqb (xorb (xat x k) (xac x k)) true) *
         (ind (Bool.eqb (xorb (xbt x k) (xbc x k)) false) * Distill (Z.of_nat k) (Z.of_nat k) 1 0 x
          + ind (Bool.eqb (xorb (xbt x k) (xbc x k)) true) * Distill (Z.of_nat k) (Z.of_nat k) 1 1 x))%R
      = (Pass k x + Rej k x * Pgt k x)%R.
  Proof.
    intros k x Hk. unfold Distill.
    replace ((Z.of_nat k =? Z.of_nat k) && (0 <=? Z.of_nat k) && (Z.of_nat k <? Z.of_nat n))%Z with true
      by (symmetry; rewrite Z.eqb_refl; cbn [andb]; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    rewrite Nat2Z.id. cbn [Z.eqb].
    unfold Pass, Rej, passb, xac, xbc, xat, xbt.
    destruct (x (cellpos k 0)), (x (cellpos k 1)), (x (cellpos k 2)), (x (cellpos k 3)); cbn; lra.
  Qed.

  Lemma En_unfold : forall x, En x = (Pass 0 x + Rej 0 x * Pgt 0 x)%R.
  Proof.
    intro x. unfold En, Pgt. destruct n as [| m] eqn:E; [lia |]. cbn [tailP].
    replace (S m - 1) with m by lia. reflexivity.
  Qed.

  Lemma Pgt_unfold : forall k x, S k < n -> Pgt k x = (Pass (S k) x + Rej (S k) x * Pgt (S k) x)%R.
  Proof.
    intros k x Hk. unfold Pgt. replace (n - S k) with (S (n - S (S k))) by lia. reflexivity.
  Qed.

  Lemma Pgt_last : forall k x, n <= S k -> Pgt k x = 0%R.
  Proof. intros k x Hk. unfold Pgt. replace (n - S k) with 0 by lia. reflexivity. Qed.

  (** The cases of Distill at the loop position (k, k) and during a retry
      (k + 1, k), and that they do not read the bits a command of the
      attempt they test writes. **)
  Lemma Distill_eq : forall k u v x, k < n ->
      Distill (Z.of_nat k) (Z.of_nat k) u v x = (if (u =? v)%Z then 1%R else Pgt k x).
  Proof.
    intros k u v x Hk. unfold Distill.
    replace ((Z.of_nat k =? Z.of_nat k) && (0 <=? Z.of_nat k) && (Z.of_nat k <? Z.of_nat n))%Z with true
      by (symmetry; rewrite Z.eqb_refl; cbn [andb]; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    rewrite Nat2Z.id. reflexivity.
  Qed.

  Lemma Distill_out : forall k u v x, n <= k -> Distill (Z.of_nat k) (Z.of_nat k) u v x = 0%R.
  Proof.
    intros k u v x Hk. unfold Distill.
    replace ((Z.of_nat k =? Z.of_nat k) && (0 <=? Z.of_nat k) && (Z.of_nat k <? Z.of_nat n))%Z with false
      by (symmetry; rewrite Z.eqb_refl; cbn [andb]; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace (Z.of_nat k =? Z.of_nat k + 1)%Z with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  Qed.

  Lemma Distill_upd_nat : forall j u v x p b, p < 4 * (j + 1) ->
      Distill (Z.of_nat j) (Z.of_nat j) u v (update x p b) = Distill (Z.of_nat j) (Z.of_nat j) u v x.
  Proof. intros j u v x p b Hp. apply Distill_upd; [lia | rewrite Nat2Z.id; exact Hp]. Qed.

  Lemma Distill_third : forall k u v x, S k < n ->
      Distill (Z.of_nat (S k)) (Z.of_nat k) u v x
      = (PiB (zb u) (S k) x + PiB (negb (zb u)) (S k) x * Pgt (S k) x)%R.
  Proof.
    intros k u v x Hk. unfold Distill.
    replace (Z.of_nat (S k) =? Z.of_nat k)%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
    replace ((Z.of_nat (S k) =? Z.of_nat k + 1) && (1 <=? Z.of_nat (S k)) && (Z.of_nat (S k) <? Z.of_nat n))%Z with true
      by (symmetry; apply andb_true_iff; split; [apply andb_true_iff; split; [apply Z.eqb_eq | apply Z.leb_le] | apply Z.ltb_lt]; lia).
    rewrite Nat2Z.id. reflexivity.
  Qed.

  Lemma Distill_third_out : forall k u v x, n <= S k -> Distill (Z.of_nat (S k)) (Z.of_nat k) u v x = 0%R.
  Proof.
    intros k u v x Hk. unfold Distill.
    replace (Z.of_nat (S k) =? Z.of_nat k)%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
    replace (Z.of_nat (S k) <? Z.of_nat n)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. reflexivity.
  Qed.

  (** The same, for the integers of a store: k = k' + 1 ≥ n gives 0. **)
  Lemma Distill_third_outZ : forall z z' u v x, z = (z' + 1)%Z -> (Z.of_nat n <= z)%Z -> Distill z z' u v x = 0%R.
  Proof.
    intros z z' u v x Hz Hn'. unfold Distill.
    replace (z =? z')%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
    replace (z <? Z.of_nat n)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. reflexivity.
  Qed.

  Lemma Distill_third_upd : forall k u v x p b,
      p <> cellpos (S k) 1 -> p <> cellpos (S k) 3 -> p < 4 * (S k + 1) ->
      Distill (Z.of_nat (S k)) (Z.of_nat k) u v (update x p b) = Distill (Z.of_nat (S k)) (Z.of_nat k) u v x.
  Proof.
    intros k u v x p b H1 H3 Hp.
    destruct (Nat.lt_ge_cases (S k) n) as [H | H]; [| rewrite !Distill_third_out by lia; reflexivity].
    rewrite !Distill_third by lia. unfold PiB, xbc, xbt. rewrite !update_neq' by assumption.
    unfold Pgt. rewrite tailP_upd by lia. reflexivity.
  Qed.

  (** ****************************************************************** **)
  (** * Part 5 — The assertions of the derivation, and its side conditions **)
  (** ****************************************************************** **)

  (** The derivation (Part 6) consists of rule applications only; every
      premise that is not a triple is discharged in this part, by name.

      The assertions, the side conditions and the derivation are the same
      for both triples of Theorem 6.3 ("the same θ, the same bound function
      and the same rule steps", Appendix B.3): they depend on the predicate
      symbol C of the invariant (θ, C(k_A, k_B, m_A, m_B)[q̄]) only through
      the quantum side conditions listed at the end of this part.  They are
      therefore stated for a predicate symbol Cop, in the section
      [Derivation].  C = Distill (Part 7) gives the first triple and
      C = Distill^good (DistillGood.v) the second. **)

  (** Reduction flags: the operators, the dimension and the integer
      comparisons are never unfolded by [cbn]. **)
  Local Arguments dg : simpl never.
  Local Arguments pad_ctrl : simpl never.
  Local Arguments pad_u : simpl never.
  Local Arguments dual : simpl never.
  Local Arguments Distill : simpl never.
  Local Arguments d : simpl never.

  Local Arguments Z.eqb : simpl never.
  Local Arguments Z.ltb : simpl never.
  Local Arguments Z.leb : simpl never.

  (** ** Reading the classical formulas
      Every classical side condition is an implication between formulas
      over the twelve variables.  [decode] reads the store: the typing
      conjuncts fix the integers, the flags are Booleans, and what remains
      is Boolean and linear-integer reasoning. **)
  Lemma n_pos : (0 <? Z.of_nat n)%Z = true.
  Proof. apply Z.ltb_lt. lia. Qed.

  (** The typing conjunct of an integer variable fails on any other value:
      case on the value and discard the two impossible cases. **)
  Ltac int_var s x :=
    let z := fresh "z" in let E := fresh "E" in
    destruct (s x) as [? | z | ?] eqn:E; cbn in *;
    rewrite ?andb_false_r, ?andb_false_l, ?orb_false_l, ?orb_false_r in *; try discriminate.

  (** [decode s]: the hypotheses and the goal are Boolean evaluations of
      formulas in the store s.  Fix the integers, read the Boolean
      connectives and the comparisons as propositions, and close by
      propositional reasoning with linear arithmetic at the leaves. **)
  (** Read the Boolean connectives and the integer comparisons as
      propositions. **)
  Ltac bool_rw :=
    repeat first [ rewrite andb_true_iff in * | rewrite orb_true_iff in * | rewrite negb_true_iff in *
                 | rewrite implb_true_iff in * | rewrite andb_false_iff in * | rewrite orb_false_iff in *
                 | rewrite negb_false_iff in * | rewrite Z.eqb_eq in * | rewrite Z.ltb_lt in *
                 | rewrite Z.eqb_neq in * | rewrite Z.ltb_ge in * | rewrite Z.leb_le in * | rewrite Z.leb_gt in * ];
    rewrite <- ?not_true_iff_false in *.

  Ltac decode_pre s :=
    unfold holds in *; cbn in *; rewrite ?n_pos in *;
    int_var s kA; int_var s kB; int_var s mA; int_var s mB; int_var s rA; int_var s rB; bool_rw.

  Ltac decode s := decode_pre s; intuition (first [lia | congruence | auto]).

  (** The outcome indices 0 and 1 of a measurement. **)
  Ltac zlits :=
    repeat first [ rewrite (proj2 (Z.leb_le 0 0) ltac:(lia)) | rewrite (proj2 (Z.ltb_lt 0 2) ltac:(lia))
                 | rewrite (proj2 (Z.leb_le 0 1) ltac:(lia)) | rewrite (proj2 (Z.ltb_lt 1 2) ltac:(lia)) ].

  (** ** Facts about conjugation and effects **)

  Lemma dual_dual : forall (K L X : Square (2 ^ d)), dual K (dual L X) = dual (L × K) X.
  Proof. intros. unfold dual. rewrite Mmult_adjoint, !Mmult_assoc. reflexivity. Qed.

  Lemma dual_psd : forall (K A : Square (2 ^ d)),
      WF_Matrix K -> positive_semidefinite A -> positive_semidefinite (dual K A).
  Proof.
    intros K A HK HA. unfold dual.
    replace (K † × A × K) with (super (K †) A) by (unfold super; rewrite adjoint_involutive; reflexivity).
    apply super_psd; auto with wf_db.
  Qed.

  (** Two Kraus operators with K0†K0 + K1†K1 = I map effects to an effect. **)
  Lemma binary_effect : forall (K0 K1 A0 A1 : Square (2 ^ d)),
      WF_Matrix K0 -> WF_Matrix K1 -> K0 † × K0 .+ K1 † × K1 = I (2 ^ d) ->
      is_effect (dim := d) A0 -> is_effect (dim := d) A1 -> is_effect (dim := d) (dual K0 A0 .+ dual K1 A1).
  Proof.
    intros K0 K1 A0 A1 HK0 HK1 HC [HA0 HB0] [HA1 HB1]. split.
    - apply psd_plus; apply dual_psd; assumption.
    - unfold lowner in *.
      assert (E : I (2 ^ d) .+ (- C1) .* (dual K0 A0 .+ dual K1 A1)
                  = dual K0 (I (2 ^ d) .+ (- C1) .* A0) .+ dual K1 (I (2 ^ d) .+ (- C1) .* A1)).
      { unfold dual. rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r.
        repeat (rewrite Mscale_mult_dist_l || rewrite Mscale_mult_dist_r).
        rewrite !Mmult_1_r by auto with wf_db. rewrite <- HC. lma. }
      rewrite E. apply psd_plus; apply dual_psd; assumption.
  Qed.

  Lemma holds_and : forall s p q, formula_holds Sig s (f_and p q) = andb (formula_holds Sig s p) (formula_holds Sig s q).
  Proof. reflexivity. Qed.

  Lemma trace_Zero : forall m, trace (@Zero m m) = C0.
  Proof. intro m. unfold trace. rewrite big_sum_0 by (intro; reflexivity). reflexivity. Qed.

  Section Derivation.

  Variable Cop : list val -> option (Square (2 ^ d)).
  Hypothesis Cop_effect : forall es, is_qpred Sig (q_sym Cop es).

  (** C = Cop(k_A, k_B, m_A, m_B)[q̄], and the invariant (θ, C). **)
  Definition Cq : qpred d := q_sym Cop [e_var kA; e_var kB; e_var mA; e_var mB].

  Lemma Cq_effect : is_qpred Sig Cq.
  Proof. apply Cop_effect. Qed.

  Definition Inv : assertion d := mk_assertion theta Cq.

  (** ** Formation: the assertions the rules produce denote effects **)
  Ltac wf_q :=
    unfold wf_assertion;
    cbn [quantum_part pre_unitary pre_meas post_meas assertion_subst assertion_restrict
         qpred_subst expr_subst reg_subst map Nat.eqb];
    repeat (first [apply is_qpred_gate | apply is_qpred_meas]; [exact dist_wf_interp |]);
    apply Cop_effect.

  (** ** The assertions of the initialization block, for symbolic outcomes y1, y2 **)

  (** The auxiliary outcome variables of Meas. **)
  Definition y1 : var := 12.
  Definition y2 : var := 13.

  (** After the block: the counters are 0, every flag is false, the received
      values are 0, and the outcomes are y1, y2. **)
  Definition chi (u v : expr) : formula :=
    fconj [ isint kA; isint kB; isbit rA; isbit rB; fe kA kB; ltn kA;
            nbv doneA; nbv sentA; nbv recvA; nbv doneB; nbv sentB; nbv recvB;
            f_eq (e_var mA) u; f_eq (e_var mB) v ].

  Definition Post0 : assertion d := mk_assertion (chi (e_var y1) (e_var y2)) Cq.

  (** The Meas postcondition of m_B := M[b_t[k_B]] (without the flags set
      afterwards), and the assertion before each command of
        S_init = k_A := 0; r_A := 0; done_A := false; CNOT; m_A := M; sent_A := false; recv_A := false;
                 k_B := 0; r_B := 0; done_B := false; CNOT; m_B := M; sent_B := false; recv_B := false,
      read forwards. **)
  Definition bookA : formula :=
    fconj [ isint kA; isint kB; isbit rA; isbit rB; fe kA kB; ltn kA; nbv doneA; nbv sentA; nbv recvA; nbv doneB ].

  Definition Gm : assertion d := mk_assertion (f_and bookA (fe mA y1)) Cq.

  Definition I_measB : assertion d := pre_meas Gm mB y2 Mz [bT.[e_var kB]].
  Definition I_cnotB : assertion d := pre_unitary I_measB CNOT [] [bC.[e_var kB]; bT.[e_var kB]].
  Definition I_doneB : assertion d := assertion_subst I_cnotB doneB e_false.
  Definition I_rB    : assertion d := assertion_subst I_doneB rB (e_int 0).
  Definition I_kB    : assertion d := assertion_subst I_rB kB (e_int 0).
  Definition I_recvA : assertion d := assertion_subst I_kB recvA e_false.
  Definition I_sentA : assertion d := assertion_subst I_recvA sentA e_false.

  (** The Meas postcondition of m_A := M[a_t[k_A]]: [I_sentA] is literally
      (φ ∧ m_A = y1, A) for the assertion G1 = (φ, A) below. **)
  Definition G1 : assertion d :=
    mk_assertion (formula_subst (formula_subst (formula_subst (formula_subst (formula_subst (formula_subst
                    bookA mB (e_var y2)) doneB e_false) rB (e_int 0)) kB (e_int 0)) recvA e_false) sentA e_false)
                 (quantum_part I_sentA).

  Lemma I_sentA_post : I_sentA = post_meas G1 mA y1.
  Proof. reflexivity. Qed.

  Definition I_measA : assertion d := pre_meas G1 mA y1 Mz [aT.[e_var kA]].
  Definition I_cnotA : assertion d := pre_unitary I_measA CNOT [] [aC.[e_var kA]; aT.[e_var kA]].
  Definition I_doneA : assertion d := assertion_subst I_cnotA doneA e_false.
  Definition I_rA    : assertion d := assertion_subst I_doneA rA (e_int 0).
  Definition I_kA    : assertion d := assertion_subst I_rA kA (e_int 0).

  (** The Aux-Subst instances y1 := u, y2 := v, and the family of
      Branch-Accum: the four outcome pairs. **)
  Definition at_uv (Q : assertion d) (u v : Z) : assertion d :=
    assertion_subst (assertion_subst Q y1 (e_int u)) y2 (e_int v).

  Definition br (u v : Z) : qpred d * formula :=
    (quantum_part (at_uv I_kA u v), classical_part (at_uv Post0 u v)).

  Definition four : list (qpred d * formula) := [br 0 0; br 0 1; br 1 0; br 1 1].

  (** ** Side conditions of Meas and Aux-Subst: fresh variables **)

  Lemma y1_fresh : ~ In y1 (assertion_vars G1).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_fresh : ~ In y2 (assertion_vars Gm).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y1_aux : ~ In y1 (lblock_read (init_block distill) ++ lblock_change (init_block distill)).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_aux : ~ In y2 (lblock_read (init_block distill) ++ lblock_change (init_block distill)).
  Proof. vm_compute. intuition congruence. Qed.

  (** ** Side condition of Branch-Accum: the four outcome formulas exclude
      each other **)

  Lemma four_exclusive : forall k l Ak ψk Al ψl, k <> l ->
      nth_error four k = Some (Ak, ψk) -> nth_error four l = Some (Al, ψl) -> exclusive Sig ψk ψl.
  Proof.
    intros k l Ak ψk Al ψl Hkl Hk Hl.
    assert (Hk4 : k < length four) by (apply nth_error_Some; rewrite Hk; discriminate).
    assert (Hl4 : l < length four) by (apply nth_error_Some; rewrite Hl; discriminate).
    cbn in Hk4, Hl4.
    destruct k as [| [| [| [| k]]]]; destruct l as [| [| [| [| l]]]]; try lia;
      cbn [four nth_error] in Hk, Hl; unfold br in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
      intros s [H1 H2]; decode s.
  Qed.

  (** ** The entailments of the Conseq steps of Step I **)

  (** The classical part of the start of the chain holds everywhere: it is
      the bookkeeping after the assignments, with the literals substituted. **)
  Lemma lit_entails : forall u v, (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
      mk_assertion f_true (fst (br u v)) ⊨[Sig] at_uv I_kA u v.
  Proof.
    intros u v Hu Hv. split; [| split].
    - intros s _. unfold holds. cbn. rewrite n_pos. destruct Hu as [-> | ->], Hv as [-> | ->]; reflexivity.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn [fst br quantum_part] in HX. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  (** After Bob's measurement the flags sent_B, recv_B are about to be
      cleared: the bookkeeping of Post0 follows. **)
  Lemma measB_to_book : post_meas Gm mB y2 ⊨[Sig] assertion_subst (assertion_subst Post0 recvB e_false) sentB e_false.
  Proof.
    split; [| split].
    - intros s Hs. decode s.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn in HX, HY. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  (** The four outcome formulas give θ. **)
  Lemma chi_to_theta : mk_assertion (fdisj (map snd four)) Cq ⊨[Sig] Inv.
  Proof.
    split; [| split].
    - intros s Hs. decode s.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn in HX, HY. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  (** ** The assertions of the communication bodies (Step II) **)

  (** The tests of the bodies. **)
  Definition bA : bexpr := b_and (b_var sentA) (b_var recvA).
  Definition bB : bexpr := b_and (b_var sentB) (b_var recvB).
  Definition eqA : bexpr := b_eq (e_var mA) (e_var rA).
  Definition eqB : bexpr := b_eq (e_var mB) (e_var rB).

  (** *** The c_AB rendezvous:  r_B := m_A; (sent_A := true; Body_A); (recv_B := true; Body_B) **)

  (** After r_B := m_A; sent_A := true. **)
  Definition phiA_AB : formula :=
    fconj [ Typed; fe kA kB; ltn kA; bv sentA; nbv recvB; nbv doneA; nbv doneB;
            f_iff (bv sentB) (bv recvA); fe rB mA; f_imp (bv sentB) (fe rA mB) ].
  Definition A2_AB : assertion d := mk_assertion phiA_AB Cq.
  Definition A1_AB : assertion d := assertion_subst A2_AB sentA e_true.
  Definition A0_AB : assertion d := assertion_subst A1_AB rB (e_var mA).

  (** Before Body_B, after recv_B := true: Alice skipped her body (her
      receive is still pending), accepted, or retried; the last two are the
      paper's θ′. **)
  Definition caseA_AB : formula := fconj [fe kA kB; bv sentA; nbv recvA; nbv doneA; nbv sentB; fe rB mA].
  Definition caseB_AB : formula := fconj [fe kA kB; bv sentA; bv recvA; bv doneA; bv sentB; fe rB mA; fe rA mB; fe mA mB].
  Definition caseC_AB : formula := fconj [fsucc kA kB; nbv sentA; nbv recvA; nbv doneA; bv sentB; fne rB mB].
  Definition phiB_AB : formula := fconj [Typed; ltn kA; bv recvB; nbv doneB; f_or caseA_AB (f_or caseB_AB caseC_AB)].
  Definition A4_AB : assertion d := mk_assertion phiB_AB Cq.
  Definition A3_AB : assertion d := assertion_subst A4_AB recvB e_true.

  (** Alice's retry in the c_AB rendezvous, for the symbolic outcome y1:
      the assertion after Retry_A (Bob has sent, not received), and the
      chain back through recv_A := false; sent_A := false; m_A := M; CNOT;
      k_A := k_A + 1. **)
  Definition psiR_AB : formula :=
    fconj [ isint kA; isint kB; isbit mB; isbit rA; isbit rB; fsucc kA kB;
            nbv sentA; nbv recvA; nbv doneA; bv sentB; nbv recvB; nbv doneB; fne rB mB ].
  Definition PostR_AB : assertion d := mk_assertion (f_and psiR_AB (fe mA y1)) Cq.
  Definition R_recv_AB : assertion d := assertion_subst PostR_AB recvA e_false.
  Definition R_sent_AB : assertion d := assertion_subst R_recv_AB sentA e_false.
  Definition GR_AB : assertion d :=
    mk_assertion (formula_subst (formula_subst psiR_AB recvA e_false) sentA e_false) Cq.
  Lemma R_sent_AB_post : R_sent_AB = post_meas GR_AB mA y1.
  Proof. reflexivity. Qed.
  Definition R_meas_AB : assertion d := pre_meas GR_AB mA y1 Mz [aT.[e_var kA]].
  Definition R_cnot_AB : assertion d := pre_unitary R_meas_AB CNOT [] [aC.[e_var kA]; aT.[e_var kA]].
  Definition R_k_AB : assertion d := assertion_subst R_cnot_AB kA (incr kA).

  (** The Aux-Subst instance y1 := u and the Branch-Accum family of the
      two outcomes. **)
  Definition at_u (Q : assertion d) (u : Z) : assertion d := assertion_subst Q y1 (e_int u).
  Definition brR_AB (u : Z) : qpred d * formula := (quantum_part (at_u R_k_AB u), classical_part (at_u PostR_AB u)).
  Definition twoR_AB : list (qpred d * formula) := [brR_AB 0; brR_AB 1].
  Definition phiR_AB : formula := classical_part R_k_AB.
  Definition PostR_AB_acc : assertion d := mk_assertion (fdisj (map snd twoR_AB)) Cq.
  (** Assert-Eq restricts the result to k_A < n: at k_A = n the predicate
      C is 0. **)
  Definition PostR_AB_lt : assertion d := mk_assertion (f_and (fdisj (map snd twoR_AB)) (ltn kA)) Cq.

  (** Bob's retry (in either rendezvous), for the symbolic outcome y2: all
      flags are clear afterwards and both parties test attempt k_A < n. **)
  Definition psiRB : formula :=
    fconj [ isint kA; isint kB; isbit mA; isbit rA; isbit rB; fe kA kB; ltn kA;
            nbv sentA; nbv recvA; nbv doneA; nbv sentB; nbv recvB; nbv doneB ].
  Definition PostRB : assertion d := mk_assertion (f_and psiRB (fe mB y2)) Cq.
  Definition RB_recv : assertion d := assertion_subst PostRB recvB e_false.
  Definition RB_sent : assertion d := assertion_subst RB_recv sentB e_false.
  Definition GRB : assertion d :=
    mk_assertion (formula_subst (formula_subst psiRB recvB e_false) sentB e_false) Cq.
  Lemma RB_sent_post : RB_sent = post_meas GRB mB y2.
  Proof. reflexivity. Qed.
  Definition RB_meas : assertion d := pre_meas GRB mB y2 Mz [bT.[e_var kB]].
  Definition RB_cnot : assertion d := pre_unitary RB_meas CNOT [] [bC.[e_var kB]; bT.[e_var kB]].
  Definition RB_k : assertion d := assertion_subst RB_cnot kB (incr kB).
  Definition at_w (Q : assertion d) (w : Z) : assertion d := assertion_subst Q y2 (e_int w).
  Definition brRB (w : Z) : qpred d * formula := (quantum_part (at_w RB_k w), classical_part (at_w PostRB w)).
  Definition twoRB : list (qpred d * formula) := [brRB 0; brRB 1].
  Definition phiRB : formula := classical_part RB_k.
  Definition PostRB_acc : assertion d := mk_assertion (fdisj (map snd twoRB)) Cq.

  (** ** Side conditions of Meas, Aux-Subst and Branch-Accum in the retries **)

  Lemma y1_freshR_AB : ~ In y1 (assertion_vars GR_AB).
  Proof. vm_compute. intuition congruence. Qed.
  Lemma y1_auxR : ~ In y1 (lblock_read retryA ++ lblock_change retryA).
  Proof. vm_compute. intuition congruence. Qed.
  Lemma y2_freshRB : ~ In y2 (assertion_vars GRB).
  Proof. vm_compute. intuition congruence. Qed.
  Lemma y2_auxRB : ~ In y2 (lblock_read retryB ++ lblock_change retryB).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma twoR_AB_exclusive : forall k l Ak ψk Al ψl, k <> l ->
      nth_error twoR_AB k = Some (Ak, ψk) -> nth_error twoR_AB l = Some (Al, ψl) -> exclusive Sig ψk ψl.
  Proof.
    intros k l Ak ψk Al ψl Hkl Hk Hl.
    assert (Hk2 : k < length twoR_AB) by (apply nth_error_Some; rewrite Hk; discriminate).
    assert (Hl2 : l < length twoR_AB) by (apply nth_error_Some; rewrite Hl; discriminate).
    cbn in Hk2, Hl2.
    destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
      cbn [twoR_AB nth_error] in Hk, Hl; unfold brR_AB in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
      intros s [H1 H2]; decode s.
  Qed.

  Lemma twoRB_exclusive : forall k l Ak ψk Al ψl, k <> l ->
      nth_error twoRB k = Some (Ak, ψk) -> nth_error twoRB l = Some (Al, ψl) -> exclusive Sig ψk ψl.
  Proof.
    intros k l Ak ψk Al ψl Hkl Hk Hl.
    assert (Hk2 : k < length twoRB) by (apply nth_error_Some; rewrite Hk; discriminate).
    assert (Hl2 : l < length twoRB) by (apply nth_error_Some; rewrite Hl; discriminate).
    cbn in Hk2, Hl2.
    destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
      cbn [twoRB nth_error] in Hk, Hl; unfold brRB in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
      intros s [H1 H2]; decode s.
  Qed.

  (** ** The classical entailments of the Conseq steps of Step II (c_AB)
      The quantum part is C on both sides. **)

  Ltac same_C :=
    let s := fresh "s" in let X := fresh "X" in let Y := fresh "Y" in
    let HX := fresh "HX" in let HY := fresh "HY" in
    intros s X Y _ HX HY; cbn in HX, HY; rewrite HX in HY; injection HY as <-; apply lowner_refl.
  Ltac classical_only :=
    split; [| split];
    [ let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; decode s
    | let s := fresh "s" in intros s _; split; intro; assumption
    | same_C ].

  Lemma guard_to_A0_AB : mk_assertion (pair_guard theta sendAB recvAB) Cq ⊨[Sig] A0_AB.
  Proof. classical_only. Qed.

  Lemma skipA_AB : assertion_restrict A2_AB (b_not bA) ⊨[Sig] A3_AB.
  Proof. classical_only. Qed.

  Lemma doneA_AB : assertion_restrict (assertion_restrict A2_AB bA) eqA ⊨[Sig] assertion_subst A3_AB doneA e_true.
  Proof. classical_only. Qed.

  Lemma retryA_AB_post : PostR_AB_lt ⊨[Sig] A3_AB.
  Proof. classical_only. Qed.

  Lemma skipB_AB : assertion_restrict A4_AB (b_not bB) ⊨[Sig] Inv.
  Proof. classical_only. Qed.

  Lemma doneB_AB : assertion_restrict (assertion_restrict A4_AB bB) eqB ⊨[Sig] assertion_subst Inv doneB e_true.
  Proof. classical_only. Qed.

  Lemma retryB_post : PostRB_acc ⊨[Sig] Inv.
  Proof. classical_only. Qed.

  (** ** The retries, in matrix form **)

  (** Both outcomes of a one-qubit measurement after a gate, accumulated:
      the Kraus operators M_u U satisfy ∑_u (M_u U)†(M_u U) = I, so the
      sum is a quantum predicate. **)
  Lemma two_meas_effect : forall U qs q (A0 A1 : qpred d),
      is_qpred Sig A0 -> is_qpred Sig A1 ->
      is_qpred Sig (q_add (q_gate U [] qs (q_meas Mz (e_int 0) [q] A0))
                          (q_add (q_gate U [] qs (q_meas Mz (e_int 1) [q] A1)) q_zero)).
  Proof.
    intros U qs q A0 A1 H0 H1 s X HX. cbn [qpred_denote] in HX.
    destruct (qpred_denote Sig s A0) as [X0 |] eqn:E0; [| discriminate].
    destruct (qpred_denote Sig s A1) as [X1 |] eqn:E1; [| discriminate].
    specialize (H0 s X0 E0). specialize (H1 s X1 E1).
    cbn in HX. zlits. cbn in HX. injection HX as <-.
    rewrite Mplus_0_r, !dual_dual.
    set (p := pos (resolve_reg Sig s q)). set (G := gate_op Sig s U [] qs).
    assert (HG : WF_Unitary G) by apply (wf_interp_unitary Sig dist_wf_interp).
    destruct HG as [WG HG].
    apply binary_effect; [auto with wf_db | auto with wf_db | | exact H0 | exact H1].
    rewrite !Mmult_adjoint, !pad_u_adjoint, braket0_herm, braket1_herm.
    rewrite !Mmult_assoc, <- !(Mmult_assoc (pad_u d p _)), <- !pad_u_mmult by auto with wf_db.
    rewrite braket0_idem, braket1_idem, <- Mmult_plus_distr_l, <- Mmult_plus_distr_r, <- pad_u_plus, braket_sum.
    unfold pad_u. rewrite pad_id by (subst p; apply pos_lt). rewrite Mmult_1_l by auto with wf_db. exact HG.
  Qed.

  Lemma sumR_AB_effect : is_qpred Sig (qsum (map fst twoR_AB)).
  Proof. apply two_meas_effect; apply Cop_effect. Qed.

  Lemma sumRB_effect : is_qpred Sig (qsum (map fst twoRB)).
  Proof. apply two_meas_effect; apply Cop_effect. Qed.

  (** What the precondition of Alice's retry says of the store. **)
  Lemma retryA_AB_facts : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A2_AB bA) (b_not eqA))) ->
      exists zk u0 w0, s kA = v_int zk /\ s kB = v_int zk /\ (0 <= zk)%Z /\ (zk < Z.of_nat n)%Z /\
        s mA = v_int u0 /\ s mB = v_int w0 /\ (u0 = 0 \/ u0 = 1)%Z /\ (w0 = 0 \/ w0 = 1)%Z /\ u0 <> w0.
  Proof.
    intros s Hs. decode_pre s.
    match goal with
    | EA : s kA = v_int ?a, EM : s mA = v_int ?b, EW : s mB = v_int ?c |- _ => exists a, b, c
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  Lemma PostR_AB_out : forall s,
      formula_holds Sig s (fdisj (map snd twoR_AB)) = true -> formula_holds Sig s (ltn kA) = false ->
      exists zk zk' u v, s kA = v_int zk /\ s kB = v_int zk' /\ zk = (zk' + 1)%Z /\ (Z.of_nat n <= zk)%Z /\
        s mA = v_int u /\ s mB = v_int v.
  Proof.
    intros s H1 H2. decode_pre s.
    match goal with
    | EA : s kA = v_int ?a, EB : s kB = v_int ?b, EM : s mA = v_int ?c, EW : s mB = v_int ?e |- _ => exists a, b, c, e
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  Lemma retryB_AB_facts : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A4_AB bB) (b_not eqB))) ->
      exists zk u0 w0, s kA = v_int (zk + 1)%Z /\ s kB = v_int zk /\ (0 <= zk)%Z /\ (zk + 1 < Z.of_nat n)%Z /\
        s mA = v_int u0 /\ s mB = v_int w0 /\ (u0 = 0 \/ u0 = 1)%Z /\ (w0 = 0 \/ w0 = 1)%Z.
  Proof.
    intros s Hs. decode_pre s.
    match goal with
    | EB : s kB = v_int ?b, EM : s mA = v_int ?c, EW : s mB = v_int ?e |- _ => exists b, c, e
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  (** *** The c_BA rendezvous:  r_A := m_B; (recv_A := true; Body_A); (sent_B := true; Body_B) **)

  (** After r_A := m_B; recv_A := true. **)
  Definition phiA_BA : formula :=
    fconj [ Typed; fe kA kB; ltn kA; bv recvA; nbv sentB; nbv doneA; nbv doneB;
            f_iff (bv sentA) (bv recvB); fe rA mB; f_imp (bv sentA) (fe rB mA) ].
  Definition A2_BA : assertion d := mk_assertion phiA_BA Cq.
  Definition A1_BA : assertion d := assertion_subst A2_BA recvA e_true.
  Definition A0_BA : assertion d := assertion_subst A1_BA rA (e_var mB).

  (** Before Body_B, after sent_B := true: Alice skipped her body (her send
      is still pending), accepted, or retried. **)
  Definition caseA_BA : formula := fconj [fe kA kB; nbv sentA; bv recvA; nbv doneA; nbv recvB; fe rA mB].
  Definition caseB_BA : formula := fconj [fe kA kB; bv sentA; bv recvA; bv doneA; bv recvB; fe rA mB; fe rB mA; fe mA mB].
  Definition caseC_BA : formula := fconj [fsucc kA kB; nbv sentA; nbv recvA; nbv doneA; bv recvB; fne rB mB].
  Definition phiB_BA : formula := fconj [Typed; ltn kA; bv sentB; nbv doneB; f_or caseA_BA (f_or caseB_BA caseC_BA)].
  Definition A4_BA : assertion d := mk_assertion phiB_BA Cq.
  Definition A3_BA : assertion d := assertion_subst A4_BA sentB e_true.

  (** Alice's retry in the c_BA rendezvous, for the symbolic outcome y1:
      afterwards Bob has received but not sent. **)
  Definition psiR_BA : formula :=
    fconj [ isint kA; isint kB; isbit mB; isbit rA; isbit rB; fsucc kA kB;
            nbv sentA; nbv recvA; nbv doneA; nbv sentB; bv recvB; nbv doneB; fne rB mB ].
  Definition PostR_BA : assertion d := mk_assertion (f_and psiR_BA (fe mA y1)) Cq.
  Definition R_recv_BA : assertion d := assertion_subst PostR_BA recvA e_false.
  Definition R_sent_BA : assertion d := assertion_subst R_recv_BA sentA e_false.
  Definition GR_BA : assertion d :=
    mk_assertion (formula_subst (formula_subst psiR_BA recvA e_false) sentA e_false) Cq.
  Lemma R_sent_BA_post : R_sent_BA = post_meas GR_BA mA y1.
  Proof. reflexivity. Qed.
  Definition R_meas_BA : assertion d := pre_meas GR_BA mA y1 Mz [aT.[e_var kA]].
  Definition R_cnot_BA : assertion d := pre_unitary R_meas_BA CNOT [] [aC.[e_var kA]; aT.[e_var kA]].
  Definition R_k_BA : assertion d := assertion_subst R_cnot_BA kA (incr kA).
  Definition brR_BA (u : Z) : qpred d * formula := (quantum_part (at_u R_k_BA u), classical_part (at_u PostR_BA u)).
  Definition twoR_BA : list (qpred d * formula) := [brR_BA 0; brR_BA 1].
  Definition phiR_BA : formula := classical_part R_k_BA.
  Definition PostR_BA_acc : assertion d := mk_assertion (fdisj (map snd twoR_BA)) Cq.
  Definition PostR_BA_lt : assertion d := mk_assertion (f_and (fdisj (map snd twoR_BA)) (ltn kA)) Cq.

  (** ** Side conditions of the c_BA rendezvous **)

  Lemma y1_freshR_BA : ~ In y1 (assertion_vars GR_BA).
  Proof. vm_compute. intuition congruence. Qed.
  Lemma twoR_BA_exclusive : forall k l Ak ψk Al ψl, k <> l ->
      nth_error twoR_BA k = Some (Ak, ψk) -> nth_error twoR_BA l = Some (Al, ψl) -> exclusive Sig ψk ψl.
  Proof.
    intros k l Ak ψk Al ψl Hkl Hk Hl.
    assert (Hk2 : k < length twoR_BA) by (apply nth_error_Some; rewrite Hk; discriminate).
    assert (Hl2 : l < length twoR_BA) by (apply nth_error_Some; rewrite Hl; discriminate).
    cbn in Hk2, Hl2.
    destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
      cbn [twoR_BA nth_error] in Hk, Hl; unfold brR_BA in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
      intros s [H1 H2]; decode s.
  Qed.

  (** The classical entailments of the Conseq steps of Step II (c_BA). **)
  Lemma guard_to_A0_BA : mk_assertion (pair_guard theta recvBA sendBA) Cq ⊨[Sig] A0_BA.
  Proof. classical_only. Qed.

  Lemma skipA_BA : assertion_restrict A2_BA (b_not bA) ⊨[Sig] A3_BA.
  Proof. classical_only. Qed.

  Lemma doneA_BA : assertion_restrict (assertion_restrict A2_BA bA) eqA ⊨[Sig] assertion_subst A3_BA doneA e_true.
  Proof. classical_only. Qed.

  Lemma retryA_BA_post : PostR_BA_lt ⊨[Sig] A3_BA.
  Proof. classical_only. Qed.

  Lemma skipB_BA : assertion_restrict A4_BA (b_not bB) ⊨[Sig] Inv.
  Proof. classical_only. Qed.

  Lemma doneB_BA : assertion_restrict (assertion_restrict A4_BA bB) eqB ⊨[Sig] assertion_subst Inv doneB e_true.
  Proof. classical_only. Qed.

  (** The retries of the c_BA rendezvous, in matrix form. **)
  Lemma sumR_BA_effect : is_qpred Sig (qsum (map fst twoR_BA)).
  Proof. apply two_meas_effect; apply Cop_effect. Qed.

  Lemma retryA_BA_facts : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A2_BA bA) (b_not eqA))) ->
      exists zk u0 w0, s kA = v_int zk /\ s kB = v_int zk /\ (0 <= zk)%Z /\ (zk < Z.of_nat n)%Z /\
        s mA = v_int u0 /\ s mB = v_int w0 /\ (u0 = 0 \/ u0 = 1)%Z /\ (w0 = 0 \/ w0 = 1)%Z /\ u0 <> w0.
  Proof.
    intros s Hs. decode_pre s.
    match goal with
    | EA : s kA = v_int ?a, EM : s mA = v_int ?b, EW : s mB = v_int ?c |- _ => exists a, b, c
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  Lemma PostR_BA_out : forall s,
      formula_holds Sig s (fdisj (map snd twoR_BA)) = true -> formula_holds Sig s (ltn kA) = false ->
      exists zk zk' u v, s kA = v_int zk /\ s kB = v_int zk' /\ zk = (zk' + 1)%Z /\ (Z.of_nat n <= zk)%Z /\
        s mA = v_int u /\ s mB = v_int v.
  Proof.
    intros s H1 H2. decode_pre s.
    match goal with
    | EA : s kA = v_int ?a, EB : s kB = v_int ?b, EM : s mA = v_int ?c, EW : s mB = v_int ?e |- _ => exists a, b, c, e
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  Lemma retryB_BA_facts : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A4_BA bB) (b_not eqB))) ->
      exists zk u0 w0, s kA = v_int (zk + 1)%Z /\ s kB = v_int zk /\ (0 <= zk)%Z /\ (zk + 1 < Z.of_nat n)%Z /\
        s mA = v_int u0 /\ s mB = v_int w0 /\ (u0 = 0 \/ u0 = 1)%Z /\ (w0 = 0 \/ w0 = 1)%Z.
  Proof.
    intros s Hs. decode_pre s.
    match goal with
    | EB : s kB = v_int ?b, EM : s mA = v_int ?c, EW : s mB = v_int ?e |- _ => exists b, c, e
    end.
    intuition (first [lia | congruence | auto]).
  Qed.

  (** ** The matching pairs, and the remaining side conditions of
      Distributed-tot **)

  Lemma dist_pairs : forall k l bra brb x e,
      matching_pair distill k l bra brb x e ->
      (bra = sendAB /\ brb = recvAB /\ x = rB /\ e = e_var mA)
      \/ (bra = recvBA /\ brb = sendBA /\ x = rA /\ e = e_var mB).
  Proof. enum_pairs distill. Qed.

  Lemma mp_AB : matching_pair distill 0 1 sendAB recvAB rB (e_var mA).
  Proof. apply (mk_matching_pair distill 0 1 alice bob 0 1); reflexivity || lia. Qed.

  Lemma mp_BA : matching_pair distill 0 1 recvBA sendBA rA (e_var mB).
  Proof. apply (mk_matching_pair distill 0 1 alice bob 1 0); reflexivity || lia. Qed.

  Lemma not_both : forall b1 b2 : bool, ~ (b1 = true /\ b2 = true) -> b1 && b2 = false.
  Proof. intros b1 b2 H. apply not_true_is_false. intro E. apply H. apply andb_true_iff. exact E. Qed.

  (** θ ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM: if Alice has not accepted, one of her
      flags is unset and θ makes the matching rendezvous enabled. **)
  Lemma term_when_blocked : forall s,
      holds Sig s theta -> no_pair_enabled Sig distill s -> holds Sig s (term_formula distill).
  Proof.
    intros s Hθ Hnp.
    pose proof (Hnp 0 1 sendAB recvAB rB (e_var mA) mp_AB) as H1.
    pose proof (Hnp 0 1 recvBA sendBA rA (e_var mB) mp_BA) as H2.
    unfold holds in H1, H2. apply not_both in H1. apply not_both in H2. decode s.
  Qed.

  (** Step III, Conseq: (θ ∧ TERM, C) ⊨ (Acc_n, I): both parties have accepted, so
      the outcomes agree and C is I. **)
  Lemma exit_facts : forall s, holds Sig s (f_and theta (term_formula distill)) ->
      exists zk u0, s kA = v_int zk /\ s kB = v_int zk /\ (0 <= zk)%Z /\ (zk < Z.of_nat n)%Z /\
        s mA = v_int u0 /\ s mB = v_int u0.
  Proof.
    intros s Hs. decode_pre s.
    match goal with EA : s kA = v_int ?a, EM : s mA = v_int ?b |- _ => exists a, b end.
    intuition (first [lia | congruence | auto]).
  Qed.

  (** ** The bound function and the assertions of its premises (Step II′)
      t = 2(n − k_A) − sent_A − recv_A (Appendix B.3), the fresh variable ξ,
      and the postcondition (t < ξ, I). **)
  Definition t_rank : expr := e_app frank [e_var kA; e_var sentA; e_var recvA].
  Definition xi : var := 14.
  Definition Bpost : assertion d := mk_assertion (f_bexp (b_lt t_rank (e_var xi))) q_id.

  Lemma xi_fresh : ~ In xi (formula_vars theta ++ expr_vars t_rank ++ program_cv distill).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma theta_facts : forall s, holds Sig s theta ->
      exists zk, s kA = v_int zk /\ (0 <= zk)%Z /\ (zk < Z.of_nat n)%Z.
  Proof.
    intros s Hs. decode_pre s.
    match goal with EA : s kA = v_int ?a |- _ => exists a end.
    intuition (first [lia | congruence | auto]).
  Qed.

  (** θ → t ≥ 0. **)
  Lemma t_nonneg : forall s, holds Sig s theta -> exists z, eval Sig s t_rank = v_int z /\ (0 <= z)%Z.
  Proof.
    intros s Hθ. destruct (theta_facts s Hθ) as (zk & EkA & Hz0 & Hzn).
    exists (rankZ zk (s sentA) (s recvA)). split.
    - unfold eval, t_rank. cbn [eval_expr]. rewrite EkA. reflexivity.
    - unfold rankZ, flagZ, flag. destruct (val_eqb (s sentA) (v_bool true)), (val_eqb (s recvA) (v_bool true)); lia.
  Qed.

  (** In the c_AB rendezvous, after sent_A := true, ξ = 2(n − k_A) − recv_A;
      in the c_BA one, after recv_A := true, ξ = 2(n − k_A) − sent_A.  Every
      branch of Alice's body then ends with t < ξ. **)
  Definition rankS : expr := e_app frank [e_var kA; e_false; e_var recvA].
  Definition rankR : expr := e_app frank [e_var kA; e_var sentA; e_false].
  Definition phiBnd_AB : formula := fconj [isint kA; bv sentA; f_eq (e_var xi) rankS].
  Definition B2_AB : assertion d := mk_assertion phiBnd_AB q_id.
  Definition B1_AB : assertion d := assertion_subst B2_AB sentA e_true.
  Definition B0_AB : assertion d := assertion_subst B1_AB rB (e_var mA).
  Definition phiBnd_BA : formula := fconj [isint kA; bv recvA; f_eq (e_var xi) rankR].
  Definition B2_BA : assertion d := mk_assertion phiBnd_BA q_id.
  Definition B1_BA : assertion d := assertion_subst B2_BA recvA e_true.
  Definition B0_BA : assertion d := assertion_subst B1_BA rA (e_var mB).
  (** Inside Alice's retry: after the flags are cleared the bound is
      2(n − k_A) < ξ, and before k_A := k_A + 1 the same at k_A + 1. **)
  Definition Br2 : assertion d := assertion_subst (assertion_subst Bpost recvA e_false) sentA e_false.
  Definition Br_k : assertion d := assertion_subst Br2 kA (incr kA).

  Ltac wf_id := unfold wf_assertion; cbn [quantum_part assertion_subst assertion_restrict qpred_subst]; exact (id_effect d Sig).

  (** Reading the bound: its value, and the two flags it counts. **)
  Ltac decode_bnd s :=
    unfold holds in *; cbn in *; rewrite ?n_pos in *;
    int_var s kA; int_var s xi;
    unfold rankZ, flagZ, flag in *; cbn [val_eqb Bool.eqb] in *;
    repeat match goal with
      | H : context [if val_eqb (s ?x) (v_bool true) then _ else _] |- _ =>
          let F := fresh "F" in destruct (val_eqb (s x) (v_bool true)) eqn:F; rewrite ?F in *; cbn [val_eqb] in *
      | |- context [if val_eqb (s ?x) (v_bool true) then _ else _] =>
          let F := fresh "F" in destruct (val_eqb (s x) (v_bool true)) eqn:F; rewrite ?F in *; cbn [val_eqb] in *
      end;
    bool_rw; intuition (first [lia | congruence | auto]).

  Ltac classical_id :=
    split; [| split];
    [ let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; decode_bnd s
    | let s := fresh "s" in intros s _; split; intro; assumption
    | same_C ].

  Lemma bnd_guard_AB :
      mk_assertion (f_and (pair_guard theta sendAB recvAB) (f_eq t_rank (e_var xi))) q_id ⊨[Sig] B0_AB.
  Proof. classical_id. Qed.
  Lemma bnd_skipA_AB : assertion_restrict B2_AB (b_not bA) ⊨[Sig] Bpost.
  Proof. classical_id. Qed.
  Lemma bnd_doneA_AB : assertion_restrict (assertion_restrict B2_AB bA) eqA ⊨[Sig] assertion_subst Bpost doneA e_true.
  Proof. classical_id. Qed.
  Lemma bnd_retryA_AB : assertion_restrict (assertion_restrict B2_AB bA) (b_not eqA) ⊨[Sig] Br_k.
  Proof. classical_id. Qed.
  Lemma bnd_guard_BA :
      mk_assertion (f_and (pair_guard theta recvBA sendBA) (f_eq t_rank (e_var xi))) q_id ⊨[Sig] B0_BA.
  Proof. classical_id. Qed.
  Lemma bnd_skipA_BA : assertion_restrict B2_BA (b_not bA) ⊨[Sig] Bpost.
  Proof. classical_id. Qed.
  Lemma bnd_doneA_BA : assertion_restrict (assertion_restrict B2_BA bA) eqA ⊨[Sig] assertion_subst Bpost doneA e_true.
  Proof. classical_id. Qed.
  Lemma bnd_retryA_BA : assertion_restrict (assertion_restrict B2_BA bA) (b_not eqA) ⊨[Sig] Br_k.
  Proof. classical_id. Qed.

  (** Restricting an assertion by a test weakens it; a gate preserves
      (φ, I). **)
  Lemma restrict_entails' : forall (Γ : assertion d) b, assertion_restrict Γ b ⊨[Sig] Γ.
  Proof.
    intros Γ b. split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs. apply andb_true_iff in Hs. tauto.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn in HX. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  Lemma restrict2_entails : forall (Γ : assertion d) b b', assertion_restrict (assertion_restrict Γ b) b' ⊨[Sig] Γ.
  Proof.
    intros Γ b b'. split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs. apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs. tauto.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn in HX. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  Lemma gate_id_entails : forall (φ : formula) U qs,
      mk_assertion φ q_id ⊨[Sig] pre_unitary (mk_assertion φ q_id) U [] qs.
  Proof.
    intros φ U qs. split; [| split].
    - intros s Hs. exact Hs.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s X Y _ HX HY. cbn [qpred_denote quantum_part pre_unitary] in HX, HY. injection HX as <-. injection HY as <-.
      apply lowner_padI. exact (wf_interp_unitary Sig dist_wf_interp U [] (resolve_regs Sig s qs)).
  Qed.

  Lemma entails_cl : forall (φ ψ : formula) (A : qpred d),
      (forall s, holds Sig s φ -> holds Sig s ψ) -> mk_assertion φ A ⊨[Sig] mk_assertion ψ A.
  Proof.
    intros φ ψ A H. split; [| split].
    - exact H.
    - intros s _. split; intro Hd; exact Hd.
    - intros s X Y _ HX HY. cbn in HX, HY. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  (** A one-qubit measurement preserves (φ, I) when φ does not mention the
      outcome variable: Meas with the fresh y, Aux-Subst y := u, Branch-Accum
      over u ∈ {0, 1} (∑_u M_u†M_u = I), and Conseq.  Once for each party. **)
  Lemma meas_id_sum : forall s q,
      qpred_denote Sig s (qsum [q_meas Mz (e_int 0) [q] q_id; q_meas Mz (e_int 1) [q] q_id]) = Some (I (2 ^ d)).
  Proof.
    intros s q. cbn. zlits. cbn. change (PosDef.Pos.to_nat 1) with 1. cbn. f_equal. rewrite Mplus_0_r. unfold dual.
    rewrite !Mmult_1_r by (apply WF_adjoint; apply WF_pad_u; auto with wf_db).
    rewrite !pad_u_adjoint, braket0_herm, braket1_herm, <- !pad_u_mmult by auto with wf_db.
    rewrite braket0_idem, braket1_idem, <- pad_u_plus, braket_sum. unfold pad_u. apply pad_id. apply pos_lt.
  Qed.

  Definition famA (φ : formula) : list (qpred d * formula) :=
    [(q_meas Mz (e_int 0) [aT.[e_var kA]] q_id, f_and φ (f_eq (e_var mA) (e_int 0)));
     (q_meas Mz (e_int 1) [aT.[e_var kA]] q_id, f_and φ (f_eq (e_var mA) (e_int 1)))].

  Lemma meas_id_A : forall (φ : formula), ~ In mA (formula_vars φ) -> ~ In y1 (formula_vars φ) ->
      Sig ⊢ {{ mk_assertion φ q_id }} <{ mA <- Mz @ [aT.[e_var kA]] }> {{ mk_assertion φ q_id }}.
  Proof.
    intros φ Hm Hy.
    assert (Hag_y : forall s v, formula_holds Sig (s ⟪ y1 ↦ v ⟫) φ = formula_holds Sig s φ).
    { intros s v. apply formula_holds_agree. intros z Hz. apply store_update_neq. intro E. subst z. exact (Hy Hz). }
    assert (Hag_m : forall s v, formula_holds Sig (s ⟪ mA ↦ v ⟫) φ = formula_holds Sig s φ).
    { intros s v. apply formula_holds_agree. intros z Hz. apply store_update_neq. intro E. subst z. exact (Hm Hz). }
    assert (Hout : forall u,
        Sig ⊢ {{ mk_assertion φ (q_meas Mz (e_int u) [aT.[e_var kA]] q_id) }} <{ mA <- Mz @ [aT.[e_var kA]] }>
            {{ mk_assertion (f_and φ (f_eq (e_var mA) (e_int u))) q_id }}).
    { intro u.
      pose proof (Aux_Subst Sig _ _ <{ mA <- Mz @ [aT.[e_var kA]] }> y1 (v_int u) ltac:(vm_compute; intuition congruence)
                    (Meas Sig (mk_assertion φ q_id) mA Mz [aT.[e_var kA]] y1 (id_effect d Sig)
                          ltac:(unfold assertion_vars; cbn [qpred_vars classical_part quantum_part]; rewrite app_nil_r; exact Hy)
                          ltac:(discriminate))) as H.
      refine (Conseq Sig _ _ _ _ _ _ _ H _); [exact (id_effect d Sig) | |]; apply entails_cl; intro s; unfold holds.
      - cbn [assertion_subst pre_meas classical_part]. rewrite !formula_holds_subst, Hag_m, Hag_y. intro Hs. exact Hs.
      - cbn [assertion_subst post_meas classical_part]. intro Hs. rewrite formula_holds_subst in Hs.
        cbn [formula_holds evalb eval_bool eval eval_expr] in Hs |- *. rewrite Hag_y in Hs. cbn in Hs. exact Hs. }
    apply (Conseq Sig _ (mk_assertion φ (qsum (map fst (famA φ)))) (mk_assertion (fdisj (map snd (famA φ))) q_id) (mk_assertion φ q_id) _ (id_effect d Sig)).
    - split; [| split].
      + intros s Hs. exact Hs.
      + intros s _. split; intros _; eexists; cbn; reflexivity.
      + intros s X Y _ HX HY. cbn in HX. injection HX as <-. cbn [famA map fst quantum_part] in HY.
        rewrite meas_id_sum in HY. injection HY as <-. apply lowner_refl.
    - apply (Branch_Accum Sig φ q_id _ (famA φ)).
      + intros Ai ψi Hin. cbn [famA In] in Hin.
        destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-; [exact (Hout 0) | exact (Hout 1)].
      + intros k l Ak ψk Al ψl Hkl Hk Hl.
        assert (Hk2 : k < length (famA φ)) by (apply nth_error_Some; rewrite Hk; discriminate).
        assert (Hl2 : l < length (famA φ)) by (apply nth_error_Some; rewrite Hl; discriminate).
        cbn in Hk2, Hl2.
        destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
          cbn [famA nth_error] in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
          intros s [H1 H2]; unfold holds in H1, H2; cbn in H1, H2;
          apply andb_true_iff in H1 as [_ H1]; apply andb_true_iff in H2 as [_ H2];
          pose proof (val_eqb_int_inj _ _ _ H1 H2); lia.
      + intros s X HX. cbn [famA map fst] in HX. rewrite meas_id_sum in HX. injection HX as <-.
        split; [apply psd_I | apply lowner_refl].
    - apply entails_cl. intros s Hs. unfold holds in *. cbn in Hs |- *.
      rewrite !orb_true_iff, !andb_true_iff in Hs. destruct Hs as [[H _] | [[H _] | H]]; [exact H | exact H | discriminate].
  Qed.

  Definition famB (φ : formula) : list (qpred d * formula) :=
    [(q_meas Mz (e_int 0) [bT.[e_var kB]] q_id, f_and φ (f_eq (e_var mB) (e_int 0)));
     (q_meas Mz (e_int 1) [bT.[e_var kB]] q_id, f_and φ (f_eq (e_var mB) (e_int 1)))].

  Lemma meas_id_B : forall (φ : formula), ~ In mB (formula_vars φ) -> ~ In y2 (formula_vars φ) ->
      Sig ⊢ {{ mk_assertion φ q_id }} <{ mB <- Mz @ [bT.[e_var kB]] }> {{ mk_assertion φ q_id }}.
  Proof.
    intros φ Hm Hy.
    assert (Hag_y : forall s v, formula_holds Sig (s ⟪ y2 ↦ v ⟫) φ = formula_holds Sig s φ).
    { intros s v. apply formula_holds_agree. intros z Hz. apply store_update_neq. intro E. subst z. exact (Hy Hz). }
    assert (Hag_m : forall s v, formula_holds Sig (s ⟪ mB ↦ v ⟫) φ = formula_holds Sig s φ).
    { intros s v. apply formula_holds_agree. intros z Hz. apply store_update_neq. intro E. subst z. exact (Hm Hz). }
    assert (Hout : forall u,
        Sig ⊢ {{ mk_assertion φ (q_meas Mz (e_int u) [bT.[e_var kB]] q_id) }} <{ mB <- Mz @ [bT.[e_var kB]] }>
            {{ mk_assertion (f_and φ (f_eq (e_var mB) (e_int u))) q_id }}).
    { intro u.
      pose proof (Aux_Subst Sig _ _ <{ mB <- Mz @ [bT.[e_var kB]] }> y2 (v_int u) ltac:(vm_compute; intuition congruence)
                    (Meas Sig (mk_assertion φ q_id) mB Mz [bT.[e_var kB]] y2 (id_effect d Sig)
                          ltac:(unfold assertion_vars; cbn [qpred_vars classical_part quantum_part]; rewrite app_nil_r; exact Hy)
                          ltac:(discriminate))) as H.
      refine (Conseq Sig _ _ _ _ _ _ _ H _); [exact (id_effect d Sig) | |]; apply entails_cl; intro s; unfold holds.
      - cbn [assertion_subst pre_meas classical_part]. rewrite !formula_holds_subst, Hag_m, Hag_y. intro Hs. exact Hs.
      - cbn [assertion_subst post_meas classical_part]. intro Hs. rewrite formula_holds_subst in Hs.
        cbn [formula_holds evalb eval_bool eval eval_expr] in Hs |- *. rewrite Hag_y in Hs. cbn in Hs. exact Hs. }
    apply (Conseq Sig _ (mk_assertion φ (qsum (map fst (famB φ)))) (mk_assertion (fdisj (map snd (famB φ))) q_id) (mk_assertion φ q_id) _ (id_effect d Sig)).
    - split; [| split].
      + intros s Hs. exact Hs.
      + intros s _. split; intros _; eexists; cbn; reflexivity.
      + intros s X Y _ HX HY. cbn in HX. injection HX as <-. cbn [famB map fst quantum_part] in HY.
        rewrite meas_id_sum in HY. injection HY as <-. apply lowner_refl.
    - apply (Branch_Accum Sig φ q_id _ (famB φ)).
      + intros Ai ψi Hin. cbn [famB In] in Hin.
        destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-; [exact (Hout 0) | exact (Hout 1)].
      + intros k l Ak ψk Al ψl Hkl Hk Hl.
        assert (Hk2 : k < length (famB φ)) by (apply nth_error_Some; rewrite Hk; discriminate).
        assert (Hl2 : l < length (famB φ)) by (apply nth_error_Some; rewrite Hl; discriminate).
        cbn in Hk2, Hl2.
        destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
          cbn [famB nth_error] in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
          intros s [H1 H2]; unfold holds in H1, H2; cbn in H1, H2;
          apply andb_true_iff in H1 as [_ H1]; apply andb_true_iff in H2 as [_ H2];
          pose proof (val_eqb_int_inj _ _ _ H1 H2); lia.
      + intros s X HX. cbn [famB map fst] in HX. rewrite meas_id_sum in HX. injection HX as <-.
        split; [apply psd_I | apply lowner_refl].
    - apply entails_cl. intros s Hs. unfold holds in *. cbn in Hs |- *.
      rewrite !orb_true_iff, !andb_true_iff in Hs. destruct Hs as [[H _] | [[H _] | H]]; [exact H | exact H | discriminate].
  Qed.

  (** ** The classical halves of the quantum side conditions
      The classical clauses of the entailments the derivation assumes
      below do not depend on C. **)

  Lemma retryA_AB_cl : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A2_AB bA) (b_not eqA))) -> holds Sig s phiR_AB.
  Proof. intros s Hs. decode s. Qed.

  Lemma retryB_AB_cl : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A4_AB bB) (b_not eqB))) -> holds Sig s phiRB.
  Proof. intros s Hs. decode s. Qed.

  Lemma retryA_BA_cl : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A2_BA bA) (b_not eqA))) -> holds Sig s phiR_BA.
  Proof. intros s Hs. decode s. Qed.

  Lemma retryB_BA_cl : forall s,
      holds Sig s (classical_part (assertion_restrict (assertion_restrict A4_BA bB) (b_not eqB))) -> holds Sig s phiRB.
  Proof. intros s Hs. decode s. Qed.

  Lemma exit_cl : forall s, holds Sig s (f_and theta (term_formula distill)) -> holds Sig s Acc.
  Proof. intros s Hs. decode s. Qed.

  (** ** The quantum side conditions
      The derivation needs the following facts about C and the pre- and
      postcondition, proved for Distill in Part 7 and for Distill^good in
      DistillGood.v: the precondition is the sum of the four branch
      preconditions of Step I and that sum is an effect; in each
      rendezvous Alice's retry starts from the sum of its two branch
      preconditions and its result is unchanged by k_A < n, and Bob's retry
      starts from the sum of its two; and the exit condition gives the
      postcondition. **)

  Variable Pre Post : assertion d.
  Hypothesis post_wf : wf_assertion Sig Post.
  Hypothesis pre_to_sum : Pre ⊨[Sig] mk_assertion f_true (qsum (map fst four)).
  Hypothesis sum_effect : is_qpred Sig (qsum (map fst four)).
  Hypothesis retryA_AB_pre :
      assertion_restrict (assertion_restrict A2_AB bA) (b_not eqA) ⊨[Sig] mk_assertion phiR_AB (qsum (map fst twoR_AB)).
  Hypothesis retryA_AB_eq : PostR_AB_acc ≡V[Sig] PostR_AB_lt.
  Hypothesis retryB_AB_pre :
      assertion_restrict (assertion_restrict A4_AB bB) (b_not eqB) ⊨[Sig] mk_assertion phiRB (qsum (map fst twoRB)).
  Hypothesis retryA_BA_pre :
      assertion_restrict (assertion_restrict A2_BA bA) (b_not eqA) ⊨[Sig] mk_assertion phiR_BA (qsum (map fst twoR_BA)).
  Hypothesis retryA_BA_eq : PostR_BA_acc ≡V[Sig] PostR_BA_lt.
  Hypothesis retryB_BA_pre :
      assertion_restrict (assertion_restrict A4_BA bB) (b_not eqB) ⊨[Sig] mk_assertion phiRB (qsum (map fst twoRB)).
  Hypothesis exit_entails : mk_assertion (f_and theta (term_formula distill)) Cq ⊨[Sig] Post.

  (** ****************************************************************** **)
  (** * Part 6 — The derivation (Figure 8)                               **)
  (** ****************************************************************** **)

  (** From here on every step is a rule of Figure 4, in the order of the
      tree of Figure 8 and Appendix B.3, read from the leaves.  The steps
      are those of Figure 8: Step I the initialization, Step II the
      communication premises, with Step II′ for the bound-function
      premises of Distributed-tot (the paragraph Termination of Appendix
      B.3), and Step III Distributed-tot followed by Conseq.  Unlike the
      other case studies the processes have no local blocks after
      initialization, so there is no step for local corrections. **)

  (** ** Step I — Initialization

        ⊢ {(lit, F_CNOT(F_M(y1)(F_CNOT(F_M(y2)(C[0, 0, y1, y2])))))}
            k_A := 0; r_A := 0; done_A := false; CNOT[a_c[k_A], a_t[k_A]]; m_A := M[a_t[k_A]];
            sent_A := false; recv_A := false; k_B := 0; r_B := 0; done_B := false;
            CNOT[b_c[k_B], b_t[k_B]]; m_B := M[b_t[k_B]]; sent_B := false; recv_B := false
          {(χ(y1, y2), C)}                        (Assign ×3, Unitary, Meas, Assign ×5, Unitary, Meas + Conseq, Assign ×2, Seq)
        ───────────────────────────────────────── (Aux-Subst y1 := u, y2 := v; Conseq, lit holds)
        ⊢ {(true, Π_uv(0) Distill(0, 0, u, v))} S_init {(χ_uv, C)}
        ───────────────────────────────────────── (Branch-Accum over the four pairs)
        ⊢ {(true, ∑_uv Π_uv(0) Distill(0, 0, u, v))} S_init {(⋁_uv χ_uv, C)}
        ───────────────────────────────────────── (Conseq, (62) at k = 0 and ⋁_uv χ_uv → θ)
        ⊢ {(true, E_n^pass)} S_init {(θ, C)}                                                   **)

  Definition I_recvB : assertion d := assertion_subst Post0 recvB e_false.
  Definition I_sentB : assertion d := assertion_subst I_recvB sentB e_false.

  Lemma step_I_sym : Sig ⊢ {{ I_kA }} init_block distill {{ Post0 }}.
  Proof.
    change (init_block distill) with (l_seq initA initB). unfold initA, initB, testA, testB.
    apply (Seq Sig _ I_kB Post0).
    - (* Alice: k_A := 0 ; r_A := 0 ; done_A := false ; CNOT ; m_A := M ; sent_A := false ; recv_A := false *)
      apply (Seq Sig _ I_rA I_kB).    { apply (Assign Sig I_rA kA (e_int 0)). wf_q. }
      apply (Seq Sig _ I_doneA I_kB). { apply (Assign Sig I_doneA rA (e_int 0)). wf_q. }
      apply (Seq Sig _ I_cnotA I_kB). { apply (Assign Sig I_cnotA doneA e_false). wf_q. }
      apply (Seq Sig _ I_sentA I_kB).
      { apply (Seq Sig _ I_measA I_sentA).
        { apply (Unitary Sig I_measA CNOT [] [aC.[e_var kA]; aT.[e_var kA]]). wf_q. }
        rewrite I_sentA_post. apply (Meas Sig G1 mA Mz [aT.[e_var kA]] y1); [wf_q | exact y1_fresh | discriminate]. }
      apply (Seq Sig _ I_recvA I_kB). { apply (Assign Sig I_recvA sentA e_false). wf_q. }
      apply (Assign Sig I_kB recvA e_false). wf_q.
    - (* Bob: k_B := 0 ; r_B := 0 ; done_B := false ; CNOT ; m_B := M ; sent_B := false ; recv_B := false *)
      apply (Seq Sig _ I_rB Post0).    { apply (Assign Sig I_rB kB (e_int 0)). wf_q. }
      apply (Seq Sig _ I_doneB Post0). { apply (Assign Sig I_doneB rB (e_int 0)). wf_q. }
      apply (Seq Sig _ I_cnotB Post0). { apply (Assign Sig I_cnotB doneB e_false). wf_q. }
      apply (Seq Sig _ I_sentB Post0).
      { apply (Seq Sig _ I_measB I_sentB).
        { apply (Unitary Sig I_measB CNOT [] [bC.[e_var kB]; bT.[e_var kB]]). wf_q. }
        apply (Conseq Sig I_measB I_measB (post_meas Gm mB y2) I_sentB); [wf_q | apply entails_refl | | exact measB_to_book].
        apply (Meas Sig Gm mB Mz [bT.[e_var kB]] y2); [wf_q | exact y2_fresh | discriminate]. }
      apply (Seq Sig _ I_recvB Post0). { apply (Assign Sig I_recvB sentB e_false). wf_q. }
      apply (Assign Sig Post0 recvB e_false). wf_q.
  Qed.

  Lemma step_I_outcome : forall u v, (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
      Sig ⊢ {{ mk_assertion f_true (fst (br u v)) }} init_block distill {{ mk_assertion (snd (br u v)) Cq }}.
  Proof.
    intros u v Hu Hv.
    apply (Conseq Sig _ (at_uv I_kA u v) (at_uv Post0 u v) _); [wf_q | exact (lit_entails u v Hu Hv) | | apply entails_refl].
    unfold at_uv.
    apply (Aux_Subst Sig _ _ _ y2 (v_int v)); [exact y2_aux |].
    apply (Aux_Subst Sig _ _ _ y1 (v_int u)); [exact y1_aux |].
    exact step_I_sym.
  Qed.

  Lemma step_I_accum :
      Sig ⊢ {{ mk_assertion f_true (qsum (map fst four)) }} init_block distill {{ mk_assertion (fdisj (map snd four)) Cq }}.
  Proof.
    apply (Branch_Accum Sig f_true Cq (init_block distill) four); [| exact four_exclusive | exact sum_effect].
    intros Ai ψi Hin. cbn [four In] in Hin.
    destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]]; injection Hin as <- <-;
      [ exact (step_I_outcome 0 0 (or_introl eq_refl) (or_introl eq_refl))
      | exact (step_I_outcome 0 1 (or_introl eq_refl) (or_intror eq_refl))
      | exact (step_I_outcome 1 0 (or_intror eq_refl) (or_introl eq_refl))
      | exact (step_I_outcome 1 1 (or_intror eq_refl) (or_intror eq_refl)) ].
  Qed.

  Lemma step_I : Sig ⊢ {{ Pre }} init_block distill {{ Inv }}.
  Proof.
    apply (Conseq Sig Pre (mk_assertion f_true (qsum (map fst four))) (mk_assertion (fdisj (map snd four)) Cq) Inv);
      [exact Cq_effect | exact pre_to_sum | exact step_I_accum | exact chi_to_theta].
  Qed.

  (** ** Step II — Communication, the c_AB rendezvous (Figure 8)

        ⊢ {(k_A = k_B < n ∧ m_A ≠ m_B, C)} k_A := k_A + 1; CNOT; m_A := M {(k_A = k_B + 1, C)}
                                        (Assign, Unitary, Meas, Aux-Subst, Branch-Accum, Assert-Eq, Conseq)
        ⊢ {(θ ∧ ¬sent_A ∧ ¬recv_B ∧ …, C)} r_B := m_A; sent_A := true; Body_A {(θ′, C)}   (Assign, If, Skip, Seq, Conseq)
        ⊢ {(θ′, C)} recv_B := true; Body_B {(θ, C)}                                    (Assign, If, Skip, Seq, Conseq)
        ─────────────────────────────────────────────────────────────────────────── (Seq)
        ⊢ {(θ ∧ b_AB, C)} r_B := m_A; (sent_A := true; Body_A); (recv_B := true; Body_B) {(θ, C)}

      The assertion between the two bodies, (θ′, C), is [A4_AB] with
      recv_B just set: the paper's θ′ for the branches where Alice
      accepted or retried, and the ¬recv_A case where she skipped. **)

  (** *** Alice's retry **)

  Lemma retryA_AB_sym : Sig ⊢ {{ R_k_AB }} retryA {{ PostR_AB }}.
  Proof.
    unfold retryA, testA.
    apply (Seq Sig _ R_cnot_AB PostR_AB). { apply (Assign Sig R_cnot_AB kA (incr kA)). wf_q. }
    apply (Seq Sig _ R_sent_AB PostR_AB).
    { apply (Seq Sig _ R_meas_AB R_sent_AB).
      { apply (Unitary Sig R_meas_AB CNOT [] [aC.[e_var kA]; aT.[e_var kA]]). wf_q. }
      rewrite R_sent_AB_post. apply (Meas Sig GR_AB mA Mz [aT.[e_var kA]] y1); [wf_q | exact y1_freshR_AB | discriminate]. }
    apply (Seq Sig _ R_recv_AB PostR_AB). { apply (Assign Sig R_recv_AB sentA e_false). wf_q. }
    apply (Assign Sig PostR_AB recvA e_false). wf_q.
  Qed.

  Lemma retryA_AB_u : forall u,
      Sig ⊢ {{ mk_assertion phiR_AB (fst (brR_AB u)) }} retryA {{ mk_assertion (snd (brR_AB u)) Cq }}.
  Proof. intro u. exact (Aux_Subst Sig _ _ _ y1 (v_int u) y1_auxR retryA_AB_sym). Qed.

  Lemma retryA_AB_accum : Sig ⊢ {{ mk_assertion phiR_AB (qsum (map fst twoR_AB)) }} retryA {{ PostR_AB_acc }}.
  Proof.
    apply (Branch_Accum Sig phiR_AB Cq retryA twoR_AB); [| exact twoR_AB_exclusive | exact sumR_AB_effect].
    intros Ai ψi Hin. cbn [twoR_AB In] in Hin.
    destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-; [exact (retryA_AB_u 0) | exact (retryA_AB_u 1)].
  Qed.

  Lemma quant_equiv_refl : forall Γ : assertion d, Γ ≡V[Sig] Γ.
  Proof. intros Γ s ρ _. reflexivity. Qed.

  Lemma retryA_AB_lt : Sig ⊢ {{ mk_assertion phiR_AB (qsum (map fst twoR_AB)) }} retryA {{ PostR_AB_lt }}.
  Proof.
    apply (Assert_Eq Sig _ _ PostR_AB_acc PostR_AB_lt retryA retryA_AB_accum);
      [apply quant_equiv_refl | exact retryA_AB_eq].
  Qed.

  (** *** Bob's retry **)

  Lemma retryB_sym : Sig ⊢ {{ RB_k }} retryB {{ PostRB }}.
  Proof.
    unfold retryB, testB.
    apply (Seq Sig _ RB_cnot PostRB). { apply (Assign Sig RB_cnot kB (incr kB)). wf_q. }
    apply (Seq Sig _ RB_sent PostRB).
    { apply (Seq Sig _ RB_meas RB_sent).
      { apply (Unitary Sig RB_meas CNOT [] [bC.[e_var kB]; bT.[e_var kB]]). wf_q. }
      rewrite RB_sent_post. apply (Meas Sig GRB mB Mz [bT.[e_var kB]] y2); [wf_q | exact y2_freshRB | discriminate]. }
    apply (Seq Sig _ RB_recv PostRB). { apply (Assign Sig RB_recv sentB e_false). wf_q. }
    apply (Assign Sig PostRB recvB e_false). wf_q.
  Qed.

  Lemma retryB_w : forall w,
      Sig ⊢ {{ mk_assertion phiRB (fst (brRB w)) }} retryB {{ mk_assertion (snd (brRB w)) Cq }}.
  Proof. intro w. exact (Aux_Subst Sig _ _ _ y2 (v_int w) y2_auxRB retryB_sym). Qed.

  Lemma retryB_accum : Sig ⊢ {{ mk_assertion phiRB (qsum (map fst twoRB)) }} retryB {{ PostRB_acc }}.
  Proof.
    apply (Branch_Accum Sig phiRB Cq retryB twoRB); [| exact twoRB_exclusive | exact sumRB_effect].
    intros Ai ψi Hin. cbn [twoRB In] in Hin.
    destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-; [exact (retryB_w 0) | exact (retryB_w 1)].
  Qed.

  (** *** The bodies and the premise **)

  Lemma bodyA_AB : Sig ⊢ {{ A2_AB }} bodyA {{ A3_AB }}.
  Proof.
    unfold bodyA. apply If.
    - apply If.
      + (* m_A = r_A: accept *)
        apply (Conseq Sig _ (assertion_subst A3_AB doneA e_true) A3_AB A3_AB);
          [wf_q | exact doneA_AB | apply (Assign Sig A3_AB doneA e_true); wf_q | apply entails_refl].
      + (* m_A ≠ r_A: retry *)
        apply (Conseq Sig _ (mk_assertion phiR_AB (qsum (map fst twoR_AB))) PostR_AB_lt A3_AB);
          [wf_q | exact retryA_AB_pre | exact retryA_AB_lt | exact retryA_AB_post].
    - (* Alice's receive is still pending *)
      apply (Conseq Sig _ A3_AB A3_AB A3_AB); [wf_q | exact skipA_AB | apply (Skip Sig A3_AB); wf_q | apply entails_refl].
  Qed.

  Lemma bodyB_AB : Sig ⊢ {{ A4_AB }} bodyB {{ Inv }}.
  Proof.
    unfold bodyB. apply If.
    - apply If.
      + apply (Conseq Sig _ (assertion_subst Inv doneB e_true) Inv Inv);
          [exact Cq_effect | exact doneB_AB | apply (Assign Sig Inv doneB e_true); exact Cq_effect | apply entails_refl].
      + apply (Conseq Sig _ (mk_assertion phiRB (qsum (map fst twoRB))) PostRB_acc Inv);
          [exact Cq_effect | exact retryB_AB_pre | exact retryB_accum | exact retryB_post].
    - apply (Conseq Sig _ Inv Inv Inv); [exact Cq_effect | exact skipB_AB | apply (Skip Sig Inv); exact Cq_effect | apply entails_refl].
  Qed.

  Lemma step_II_AB :
      Sig ⊢ {{ mk_assertion (pair_guard theta sendAB recvAB) Cq }} comm_block sendAB recvAB rB (e_var mA) {{ Inv }}.
  Proof.
    unfold comm_block, sendAB, recvAB. cbn [br_body].
    apply (Conseq Sig _ A0_AB Inv Inv); [exact Cq_effect | exact guard_to_A0_AB | | apply entails_refl].
    apply (Seq Sig _ A1_AB Inv). { apply (Assign Sig A1_AB rB (e_var mA)). wf_q. }
    apply (Seq Sig _ A3_AB Inv).
    - apply (Seq Sig _ A2_AB A3_AB). { apply (Assign Sig A2_AB sentA e_true). wf_q. } exact bodyA_AB.
    - apply (Seq Sig _ A4_AB Inv). { apply (Assign Sig A4_AB recvB e_true). wf_q. } exact bodyB_AB.
  Qed.

  (** ** Step II — Communication, the c_BA rendezvous

        The same derivation with the roles of the flags exchanged:
        r_A := m_B; (recv_A := true; Body_A); (sent_B := true; Body_B), through
        (θ′, C) = [A4_BA] with sent_B just set. **)

  (** *** Alice's retry **)

  Lemma retryA_BA_sym : Sig ⊢ {{ R_k_BA }} retryA {{ PostR_BA }}.
  Proof.
    unfold retryA, testA.
    apply (Seq Sig _ R_cnot_BA PostR_BA). { apply (Assign Sig R_cnot_BA kA (incr kA)). wf_q. }
    apply (Seq Sig _ R_sent_BA PostR_BA).
    { apply (Seq Sig _ R_meas_BA R_sent_BA).
      { apply (Unitary Sig R_meas_BA CNOT [] [aC.[e_var kA]; aT.[e_var kA]]). wf_q. }
      rewrite R_sent_BA_post. apply (Meas Sig GR_BA mA Mz [aT.[e_var kA]] y1); [wf_q | exact y1_freshR_BA | discriminate]. }
    apply (Seq Sig _ R_recv_BA PostR_BA). { apply (Assign Sig R_recv_BA sentA e_false). wf_q. }
    apply (Assign Sig PostR_BA recvA e_false). wf_q.
  Qed.

  Lemma retryA_BA_u : forall u,
      Sig ⊢ {{ mk_assertion phiR_BA (fst (brR_BA u)) }} retryA {{ mk_assertion (snd (brR_BA u)) Cq }}.
  Proof. intro u. exact (Aux_Subst Sig _ _ _ y1 (v_int u) y1_auxR retryA_BA_sym). Qed.

  Lemma retryA_BA_accum : Sig ⊢ {{ mk_assertion phiR_BA (qsum (map fst twoR_BA)) }} retryA {{ PostR_BA_acc }}.
  Proof.
    apply (Branch_Accum Sig phiR_BA Cq retryA twoR_BA); [| exact twoR_BA_exclusive | exact sumR_BA_effect].
    intros Ai ψi Hin. cbn [twoR_BA In] in Hin.
    destruct Hin as [Hin | [Hin | []]]; injection Hin as <- <-; [exact (retryA_BA_u 0) | exact (retryA_BA_u 1)].
  Qed.

  Lemma retryA_BA_lt : Sig ⊢ {{ mk_assertion phiR_BA (qsum (map fst twoR_BA)) }} retryA {{ PostR_BA_lt }}.
  Proof.
    apply (Assert_Eq Sig _ _ PostR_BA_acc PostR_BA_lt retryA retryA_BA_accum);
      [apply quant_equiv_refl | exact retryA_BA_eq].
  Qed.

  Lemma bodyA_BA : Sig ⊢ {{ A2_BA }} bodyA {{ A3_BA }}.
  Proof.
    unfold bodyA. apply If.
    - apply If.
      + (* m_A = r_A: accept *)
        apply (Conseq Sig _ (assertion_subst A3_BA doneA e_true) A3_BA A3_BA);
          [wf_q | exact doneA_BA | apply (Assign Sig A3_BA doneA e_true); wf_q | apply entails_refl].
      + (* m_A ≠ r_A: retry *)
        apply (Conseq Sig _ (mk_assertion phiR_BA (qsum (map fst twoR_BA))) PostR_BA_lt A3_BA);
          [wf_q | exact retryA_BA_pre | exact retryA_BA_lt | exact retryA_BA_post].
    - (* Alice's receive is still pending *)
      apply (Conseq Sig _ A3_BA A3_BA A3_BA); [wf_q | exact skipA_BA | apply (Skip Sig A3_BA); wf_q | apply entails_refl].
  Qed.

  Lemma bodyB_BA : Sig ⊢ {{ A4_BA }} bodyB {{ Inv }}.
  Proof.
    unfold bodyB. apply If.
    - apply If.
      + apply (Conseq Sig _ (assertion_subst Inv doneB e_true) Inv Inv);
          [exact Cq_effect | exact doneB_BA | apply (Assign Sig Inv doneB e_true); exact Cq_effect | apply entails_refl].
      + apply (Conseq Sig _ (mk_assertion phiRB (qsum (map fst twoRB))) PostRB_acc Inv);
          [exact Cq_effect | exact retryB_BA_pre | exact retryB_accum | exact retryB_post].
    - apply (Conseq Sig _ Inv Inv Inv); [exact Cq_effect | exact skipB_BA | apply (Skip Sig Inv); exact Cq_effect | apply entails_refl].
  Qed.

  Lemma step_II_BA :
      Sig ⊢ {{ mk_assertion (pair_guard theta recvBA sendBA) Cq }} comm_block recvBA sendBA rA (e_var mB) {{ Inv }}.
  Proof.
    unfold comm_block, recvBA, sendBA. cbn [br_body].
    apply (Conseq Sig _ A0_BA Inv Inv); [exact Cq_effect | exact guard_to_A0_BA | | apply entails_refl].
    apply (Seq Sig _ A1_BA Inv). { apply (Assign Sig A1_BA rA (e_var mB)). wf_q. }
    apply (Seq Sig _ A3_BA Inv).
    - apply (Seq Sig _ A2_BA A3_BA). { apply (Assign Sig A2_BA recvA e_true). wf_q. } exact bodyA_BA.
    - apply (Seq Sig _ A4_BA Inv). { apply (Assign Sig A4_BA sentB e_true). wf_q. } exact bodyB_BA.
  Qed.

  (** ** Step II — the communication premises, over the matching pairs **)

  Lemma step_II : forall k l bra brb x e, matching_pair distill k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (pair_guard theta bra brb) Cq }} comm_block bra brb x e {{ Inv }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (dist_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact step_II_AB | exact step_II_BA].
  Qed.

  (** ** Step II′ — The bound-function premises of Distributed-tot (Termination, Appendix B.3)

        ⊢ {(θ ∧ b_AB ∧ t = ξ, I)} r_B := m_A; (sent_A := true; Body_A); (recv_B := true; Body_B) {(t < ξ, I)}
      Alice's part decreases t by one in every branch of her body (Assign,
      If, Skip, Unitary, Meas with Branch-Accum, Seq, Conseq); Bob's part
      changes no variable of t. **)

  (** Alice's retry under (·, I), from the bound at k_A + 1. **)
  Lemma retryA_bnd : Sig ⊢ {{ Br_k }} retryA {{ Bpost }}.
  Proof.
    unfold retryA, testA.
    apply (Seq Sig _ Br2 Bpost). { apply (Assign Sig Br2 kA (incr kA)). wf_id. }
    apply (Seq Sig _ Br2 Bpost).
    { apply (Seq Sig _ Br2 Br2).
      { apply (Conseq Sig Br2 (pre_unitary Br2 CNOT [] [aC.[e_var kA]; aT.[e_var kA]]) Br2 Br2);
          [wf_id | apply (gate_id_entails (classical_part Br2))
           | apply (Unitary Sig Br2 CNOT [] [aC.[e_var kA]; aT.[e_var kA]]); wf_id | apply entails_refl]. }
      apply (meas_id_A (classical_part Br2)); vm_compute; intuition congruence. }
    apply (Seq Sig _ (assertion_subst Bpost recvA e_false) Bpost). { apply (Assign Sig _ sentA e_false). wf_id. }
    apply (Assign Sig Bpost recvA e_false). wf_id.
  Qed.

  (** Bob's body under (t < ξ, I): it changes no variable of t. **)
  Lemma retryB_bnd : Sig ⊢ {{ Bpost }} retryB {{ Bpost }}.
  Proof.
    unfold retryB, testB.
    apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost kB (incr kB)). wf_id. }
    apply (Seq Sig _ Bpost Bpost).
    { apply (Seq Sig _ Bpost Bpost).
      { apply (Conseq Sig Bpost (pre_unitary Bpost CNOT [] [bC.[e_var kB]; bT.[e_var kB]]) Bpost Bpost);
          [wf_id | apply (gate_id_entails (classical_part Bpost))
           | apply (Unitary Sig Bpost CNOT [] [bC.[e_var kB]; bT.[e_var kB]]); wf_id | apply entails_refl]. }
      apply (meas_id_B (classical_part Bpost)); vm_compute; intuition congruence. }
    apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost sentB e_false). wf_id. }
    apply (Assign Sig Bpost recvB e_false). wf_id.
  Qed.

  Lemma bodyB_bnd : Sig ⊢ {{ Bpost }} bodyB {{ Bpost }}.
  Proof.
    unfold bodyB. apply If.
    - apply If.
      + apply (Conseq Sig _ Bpost Bpost Bpost);
          [wf_id | apply restrict2_entails | apply (Assign Sig Bpost doneB e_true); wf_id | apply entails_refl].
      + apply (Conseq Sig _ Bpost Bpost Bpost); [wf_id | apply restrict2_entails | exact retryB_bnd | apply entails_refl].
    - apply (Conseq Sig _ Bpost Bpost Bpost);
        [wf_id | apply (restrict_entails' Bpost) | apply (Skip Sig Bpost); wf_id | apply entails_refl].
  Qed.

  Lemma bodyA_bnd_AB : Sig ⊢ {{ B2_AB }} bodyA {{ Bpost }}.
  Proof.
    unfold bodyA. apply If.
    - apply If.
      + apply (Conseq Sig _ (assertion_subst Bpost doneA e_true) Bpost Bpost);
          [wf_id | exact bnd_doneA_AB | apply (Assign Sig Bpost doneA e_true); wf_id | apply entails_refl].
      + apply (Conseq Sig _ Br_k Bpost Bpost); [wf_id | exact bnd_retryA_AB | exact retryA_bnd | apply entails_refl].
    - apply (Conseq Sig _ Bpost Bpost Bpost); [wf_id | exact bnd_skipA_AB | apply (Skip Sig Bpost); wf_id | apply entails_refl].
  Qed.

  Lemma bodyA_bnd_BA : Sig ⊢ {{ B2_BA }} bodyA {{ Bpost }}.
  Proof.
    unfold bodyA. apply If.
    - apply If.
      + apply (Conseq Sig _ (assertion_subst Bpost doneA e_true) Bpost Bpost);
          [wf_id | exact bnd_doneA_BA | apply (Assign Sig Bpost doneA e_true); wf_id | apply entails_refl].
      + apply (Conseq Sig _ Br_k Bpost Bpost); [wf_id | exact bnd_retryA_BA | exact retryA_bnd | apply entails_refl].
    - apply (Conseq Sig _ Bpost Bpost Bpost); [wf_id | exact bnd_skipA_BA | apply (Skip Sig Bpost); wf_id | apply entails_refl].
  Qed.

  Lemma bound_AB :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta sendAB recvAB) (f_eq t_rank (e_var xi))) q_id }}
            comm_block sendAB recvAB rB (e_var mA) {{ Bpost }}.
  Proof.
    unfold comm_block, sendAB, recvAB. cbn [br_body].
    apply (Conseq Sig _ B0_AB Bpost Bpost); [wf_id | exact bnd_guard_AB | | apply entails_refl].
    apply (Seq Sig _ B1_AB Bpost). { apply (Assign Sig B1_AB rB (e_var mA)). wf_id. }
    apply (Seq Sig _ Bpost Bpost).
    - apply (Seq Sig _ B2_AB Bpost). { apply (Assign Sig B2_AB sentA e_true). wf_id. } exact bodyA_bnd_AB.
    - apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost recvB e_true). wf_id. } exact bodyB_bnd.
  Qed.

  Lemma bound_BA :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta recvBA sendBA) (f_eq t_rank (e_var xi))) q_id }}
            comm_block recvBA sendBA rA (e_var mB) {{ Bpost }}.
  Proof.
    unfold comm_block, recvBA, sendBA. cbn [br_body].
    apply (Conseq Sig _ B0_BA Bpost Bpost); [wf_id | exact bnd_guard_BA | | apply entails_refl].
    apply (Seq Sig _ B1_BA Bpost). { apply (Assign Sig B1_BA rA (e_var mB)). wf_id. }
    apply (Seq Sig _ Bpost Bpost).
    - apply (Seq Sig _ B2_BA Bpost). { apply (Assign Sig B2_BA recvA e_true). wf_id. } exact bodyA_bnd_BA.
    - apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost sentB e_true). wf_id. } exact bodyB_bnd.
  Qed.

  Lemma step_II' : forall k l bra brb x e, matching_pair distill k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq t_rank (e_var xi))) q_id }}
            comm_block bra brb x e {{ Bpost }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (dist_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact bound_AB | exact bound_BA].
  Qed.

  (** ** Step III — Apply Distributed-tot and Conseq

        Step I    θ → t ≥ 0    θ ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM    Step II    Step II′
        ───────────────────────────────────────────────────────────────── (Distributed-tot)
        ⊢tot {(true, E_n^pass)} DistillProgram {(θ ∧ TERM, C)}                                   **)

  Lemma step_III : Sig ⊢ Tot {{ Pre }} distill {{ mk_assertion (f_and theta (term_formula distill)) Cq }}.
  Proof.
    exact (Distributed_tot Sig Pre theta Cq distill t_rank xi Cq_effect
             xi_fresh t_nonneg term_when_blocked step_I step_II step_II').
  Qed.

  (** *** Conseq, the last step of Figure 8

        Distributed-tot    (θ ∧ TERM, C) ⊨ (Acc_n, I)
        ───────────────────────────────────────── (Conseq)
        ⊢tot {(true, E_n^pass)} DistillProgram {(Acc_n, I)}                                      **)

  Lemma derivable_tot : Sig ⊢ Tot {{ Pre }} distill {{ Post }}.
  Proof.
    exact (Conseq_prog Sig Tot Pre Pre _ Post distill post_wf (entails_refl Sig Pre)
             step_III exit_entails).
  Qed.

  (** By Theorem 5.1 (2). **)
  Lemma valid_tot : Sig ⊨ₜ {{ Pre }} distill {{ Post }}.
  Proof.
    exact (soundness_tot d Sig dist_wf_interp dist_standard_rels Pre Post distill
             dist_well_formed dist_separated derivable_tot).
  Qed.

  End Derivation.

  (** The reduction flags of Part 5, which the section does not keep. **)
  Local Arguments dg : simpl never.
  Local Arguments pad_ctrl : simpl never.
  Local Arguments pad_u : simpl never.
  Local Arguments dual : simpl never.
  Local Arguments Distill : simpl never.
  Local Arguments d : simpl never.
  Local Arguments Z.eqb : simpl never.
  Local Arguments Z.ltb : simpl never.
  Local Arguments Z.leb : simpl never.

  (** ****************************************************************** **)
  (** * Part 7 — The quantum side conditions of the first triple          **)
  (** ****************************************************************** **)

  (** C = Distill.  Every predicate of the derivation is diagonal in the
      computational basis, so each matrix entailment is an identity between
      functions of bit strings (DiagPred.v). **)

  (** Conjugation by the computational-basis projectors of a measurement
      and by CNOT keeps a predicate diagonal (DiagPred.v). **)
  Lemma conj_P0 : forall p g, p < d ->
      dual (pad_u d p ∣0⟩⟨0∣) (dg d g) = dg d (fun x => if Bool.eqb (x p) false then g x else 0%R).
  Proof. intros p g Hp. exact (dg_conj_proj d p false g Hp). Qed.

  Lemma conj_P1 : forall p g, p < d ->
      dual (pad_u d p ∣1⟩⟨1∣) (dg d g) = dg d (fun x => if Bool.eqb (x p) true then g x else 0%R).
  Proof. intros p g Hp. exact (dg_conj_proj d p true g Hp). Qed.

  Lemma conj_CX : forall p q g, p < d -> q < d -> p <> q ->
      dual (pad_ctrl d p q σx) (dg d g) = dg d (fun x => g (update x q (xorb (x q) (x p)))).
  Proof. intros p q g Hp Hq Hpq. exact (dg_conj_cnot d p q g Hp Hq Hpq). Qed.

  Lemma dual_zero : forall K : Square (2 ^ d), dual K Zero = Zero.
  Proof. intro K. unfold dual. rewrite Mmult_0_r, Mmult_0_l. reflexivity. Qed.

  Ltac dgrw := repeat (first [ rewrite conj_P0 by (unfold d, cellpos; lia) | rewrite conj_P1 by (unfold d, cellpos; lia)
                              | rewrite conj_CX by (unfold d, cellpos; lia) | rewrite dg_plus ]).
  Ltac dgrw_zero := repeat (first [ rewrite dual_zero | rewrite Mplus_0_l | rewrite Mplus_0_r ]).
  Ltac updrw := repeat (first [ rewrite update_index_eq | rewrite update_neq' by (unfold cellpos; lia) ]).

  Ltac zeqlits :=
    repeat first [ rewrite (proj2 (Z.eqb_neq 0 1) ltac:(lia)) | rewrite (proj2 (Z.eqb_neq 1 0) ltac:(lia))
                 | rewrite Z.eqb_refl ].

  (** Reduce a denotation: the register positions of attempt 0 and the
      outcome indices. **)
  Ltac reduce_den :=
    cbn; rewrite ?n_pos; zlits; cbn; zlits; cbn; change (PosDef.Pos.to_nat 1) with 1; cbn; zlits; cbn;
    repeat rewrite (proj2 (Nat.eqb_neq (cellpos _ _) (cellpos _ _))) by (unfold cellpos; lia); cbn; zlits; cbn.

  (** The precondition of the four outcome pairs of the bilateral test of
      attempt 0: Π_uv(0) Distill(0, 0, u, v), as a function of bit strings. **)
  Definition brf (u v : Z) (x : nat -> bool) : R :=
    (PiA (zb u) 0 x * PiB (zb v) 0 x * Distill 0 0 u v x)%R.

  Lemma denote_br : forall s u v, (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
      qpred_denote Sig s (fst (br distill_op u v)) = Some (dg d (brf u v)).
  Proof.
    intros s u v Hu Hv.
    destruct Hu as [-> | ->], Hv as [-> | ->];
      unfold br, at_uv, I_kA, I_rA, I_doneA, I_cnotA, I_measA, G1, I_sentA, I_recvA, I_kB, I_rB, I_doneB, I_cnotB, I_measB, Gm;
      reduce_den; f_equal; dgrw; apply dg_ext; intro x; generalize (trunc d x); clear x; intro x; cbv beta;
      updrw; rewrite !Distill_upd by (cbn; unfold cellpos; lia);
      unfold brf, PiA, PiB, xac, xbc, xat, xbt, zb; zeqlits;
      destruct (x (cellpos 0 0)), (x (cellpos 0 1)), (x (cellpos 0 2)), (x (cellpos 0 3)); cbn; lra.
  Qed.

  (** The four preconditions add up to E_n^pass: identity (62) of Appendix
      B.3 at k = 0, Pass_0 + Rej_0 Pass_{>0}. **)
  Lemma brf_sum : forall x, (brf 0 0 x + (brf 0 1 x + (brf 1 0 x + (brf 1 1 x + 0))))%R = En x.
  Proof.
    intro x. rewrite En_unfold. unfold brf, PiA, PiB. rewrite !(Distill_eq 0) by lia. unfold zb. zeqlits.
    unfold Pass, Rej, passb, xac, xbc, xat, xbt.
    destruct (x (cellpos 0 0)), (x (cellpos 0 1)), (x (cellpos 0 2)), (x (cellpos 0 3)); cbn; lra.
  Qed.

  Lemma denote_sum : forall s, qpred_denote Sig s (qsum (map fst (four distill_op))) = Some (dg d En).
  Proof.
    intro s.
    change (qsum (map fst (four distill_op))) with
      (q_add (fst (br distill_op 0 0)) (q_add (fst (br distill_op 0 1)) (q_add (fst (br distill_op 1 0)) (q_add (fst (br distill_op 1 1)) q_zero)))).
    cbn [qpred_denote].
    rewrite (denote_br s 0 0), (denote_br s 0 1), (denote_br s 1 0), (denote_br s 1 1) by auto.
    rewrite <- (dg_zero d), !dg_plus. f_equal. apply dg_ext. intro x. apply brf_sum.
  Qed.

  Lemma sum_effect : is_qpred Sig (qsum (map fst (four distill_op))).
  Proof. intros s M HM. rewrite denote_sum in HM. injection HM as <-. apply dg_effect, En_01. Qed.

  (** Step I: the input E_n^pass is the sum of the four branch preconditions. **)
  Lemma pre_to_sum : dist_pre ⊨[Sig] mk_assertion f_true (qsum (map fst (four distill_op))).
  Proof.
    split; [| split].
    - intros s Hs. exact Hs.
    - intros s _. split; intros _; eexists; [apply denote_sum | reflexivity].
    - intros s X Y _ HX HY. cbn in HX. injection HX as <-. rewrite denote_sum in HY. injection HY as <-.
      apply lowner_refl.
  Qed.

  (** The preconditions of Alice's retry from attempt k with Bob's outcome
      w0, for the two outcomes u: Π^A_u(k + 1) Distill(k + 1, k, u, w0). **)
  Ltac reduce_den_k k :=
    cbn; replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia; rewrite ?Nat2Z.id;
    replace (S k <=? n) with true by (symmetry; apply Nat.leb_le; lia);
    zlits; cbn; change (PosDef.Pos.to_nat 1) with 1; cbn; zlits; cbn;
    repeat rewrite (proj2 (Nat.eqb_neq (cellpos _ _) (cellpos _ _))) by (unfold cellpos; lia); cbn; zlits; cbn;
    try change (Z.pos (PosDef.Pos.of_succ_nat k)) with (Z.of_nat (S k)).

  Lemma denote_R_AB : forall s k u w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n -> (u = 0 \/ u = 1)%Z ->
      qpred_denote Sig s (fst (brR_AB distill_op u))
      = Some (dg d (fun x => (PiA (zb u) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat k) u w0 x)%R)).
  Proof.
    intros s k u w0 EkA EkB EmB Hk Hu.
    destruct Hu as [-> | ->]; unfold brR_AB, at_u, R_k_AB, R_cnot_AB, R_meas_AB, GR_AB;
      cbn; rewrite EkA, EkB, EmB; reduce_den_k k;
      f_equal; dgrw; apply dg_ext; intro x; generalize (trunc d x); clear x; intro x; cbv beta;
      updrw; rewrite !Distill_third_upd by (unfold cellpos; lia);
      unfold PiA, xac, xat, zb; zeqlits;
      destruct (x (cellpos (S k) 0)), (x (cellpos (S k) 2)); cbn; lra.
  Qed.

  (** Identity (63) with (62) at attempt k + 1: the two preconditions add
      up to Pass_{>k}, and to 0 when k + 1 = n. **)
  Lemma brR_sum : forall k w0 x, k < n -> (w0 = 0 \/ w0 = 1)%Z ->
      (PiA (zb 0) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat k) 0 w0 x
       + (PiA (zb 1) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat k) 1 w0 x + 0))%R = Pgt k x.
  Proof.
    intros k w0 x Hk Hw. destruct (Nat.lt_ge_cases (S k) n) as [Hlt | Hge].
    - rewrite !Distill_third by lia. rewrite (Pgt_unfold k x Hlt).
      unfold PiA, PiB, Pass, Rej, passb, xac, xbc, xat, xbt, zb. zeqlits. cbn [negb].
      destruct (x (cellpos (S k) 0)), (x (cellpos (S k) 1)), (x (cellpos (S k) 2)), (x (cellpos (S k) 3)); cbn; lra.
    - rewrite !Distill_third_out by lia. rewrite Pgt_last by lia. lra.
  Qed.

  Lemma denote_sumR_AB : forall s k w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n -> (w0 = 0 \/ w0 = 1)%Z ->
      qpred_denote Sig s (qsum (map fst (twoR_AB distill_op))) = Some (dg d (Pgt k)).
  Proof.
    intros s k w0 EkA EkB EmB Hk Hw.
    change (qsum (map fst (twoR_AB distill_op))) with (q_add (fst (brR_AB distill_op 0)) (q_add (fst (brR_AB distill_op 1)) q_zero)).
    cbn [qpred_denote].
    rewrite (denote_R_AB s k 0 w0), (denote_R_AB s k 1 w0) by auto.
    rewrite <- (dg_zero d), !dg_plus. f_equal. apply dg_ext. intro x. apply brR_sum; assumption.
  Qed.

  (** Step II: Alice's retry starts from Distill(k, k, m_A, m_B) with
      m_A ≠ m_B, which is Pass_{>k}, the sum of the two preconditions. **)
  Lemma retryA_AB_pre :
      assertion_restrict (assertion_restrict (A2_AB distill_op) bA) (b_not eqA) ⊨[Sig] mk_assertion (phiR_AB distill_op) (qsum (map fst (twoR_AB distill_op))).
  Proof.
    split; [| split].
    - exact (retryA_AB_cl distill_op).
    - intros s Hs. destruct (retryA_AB_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB.
      split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (retryA_AB_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. assert (Hk : k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_sumR_AB s k w0) in HY by auto. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      replace (dg d (Distill (Z.of_nat k) (Z.of_nat k) u0 w0)) with (dg d (Pgt k)); [apply lowner_refl |].
      apply dg_ext. intro x. rewrite Distill_eq by exact Hk.
      replace (u0 =? w0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hne). reflexivity.
  Qed.

  (** Assert-Eq: restricting the outcome of Alice's retry to k_A < n does
      not change its value, since Distill(n, n − 1, u, v) = 0. **)
  Lemma retryA_AB_eq : (PostR_AB_acc distill_op) ≡V[Sig] (PostR_AB_lt distill_op).
  Proof.
    intros s ρ _. rewrite !expectation_eq. cbn [classical_part quantum_part PostR_AB_acc PostR_AB_lt].
    rewrite holds_and.
    destruct (formula_holds Sig s (fdisj (map snd (twoR_AB distill_op)))) eqn:E1; [| reflexivity].
    destruct (formula_holds Sig s (ltn kA)) eqn:E2; [reflexivity |].
    cbn [andb].
    destruct (PostR_AB_out distill_op s E1 E2) as (zk & zk' & u & v & EkA & EkB & Hs & Hn' & EmA & EmB).
    cbn. rewrite EkA, EkB, EmA, EmB. cbn.
    replace (dg d (Distill zk zk' u v)) with (@Zero (2 ^ d) (2 ^ d)).
    - rewrite Mmult_0_l, trace_Zero. reflexivity.
    - rewrite <- (dg_zero d). apply dg_ext. intro x. symmetry. apply Distill_third_outZ; assumption.
  Qed.

  (** Bob's retry in the c_AB rendezvous starts from Distill(k + 1, k, m_A, m_B)
      and its two preconditions Π^B_w(k + 1) Distill(k + 1, k + 1, m_A, w)
      add up to it (the third case of Distill, Appendix B.3). **)
  Lemma denote_RB : forall s k u0 w,
      s kA = v_int (Z.of_nat (S k)) -> s kB = v_int (Z.of_nat k) -> s mA = v_int u0 -> S k < n -> (w = 0 \/ w = 1)%Z ->
      qpred_denote Sig s (fst (brRB distill_op w))
      = Some (dg d (fun x => (PiB (zb w) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat (S k)) u0 w x)%R)).
  Proof.
    intros s k u0 w EkA EkB EmA Hk Hw.
    destruct Hw as [-> | ->]; unfold brRB, at_w, RB_k, RB_cnot, RB_meas, GRB;
      cbn; rewrite EkA, EkB, EmA; reduce_den_k k;
      f_equal; dgrw; apply dg_ext; intro x; generalize (trunc d x); clear x; intro x; cbv beta;
      updrw; rewrite !Distill_upd_nat by (unfold cellpos; lia);
      unfold PiB, xbc, xbt, zb; zeqlits;
      destruct (x (cellpos (S k) 1)), (x (cellpos (S k) 3)); cbn; lra.
  Qed.

  Lemma brRB_sum : forall k u0 w0 x, S k < n -> (u0 = 0 \/ u0 = 1)%Z ->
      (PiB (zb 0) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat (S k)) u0 0 x
       + (PiB (zb 1) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat (S k)) u0 1 x + 0))%R
      = Distill (Z.of_nat (S k)) (Z.of_nat k) u0 w0 x.
  Proof.
    intros k u0 w0 x Hk Hu. rewrite Distill_third by exact Hk. rewrite !Distill_eq by lia.
    destruct Hu as [-> | ->]; unfold PiB, xbc, xbt, zb; zeqlits; cbn [negb];
      destruct (x (cellpos (S k) 1)), (x (cellpos (S k) 3)); cbn; lra.
  Qed.

  Lemma denote_sumRB : forall s k u0 w0,
      s kA = v_int (Z.of_nat (S k)) -> s kB = v_int (Z.of_nat k) -> s mA = v_int u0 -> S k < n -> (u0 = 0 \/ u0 = 1)%Z ->
      qpred_denote Sig s (qsum (map fst (twoRB distill_op))) = Some (dg d (Distill (Z.of_nat (S k)) (Z.of_nat k) u0 w0)).
  Proof.
    intros s k u0 w0 EkA EkB EmA Hk Hu.
    change (qsum (map fst (twoRB distill_op))) with (q_add (fst (brRB distill_op 0)) (q_add (fst (brRB distill_op 1)) q_zero)).
    cbn [qpred_denote].
    rewrite (denote_RB s k u0 0), (denote_RB s k u0 1) by auto.
    rewrite <- (dg_zero d), !dg_plus. f_equal. apply dg_ext. intro x. apply brRB_sum; assumption.
  Qed.

  Lemma retryB_AB_pre :
      assertion_restrict (assertion_restrict (A4_AB distill_op) bB) (b_not eqB) ⊨[Sig] mk_assertion (phiRB distill_op) (qsum (map fst (twoRB distill_op))).
  Proof.
    split; [| split].
    - exact (retryB_AB_cl distill_op).
    - intros s Hs. destruct (retryB_AB_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (retryB_AB_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      assert (Hk : S k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_sumRB s k u0 w0) in HY by auto. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      apply lowner_refl.
  Qed.

  Lemma denote_R_BA : forall s k u w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n -> (u = 0 \/ u = 1)%Z ->
      qpred_denote Sig s (fst (brR_BA distill_op u))
      = Some (dg d (fun x => (PiA (zb u) (S k) x * Distill (Z.of_nat (S k)) (Z.of_nat k) u w0 x)%R)).
  Proof.
    intros s k u w0 EkA EkB EmB Hk Hu.
    destruct Hu as [-> | ->]; unfold brR_BA, at_u, R_k_BA, R_cnot_BA, R_meas_BA, GR_BA;
      cbn; rewrite EkA, EkB, EmB; reduce_den_k k;
      f_equal; dgrw; apply dg_ext; intro x; generalize (trunc d x); clear x; intro x; cbv beta;
      updrw; rewrite !Distill_third_upd by (unfold cellpos; lia);
      unfold PiA, xac, xat, zb; zeqlits;
      destruct (x (cellpos (S k) 0)), (x (cellpos (S k) 2)); cbn; lra.
  Qed.

  Lemma denote_sumR_BA : forall s k w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n -> (w0 = 0 \/ w0 = 1)%Z ->
      qpred_denote Sig s (qsum (map fst (twoR_BA distill_op))) = Some (dg d (Pgt k)).
  Proof.
    intros s k w0 EkA EkB EmB Hk Hw.
    change (qsum (map fst (twoR_BA distill_op))) with (q_add (fst (brR_BA distill_op 0)) (q_add (fst (brR_BA distill_op 1)) q_zero)).
    cbn [qpred_denote].
    rewrite (denote_R_BA s k 0 w0), (denote_R_BA s k 1 w0) by auto.
    rewrite <- (dg_zero d), !dg_plus. f_equal. apply dg_ext. intro x. apply brR_sum; assumption.
  Qed.

  Lemma retryA_BA_pre :
      assertion_restrict (assertion_restrict (A2_BA distill_op) bA) (b_not eqA) ⊨[Sig] mk_assertion (phiR_BA distill_op) (qsum (map fst (twoR_BA distill_op))).
  Proof.
    split; [| split].
    - exact (retryA_BA_cl distill_op).
    - intros s Hs. destruct (retryA_BA_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB.
      split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (retryA_BA_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. assert (Hk : k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_sumR_BA s k w0) in HY by auto. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      replace (dg d (Distill (Z.of_nat k) (Z.of_nat k) u0 w0)) with (dg d (Pgt k)); [apply lowner_refl |].
      apply dg_ext. intro x. rewrite Distill_eq by exact Hk.
      replace (u0 =? w0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hne). reflexivity.
  Qed.

  Lemma retryA_BA_eq : (PostR_BA_acc distill_op) ≡V[Sig] (PostR_BA_lt distill_op).
  Proof.
    intros s ρ _. rewrite !expectation_eq. cbn [classical_part quantum_part PostR_BA_acc PostR_BA_lt].
    rewrite holds_and.
    destruct (formula_holds Sig s (fdisj (map snd (twoR_BA distill_op)))) eqn:E1; [| reflexivity].
    destruct (formula_holds Sig s (ltn kA)) eqn:E2; [reflexivity |].
    cbn [andb].
    destruct (PostR_BA_out distill_op s E1 E2) as (zk & zk' & u & v & EkA & EkB & Hs & Hn' & EmA & EmB).
    cbn. rewrite EkA, EkB, EmA, EmB. cbn.
    replace (dg d (Distill zk zk' u v)) with (@Zero (2 ^ d) (2 ^ d)).
    - rewrite Mmult_0_l, trace_Zero. reflexivity.
    - rewrite <- (dg_zero d). apply dg_ext. intro x. symmetry. apply Distill_third_outZ; assumption.
  Qed.

  Lemma retryB_BA_pre :
      assertion_restrict (assertion_restrict (A4_BA distill_op) bB) (b_not eqB) ⊨[Sig] mk_assertion (phiRB distill_op) (qsum (map fst (twoRB distill_op))).
  Proof.
    split; [| split].
    - exact (retryB_BA_cl distill_op).
    - intros s Hs. destruct (retryB_BA_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (retryB_BA_facts distill_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia).
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      assert (Hk : S k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_sumRB s k u0 w0) in HY by auto. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      apply lowner_refl.
  Qed.

  Lemma post_wf : wf_assertion Sig dist_post.
  Proof. exact (id_effect d Sig). Qed.

  Lemma exit_entails : mk_assertion (f_and theta (term_formula distill)) qC ⊨[Sig] dist_post.
  Proof.
    split; [| split].
    - exact exit_cl.
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (exit_facts s Hs) as (zk & u0 & EkA & EkB & Hz0 & Hzn & EmA & EmB).
      cbn in HX, HY. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-. injection HY as <-.
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k. rewrite Ek.
      replace (dg d (Distill (Z.of_nat k) (Z.of_nat k) u0 u0)) with (I (2 ^ d)); [apply lowner_refl |].
      rewrite <- (dg_one d). apply dg_ext. intro x. rewrite Distill_eq by lia. rewrite Z.eqb_refl. reflexivity.
  Qed.

  (** ****************************************************************** **)
  (** * Part 8 — Theorem 6.3, first triple                                **)
  (** ****************************************************************** **)

  (** The derivation of Part 6 with C = Distill. **)
  Lemma distill_derivable_tot : Sig ⊢ Tot {{ dist_pre }} distill {{ dist_post }}.
  Proof.
    apply (derivable_tot distill_op distill_sym_effect dist_pre dist_post);
      first [ exact post_wf | exact pre_to_sum | exact sum_effect
            | exact retryA_AB_pre | exact retryA_AB_eq | exact retryB_AB_pre
            | exact retryA_BA_pre | exact retryA_BA_eq | exact retryB_BA_pre | exact exit_entails ].
  Qed.

  (** Theorem 6.3 (first triple), by Theorem 5.1 (2): from E_n^pass, every
      computation terminates with probability one, and the mass of E_n^pass
      is found in branches where both parties accept the same attempt
      below n. **)
  Theorem distillation_pass : Sig ⊨ₜ {{ dist_pre }} distill {{ dist_post }}.
  Proof.
    exact (soundness_tot d Sig dist_wf_interp dist_standard_rels dist_pre dist_post distill
             dist_well_formed dist_separated distill_derivable_tot).
  Qed.

End Distill.
