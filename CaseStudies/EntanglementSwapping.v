(** * Entanglement swapping — the second case study (Section 6.2).

    Charlie holds C_A and C_B, Alice holds A and Bob holds B; (A, C_A) and
    (B, C_B) are two shared EPR pairs.  Charlie measures his two qubits in
    the Bell basis and sends m1 to Alice over c_A and m2 to Bob over c_B,
    in either order; each receiver applies its Pauli correction as soon as
    its bit arrives.  At the end A and B, which never met, share an EPR
    pair.

           Charlie                          Alice                 Bob
      ──────────────────────────────   ─────────────────    ─────────────────
      CNOT[CA, CB]; H[CA];             pA := 0;             pB := 0;
      m1 := M[CA]; m2 := M[CB];        do pA = 0; cA?i →    do pB = 0; cB?j →
      dCA := false; dCB := false;         if i = 1 then        if j = 1 then
      do ¬dCA; cA!m1 → dCA := true         Z[A] fi;             X[B] fi;
       □ ¬dCB; cB!m2 → dCB := true        pA := 1              pB := 1
      od                               od                   od

    This is the program SwapProgram of Figure 6(b).  The file proves, in the
    proof system of Figure 4,
        ⊢ {(true, |Φ⁺⟩_{A C_A} |Φ⁺⟩_{B C_B})} Swap {(true, |Φ⁺⟩_{AB})}
    and then, by Theorem 5.1, that the triple is valid, for partial and
    finally for total correctness (Theorem 6.2), the last theorem of the
    file.

    Shape of the derivation, as for teleportation.  The qubits are ordered
    A, B, C_A, C_B, so the postcondition is EPR ⊗ I ⊗ I.  The invariant of
    the main loops is (θ, C) with C = Corr(pz, px) ⊗ I ⊗ I, where
    Corr(u, v) = (Z^u ⊗ X^v)† EPR (Z^u ⊗ X^v) is "the EPR pair on AB with
    the corrections Z^u on A and X^v on B still pending", pz and px read
    from the completion bits pA, pB and the outcomes m1, m2; θ says that the
    outcomes are bits, that pA, pB are bits, and that the sent flags agree
    with the completion bits.  The initialization block is derived through
    Meas with auxiliary outcome variables, Aux-Subst and Branch-Accum, and
    the one matrix fact is the completeness of Charlie's Bell measurement
    (CaseStudies/SwapComplete.v).  Unlike teleportation the two Paulis act
    on different qubits, so they commute and no sign is chased. **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia.
From QuantumLib Require Import Matrix Quantum Pad.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
From Locqhl.CaseStudies Require Import Common.
From Locqhl.CaseStudies Require SwapComplete.
Import ListNotations.
Open Scope com_scope.
Open Scope proc_scope.
Local Open Scope nat_scope.

(** ****************************************************************** **)
(** * Part 1 — The protocol                                            **)
(** ****************************************************************** **)

(** ** Names **)

(** Quantum variables, in the order of the register: Alice's A, Bob's B,
    Charlie's C_A and C_B. **)
Definition A  : qvar := qv_name 0.
Definition B  : qvar := qv_name 1.
Definition CA : qvar := qv_name 2.
Definition CB : qvar := qv_name 3.
Definition qA  : reg := r_qvar A.
Definition qB  : reg := r_qvar B.
Definition qCA : reg := r_qvar CA.
Definition qCB : reg := r_qvar CB.

(** Classical variables: Charlie's outcomes m1, m2 and sent flags dCA, dCB;
    Alice's received bit i and completion bit pA; Bob's j and pB. **)
Definition m1  : var := 0.
Definition m2  : var := 1.
Definition i   : var := 2.
Definition j   : var := 3.
Definition dCA : var := 4.
Definition dCB : var := 5.
Definition pA  : var := 6.
Definition pB  : var := 7.

(** Channels: c_A carries m1 to Alice, c_B carries m2 to Bob. **)
Definition cA : chan := 0.
Definition cB : chan := 1.

(** Gate and measurement symbols. **)
Definition CNOT : usym := 0.
Definition H    : usym := 1.
Definition Z    : usym := 2.
Definition X    : usym := 3.
Definition Meas : msym := 0.

(** ** The program **)

Definition fixZ : lblock := <{ if (b_eq (e_var i) (e_nat 1)) then Z @ [qA] else skip fi }>.
Definition fixX : lblock := <{ if (b_eq (e_var j) (e_nat 1)) then X @ [qB] else skip fi }>.

Definition charlie : gproc :=
  <{ CNOT @ [qCA; qCB] ; H @ [qCA] ;
     m1 <- Meas @ [qCA] ; m2 <- Meas @ [qCB] ;
     dCA := e_false ; dCB := e_false }>
  ⨾ [ b_not (b_var dCA) ;; cA ‼ e_var m1 ⟶ <{ dCA := e_true }> ;
      b_not (b_var dCB) ;; cB ‼ e_var m2 ⟶ <{ dCB := e_true }> ].

Definition alice : gproc :=
  <{ pA := (e_nat 0) }>
  ⨾ [ b_eq (e_var pA) (e_nat 0) ;; cA ⁇ i ⟶ <{ fixZ ; pA := (e_nat 1) }> ].

Definition bob : gproc :=
  <{ pB := (e_nat 0) }>
  ⨾ [ b_eq (e_var pB) (e_nat 0) ;; cB ⁇ j ⟶ <{ fixX ; pB := (e_nat 1) }> ].

Definition swap : program := [charlie; alice; bob].

(** Named pieces of [swap], definitionally equal to its subterms. **)
Definition sendA : branch := b_not (b_var dCA) ;; cA ‼ e_var m1 ⟶ <{ dCA := e_true }>.
Definition sendB : branch := b_not (b_var dCB) ;; cB ‼ e_var m2 ⟶ <{ dCB := e_true }>.
Definition recvA : branch := b_eq (e_var pA) (e_nat 0) ;; cA ⁇ i ⟶ <{ fixZ ; pA := (e_nat 1) }>.
Definition recvB : branch := b_eq (e_var pB) (e_nat 0) ;; cB ⁇ j ⟶ <{ fixX ; pB := (e_nat 1) }>.

(** ****************************************************************** **)
(** * Part 2 — The structure Σ                                         **)
(** ****************************************************************** **)

(** Four qubits: A at position 0, B at 1, C_A at 2, C_B at 3. **)
Definition pos : qvar -> nat := name_pos 4.

Lemma pos_lt4 : forall u, (pos u < 4)%nat.
Proof. intro u. apply name_pos_lt. lia. Qed.

Local Open Scope matrix_scope.

(** The gates: CNOT on two distinct qubits, H, Z, X on one. **)
Definition swap_uu (U : usym) (vs : list val) (qs : list qvar) : Square (2 ^ 4) :=
  match U, qs with
  | 0, [a; b] => if pos a =? pos b then I (2 ^ 4) else pad_ctrl 4 (pos a) (pos b) σx
  | 1, [a]    => pad_u 4 (pos a) hadamard
  | 2, [a]    => pad_u 4 (pos a) σz
  | 3, [a]    => pad_u 4 (pos a) σx
  | _, _      => I (2 ^ 4)
  end.

(** The measurement symbol is the computational-basis measurement on one
    qubit, = and < are read standardly, and pending(dCA, dCB) counts the
    messages not yet sent (Common.v). **)
Definition Sig : interp 4 :=
  {| i_fn := std_fn; i_rl := std_rl; i_pos := pos; i_uu := swap_uu; i_mm := std_mm 4 pos |}.

(** ** Σ is as the paper assumes **)

Lemma swap_standard_rels : standard_rels Sig.
Proof. apply (std_rl_standard 4 Sig). reflexivity. Qed.

Lemma swap_gates_padded : forall U vs qs, padded 4 (swap_uu U vs qs) (map pos qs).
Proof.
  intros U vs qs. unfold swap_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; cbn [map];
    try (apply pd_I); try (apply pd_u; [auto with wf_db | left; reflexivity]).
  destruct (pos a =? pos b) eqn:E; [apply pd_I |].
  apply pd_ctrl; [auto with wf_db | apply Nat.eqb_neq; exact E | left; reflexivity | right; left; reflexivity].
Qed.

Lemma swap_wf_interp : wf_interp Sig.
Proof.
  apply (wf_interp_of 4 Sig); [| exact pos_lt4 | reflexivity | exact swap_gates_padded].
  intros U vs qs. simpl. unfold swap_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; simpl;
    try apply id_unitary;
    try (apply (pad_u_unitary 4); [apply pos_lt4 | first [apply H_unitary | apply σz_unitary | apply σx_unitary]]).
  destruct (pos a =? pos b) eqn:E; [apply id_unitary |].
  apply (pad_ctrl_unitary 4); [apply Nat.eqb_neq; exact E | apply pos_lt4 | apply pos_lt4 | apply σx_unitary].
Qed.

(** ** The program is well formed, and Σ separates its processes **)

Lemma swap_well_formed : well_formed swap.
Proof. prove_well_formed swap. Qed.

Lemma swap_separated : separated Sig swap.
Proof. prove_separated swap. Qed.

(** ****************************************************************** **)
(** * Part 3 — The specification                                       **)
(** ****************************************************************** **)

(** The matrices are SwapComplete.v's: EPR = |Φ⁺⟩⟨Φ⁺| on AB, the two
    pre-shared pairs Psi0 = |Φ⁺⟩_{A C_A} |Φ⁺⟩_{B C_B} in the order
    A, B, C_A, C_B, Charlie's unitary UC = H[C_A] CNOT[C_A, C_B], and the
    frame Corr(u, v) = (Z^u ⊗ X^v)† EPR (Z^u ⊗ X^v). **)
(* They are used qualified, and stay folded under [cbn]; the lemmas about
   them unfold what they need. *)
Local Arguments SwapComplete.Corr : simpl never.
Local Arguments SwapComplete.ZX : simpl never.
Local Arguments SwapComplete.EPR : simpl never.
Local Arguments SwapComplete.Psi0 : simpl never.
Local Arguments SwapComplete.UC : simpl never.

#[local] Hint Resolve SwapComplete.WF_Corr SwapComplete.WF_EPR SwapComplete.WF_ZX
                      SwapComplete.WF_Psi0 SwapComplete.WF_UC SwapComplete.WF_Sblk : wf_db.

(** Every assertion of this case study is an AB operator padded with I on
    Charlie's qubits; it is an effect when the AB operator is a projector. **)
Lemma is_effect_ab : forall C : Square 4,
    WF_Matrix C -> C † = C -> C × C = C -> is_effect (dim := 4) (C ⊗ I 2 ⊗ I 2).
Proof.
  intros C WC Hh Hi. apply herm_idem_effect;
    [apply SwapComplete.WF_ab | apply SwapComplete.ab_herm | apply SwapComplete.ab_idem]; assumption.
Qed.

Lemma is_effect_corr : forall u v, is_effect (dim := 4) (SwapComplete.Corr u v ⊗ I 2 ⊗ I 2).
Proof.
  intros u v. apply is_effect_ab; auto using SwapComplete.WF_Corr, SwapComplete.Corr_herm,
                                             SwapComplete.Corr_idem.
Qed.

Lemma is_effect_epr : is_effect (dim := 4) (SwapComplete.EPR ⊗ I 2 ⊗ I 2).
Proof. apply is_effect_ab; auto using SwapComplete.WF_EPR, SwapComplete.EPR_herm, SwapComplete.EPR_idem. Qed.

(** ** Conjugation by the corrections and by Charlie's gates **)

(** A gate on A, resp. on B, conjugates the AB operator. **)
Lemma padA_dual : forall (M : Square 2) (C : Square 4),
    WF_Matrix M -> WF_Matrix C ->
    dual (pad_u 4 0 M) (C ⊗ I 2 ⊗ I 2) = ((M ⊗ I 2) † × C × (M ⊗ I 2)) ⊗ I 2 ⊗ I 2.
Proof. intros M C WM WC. exact (SwapComplete.padA_conj M C WM WC). Qed.

Lemma padB_dual : forall (M : Square 2) (C : Square 4),
    WF_Matrix M -> WF_Matrix C ->
    dual (pad_u 4 1 M) (C ⊗ I 2 ⊗ I 2) = ((I 2 ⊗ M) † × C × (I 2 ⊗ M)) ⊗ I 2 ⊗ I 2.
Proof. intros M C WM WC. exact (SwapComplete.padB_conj M C WM WC). Qed.

(** The four branch preconditions the rules produce, in matrix form:
    CNOT and H conjugated in, then the two outcome projectors on C_A, C_B. **)
Lemma chain : forall (P Q : Square 2) (C : Square 4),
    WF_Matrix P -> WF_Matrix Q -> WF_Matrix C ->
    P † = P -> P × P = P -> Q † = Q -> Q × Q = Q ->
    dual (pad_ctrl 4 2 3 σx)
      (dual (pad_u 4 2 hadamard)
         (dual (pad_u 4 2 P) (dual (pad_u 4 3 Q) (C ⊗ I 2 ⊗ I 2))))
    = SwapComplete.UC † × (C ⊗ P ⊗ Q) × SwapComplete.UC.
Proof.
  intros P Q C WFP WFQ WFC HPh HPi HQh HQi.
  exact (SwapComplete.chain_eq P Q C WFP WFQ WFC HPh HPi HQh HQi).
Qed.

(** ** Pre- and postcondition (Theorem 6.2) **)

Definition swap_pre : assertion 4 :=
  mk_assertion f_true (q_sym (fun _ => Some (SwapComplete.Psi0 × SwapComplete.Psi0 †)) []).

Definition qAB : qpred 4 := q_sym (fun _ => Some (SwapComplete.EPR ⊗ I 2 ⊗ I 2)) [].

Definition swap_post : assertion 4 := mk_assertion f_true qAB.

(** ** The invariant of the main loops **)

(** C = Corr(pz, px) ⊗ I ⊗ I, a symbol with the parameters pA, pB, m1, m2:
    the Z correction is pending while pA ≠ 1, the X correction while
    pB ≠ 1. **)
Definition corr_op (vs : list val) : option (Square (2 ^ 4)) :=
  Some (SwapComplete.Corr (pendi (nth 0 vs dflt) (nth 2 vs dflt))
             (pendi (nth 1 vs dflt) (nth 3 vs dflt)) ⊗ I 2 ⊗ I 2).

Definition qC : qpred 4 := q_sym corr_op [e_var pA; e_var pB; e_var m1; e_var m2].

Lemma corr_sym_effect : forall es, is_qpred Sig (q_sym corr_op es).
Proof. intros es s M HM. cbn in HM. injection HM as <-. apply is_effect_corr. Qed.

Lemma qC_effect : is_qpred Sig qC.
Proof. apply corr_sym_effect. Qed.

(** The bookkeeping part of θ: pA and pB are bits, and each sent flag
    agrees with the completion bit of its receiver. **)
Definition bv (x : var) : formula := f_bexp (b_var x).
Definition is1 (x : var) : formula := f_eq (e_var x) (e_nat 1).
Definition isbit (x : var) : formula := f_or (f_eq (e_var x) (e_nat 0)) (is1 x).
Definition flags_ok : formula :=
  f_and (f_and (f_iff (bv dCA) (is1 pA)) (f_iff (bv dCB) (is1 pB)))
        (f_and (isbit pA) (isbit pB)).

(** The auxiliary outcome variables of Meas. **)
Definition y1 : var := 8.
Definition y2 : var := 9.

(** The classical part the Meas rule produces, with the bookkeeping. **)
Definition chi (u v : expr) : formula :=
  f_and (f_and (f_and f_true (f_eq (e_var m1) u)) (f_eq (e_var m2) v)) flags_ok.

(** The precondition of the initialization block for symbolic outcomes
    y1, y2: CNOT and H conjugated in, the two outcome projectors, and C
    with the completion bits 0 and the outcomes y1, y2. **)
Definition Apre : qpred 4 :=
  q_gate CNOT [] [qCA; qCB]
    (q_gate H [] [qCA]
       (q_meas Meas (e_var y1) [qCA]
          (q_meas Meas (e_var y2) [qCB]
             (q_sym corr_op [e_nat 0; e_nat 0; e_var y1; e_var y2])))).

Definition at_uv (Q : assertion 4) (u v : BinInt.Z) : assertion 4 :=
  assertion_subst (assertion_subst Q y1 (e_int u)) y2 (e_int v).

Definition br (u v : BinInt.Z) : qpred 4 * formula :=
  (quantum_part (at_uv (mk_assertion f_true Apre) u v),
   classical_part (at_uv (mk_assertion (chi (e_var y1) (e_var y2)) qC) u v)).

Definition four : list (qpred 4 * formula) := [br 0 0; br 0 1; br 1 0; br 1 1].

Definition theta : formula := fdisj (map snd four).

Definition Inv : assertion 4 := mk_assertion theta qC.

(** ** The branch preconditions, as matrices **)

Lemma denote_br : forall s u v,
    (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
    qpred_denote Sig s (fst (br u v))
    = Some (SwapComplete.UC † × (SwapComplete.Corr (bit (v_int u)) (bit (v_int v)) ⊗ Pi (bit (v_int u)) ⊗ Pi (bit (v_int v))) × SwapComplete.UC).
Proof.
  intros s u v Hu Hv.
  destruct Hu as [-> | ->]; destruct Hv as [-> | ->]; cbn; f_equal;
    apply chain; auto using braket0_herm, braket1_herm, braket0_idem, braket1_idem with wf_db.
Qed.

(** The sum of the four, in the shape of [SwapComplete.swap_completeness]. **)
Definition Ssum : Square (2 ^ 4) :=
  SwapComplete.UC † × (SwapComplete.Corr 0 0 ⊗ Pi 0 ⊗ Pi 0) × SwapComplete.UC
  .+ (SwapComplete.UC † × (SwapComplete.Corr 0 1 ⊗ Pi 0 ⊗ Pi 1) × SwapComplete.UC
  .+ (SwapComplete.UC † × (SwapComplete.Corr 1 0 ⊗ Pi 1 ⊗ Pi 0) × SwapComplete.UC
  .+ SwapComplete.UC † × (SwapComplete.Corr 1 1 ⊗ Pi 1 ⊗ Pi 1) × SwapComplete.UC)).

Lemma denote_sum : forall s, qpred_denote Sig s (qsum (map fst four)) = Some Ssum.
Proof.
  intro s.
  change (qsum (map fst four))
    with (q_add (fst (br 0 0)) (q_add (fst (br 0 1)) (q_add (fst (br 1 0)) (q_add (fst (br 1 1)) q_zero)))).
  cbn [qpred_denote].
  rewrite (denote_br s 0 0), (denote_br s 0 1), (denote_br s 1 0), (denote_br s 1 1) by auto.
  f_equal. rewrite Mplus_0_r. reflexivity.
Qed.

(** The sum is the projector UC† S UC, S the block projector of
    SwapComplete.v. **)
Lemma Ssum_eq : Ssum = SwapComplete.UC † × SwapComplete.Sblk × SwapComplete.UC.
Proof.
  unfold Ssum, SwapComplete.Sblk, SwapComplete.blk.
  rewrite <- !(kron_assoc (SwapComplete.Corr _ _) (Pi _) (Pi _)) by auto with wf_db.
  restore_dims.
  rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r.
  rewrite !Mplus_assoc. reflexivity.
Qed.

Lemma proj_effect : is_effect (dim := 4) Ssum.
Proof.
  rewrite Ssum_eq. apply herm_idem_effect.
  - auto with wf_db.
  - rewrite !Mmult_adjoint, adjoint_involutive, SwapComplete.Sblk_herm, !Mmult_assoc. reflexivity.
  - rewrite !Mmult_assoc, <- (Mmult_assoc SwapComplete.UC), SwapComplete.UC_flip, Mmult_1_l by auto with wf_db.
    rewrite <- (Mmult_assoc SwapComplete.Sblk), SwapComplete.Sblk_idem. reflexivity.
Qed.

Lemma sum_effect : is_qpred Sig (qsum (map fst four)).
Proof. intros s M HM. rewrite denote_sum in HM. injection HM as <-. exact proj_effect. Qed.

(** The mathematical content of entanglement swapping: completeness of
    Charlie's Bell measurement, Psi0 Psi0† ⊑ UC† S UC (SwapComplete.v). **)
Lemma bell : SwapComplete.Psi0 × SwapComplete.Psi0 † ⊑ Ssum.
Proof. exact SwapComplete.swap_completeness. Qed.

(** ****************************************************************** **)
(** * Part 4 — The assertions of the derivation, and its side conditions **)
(** ****************************************************************** **)

(** The derivation (Part 5) consists of rule applications only; every
    premise that is not a triple is discharged here, by name. **)

(** ** Formation: the assertions the rules produce denote effects **)
Ltac wf_q :=
  unfold wf_assertion;
  cbn [quantum_part pre_unitary pre_meas post_meas assertion_subst assertion_restrict
       qpred_subst expr_subst reg_subst map Nat.eqb];
  repeat (first [apply is_qpred_gate | apply is_qpred_meas]; [exact swap_wf_interp |]);
  apply corr_sym_effect.

(** ** The assertions of the initialization block, for symbolic outcomes y1, y2 **)

(** After the block: (χ(y1, y2), C). **)
Definition Post0 : assertion 4 := mk_assertion (chi (e_var y1) (e_var y2)) qC.

(** The Meas postconditions of m2 := M[CB] (without the bookkeeping
    conjunct, C read at pA = pB = 0) and of m1 := M[CA]. **)
Definition Gm : assertion 4 :=
  mk_assertion (f_and f_true (f_eq (e_var m1) (e_var y1)))
               (q_sym corr_op [e_nat 0; e_nat 0; e_var m1; e_var m2]).

Definition G1 : assertion 4 :=
  mk_assertion f_true
    (q_meas Meas (e_var y2) [qCB] (q_sym corr_op [e_nat 0; e_nat 0; e_var m1; e_var y2])).

(** Reading S_init = CNOT[CA,CB]; H[CA]; m1 := M[CA]; m2 := M[CB];
    dCA := false; dCB := false; pA := 0; pB := 0 forwards, the assertion
    before each command: **)
Definition I_H     : assertion 4 := pre_unitary (pre_meas G1 m1 y1 Meas [qCA]) H [] [qCA].
Definition I_meas1 : assertion 4 := pre_meas G1 m1 y1 Meas [qCA].
Definition I_meas2 : assertion 4 := pre_meas Gm m2 y2 Meas [qCB].
Definition I_pB    : assertion 4 := assertion_subst Post0 pB (e_nat 0).
Definition I_pA    : assertion 4 := assertion_subst I_pB pA (e_nat 0).
Definition I_dCB   : assertion 4 := assertion_subst I_pA dCB e_false.
Definition I_dCA   : assertion 4 := assertion_subst I_dCB dCA e_false.

Lemma Apre_pre : mk_assertion f_true Apre = pre_unitary I_H CNOT [] [qCA; qCB].
Proof. reflexivity. Qed.

(** ** The assertions of the communication bodies **)

(** The invariant with a completion bit read as 1 (set at the end of the
    body), and the assertion before the conditional correction: the
    received bit equals the outcome and the bit is still not 1, so C still
    carries the pending correction. **)
Definition Inv1 : assertion 4 := assertion_subst Inv pA (e_nat 1).
Definition GifZ : assertion 4 :=
  mk_assertion (f_and (classical_part Inv1) (f_and (f_eq (e_var i) (e_var m1)) (f_not (is1 pA)))) qC.
Definition GifZ_d : assertion 4 := assertion_subst GifZ dCA e_true.

Definition Inv2 : assertion 4 := assertion_subst Inv pB (e_nat 1).
Definition GifX : assertion 4 :=
  mk_assertion (f_and (classical_part Inv2) (f_and (f_eq (e_var j) (e_var m2)) (f_not (is1 pB)))) qC.
Definition GifX_d : assertion 4 := assertion_subst GifX dCB e_true.

(** ** The assertions of the bound-function premises **)

(** The bound t = pending(dCA, dCB), the number of messages still to
    send, and the fresh integer variable ξ. **)
Definition t_pend : expr := e_app pending [e_var dCA; e_var dCB].
Definition xi : var := 10.

Definition Bpost : assertion 4 := mk_assertion (f_bexp (b_lt t_pend (e_var xi))) q_id.
Definition B_pA  : assertion 4 := mk_assertion (formula_subst (classical_part Bpost) pA (e_nat 1)) q_id.
Definition B_dCA : assertion 4 := assertion_subst B_pA dCA e_true.
Definition B_pB  : assertion 4 := mk_assertion (formula_subst (classical_part Bpost) pB (e_nat 1)) q_id.
Definition B_dCB : assertion 4 := assertion_subst B_pB dCB e_true.

Ltac wf_id :=
  unfold wf_assertion;
  cbn [quantum_part assertion_subst assertion_restrict pre_unitary qpred_subst Bpost B_pA B_pB];
  try (apply is_qpred_gate; [exact swap_wf_interp |]); exact (id_effect 4 Sig).

(** ** Side conditions of Meas and Aux-Subst: fresh variables **)

Lemma y1_fresh : ~ In y1 (assertion_vars G1).
Proof. vm_compute. intuition congruence. Qed.

Lemma y2_fresh : ~ In y2 (assertion_vars Gm).
Proof. vm_compute. intuition congruence. Qed.

Lemma y1_aux : ~ In y1 (lblock_read (init_block swap) ++ lblock_change (init_block swap)).
Proof. vm_compute. intuition congruence. Qed.

Lemma y2_aux : ~ In y2 (lblock_read (init_block swap) ++ lblock_change (init_block swap)).
Proof. vm_compute. intuition congruence. Qed.

Lemma xi_fresh : ~ In xi (formula_vars theta ++ expr_vars t_pend ++ program_cv swap).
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
    intros s [H1 H2]; unfold holds in H1, H2; cbn in H1, H2;
    repeat match goal with Hx : andb _ _ = true |- _ => apply andb_true_iff in Hx; destruct Hx end;
    match goal with
    | Ha : val_eqb ?v (v_int ?a) = true, Hb : val_eqb ?v (v_int ?b) = true |- _ =>
        pose proof (val_eqb_int_inj _ _ _ Ha Hb) as Hab; discriminate Hab
    end.
Qed.

(** ** The entailments of the Conseq steps **)

(** Step I: the bookkeeping conjunct holds once the flags are false and
    the completion bits 0. **)
Lemma meas2_to_flags : post_meas Gm m2 y2 ⊨[Sig] I_dCA.
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff. split; [exact Hs | reflexivity].
  - intros s _. split; intro Hd; exact Hd.
  - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** Step I: completeness of Charlie's Bell measurement, Psi0 ⊑ ∑ A_uv. **)
Lemma pre_to_sum : swap_pre ⊨[Sig] mk_assertion f_true (qsum (map fst four)).
Proof.
  split; [| split].
  - intros s Hs. exact Hs.
  - intros s _. split; intros _; eexists; [apply denote_sum | reflexivity].
  - intros s M N _ HM HN. cbn in HM. injection HM as <-. rewrite denote_sum in HN. injection HN as <-.
    exact bell.
Qed.

Local Arguments pendi : simpl never.
Local Arguments bit : simpl never.

(** Step II: with i = m1 = 1 the pending Z is Z† C Z; with i = 0 nothing is
    pending (and the same for X on B). **)
Lemma Z_fires : assertion_restrict GifZ (b_eq (e_var i) (e_nat 1)) ⊨[Sig] pre_unitary Inv1 Z [] [qA].
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hi1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Him HpA]. apply negb_true_iff in HpA.
    rewrite (pendi_unset _ _ HpA), pendi_one.
    rewrite (bit_1 (s m1)) by (rewrite (val_eqb_bit _ _ Him); exact Hi1).
    rewrite padA_dual by auto with wf_db.
    rewrite <- (SwapComplete.corr_Z 1 _ eq_refl). apply lowner_refl.
Qed.

Lemma Z_skipped : assertion_restrict GifZ (b_not (b_eq (e_var i) (e_nat 1))) ⊨[Sig] Inv1.
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hi1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Him HpA]. apply negb_true_iff in HpA. apply negb_true_iff in Hi1.
    rewrite (pendi_unset _ _ HpA), pendi_one.
    rewrite (bit_0 (s m1)) by (rewrite (val_eqb_bit _ _ Him); exact Hi1).
    apply lowner_refl.
Qed.

(** X on B undoes a pending X, whatever the pending Z. **)
Lemma corr_X' : forall u, SwapComplete.Corr u 1 = (I 2 ⊗ σx) † × SwapComplete.Corr u 0 × (I 2 ⊗ σx).
Proof.
  intro u. unfold SwapComplete.Corr, SwapComplete.ZX. cbn [Nat.eqb].
  rewrite conj_merge. destruct (Nat.eqb u 1); restore_dims;
    rewrite kron_mixed_product, Mmult_1_r, Mmult_1_l by auto with wf_db; reflexivity.
Qed.

Lemma X_fires : assertion_restrict GifX (b_eq (e_var j) (e_nat 1)) ⊨[Sig] pre_unitary Inv2 X [] [qB].
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hj1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Hjm HpB]. apply negb_true_iff in HpB.
    rewrite (pendi_unset _ _ HpB), pendi_one.
    rewrite (bit_1 (s m2)) by (rewrite (val_eqb_bit _ _ Hjm); exact Hj1).
    rewrite padB_dual by auto with wf_db. rewrite <- corr_X'. apply lowner_refl.
Qed.

Lemma X_skipped : assertion_restrict GifX (b_not (b_eq (e_var j) (e_nat 1))) ⊨[Sig] Inv2.
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hj1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Hjm HpB]. apply negb_true_iff in HpB. apply negb_true_iff in Hj1.
    rewrite (pendi_unset _ _ HpB), pendi_one.
    rewrite (bit_0 (s m2)) by (rewrite (val_eqb_bit _ _ Hjm); exact Hj1).
    apply lowner_refl.
Qed.

(** Step III: the guard θ ∧ ¬dCA ∧ pA = 0 gives the assertion before the
    body (θ says in particular that m1 is an integer). **)
Lemma theta_ints : forall s, formula_holds Sig s theta = true ->
    (exists u, val_eqb (s m1) (v_int u) = true) /\ (exists v, val_eqb (s m2) (v_int v) = true).
Proof.
  intros s Hs. cbn in Hs. rewrite !orb_true_iff, !andb_true_iff in Hs.
  destruct Hs as [[[Hm Hm'] _] | [[[Hm Hm'] _] | [[[Hm Hm'] _] | [[[Hm Hm'] _] | Hf]]]];
    try discriminate Hf; split; eexists; eassumption.
Qed.

Lemma guard_to_GifZ :
    mk_assertion (pair_guard theta sendA recvA) qC ⊨[Sig] assertion_subst GifZ_d i (e_var m1).
Proof.
  split; [| split].
  - intros s Hs. unfold holds, pair_guard in Hs. cbn [formula_holds] in Hs.
    apply andb_true_iff in Hs as [Hθ Hg].
    destruct (theta_ints s Hθ) as [[u Hu] _].
    unfold holds. cbn in Hθ, Hg |- *.
    apply andb_true_iff in Hg as [_ HpA].
    apply andb_true_iff. split;
      [| apply andb_true_iff; split; [exact (val_eqb_self _ _ Hu) | apply negb_true_iff; exact (val_eqb_0_not_1 _ HpA)]].
    revert Hθ. rewrite !orb_true_iff, !andb_true_iff. tauto.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

Lemma guard_to_GifX :
    mk_assertion (pair_guard theta sendB recvB) qC ⊨[Sig] assertion_subst GifX_d j (e_var m2).
Proof.
  split; [| split].
  - intros s Hs. unfold holds, pair_guard in Hs. cbn [formula_holds] in Hs.
    apply andb_true_iff in Hs as [Hθ Hg].
    destruct (theta_ints s Hθ) as [_ [v Hv]].
    unfold holds. cbn in Hθ, Hg |- *.
    apply andb_true_iff in Hg as [_ HpB].
    apply andb_true_iff. split;
      [| apply andb_true_iff; split; [exact (val_eqb_self _ _ Hv) | apply negb_true_iff; exact (val_eqb_0_not_1 _ HpB)]].
    revert Hθ. rewrite !orb_true_iff, !andb_true_iff. tauto.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** Step III′: under ¬dCA the body's assignment dCA := true drops
    pending(dCA, dCB) below its old value ξ. **)
Lemma bound_guard_A :
    mk_assertion (f_and (pair_guard theta sendA recvA) (f_eq t_pend (e_var xi))) q_id
    ⊨[Sig] assertion_subst B_dCA i (e_var m1).
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
    apply andb_true_iff in Hg as [HdA _]. apply negb_true_iff in HdA.
    unfold flag in Hxi |- *. rewrite HdA in Hxi.
    destruct (s xi) as [| z |]; cbn in Hxi |- *; try discriminate.
    apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt.
    destruct (val_eqb (s dCB) (v_bool true)); lia.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

Lemma bound_guard_B :
    mk_assertion (f_and (pair_guard theta sendB recvB) (f_eq t_pend (e_var xi))) q_id
    ⊨[Sig] assertion_subst B_dCB j (e_var m2).
Proof.
  split; [| split].
  - intros s Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
    apply andb_true_iff in Hg as [HdB _]. apply negb_true_iff in HdB.
    unfold flag in Hxi |- *. rewrite HdB in Hxi.
    destruct (s xi) as [| z |]; cbn in Hxi |- *; try discriminate.
    apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt.
    destruct (val_eqb (s dCA) (v_bool true)); lia.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** Step V: at termination both completion bits are 1, so no correction is
    pending and C is EPR ⊗ I ⊗ I. **)
Lemma post_effect : wf_assertion Sig swap_post.
Proof. intros s M HM. cbn in HM. injection HM as <-. exact is_effect_epr. Qed.

Lemma final_entails : mk_assertion (f_and theta (term_formula swap)) qC ⊨[Sig] swap_post.
Proof.
  split; [| split].
  - intros s _. reflexivity.
  - intros s _. split; intros _; eexists; cbn; reflexivity.
  - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hθ Ht]. rewrite !negb_involutive in Ht.
    apply andb_true_iff in Ht as [HdA Ht]. apply andb_true_iff in Ht as [HdB Ht].
    assert (HpA : val_eqb (s pA) (v_int 1) = true /\ val_eqb (s pB) (v_int 1) = true).
    { rewrite !orb_true_iff, !andb_true_iff in Hθ.
      destruct Hθ as [[_ [[[Ha _] [Hb _]] _]] | [[_ [[[Ha _] [Hb _]] _]] | [[_ [[[Ha _] [Hb _]] _]]
                     | [[_ [[[Ha _] [Hb _]] _]] | Hf]]]];
        try discriminate Hf; rewrite HdA in Ha; rewrite HdB in Hb; split; assumption. }
    destruct HpA as [HpA HpB].
    rewrite (pendi_set _ _ HpA), (pendi_set _ _ HpB), (SwapComplete.corr_noX 0 eq_refl). apply lowner_refl.
Qed.

(** ** The matching pairs, and the remaining side conditions of
    Distributed-tot **)

Lemma swap_pairs : forall k l bra brb x e,
    matching_pair swap k l bra brb x e ->
    (bra = sendA /\ brb = recvA /\ x = i /\ e = e_var m1)
    \/ (bra = sendB /\ brb = recvB /\ x = j /\ e = e_var m2).
Proof. enum_pairs swap. Qed.

Lemma mp_A : matching_pair swap 0 1 sendA recvA i (e_var m1).
Proof. apply (mk_matching_pair swap 0 1 charlie alice 0 0); reflexivity || lia. Qed.

Lemma mp_B : matching_pair swap 0 2 sendB recvB j (e_var m2).
Proof. apply (mk_matching_pair swap 0 2 charlie bob 1 0); reflexivity || lia. Qed.

(** θ → t ≥ 0. **)
Lemma t_pend_int : forall s, holds Sig s theta -> exists z, eval Sig s t_pend = v_int z /\ (0 <= z)%Z.
Proof.
  intros s _. eexists. split; [reflexivity |]. cbn. unfold flag.
  destruct (val_eqb (s dCA) (v_bool true)), (val_eqb (s dCB) (v_bool true)); lia.
Qed.

(** θ says that the flags agree with the completion bits, which are bits. **)
Lemma theta_flags : forall s, formula_holds Sig s theta = true ->
    (val_eqb (s dCA) (v_bool true) = val_eqb (s pA) (v_int 1)
     /\ val_eqb (s dCB) (v_bool true) = val_eqb (s pB) (v_int 1))
    /\ ((val_eqb (s pA) (v_int 0) = true \/ val_eqb (s pA) (v_int 1) = true)
        /\ (val_eqb (s pB) (v_int 0) = true \/ val_eqb (s pB) (v_int 1) = true)).
Proof.
  intros s Hs. cbn in Hs. rewrite !orb_true_iff, !andb_true_iff in Hs.
  destruct Hs as [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]]
                 | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | Hz]]]];
    try discriminate Hz;
    (split; [split; apply implb_both; assumption | split; [revert He | revert Hf]; rewrite orb_true_iff; tauto]).
Qed.

(** θ ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM. **)
Lemma term_when_blocked : forall s,
    holds Sig s theta -> no_pair_enabled Sig swap s -> holds Sig s (term_formula swap).
Proof.
  intros s Hθ Hnp.
  pose proof (Hnp 0 1 sendA recvA i (e_var m1) mp_A) as H1.
  pose proof (Hnp 0 2 sendB recvB j (e_var m2) mp_B) as H2.
  destruct (theta_flags s Hθ) as [[HF1 HF2] [HbA HbB]].
  pose proof (bit_not1_0 _ HbA) as HbA'. pose proof (bit_not1_0 _ HbB) as HbB'. clear HbA HbB.
  unfold holds in *. cbn in H1, H2 |- *. rewrite !negb_involutive.
  revert H1 H2 HF1 HF2 HbA' HbB'.
  destruct (val_eqb (s dCA) (v_bool true)), (val_eqb (s dCB) (v_bool true)),
           (val_eqb (s pA) (v_int 1)) eqn:EA, (val_eqb (s pB) (v_int 1)) eqn:EB;
    cbn; intros H1 H2 HF1 HF2 HbA' HbB'; try discriminate;
    try rewrite (val_eqb_int_ne _ 1 0 one_ne_zero EA);
    try rewrite (val_eqb_int_ne _ 1 0 one_ne_zero EB);
    cbn; try reflexivity;
    exfalso;
    first [ apply H1; split; [reflexivity | exact (HbA' eq_refl)]
          | apply H2; split; [reflexivity | exact (HbB' eq_refl)] ].
Qed.

(** ****************************************************************** **)
(** * Part 5 — The derivation (Figure 9)                               **)
(** ****************************************************************** **)

(** From here on every step is a rule of Figure 4, in the order of the
    paper's derivation for entanglement swapping (Fig. 9). **)

(** ** Step I — Initialization

      ⊢ {(true, F_CNOT(F_H(F_M(y1)(F_M(y2)(C[0, 0, y1, y2])))))}
          CNOT[CA,CB]; H[CA]; m1 := M[CA]; m2 := M[CB];
          dCA := false; dCB := false; pA := 0; pB := 0
        {(χ(y1, y2), C)}                        (Unitary, Unitary, Meas, Meas + Conseq, Assign ×4, Seq)
      ───────────────────────────────────────── (Aux-Subst, y1 := u, y2 := v)
      ⊢ {(true, A_uv)} S_init {(χ_uv, C)}
      ───────────────────────────────────────── (Branch-Accum over the four pairs)
      ⊢ {(true, ∑_uv A_uv)} S_init {(⋁_uv χ_uv, C)}
      ───────────────────────────────────────── (Conseq, Psi0 ⊑ ∑_uv A_uv: SwapComplete.v)
      ⊢ {(true, |Φ⁺⟩_{A CA} |Φ⁺⟩_{B CB})} S_init {(θ, C)}                                     **)

Lemma step_I_sym : Sig ⊢ {{ mk_assertion f_true Apre }} init_block swap {{ Post0 }}.
Proof.
  change (init_block swap) with (l_seq (p_init charlie) (l_seq (p_init alice) (p_init bob))).
  unfold charlie, alice, bob. cbn [p_init]. rewrite Apre_pre.
  apply (Seq Sig _ I_pA Post0).
  - (* Charlie: CNOT[CA,CB] ; H[CA] ; m1 := M[CA] ; m2 := M[CB] ; dCA := false ; dCB := false *)
    apply (Seq Sig _ I_H I_pA).     { apply (Unitary Sig I_H CNOT [] [qCA; qCB]). wf_q. }
    apply (Seq Sig _ I_meas1 I_pA). { apply (Unitary Sig I_meas1 H [] [qCA]). wf_q. }
    apply (Seq Sig _ I_meas2 I_pA). { apply (Rules.Meas Sig G1 m1 Meas [qCA] y1); [wf_q | exact y1_fresh | discriminate]. }
    apply (Seq Sig _ I_dCA I_pA).
    { apply (Conseq Sig I_meas2 I_meas2 (post_meas Gm m2 y2) I_dCA); [wf_q | apply entails_refl | | exact meas2_to_flags].
      apply (Rules.Meas Sig Gm m2 Meas [qCB] y2); [wf_q | exact y2_fresh | discriminate]. }
    apply (Seq Sig _ I_dCB I_pA).
    { apply (Assign Sig I_dCB dCA e_false). wf_q. }
    { apply (Assign Sig I_pA dCB e_false). wf_q. }
  - (* Alice ; Bob: pA := 0 ; pB := 0 *)
    apply (Seq Sig _ I_pB Post0).
    { apply (Assign Sig I_pB pA (e_nat 0)). wf_q. }
    { apply (Assign Sig Post0 pB (e_nat 0)). wf_q. }
Qed.

Lemma step_I_outcome : forall u v,
    Sig ⊢ {{ at_uv (mk_assertion f_true Apre) u v }} init_block swap {{ at_uv Post0 u v }}.
Proof.
  intros u v. unfold at_uv.
  apply (Aux_Subst Sig _ _ _ y2 (v_int v)); [exact y2_aux |].
  apply (Aux_Subst Sig _ _ _ y1 (v_int u)); [exact y1_aux |].
  exact step_I_sym.
Qed.

Lemma step_I_accum : Sig ⊢ {{ mk_assertion f_true (qsum (map fst four)) }} init_block swap {{ Inv }}.
Proof.
  apply (Branch_Accum Sig f_true qC (init_block swap) four); [| exact four_exclusive | exact sum_effect].
  intros Ai ψi Hin. cbn [four In] in Hin.
  destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]]; unfold br in Hin; injection Hin as <- <-;
    [exact (step_I_outcome 0 0) | exact (step_I_outcome 0 1) | exact (step_I_outcome 1 0) | exact (step_I_outcome 1 1)].
Qed.

Lemma step_I : Sig ⊢ {{ swap_pre }} init_block swap {{ Inv }}.
Proof.
  apply (Conseq Sig swap_pre (mk_assertion f_true (qsum (map fst four))) Inv Inv);
    [exact qC_effect | exact pre_to_sum | exact step_I_accum | apply entails_refl].
Qed.

(** ** Step II — Pauli corrections

      ⊢ {(φ ∧ i = 1, C)} Z[A] {(θ, C)[1/pA]}     (Conseq + Unitary)
      ⊢ {(φ ∧ i ≠ 1, C)} skip {(θ, C)[1/pA]}    (Conseq + Skip)
      ─────────────────────────────────────────── (If)
      ⊢ {(φ, C)} if i = 1 then Z[A] else skip fi {(θ, C)[1/pA]}
    with φ ≡ θ[1/pA] ∧ i = m1 ∧ pA ≠ 1, and the same for X[B] with j, pB. **)

Lemma step_II_Z : Sig ⊢ {{ GifZ }} fixZ {{ Inv1 }}.
Proof.
  unfold fixZ. apply If.
  - apply (Conseq Sig _ (pre_unitary Inv1 Z [] [qA]) Inv1 Inv1);
      [wf_q | exact Z_fires | apply (Unitary Sig Inv1 Z [] [qA]); wf_q | apply entails_refl].
  - apply (Conseq Sig _ Inv1 Inv1 Inv1);
      [wf_q | exact Z_skipped | apply (Skip Sig Inv1); wf_q | apply entails_refl].
Qed.

Lemma step_II_X : Sig ⊢ {{ GifX }} fixX {{ Inv2 }}.
Proof.
  unfold fixX. apply If.
  - apply (Conseq Sig _ (pre_unitary Inv2 X [] [qB]) Inv2 Inv2);
      [wf_q | exact X_fires | apply (Unitary Sig Inv2 X [] [qB]); wf_q | apply entails_refl].
  - apply (Conseq Sig _ Inv2 Inv2 Inv2);
      [wf_q | exact X_skipped | apply (Skip Sig Inv2); wf_q | apply entails_refl].
Qed.

(** ** Step III — Communication

      ⊢ {(θ ∧ ¬dCA ∧ pA = 0, C)}
          i := m1; dCA := true; if i = 1 then Z[A] else skip fi; pA := 1
        {(θ, C)}                               (Conseq, Assign, Assign, Step II, Assign, Seq)
    and the same for the cB rendezvous. **)

Lemma step_III_A :
    Sig ⊢ {{ mk_assertion (pair_guard theta sendA recvA) qC }} comm_block sendA recvA i (e_var m1) {{ Inv }}.
Proof.
  unfold comm_block, sendA, recvA. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst GifZ_d i (e_var m1)) Inv Inv);
    [exact qC_effect | exact guard_to_GifZ | | apply entails_refl].
  apply (Seq Sig _ GifZ_d Inv). { apply (Assign Sig GifZ_d i (e_var m1)). wf_q. }
  apply (Seq Sig _ GifZ Inv).   { apply (Assign Sig GifZ dCA e_true). wf_q. }
  apply (Seq Sig _ Inv1 Inv).   { exact step_II_Z. }
  apply (Assign Sig Inv pA (e_nat 1)). exact qC_effect.
Qed.

Lemma step_III_B :
    Sig ⊢ {{ mk_assertion (pair_guard theta sendB recvB) qC }} comm_block sendB recvB j (e_var m2) {{ Inv }}.
Proof.
  unfold comm_block, sendB, recvB. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst GifX_d j (e_var m2)) Inv Inv);
    [exact qC_effect | exact guard_to_GifX | | apply entails_refl].
  apply (Seq Sig _ GifX_d Inv). { apply (Assign Sig GifX_d j (e_var m2)). wf_q. }
  apply (Seq Sig _ GifX Inv).   { apply (Assign Sig GifX dCB e_true). wf_q. }
  apply (Seq Sig _ Inv2 Inv).   { exact step_II_X. }
  apply (Assign Sig Inv pB (e_nat 1)). exact qC_effect.
Qed.

Lemma step_III : forall k l bra brb x e, matching_pair swap k l bra brb x e ->
    Sig ⊢ {{ mk_assertion (pair_guard theta bra brb) qC }} comm_block bra brb x e {{ Inv }}.
Proof.
  intros k l bra brb x e Hm.
  destruct (swap_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
    [exact step_III_A | exact step_III_B].
Qed.

(** ** Step III′ — The bound-function premises of Distributed-tot

      ⊢ {(θ ∧ ¬dCA ∧ pA = 0 ∧ pending(dCA, dCB) = ξ, I)}
          i := m1; dCA := true; if i = 1 then Z[A] else skip fi; pA := 1
        {(pending(dCA, dCB) < ξ, I)}           (Conseq, Assign, Assign, If + Unitary/Skip, Assign, Seq) **)

Lemma step_III'_A :
    Sig ⊢ {{ mk_assertion (f_and (pair_guard theta sendA recvA) (f_eq t_pend (e_var xi))) q_id }}
          comm_block sendA recvA i (e_var m1) {{ Bpost }}.
Proof.
  unfold comm_block, sendA, recvA. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst B_dCA i (e_var m1)) Bpost Bpost);
    [wf_id | exact bound_guard_A | | apply entails_refl].
  apply (Seq Sig _ B_dCA Bpost). { apply (Assign Sig B_dCA i (e_var m1)). wf_id. }
  apply (Seq Sig _ B_pA Bpost).  { apply (Assign Sig B_pA dCA e_true). wf_id. }
  apply (Seq Sig _ B_pA Bpost).  { unfold fixZ. apply (fix_id 4 Sig swap_wf_interp). }
  apply (Assign Sig Bpost pA (e_nat 1)). wf_id.
Qed.

Lemma step_III'_B :
    Sig ⊢ {{ mk_assertion (f_and (pair_guard theta sendB recvB) (f_eq t_pend (e_var xi))) q_id }}
          comm_block sendB recvB j (e_var m2) {{ Bpost }}.
Proof.
  unfold comm_block, sendB, recvB. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst B_dCB j (e_var m2)) Bpost Bpost);
    [wf_id | exact bound_guard_B | | apply entails_refl].
  apply (Seq Sig _ B_dCB Bpost). { apply (Assign Sig B_dCB j (e_var m2)). wf_id. }
  apply (Seq Sig _ B_pB Bpost).  { apply (Assign Sig B_pB dCB e_true). wf_id. }
  apply (Seq Sig _ B_pB Bpost).  { unfold fixX. apply (fix_id 4 Sig swap_wf_interp). }
  apply (Assign Sig Bpost pB (e_nat 1)). wf_id.
Qed.

Lemma step_III' : forall k l bra brb x e, matching_pair swap k l bra brb x e ->
    Sig ⊢ {{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq t_pend (e_var xi))) q_id }}
          comm_block bra brb x e {{ Bpost }}.
Proof.
  intros k l bra brb x e Hm.
  destruct (swap_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
    [exact step_III'_A | exact step_III'_B].
Qed.

(** ** Step IV — Distributed / Distributed-tot

      Step I    Step III (every matching pair)
      ─────────────────────────────────────────── (Distributed)
      ⊢ {(true, Psi0)} Swap {(θ ∧ TERM, C)}

      Step I    θ → t ≥ 0    θ ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM    Step III    Step III′
      ───────────────────────────────────────────────────────────────── (Distributed-tot)
      ⊢tot {(true, Psi0)} Swap {(θ ∧ TERM, C)}                                               **)

Lemma step_IV_par : Sig ⊢ Par {{ swap_pre }} swap {{ mk_assertion (f_and theta (term_formula swap)) qC }}.
Proof. exact (Distributed Sig swap_pre theta qC swap qC_effect step_I step_III). Qed.

Lemma step_IV_tot : Sig ⊢ Tot {{ swap_pre }} swap {{ mk_assertion (f_and theta (term_formula swap)) qC }}.
Proof.
  exact (Distributed_tot Sig swap_pre theta qC swap t_pend xi qC_effect
           xi_fresh t_pend_int term_when_blocked step_I step_III step_III').
Qed.

(** ** Step V — Obtain the remote Bell pair

      Step IV    (θ ∧ TERM, C) ⊨ (true, |Φ⁺⟩_{AB})
      ──────────────────────────────────────────── (Conseq)
      ⊢ {(true, |Φ⁺⟩_{A CA} |Φ⁺⟩_{B CB})} Swap {(true, |Φ⁺⟩_{AB})}                           **)

Lemma swap_derivable_par : Sig ⊢ Par {{ swap_pre }} swap {{ swap_post }}.
Proof.
  exact (Conseq_prog Sig Par swap_pre swap_pre _ swap_post swap post_effect (entails_refl Sig swap_pre)
           step_IV_par final_entails).
Qed.

Lemma swap_derivable_tot : Sig ⊢ Tot {{ swap_pre }} swap {{ swap_post }}.
Proof.
  exact (Conseq_prog Sig Tot swap_pre swap_pre _ swap_post swap post_effect (entails_refl Sig swap_pre)
           step_IV_tot final_entails).
Qed.

(** ****************************************************************** **)
(** * Part 6 — Theorem 6.2, by soundness                               **)
(** ****************************************************************** **)

Theorem entanglement_swapping_par : Sig ⊨ₚ {{ swap_pre }} swap {{ swap_post }}.
Proof.
  exact (soundness_par 4 Sig swap_wf_interp swap_standard_rels swap_pre swap_post swap
           swap_well_formed swap_separated swap_derivable_par).
Qed.

(** Theorem 6.2 (correctness of entanglement swapping), by Theorem 5.1 (2):
    from |Φ⁺⟩_{A CA} |Φ⁺⟩_{B CB}, every computation of Swap terminates
    with probability one and leaves |Φ⁺⟩ on A, B. **)
Theorem entanglement_swapping : Sig ⊨ₜ {{ swap_pre }} swap {{ swap_post }}.
Proof.
  exact (soundness_tot 4 Sig swap_wf_interp swap_standard_rels swap_pre swap_post swap
           swap_well_formed swap_separated swap_derivable_tot).
Qed.
