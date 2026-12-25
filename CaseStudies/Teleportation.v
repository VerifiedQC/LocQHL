(** * Teleportation — the first case study (Theorem 6.1).

    Alice holds a qubit A1 in an unknown state ψ and shares an EPR pair
    (A2, B) with Bob.  She measures (A1, A2) in the Bell basis and sends the
    two outcome bits to Bob over the classical channels cz and cx.  Once
    both bits have arrived, Bob applies X^{m2} and then Z^{m1} to B, and B
    holds ψ.  The program is TeleProgram of Figure 3(b), with completion
    bits p_A, p_B and channel flags d_Az, d_Ax, d_Bz, d_Bx.  Either message
    may rendezvous first.

      Alice   CNOT[A1, A2]; H[A1]; m1 := M[A1]; m2 := M[A2];
              p_A := 0; d_Az := false; d_Ax := false;
              do (p_A = 0 ∧ ¬d_Az); cz!m1 → d_Az := true; finish_A
               □ (p_A = 0 ∧ ¬d_Ax); cx!m2 → d_Ax := true; finish_A
              od
      Bob     p_B := 0; d_Bz := false; d_Bx := false;
              do (p_B = 0 ∧ ¬d_Bz); cz?i → d_Bz := true; finish_B
               □ (p_B = 0 ∧ ¬d_Bx); cx?j → d_Bx := true; finish_B
              od

      finish_A ≡ if d_Az ∧ d_Ax then skip; p_A := 1 else skip fi
      finish_B ≡ if d_Bz ∧ d_Bx then
                   (if j = 1 then X[B] else skip fi);
                   (if i = 1 then Z[B] else skip fi); p_B := 1
                 else skip fi

    The file proves, in the proof system of Figure 4,
        ⊢ {(true, ρψ ⊗ Φ⁺)} tele {(true, I ⊗ I ⊗ ρψ)}
    and then, by Theorem 5.1, that the triple is valid: first for partial
    correctness (Distributed) and finally for total correctness
    (Distributed-tot), the last theorem of the file.

    Shape of the derivation (Figure 5 and Appendix B.1).  The invariant of
    the main loops is (Sync, C) with C = I ⊗ I ⊗ Tele(p_B, m1, m2), where
    Tele(p, u, v) = Corr((1 − p)u, (1 − p)v) and Corr(u, v) =
    (Z^u X^v)† ρψ (Z^u X^v) is the state X^v Z^u ψ that B holds before the
    corrections.  So C records the pending corrections while p_B = 0 and
    is ρψ once p_B = 1.  Sync is the classical formula of Appendix B.1:
    m1, m2 and p_B are bits, p_A = p_B, the flags of the two parties agree,
    p_B = 1 exactly when both bits have arrived, and each received bit
    equals the outcome it carries.  The initialization block is derived
    through Meas with auxiliary outcome variables y1, y2, then Aux-Subst
    and Branch-Accum over the four outcomes, and closed by Conseq with the
    completeness of the Bell measurement (CaseStudies/BellComplete.v):
    ρψ ⊗ Φ⁺ is below the sum of the four branch preconditions.  Each
    communication premise of Distributed is derived backwards with the
    sequential rules.  Bob's corrections close by Conseq with the Pauli
    identities X Corr(u, 0) X = Corr(u, 1) and Z Corr(0, 0) Z = Corr(1, 0).
    The bound function is 2 − d_Az − d_Ax, written pending(d_Az, d_Ax). **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia.
From QuantumLib Require Import Matrix Quantum Pad.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
From Locqhl.CaseStudies Require Import Common.
From Locqhl.CaseStudies Require BellComplete.
Import ListNotations.
Open Scope com_scope.
Open Scope proc_scope.
Local Open Scope nat_scope.


(** ****************************************************************** **)
(** * Part 1 — The protocol                                            **)
(** ****************************************************************** **)

(** ** Names **)

(** Quantum variables: Alice's A1 (the input) and A2, Bob's B; (A2, B) is
    the shared EPR pair.  The registers naming them. **)
Definition A1 : qvar := qv_name 0.
Definition A2 : qvar := qv_name 1.
Definition B  : qvar := qv_name 2.
Definition qA1 : reg := r_qvar A1.
Definition qA2 : reg := r_qvar A2.
Definition qB  : reg := r_qvar B.

(** Classical variables: Alice's outcomes m1, m2, completion bit p_A and
    sent-flags d_Az, d_Ax; Bob's received bits i, j, completion bit p_B
    and received-flags d_Bz, d_Bx. **)
Definition m1  : var := 0.
Definition m2  : var := 1.
Definition i   : var := 2.
Definition j   : var := 3.
Definition pA  : var := 4.
Definition dAz : var := 5.
Definition dAx : var := 6.
Definition pB  : var := 7.
Definition dBz : var := 8.
Definition dBx : var := 9.

(** Channels: cz carries m1 (the Z correction), cx carries m2 (the X
    correction). **)
Definition cz : chan := 0.
Definition cx : chan := 1.

(** Gate and measurement symbols. **)
Definition CNOT : usym := 0.
Definition H    : usym := 1.
Definition Z    : usym := 2.
Definition X    : usym := 3.
Definition Meas : msym := 0.

(** ** The program **)

(** Bob's conditional corrections: if the received bit is 1, apply the
    Pauli gate to B. **)
Definition fixX : lblock := <{ if (b_eq (e_var j) (e_nat 1)) then X @ [qB] else skip fi }>.
Definition fixZ : lblock := <{ if (b_eq (e_var i) (e_nat 1)) then Z @ [qB] else skip fi }>.

(** What a party does once both of its flags are set: Alice sets p_A,
    Bob applies X^j, then Z^i, and sets p_B. **)
Definition joinA : lblock := <{ skip ; pA := (e_nat 1) }>.
Definition joinB : lblock := <{ fixX ; fixZ ; pB := (e_nat 1) }>.
Definition finishA : lblock := <{ if (b_and (b_var dAz) (b_var dAx)) then joinA else skip fi }>.
Definition finishB : lblock := <{ if (b_and (b_var dBz) (b_var dBx)) then joinB else skip fi }>.

(** The guards (p = 0 ∧ ¬d) of the four branches. **)
Definition guardA (d : var) : bexpr := b_and (b_eq (e_var pA) (e_nat 0)) (b_not (b_var d)).
Definition guardB (d : var) : bexpr := b_and (b_eq (e_var pB) (e_nat 0)) (b_not (b_var d)).

Definition alice : gproc :=
  <{ CNOT @ [qA1; qA2] ; H @ [qA1] ;
     m1 <- Meas @ [qA1] ; m2 <- Meas @ [qA2] ;
     pA := (e_nat 0) ; dAz := e_false ; dAx := e_false }>
  ⨾ [ guardA dAz ;; cz ‼ e_var m1 ⟶ <{ dAz := e_true ; finishA }> ;
      guardA dAx ;; cx ‼ e_var m2 ⟶ <{ dAx := e_true ; finishA }> ].

Definition bob : gproc :=
  <{ pB := (e_nat 0) ; dBz := e_false ; dBx := e_false }>
  ⨾ [ guardB dBz ;; cz ⁇ i ⟶ <{ dBz := e_true ; finishB }> ;
      guardB dBx ;; cx ⁇ j ⟶ <{ dBx := e_true ; finishB }> ].

Definition tele : program := [alice; bob].

(** Named pieces of [tele], definitionally equal to its subterms. **)
Definition sendZ : branch := guardA dAz ;; cz ‼ e_var m1 ⟶ <{ dAz := e_true ; finishA }>.
Definition sendX : branch := guardA dAx ;; cx ‼ e_var m2 ⟶ <{ dAx := e_true ; finishA }>.
Definition recvZ : branch := guardB dBz ;; cz ⁇ i ⟶ <{ dBz := e_true ; finishB }>.
Definition recvX : branch := guardB dBx ;; cx ⁇ j ⟶ <{ dBx := e_true ; finishB }>.

(** ****************************************************************** **)
(** * Part 2 — The structure Σ                                         **)
(** ****************************************************************** **)

(** Three qubits: A1 at position 0, A2 at 1, B at 2.  Every other quantum
    variable is placed at 0 as well; only the three above occur. **)
Definition pos : qvar -> nat := name_pos 3.

Lemma pos_lt3 : forall u, (pos u < 3)%nat.
Proof. intro u. apply name_pos_lt. lia. Qed.

Local Open Scope matrix_scope.

(** The gates: CNOT on two distinct qubits, H, Z, X on one. **)
Definition tele_uu (U : usym) (vs : list val) (qs : list qvar) : Square (2 ^ 3) :=
  match U, qs with
  | 0, [a; b] => if pos a =? pos b then I (2 ^ 3) else pad_ctrl 3 (pos a) (pos b) σx
  | 1, [a]    => pad_u 3 (pos a) hadamard
  | 2, [a]    => pad_u 3 (pos a) σz
  | 3, [a]    => pad_u 3 (pos a) σx
  | _, _      => I (2 ^ 3)
  end.

(** The measurement symbol is the computational-basis measurement on one
    qubit ([std_mm]); = and < are read standardly ([std_rl]); the one
    function symbol, pending(s1, s2), counts the messages not yet sent, for
    the bound of Distributed-tot ([std_fn]). **)
Definition Sig : interp 3 :=
  {| i_fn := std_fn; i_rl := std_rl; i_pos := pos; i_uu := tele_uu; i_mm := std_mm 3 pos |}.

(** ** Σ is as the paper assumes **)

Lemma tele_standard_rels : standard_rels Sig.
Proof. apply (std_rl_standard 3 Sig). reflexivity. Qed.

(** Every gate Σ hands out is a padding of a one- or two-qubit gate at the
    very positions the primitive names, or I. **)
Lemma tele_gates_padded : forall U vs qs, padded 3 (tele_uu U vs qs) (map pos qs).
Proof.
  intros U vs qs. unfold tele_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; cbn [map];
    try (apply pd_I); try (apply pd_u; [auto with wf_db | left; reflexivity]).
  destruct (pos a =? pos b) eqn:E; [apply pd_I |].
  apply pd_ctrl; [auto with wf_db | apply Nat.eqb_neq; exact E | left; reflexivity | right; left; reflexivity].
Qed.

Lemma tele_wf_interp : wf_interp Sig.
Proof.
  apply (wf_interp_of 3 Sig); [| exact pos_lt3 | reflexivity | exact tele_gates_padded].
  intros U vs qs. simpl. unfold tele_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; simpl;
    try apply id_unitary;
    try (apply (pad_u_unitary 3); [apply pos_lt3 | first [apply H_unitary | apply σz_unitary | apply σx_unitary]]).
  destruct (pos a =? pos b) eqn:E; [apply id_unitary |].
  apply (pad_ctrl_unitary 3); [apply Nat.eqb_neq; exact E | apply pos_lt3 | apply pos_lt3 | apply σx_unitary].
Qed.

(** Every measurement symbol has one outcome set (two outcomes here; the
    trivial measurement has one, but [fixed_outcomes] compares register
    lists of the same symbol: M on one qubit has two outcomes, M on
    anything else one).  This hypothesis is not needed below; it is noted
    because the syntactic weakest precondition of WlpFacts.v would need
    it. **)

(** ** The program is well formed, and Σ separates its processes **)

Lemma tele_well_formed : well_formed tele.
Proof. prove_well_formed tele. Qed.

Lemma tele_separated : separated Sig tele.
Proof. prove_separated tele. Qed.

(** ****************************************************************** **)
(** * Part 3 — The specification                                       **)
(** ****************************************************************** **)

Section Spec.

  (** The teleported state ψ, a unit vector.  (Necessary: ρψ is an effect
      only for a unit vector, and the postcondition has to be one.) **)
  Variable psi : Vector 2.
  Hypothesis WF_psi   : WF_Matrix psi.
  Hypothesis norm_psi : psi † × psi = I 1.

  (** The matrices, verbatim from BellComplete.v so that its lemmas apply
      by conversion. **)
  Definition rho_psi : Square 2 := psi × psi †.
  Definition ZX (u v : nat) : Square 2 :=
    (if Nat.eqb u 1 then σz else I 2) × (if Nat.eqb v 1 then σx else I 2).
  (** ψ with the corrections Z^u X^v still pending. **)
  Definition Corr (u v : nat) : Square 2 := (ZX u v) † × rho_psi × (ZX u v).
  Definition UA : Square (2 ^ 3) := pad_u 3 0 hadamard × pad_ctrl 3 0 1 σx.

  Local Arguments rho_psi : simpl never.
  Local Arguments ZX : simpl never.
  Local Arguments Corr : simpl never.
  Local Arguments UA : simpl never.

  Lemma WF_rho : WF_Matrix rho_psi.
  Proof. unfold rho_psi; auto with wf_db. Qed.
  #[local] Hint Resolve WF_rho : wf_db.

  Lemma rho_herm : rho_psi † = rho_psi.
  Proof. unfold rho_psi. rewrite Mmult_adjoint, adjoint_involutive. reflexivity. Qed.

  Lemma rho_idem : rho_psi × rho_psi = rho_psi.
  Proof.
    unfold rho_psi. rewrite Mmult_assoc, <- (Mmult_assoc (psi †)), norm_psi.
    rewrite Mmult_1_l; auto with wf_db.
  Qed.

  Lemma WF_ZX : forall u v, WF_Matrix (ZX u v).
  Proof.
    intros u v; unfold ZX;
      destruct (Nat.eqb u 1); destruct (Nat.eqb v 1); auto with wf_db.
  Qed.
  #[local] Hint Resolve WF_ZX : wf_db.

  Lemma WF_Corr : forall u v, WF_Matrix (Corr u v).
  Proof. intros u v; unfold Corr; auto with wf_db. Qed.
  #[local] Hint Resolve WF_Corr : wf_db.

  Lemma ZX_unitary : forall u v, ZX u v × (ZX u v) † = I 2.
  Proof.
    intros u v; unfold ZX;
      destruct (Nat.eqb u 1); destruct (Nat.eqb v 1); lma'.
  Qed.

  Lemma Corr_herm : forall u v, (Corr u v) † = Corr u v.
  Proof.
    intros u v; unfold Corr.
    rewrite !Mmult_adjoint, adjoint_involutive, rho_herm, Mmult_assoc.
    reflexivity.
  Qed.

  Lemma Corr_idem : forall u v, Corr u v × Corr u v = Corr u v.
  Proof.
    intros u v; unfold Corr.
    rewrite !Mmult_assoc.
    rewrite <- (Mmult_assoc (ZX u v)).
    rewrite ZX_unitary.
    rewrite Mmult_1_l by auto with wf_db.
    rewrite <- (Mmult_assoc rho_psi), rho_idem.
    reflexivity.
  Qed.

  Lemma is_effect_corr3 : forall u v, is_effect (dim := 3) (I 2 ⊗ I 2 ⊗ Corr u v).
  Proof.
    intros u v. apply herm_idem_effect.
    - auto with wf_db.
    - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq, Corr_herm. reflexivity.
    - restore_dims. rewrite !kron_mixed_product.
      rewrite Mmult_1_l, Corr_idem by auto with wf_db. reflexivity.
  Qed.

  Lemma is_effect_base3 : is_effect (dim := 3) (I 2 ⊗ I 2 ⊗ rho_psi).
  Proof.
    apply herm_idem_effect.
    - auto with wf_db.
    - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq, rho_herm. reflexivity.
    - restore_dims. rewrite !kron_mixed_product.
      rewrite Mmult_1_l, rho_idem by auto with wf_db. reflexivity.
  Qed.

  (** ** How the pending corrections change under the Pauli fixes **)

  (** Z undoes a pending Z: Corr(1, w) = Z† Corr(0, w) Z, the −1 of
      anticommuting Z past X absorbed by [sandwich_neg]. **)
  Lemma corr_Z : forall w, Corr 1 w = σz † × Corr 0 w × σz.
  Proof.
    intros w. unfold Corr, ZX. cbn [Nat.eqb].
    rewrite conj_merge.
    destruct (Nat.eqb w 1).
    - replace ((I 2 × σx) × σz) with ((- C1) .* (σz × σx)) by lma'.
      rewrite sandwich_neg. reflexivity.
    - replace ((I 2 × I 2) × σz) with (σz × I 2) by lma'. reflexivity.
  Qed.

  (** X undoes a pending X. **)
  Lemma corr_X : Corr 0 1 = σx † × Corr 0 0 × σx.
  Proof.
    unfold Corr, ZX. cbn [Nat.eqb]. rewrite conj_merge.
    replace ((I 2 × I 2) × σx) with (I 2 × σx) by lma'. reflexivity.
  Qed.

  Lemma corr_00 : Corr 0 0 = rho_psi.
  Proof.
    unfold Corr, ZX. cbn [Nat.eqb].
    replace (I 2 × I 2) with (I 2) by lma'.
    rewrite id_adjoint_eq, Mmult_1_l, Mmult_1_r by auto with wf_db. reflexivity.
  Qed.

  (** Conjugation by a one-qubit gate at B, inside I ⊗ I ⊗ −. **)
  Lemma padB_conj : forall M N : Square 2,
      WF_Matrix M -> WF_Matrix N ->
      dual (pad_u 3 2 M) (I 2 ⊗ I 2 ⊗ N) = I 2 ⊗ I 2 ⊗ (M † × N × M).
  Proof.
    intros M N WM WN. unfold dual, pad_u, pad. cbn.
    assert (E : I 4 ⊗ M ⊗ I 1 = I 2 ⊗ I 2 ⊗ M).
    { rewrite kron_1_r.
      replace (I 4) with (I 2 ⊗ I 2) by (rewrite id_kron; reflexivity).
      reflexivity. }
    restore_dims. rewrite E. restore_dims.
    rewrite !kron_adjoint, !id_adjoint_eq.
    restore_dims. rewrite !kron_mixed_product. Msimpl. reflexivity.
  Qed.

  (** The four branch preconditions produced by the rules, in matrix form:
      CNOT and H conjugated in, then the two outcome projectors. **)
  Lemma chain : forall P Q C2 : Square 2,
      WF_Matrix P -> WF_Matrix Q -> WF_Matrix C2 ->
      P † = P -> P × P = P -> Q † = Q -> Q × Q = Q ->
      dual (pad_ctrl 3 0 1 σx)
        (dual (pad_u 3 0 hadamard)
           (dual (pad_u 3 0 P) (dual (pad_u 3 1 Q) (I 2 ⊗ I 2 ⊗ C2))))
      = UA † × (P ⊗ Q ⊗ C2) × UA.
  Proof.
    intros P Q C2 WFP WFQ WFC HPh HPi HQh HQi.
    assert (Hmid : dual (pad_u 3 0 P) (dual (pad_u 3 1 Q) (I 2 ⊗ I 2 ⊗ C2)) = P ⊗ Q ⊗ C2).
    { unfold dual, pad_u, pad. cbn.
      assert (EP : I 1 ⊗ P ⊗ I 4 = P ⊗ I 2 ⊗ I 2).
      { rewrite kron_1_l by auto with wf_db.
        replace (I 4) with (I 2 ⊗ I 2) by (rewrite id_kron; reflexivity).
        restore_dims. rewrite <- kron_assoc; auto with wf_db. }
      restore_dims. rewrite EP. restore_dims.
      rewrite !kron_adjoint, !id_adjoint_eq, HPh, HQh. restore_dims.
      rewrite !kron_mixed_product. Msimpl. rewrite HQi, HPi. reflexivity. }
    rewrite Hmid. unfold dual, UA. rewrite Mmult_adjoint, !Mmult_assoc. reflexivity.
  Qed.

  (** ** Pre- and postcondition **)

  Definition tele_pre : assertion 3 :=
    mk_assertion f_true (q_sym (fun _ => Some (rho_psi ⊗ (∣Φ+⟩ × ∣Φ+⟩ †))) []).

  Definition qPsiB : qpred 3 := q_sym (fun _ => Some (I 2 ⊗ I 2 ⊗ rho_psi)) [].

  Definition tele_post : assertion 3 := mk_assertion f_true qPsiB.


  (** ** The invariant of the main loops **)

  (** C = I ⊗ I ⊗ Tele(p_B, m1, m2) = I ⊗ I ⊗ Corr((1 − p_B)m1, (1 − p_B)m2),
      a symbol with the parameters p_B, m1, m2.  [pendi p m] (Common.v)
      is (1 − p)m for a completion bit p. **)
  Definition tele_op (vs : list val) : option (Square (2 ^ 3)) :=
    Some (I 2 ⊗ I 2 ⊗ Corr (pendi (nth 0 vs dflt) (nth 1 vs dflt))
                               (pendi (nth 0 vs dflt) (nth 2 vs dflt))).

  Definition qC : qpred 3 := q_sym tele_op [e_var pB; e_var m1; e_var m2].

  Lemma tele_sym_effect : forall es, is_qpred Sig (q_sym tele_op es).
  Proof. intros es s M HM. cbn in HM. injection HM as <-. apply is_effect_corr3. Qed.

  Lemma qC_effect : is_qpred Sig qC.
  Proof. apply tele_sym_effect. Qed.

  (** Sync (Appendix B.1):
        m1, m2 ∈ {0, 1} ∧ p_A = p_B ∈ {0, 1} ∧ d_Az = d_Bz ∧ d_Ax = d_Bx
        ∧ (p_B = 1 ↔ d_Bz ∧ d_Bx) ∧ (d_Bz ⇒ i = m1) ∧ (d_Bx ⇒ j = m2).
      [Flags] is the part after the two outcome bits. **)
  Definition bv (x : var) : formula := f_bexp (b_var x).
  Definition is_n (x : var) (n : nat) : formula := f_eq (e_var x) (e_nat n).
  Definition is_bit (x : var) : formula := f_or (is_n x 0) (is_n x 1).

  Definition Flags : formula :=
    f_and (f_eq (e_var pA) (e_var pB))
   (f_and (is_bit pB)
   (f_and (f_iff (bv dAz) (bv dBz))
   (f_and (f_iff (bv dAx) (bv dBx))
   (f_and (f_iff (is_n pB 1) (f_and (bv dBz) (bv dBx)))
   (f_and (f_imp (bv dBz) (f_eq (e_var i) (e_var m1)))
          (f_imp (bv dBx) (f_eq (e_var j) (e_var m2)))))))).

  Definition Sync : formula := f_and (is_bit m1) (f_and (is_bit m2) Flags).

  Definition Inv : assertion 3 := mk_assertion Sync qC.

  (** The auxiliary outcome variables of Meas. **)
  Definition y1 : var := 10.
  Definition y2 : var := 11.

  (** The classical part the Meas rule produces, with [Flags], which the
      assignments of the initialization establish. **)
  Definition chi (u v : expr) : formula :=
    f_and (f_and (f_and f_true (f_eq (e_var m1) u)) (f_eq (e_var m2) v)) Flags.

  (** The precondition of the initialization block for symbolic outcomes
      y1, y2: CNOT and H conjugated in, the two outcome projectors, and C
      with p_B = 0 and the outcomes y1, y2. **)
  Definition Apre : qpred 3 :=
    q_gate CNOT [] [qA1; qA2]
      (q_gate H [] [qA1]
         (q_meas Meas (e_var y1) [qA1]
            (q_meas Meas (e_var y2) [qA2]
               (q_sym tele_op [e_nat 0; e_var y1; e_var y2])))).

  Definition at_uv (Q : assertion 3) (u v : BinInt.Z) : assertion 3 :=
    assertion_subst (assertion_subst Q y1 (e_int u)) y2 (e_int v).

  Definition br (u v : BinInt.Z) : qpred 3 * formula :=
    (quantum_part (at_uv (mk_assertion f_true Apre) u v),
     classical_part (at_uv (mk_assertion (chi (e_var y1) (e_var y2)) qC) u v)).

  Definition four : list (qpred 3 * formula) := [br 0 0; br 0 1; br 1 0; br 1 1].

  (** The disjunction over the four outcomes that Branch-Accum produces. **)
  Definition theta4 : formula := fdisj (map snd four).

  (** ** The branch preconditions, as matrices **)

  Lemma denote_br : forall s u v,
      (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
      qpred_denote Sig s (fst (br u v))
      = Some (UA † × (Pi (bit (v_int u)) ⊗ Pi (bit (v_int v)) ⊗ Corr (bit (v_int u)) (bit (v_int v))) × UA).
  Proof.
    intros s u v Hu Hv.
    destruct Hu as [-> | ->]; destruct Hv as [-> | ->]; cbn; f_equal;
      apply chain; auto using braket0_herm, braket1_herm, braket0_idem, braket1_idem with wf_db.
  Qed.


  (** ** The sum of the four branch preconditions is the projector UA† S UA **)

  Definition Sblk : Square (2 ^ 3) := BellComplete.Sblk psi.

  Lemma WF_UA : WF_Matrix UA.
  Proof. destruct BellComplete.UA_unitary as [W _]. exact W. Qed.
  #[local] Hint Resolve WF_UA : wf_db.

  Lemma WF_Sblk : WF_Matrix Sblk.
  Proof. exact (BellComplete.WF_Sblk psi WF_psi). Qed.
  #[local] Hint Resolve WF_Sblk : wf_db.

  Lemma Sblk_herm : Sblk † = Sblk.
  Proof. exact (BellComplete.Sblk_herm psi). Qed.
  Lemma Sblk_idem : Sblk × Sblk = Sblk.
  Proof. exact (BellComplete.Sblk_idem psi WF_psi norm_psi). Qed.
  Lemma UA_flip : UA × UA † = I (2 ^ 3).
  Proof. exact BellComplete.UA_flip. Qed.

  Lemma denote_sum : forall s, qpred_denote Sig s (qsum (map fst four)) = Some (UA † × Sblk × UA).
  Proof.
    intro s.
    change (qsum (map fst four))
      with (q_add (fst (br 0 0)) (q_add (fst (br 0 1)) (q_add (fst (br 1 0)) (q_add (fst (br 1 1)) q_zero)))).
    cbn [qpred_denote].
    rewrite (denote_br s 0 0), (denote_br s 0 1), (denote_br s 1 0), (denote_br s 1 1) by auto.
    f_equal. rewrite Mplus_0_r. unfold Sblk, BellComplete.Sblk.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mplus_assoc. reflexivity.
  Qed.

  Lemma proj_effect : is_effect (dim := 3) (UA † × Sblk × UA).
  Proof.
    apply herm_idem_effect; [auto with wf_db | |].
    - rewrite !Mmult_adjoint, adjoint_involutive, Sblk_herm, !Mmult_assoc. reflexivity.
    - rewrite !Mmult_assoc, <- (Mmult_assoc UA), UA_flip, Mmult_1_l by auto with wf_db.
      rewrite <- (Mmult_assoc Sblk), Sblk_idem. reflexivity.
  Qed.

  Lemma sum_effect : is_qpred Sig (qsum (map fst four)).
  Proof. intros s M HM. rewrite denote_sum in HM. injection HM as <-. exact proj_effect. Qed.

  (** The mathematical content of teleportation: completeness of the Bell
      measurement, ρψ ⊗ Φ⁺ ⊑ UA† S UA (BellComplete.v). **)
  Lemma bell : rho_psi ⊗ (∣Φ+⟩ × ∣Φ+⟩ †) ⊑ UA † × Sblk × UA.
  Proof.
    pose proof (BellComplete.bell_completeness psi WF_psi norm_psi) as Hb.
    unfold Sblk, BellComplete.Sblk.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mplus_assoc. exact Hb.
  Qed.


  (** ****************************************************************** **)
  (** * Part 4 — The assertions of the derivation, and its side conditions **)
  (** ****************************************************************** **)

  (** The derivation (Part 5) consists of rule applications only.  Every
      premise that is not itself a triple is discharged here, by name:
      the formation condition that an assertion's quantum part is an
      effect ([wf_q], [wf_c], [wf_id]), freshness of the auxiliary
      variables, the entailments of the Conseq steps, and the side
      conditions of Distributed-tot. **)

  (** ** Formation: the assertions the rules produce denote effects **)
  Ltac wf_q :=
    unfold wf_assertion;
    cbn [quantum_part pre_unitary pre_meas post_meas assertion_subst assertion_restrict
         qpred_subst expr_subst reg_subst map Nat.eqb];
    repeat (first [apply is_qpred_gate | apply is_qpred_meas]; [exact tele_wf_interp |]);
    apply tele_sym_effect.

  (** An assertion whose quantum part is I ⊗ I ⊗ Corr(u, v). **)
  Ltac wf_c := intros ?s ?M ?HM; cbn in HM; injection HM as <-; apply is_effect_corr3.

  (** ** The assertions of the initialization block, for symbolic outcomes y1, y2 **)

  (** After the block: (χ(y1, y2), C). **)
  Definition Post0 : assertion 3 := mk_assertion (chi (e_var y1) (e_var y2)) qC.

  (** The Meas postcondition of m2 := M[A2], without [Flags], and the one
      of m1 := M[A1]. **)
  Definition Gm : assertion 3 :=
    mk_assertion (f_and f_true (f_eq (e_var m1) (e_var y1)))
                 (q_sym tele_op [e_nat 0; e_var m1; e_var m2]).

  Definition G1 : assertion 3 :=
    mk_assertion f_true
      (q_meas Meas (e_var y2) [qA2] (q_sym tele_op [e_nat 0; e_var m1; e_var y2])).

  (** Reading S_init = CNOT[A1,A2]; H[A1]; m1 := M[A1]; m2 := M[A2];
      p_A := 0; d_Az := false; d_Ax := false; p_B := 0; d_Bz := false;
      d_Bx := false forwards, the assertion before each command: **)
  Definition I_H     : assertion 3 := pre_unitary (pre_meas G1 m1 y1 Meas [qA1]) H [] [qA1].
  Definition I_meas1 : assertion 3 := pre_meas G1 m1 y1 Meas [qA1].
  Definition I_meas2 : assertion 3 := pre_meas Gm m2 y2 Meas [qA2].
  Definition I_dBx   : assertion 3 := assertion_subst Post0 dBx e_false.
  Definition I_dBz   : assertion 3 := assertion_subst I_dBx dBz e_false.
  Definition I_pB    : assertion 3 := assertion_subst I_dBz pB (e_nat 0).
  Definition I_dAx   : assertion 3 := assertion_subst I_pB dAx e_false.
  Definition I_dAz   : assertion 3 := assertion_subst I_dAx dAz e_false.
  Definition I_pA    : assertion 3 := assertion_subst I_dAz pA (e_nat 0).

  (** (true, Apre) is I_H with CNOT conjugated in. **)
  Lemma Apre_pre : mk_assertion f_true Apre = pre_unitary I_H CNOT [] [qA1; qA2].
  Proof. reflexivity. Qed.

  (** ** The assertions of Bob's corrections (Step II) **)

  (** The invariant with p_B = 1: no correction is pending. **)
  Definition InvP : assertion 3 := assertion_subst Inv pB (e_nat 1).

  (** I ⊗ I ⊗ Corr(u, v) for the bits u, v of two parameters. **)
  Definition corr2 (vs : list val) : option (Square (2 ^ 3)) :=
    Some (I 2 ⊗ I 2 ⊗ Corr (bit (nth 0 vs dflt)) (bit (nth 1 vs dflt))).

  (** Before Z^i the state of B is Z^i ψ, given by Corr(i, 0); before X^j
      it is X^j Z^i ψ, given by Corr(i, j). **)
  Definition GZ : assertion 3 := mk_assertion (classical_part InvP) (q_sym corr2 [e_var i; e_nat 0]).
  Definition GX : assertion 3 := mk_assertion (classical_part InvP) (q_sym corr2 [e_var i; e_var j]).

  (** ** The assertions of the communication bodies (Step III) **)

  (** When Bob tests d_Bz ∧ d_Bx: p_B is still 0, p_A is 1 exactly when
      both flags are set, and each set flag has delivered its bit. **)
  Definition cB : formula :=
    f_and (is_bit m1) (f_and (is_bit m2) (f_and (is_n pB 0) (f_and (is_bit pA)
   (f_and (f_iff (bv dAz) (bv dBz)) (f_and (f_iff (bv dAx) (bv dBx))
   (f_and (f_iff (is_n pA 1) (f_and (bv dBz) (bv dBx)))
   (f_and (f_imp (bv dBz) (f_eq (e_var i) (e_var m1)))
          (f_imp (bv dBx) (f_eq (e_var j) (e_var m2)))))))))).

  Definition GB : assertion 3 := mk_assertion cB qC.

  (** The cz rendezvous.  Before Bob's flag assignment, and, when Alice
      tests d_Az ∧ d_Ax, the state after i := m1 and d_Az := true. **)
  Definition GBz : assertion 3 := assertion_subst GB dBz e_true.
  Definition GBz_pA : assertion 3 := assertion_subst GBz pA (e_nat 1).

  Definition cAz : formula :=
    f_and (is_bit m1) (f_and (is_bit m2) (f_and (is_n pA 0) (f_and (is_n pB 0)
   (f_and (bv dAz) (f_and (f_not (bv dBz)) (f_and (f_iff (bv dAx) (bv dBx))
   (f_and (f_eq (e_var i) (e_var m1)) (f_imp (bv dBx) (f_eq (e_var j) (e_var m2)))))))))).

  Definition GAz : assertion 3 := mk_assertion cAz qC.
  Definition GAz_dAz : assertion 3 := assertion_subst GAz dAz e_true.

  (** The cx rendezvous, the same with d_Ax, d_Bx, j, m2. **)
  Definition GBx : assertion 3 := assertion_subst GB dBx e_true.
  Definition GBx_pA : assertion 3 := assertion_subst GBx pA (e_nat 1).

  Definition cAx : formula :=
    f_and (is_bit m1) (f_and (is_bit m2) (f_and (is_n pA 0) (f_and (is_n pB 0)
   (f_and (bv dAx) (f_and (f_not (bv dBx)) (f_and (f_iff (bv dAz) (bv dBz))
   (f_and (f_eq (e_var j) (e_var m2)) (f_imp (bv dBz) (f_eq (e_var i) (e_var m1)))))))))).

  Definition GAx : assertion 3 := mk_assertion cAx qC.
  Definition GAx_dAx : assertion 3 := assertion_subst GAx dAx e_true.

  (** ** The assertions of the bound-function premises **)

  (** The bound t = pending(d_Az, d_Ax) = 2 − d_Az − d_Ax, the number of
      messages still to send, and the fresh integer variable ξ. **)
  Definition t_pend : expr := e_app pending [e_var dAz; e_var dAx].
  Definition xi : var := 12.

  Definition Bpost : assertion 3 := mk_assertion (f_bexp (b_lt t_pend (e_var xi))) q_id.
  Definition B_dAz : assertion 3 := assertion_subst Bpost dAz e_true.
  Definition B_dAx : assertion 3 := assertion_subst Bpost dAx e_true.

  Ltac wf_id :=
    unfold wf_assertion;
    cbn [quantum_part assertion_subst assertion_restrict pre_unitary qpred_subst Bpost B_dAz B_dAx];
    try (apply is_qpred_gate; [exact tele_wf_interp |]); exact (id_effect 3 Sig).

  (** ** Side conditions of Meas and Aux-Subst: fresh variables **)

  Lemma y1_fresh : ~ In y1 (assertion_vars G1).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_fresh : ~ In y2 (assertion_vars Gm).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y1_aux : ~ In y1 (lblock_read (init_block tele) ++ lblock_change (init_block tele)).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_aux : ~ In y2 (lblock_read (init_block tele) ++ lblock_change (init_block tele)).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma xi_fresh : ~ In xi (formula_vars Sync ++ expr_vars t_pend ++ program_cv tele).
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

  (** ** Classical reasoning about stores
      The classical side conditions are Boolean combinations of tests
      σ(x) = v.  [bnorm] splits the hypotheses and rewrites the store with
      every test that holds; [bfinish] decides what is left. **)

  Lemma val_eqb_eq : forall v w, val_eqb v w = true -> v = w.
  Proof.
    intros [a | a | a] [b | b | b]; cbn; intro Hab; try discriminate.
    - destruct a, b; try reflexivity; discriminate.
    - apply BinInt.Z.eqb_eq in Hab. subst. reflexivity.
    - match type of Hab with context [if ?c then _ else _] =>
        destruct c as [-> | _]; [reflexivity | discriminate] end.
  Qed.

  Lemma val_eqb_refl : forall v, val_eqb v v = true.
  Proof.
    intros [a | a | a]; cbn.
    - destruct a; reflexivity.
    - apply BinInt.Z.eqb_refl.
    - match goal with |- context [if ?c then _ else _] =>
        destruct c as [_ | n]; [reflexivity | exfalso; apply n; reflexivity] end.
  Qed.

  Ltac bred := cbn [val_eqb Bool.eqb Z.eqb Pos.eqb andb orb negb implb] in *.

  Ltac bnorm :=
    repeat (bred; match goal with
    | H : true = true |- _ => clear H
    | H : false = true |- _ => discriminate H
    | H : true = false |- _ => discriminate H
    | H : andb _ _ = true |- _ => apply andb_true_iff in H as [? ?]
    | H : orb _ _ = false |- _ => apply orb_false_iff in H as [? ?]
    | H : negb _ = true |- _ => apply negb_true_iff in H
    | H : negb _ = false |- _ => apply negb_false_iff in H
    | H : orb _ _ = true |- _ => apply orb_true_iff in H as [? | ?]
    | H : andb _ _ = false |- _ => apply andb_false_iff in H as [? | ?]
    | H : implb ?a _ = true |- _ => destruct a eqn:?
    | H : implb ?a _ = false |- _ => destruct a eqn:?
    | H : val_eqb (?s ?x) ?w = true |- _ =>
        is_var s; apply val_eqb_eq in H; try rewrite H in *
    | H : val_eqb ?w (?s ?x) = true |- _ =>
        is_var s; apply val_eqb_eq in H; symmetry in H; try rewrite H in *
    | H : val_eqb ?a ?b = false |- context [val_eqb ?a ?b] => rewrite H
    | H : val_eqb ?a ?b = false, H' : context [val_eqb ?a ?b] |- _ =>
        match type of H' with val_eqb a b = false => fail 1 | _ => rewrite H in H' end
    end).

  Ltac bfinish :=
    bred; rewrite ?val_eqb_refl; bred; try reflexivity;
    repeat (match goal with
            | |- context [val_eqb ?a ?b] => destruct (val_eqb a b) eqn:?
            end; bred; try reflexivity);
    try congruence;
    try (exfalso; match goal with Hn : ~ _ |- _ => apply Hn; split; reflexivity end).

  (** Two assertions with the same quantum formula, always defined: the
      entailment is the classical implication. **)
  Lemma entails_cls : forall (Γ Δ : assertion 3),
      quantum_part Γ = quantum_part Δ ->
      (forall s, exists X, qpred_denote Sig s (quantum_part Γ) = Some X) ->
      (forall s, holds Sig s (classical_part Γ) -> holds Sig s (classical_part Δ)) ->
      Γ ⊨[Sig] Δ.
  Proof.
    intros [φ A] [ψ A'] HA Hd Hc. cbn in HA, Hd, Hc. subst A'. split; [exact Hc | split].
    - intros s _. unfold defined_in. cbn. tauto.
    - intros s X Y _ HX HY. cbn in HX, HY. rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  Ltac cls := apply entails_cls;
    [ reflexivity
    | intro s; eexists; reflexivity
    | intros s Hs; unfold holds in *; cbn in Hs |- *; bnorm; bfinish ].

  (** ** The entailments of the Conseq steps **)

  (** Step I: [Flags] holds once p_A = p_B = 0 and all four flags are false. **)
  Lemma meas2_to_flags : post_meas Gm m2 y2 ⊨[Sig] I_pA.
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff. split; [exact Hs | reflexivity].
    - intros s _. split; intro Hd; exact Hd.
    - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step I: completeness of the Bell measurement, ρψ ⊗ Φ⁺ ⊑ ∑ A_uv. **)
  Lemma pre_to_sum : tele_pre ⊨[Sig] mk_assertion f_true (qsum (map fst four)).
  Proof.
    split; [| split].
    - intros s Hs. exact Hs.
    - intros s _. split; intros _; eexists; [apply denote_sum | reflexivity].
    - intros s M N _ HM HN. cbn in HM. injection HM as <-. rewrite denote_sum in HN. injection HN as <-.
      exact bell.
  Qed.

  (** Step I: each of the four outcome formulas gives Sync. **)
  Lemma sum_to_sync : mk_assertion theta4 qC ⊨[Sig] Inv.
  Proof. cls. Qed.

  Local Arguments pendi : simpl never.
  Local Arguments bit : simpl never.

  Lemma bit_v0 : bit (v_int 0) = 0.
  Proof. reflexivity. Qed.

  Lemma pendi_v0 : forall m, pendi (v_int 0) m = bit m.
  Proof. intro m. apply pendi_unset. reflexivity. Qed.

  (** Step II: with j = 1 the pending X is X† Corr(i, 0) X = Corr(i, 1);
      with j ≠ 1 nothing changes. **)
  Lemma corr_X' : forall u, Corr u 1 = σx † × Corr u 0 × σx.
  Proof.
    intro u. unfold Corr, ZX. cbn [Nat.eqb]. rewrite conj_merge.
    destruct (Nat.eqb u 1).
    - replace ((σz × I 2) × σx) with (σz × σx) by lma'. reflexivity.
    - replace ((I 2 × I 2) × σx) with (I 2 × σx) by lma'. reflexivity.
  Qed.

  Lemma X_fires : assertion_restrict GX (b_eq (e_var j) (e_nat 1)) ⊨[Sig] pre_unitary GZ X [] [qB].
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Hj1].
      rewrite (bit_1 (s j) Hj1), bit_v0.
      rewrite padB_conj by auto with wf_db. rewrite <- corr_X'. apply lowner_refl.
  Qed.

  Lemma X_skipped : assertion_restrict GX (b_not (b_eq (e_var j) (e_nat 1))) ⊨[Sig] GZ.
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Hj1]. apply negb_true_iff in Hj1.
      rewrite (bit_0 (s j) Hj1), bit_v0. apply lowner_refl.
  Qed.

  (** Step II: with i = 1 the pending Z is Z† ρψ Z = Corr(1, 0); with
      i ≠ 1 nothing is pending. **)
  Lemma Z_fires : assertion_restrict GZ (b_eq (e_var i) (e_nat 1)) ⊨[Sig] pre_unitary InvP Z [] [qB].
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Hi1].
      rewrite (bit_1 (s i) Hi1), bit_v0, !pendi_one.
      rewrite padB_conj by auto with wf_db. rewrite <- corr_Z. apply lowner_refl.
  Qed.

  Lemma Z_skipped : assertion_restrict GZ (b_not (b_eq (e_var i) (e_nat 1))) ⊨[Sig] InvP.
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Hi1]. apply negb_true_iff in Hi1.
      rewrite (bit_0 (s i) Hi1), bit_v0, !pendi_one. apply lowner_refl.
  Qed.

  (** Step III, Bob's test: with both bits in, C = Corr(m1, m2) =
      Corr(i, j) and the classical part is Sync[1/p_B]; otherwise Sync
      holds again. **)
  Lemma both_to_GX : assertion_restrict GB (b_and (b_var dBz) (b_var dBx)) ⊨[Sig] GX.
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. bnorm; bfinish.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      bnorm. all: rewrite ?pendi_v0; apply lowner_refl.
  Qed.

  Lemma one_to_Inv : assertion_restrict GB (b_not (b_and (b_var dBz) (b_var dBx))) ⊨[Sig] Inv.
  Proof. cls. Qed.

  (** Step III, Alice's test: p_A := 1 exactly when both of her flags are
      set, which by Sync is when both of Bob's are. **)
  Lemma alice_both_Z : assertion_restrict GAz (b_and (b_var dAz) (b_var dAx)) ⊨[Sig] GBz_pA.
  Proof. cls. Qed.

  Lemma alice_one_Z : assertion_restrict GAz (b_not (b_and (b_var dAz) (b_var dAx))) ⊨[Sig] GBz.
  Proof. cls. Qed.

  Lemma alice_both_X : assertion_restrict GAx (b_and (b_var dAz) (b_var dAx)) ⊨[Sig] GBx_pA.
  Proof. cls. Qed.

  Lemma alice_one_X : assertion_restrict GAx (b_not (b_and (b_var dAz) (b_var dAx))) ⊨[Sig] GBx.
  Proof. cls. Qed.

  (** Step III: the guard Sync ∧ p_A = 0 ∧ ¬d_Az ∧ p_B = 0 ∧ ¬d_Bz gives
      the assertion before the body. **)
  Lemma guard_to_GAz :
      mk_assertion (pair_guard Sync sendZ recvZ) qC ⊨[Sig] assertion_subst GAz_dAz i (e_var m1).
  Proof. cls. Qed.

  Lemma guard_to_GAx :
      mk_assertion (pair_guard Sync sendX recvX) qC ⊨[Sig] assertion_subst GAx_dAx j (e_var m2).
  Proof. cls. Qed.

  (** Step III′: under ¬d_Az the assignment d_Az := true drops
      pending(d_Az, d_Ax) below its old value ξ, and the same for d_Ax. **)
  Lemma bound_guard_Z :
      mk_assertion (f_and (pair_guard Sync sendZ recvZ) (f_eq t_pend (e_var xi))) q_id
      ⊨[Sig] assertion_subst B_dAz i (e_var m1).
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
      apply andb_true_iff in Hg as [Hg _]. apply andb_true_iff in Hg as [_ Hd]. apply negb_true_iff in Hd.
      destruct (s xi) as [b | z | r]; cbn in Hxi |- *; try discriminate.
      apply BinInt.Z.eqb_eq in Hxi. subst z. unfold flag. rewrite Hd.
      destruct (val_eqb (s dAx) (v_bool true)); reflexivity.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  Lemma bound_guard_X :
      mk_assertion (f_and (pair_guard Sync sendX recvX) (f_eq t_pend (e_var xi))) q_id
      ⊨[Sig] assertion_subst B_dAx j (e_var m2).
  Proof.
    split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
      apply andb_true_iff in Hg as [Hg _]. apply andb_true_iff in Hg as [_ Hd]. apply negb_true_iff in Hd.
      destruct (s xi) as [b | z | r]; cbn in Hxi |- *; try discriminate.
      apply BinInt.Z.eqb_eq in Hxi. subst z. unfold flag. rewrite Hd.
      destruct (val_eqb (s dAz) (v_bool true)); reflexivity.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step III′: the bodies of finish_A and finish_B leave the bound
      unchanged.  A restriction entails what it restricts, a conditional
      whose branch keeps Γ keeps Γ, and an assignment to a variable that Γ
      does not mention keeps Γ. **)
  Lemma restrict_entails : forall (Γ : assertion 3) b, assertion_restrict Γ b ⊨[Sig] Γ.
  Proof.
    intros [φ A] b. split; [| split].
    - intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros s _. unfold defined_in. cbn [quantum_part assertion_restrict]. tauto.
    - intros s X Y _ HX HY. cbn [quantum_part assertion_restrict] in HX, HY.
      rewrite HX in HY. injection HY as <-. apply lowner_refl.
  Qed.

  Lemma if_skip_same : forall (Γ : assertion 3) b L,
      wf_assertion Sig Γ -> Sig ⊢ {{ Γ }} L {{ Γ }} ->
      Sig ⊢ {{ Γ }} <{ if b then L else skip fi }> {{ Γ }}.
  Proof.
    intros Γ b L Hwf HL. apply If.
    - apply (Conseq Sig _ Γ Γ Γ); [exact Hwf | apply restrict_entails | exact HL | apply entails_refl].
    - apply (Conseq Sig _ Γ Γ Γ); [exact Hwf | apply restrict_entails | apply Skip; exact Hwf | apply entails_refl].
  Qed.

  Lemma assign_same : forall (Γ : assertion 3) x e,
      assertion_subst Γ x e = Γ -> wf_assertion Sig Γ -> Sig ⊢ {{ Γ }} <{ x := e }> {{ Γ }}.
  Proof. intros Γ x e Heq Hwf. pose proof (Assign Sig Γ x e Hwf) as HA. rewrite Heq in HA. exact HA. Qed.

  (** Step V: at termination every guard fails, so Sync gives p_B = 1, no
      correction is pending, and C is I ⊗ I ⊗ ρψ. **)
  Lemma post_effect : wf_assertion Sig tele_post.
  Proof. intros s M HM. cbn in HM. injection HM as <-. exact is_effect_base3. Qed.

  Lemma final_entails : mk_assertion (f_and Sync (term_formula tele)) qC ⊨[Sig] tele_post.
  Proof.
    split; [| split].
    - intros s _. reflexivity.
    - intros s _. split; intros _; eexists; cbn; reflexivity.
    - intros s M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      bnorm. all: rewrite !pendi_one, corr_00; apply lowner_refl.
  Qed.

  (** ** The matching pairs, and the remaining side conditions of
      Distributed-tot **)

  (** The matching pairs of tele are exactly the two rendezvous. **)
  Lemma tele_pairs : forall k l bra brb x e,
      matching_pair tele k l bra brb x e ->
      (bra = sendZ /\ brb = recvZ /\ x = i /\ e = e_var m1)
      \/ (bra = sendX /\ brb = recvX /\ x = j /\ e = e_var m2).
  Proof. enum_pairs tele. Qed.

  Lemma mp_Z : matching_pair tele 0 1 sendZ recvZ i (e_var m1).
  Proof. apply (mk_matching_pair tele 0 1 alice bob 0 0); reflexivity || lia. Qed.

  Lemma mp_X : matching_pair tele 0 1 sendX recvX j (e_var m2).
  Proof. apply (mk_matching_pair tele 0 1 alice bob 1 1); reflexivity || lia. Qed.

  (** Sync → t ≥ 0: the bound is a nonnegative integer. **)
  Lemma t_pend_int : forall s, holds Sig s Sync -> exists z, eval Sig s t_pend = v_int z /\ (0 <= z)%Z.
  Proof.
    intros s _. eexists. split; [reflexivity |]. cbn. unfold flag.
    destruct (val_eqb (s dAz) (v_bool true)), (val_eqb (s dAx) (v_bool true)); lia.
  Qed.

  (** Sync ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM: with p_B = 0 a bit would still be
      pending and its rendezvous enabled, so p_A = p_B = 1 and every guard
      fails. **)
  Lemma term_when_blocked : forall s,
      holds Sig s Sync -> no_pair_enabled Sig tele s -> holds Sig s (term_formula tele).
  Proof.
    intros s Hθ Hnp.
    pose proof (Hnp 0 1 sendZ recvZ i (e_var m1) mp_Z) as H1.
    pose proof (Hnp 0 1 sendX recvX j (e_var m2) mp_X) as H2.
    unfold holds in *. cbn in Hθ, H1, H2 |- *.
    bnorm; bfinish.
  Qed.

  (** ****************************************************************** **)
  (** * Part 5 — The derivation (Figure 5)                               **)
  (** ****************************************************************** **)

  (** From here on every step is a rule of Figure 4, or one of the derived
      rules of Part 4 for the bound.  The steps follow the paper's
      derivation for teleportation (Figure 5 and Appendix B.1).  In the
      trees below C_uv abbreviates I ⊗ I ⊗ Corr(u, v), so that C is
      C_{m1 m2} while p_B = 0 and C_00 = I ⊗ I ⊗ ρψ once p_B = 1, and
      (χ_uv, C) abbreviates (χ(u, v), C), with χ(u, v) ≡ m1 = u ∧ m2 = v ∧
      Flags. **)

  (** ** Step I — Initialization

        ⊢ {(true, F_CNOT(F_H(F_M(y1)(F_M(y2)(C[0, y1, y2])))))}
            CNOT[A1,A2]; H[A1]; m1 := M[A1]; m2 := M[A2];
            p_A := 0; d_Az := false; d_Ax := false;
            p_B := 0; d_Bz := false; d_Bx := false
          {(χ(y1, y2), C)}                        (Unitary, Unitary, Meas, Meas + Conseq, Assign ×6, Seq)
        ───────────────────────────────────────── (Aux-Subst, y1 := u, y2 := v, for each u, v ∈ {0,1})
        ⊢ {(true, A_uv)} S_init {(χ_uv, C)}
        ───────────────────────────────────────── (Branch-Accum over the four pairs)
        ⊢ {(true, ∑_uv A_uv)} S_init {(⋁_uv χ_uv, C)}
        ───────────────────────────────────────── (Conseq, ρψ ⊗ Φ⁺ ⊑ ∑_uv A_uv: BellComplete.v,
                                                    and ⋁_uv χ_uv → Sync)
        ⊢ {(true, ρψ ⊗ Φ⁺)} S_init {(Sync, C)}                                              **)

  Lemma step_I_sym : Sig ⊢ {{ mk_assertion f_true Apre }} init_block tele {{ Post0 }}.
  Proof.
    change (init_block tele) with (l_seq (p_init alice) (p_init bob)).
    unfold alice, bob. cbn [p_init]. rewrite Apre_pre.
    apply (Seq Sig _ I_pB Post0).
    - (* Alice: CNOT[A1,A2] ; H[A1] ; m1 := M[A1] ; m2 := M[A2] ;
         p_A := 0 ; d_Az := false ; d_Ax := false *)
      apply (Seq Sig _ I_H I_pB).     { apply (Unitary Sig I_H CNOT [] [qA1; qA2]). wf_q. }
      apply (Seq Sig _ I_meas1 I_pB). { apply (Unitary Sig I_meas1 H [] [qA1]). wf_q. }
      apply (Seq Sig _ I_meas2 I_pB). { apply (Rules.Meas Sig G1 m1 Meas [qA1] y1); [wf_q | exact y1_fresh | discriminate]. }
      apply (Seq Sig _ I_pA I_pB).
      { apply (Conseq Sig I_meas2 I_meas2 (post_meas Gm m2 y2) I_pA); [wf_q | apply entails_refl | | exact meas2_to_flags].
        apply (Rules.Meas Sig Gm m2 Meas [qA2] y2); [wf_q | exact y2_fresh | discriminate]. }
      apply (Seq Sig _ I_dAz I_pB). { apply (Assign Sig I_dAz pA (e_nat 0)). wf_q. }
      apply (Seq Sig _ I_dAx I_pB). { apply (Assign Sig I_dAx dAz e_false). wf_q. }
      { apply (Assign Sig I_pB dAx e_false). wf_q. }
    - (* Bob: p_B := 0 ; d_Bz := false ; d_Bx := false *)
      apply (Seq Sig _ I_dBz Post0). { apply (Assign Sig I_dBz pB (e_nat 0)). wf_q. }
      apply (Seq Sig _ I_dBx Post0). { apply (Assign Sig I_dBx dBz e_false). wf_q. }
      { apply (Assign Sig Post0 dBx e_false). wf_q. }
  Qed.

  Lemma step_I_outcome : forall u v,
      Sig ⊢ {{ at_uv (mk_assertion f_true Apre) u v }} init_block tele {{ at_uv Post0 u v }}.
  Proof.
    intros u v. unfold at_uv.
    apply (Aux_Subst Sig _ _ _ y2 (v_int v)); [exact y2_aux |].
    apply (Aux_Subst Sig _ _ _ y1 (v_int u)); [exact y1_aux |].
    exact step_I_sym.
  Qed.

  Lemma step_I_accum :
      Sig ⊢ {{ mk_assertion f_true (qsum (map fst four)) }} init_block tele {{ mk_assertion theta4 qC }}.
  Proof.
    apply (Branch_Accum Sig f_true qC (init_block tele) four); [| exact four_exclusive | exact sum_effect].
    intros Ai ψi Hin. cbn [four In] in Hin.
    destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]]; unfold br in Hin; injection Hin as <- <-;
      [exact (step_I_outcome 0 0) | exact (step_I_outcome 0 1) | exact (step_I_outcome 1 0) | exact (step_I_outcome 1 1)].
  Qed.

  Lemma step_I : Sig ⊢ {{ tele_pre }} init_block tele {{ Inv }}.
  Proof.
    apply (Conseq Sig tele_pre (mk_assertion f_true (qsum (map fst four))) (mk_assertion theta4 qC) Inv);
      [exact qC_effect | exact pre_to_sum | exact step_I_accum | exact sum_to_sync].
  Qed.

  (** ** Step II — Correct Bob's qubit after receiving both bits

        ⊢ {(φ ∧ j = 1, C_ij)} X[B] {(φ, C_i0)}        (Conseq + Unitary)
        ⊢ {(φ ∧ j ≠ 1, C_ij)} skip {(φ, C_i0)}        (Conseq + Skip)
        ─────────────────────────────────────────── (If)
        ⊢ {(φ, C_ij)} if j = 1 then X[B] else skip fi {(φ, C_i0)}

        ⊢ {(φ ∧ i = 1, C_i0)} Z[B] {(φ, C_00)}        (Conseq + Unitary)
        ⊢ {(φ ∧ i ≠ 1, C_i0)} skip {(φ, C_00)}        (Conseq + Skip)
        ─────────────────────────────────────────── (If)
        ⊢ {(φ, C_i0)} if i = 1 then Z[B] else skip fi {(φ, C_00)}

      with φ ≡ Sync[1/p_B].  Then p_B := 1 gives (Sync, C) (Assign, Seq). **)

  Lemma step_II_X : Sig ⊢ {{ GX }} fixX {{ GZ }}.
  Proof.
    unfold fixX. apply If.
    - apply (Conseq Sig _ (pre_unitary GZ X [] [qB]) GZ GZ);
        [wf_c | exact X_fires | apply (Unitary Sig GZ X [] [qB]); wf_c | apply entails_refl].
    - apply (Conseq Sig _ GZ GZ GZ);
        [wf_c | exact X_skipped | apply (Skip Sig GZ); wf_c | apply entails_refl].
  Qed.

  Lemma step_II_Z : Sig ⊢ {{ GZ }} fixZ {{ InvP }}.
  Proof.
    unfold fixZ. apply If.
    - apply (Conseq Sig _ (pre_unitary InvP Z [] [qB]) InvP InvP);
        [wf_c | exact Z_fires | apply (Unitary Sig InvP Z [] [qB]); wf_c | apply entails_refl].
    - apply (Conseq Sig _ InvP InvP InvP);
        [wf_c | exact Z_skipped | apply (Skip Sig InvP); wf_c | apply entails_refl].
  Qed.

  Lemma step_II : Sig ⊢ {{ GX }} joinB {{ Inv }}.
  Proof.
    unfold joinB.
    apply (Seq Sig _ GZ Inv).   { exact step_II_X. }
    apply (Seq Sig _ InvP Inv). { exact step_II_Z. }
    apply (Assign Sig Inv pB (e_nat 1)). exact qC_effect.
  Qed.

  (** ** Step III — Communication

        Step II    (cB ∧ d_Bz ∧ d_Bx, C) ⊨ (Sync[1/p_B], C_ij)
        ⊢ {(cB ∧ ¬(d_Bz ∧ d_Bx), C)} skip {(Sync, C)}             (Conseq + Skip)
        ─────────────────────────────────────────── (If, Conseq)
        ⊢ {(cB, C)} finish_B {(Sync, C)}

        ⊢ {(cAz ∧ d_Az ∧ d_Ax, C)} skip; p_A := 1 {(cB, C)[true/d_Bz]}   (Conseq + Skip + Assign + Seq)
        ⊢ {(cAz ∧ ¬(d_Az ∧ d_Ax), C)} skip {(cB, C)[true/d_Bz]}           (Conseq + Skip)
        ─────────────────────────────────────────── (If)
        ⊢ {(cAz, C)} finish_A {(cB, C)[true/d_Bz]}

        ⊢ {(Sync ∧ p_A = 0 ∧ ¬d_Az ∧ p_B = 0 ∧ ¬d_Bz, C)}
            i := m1; d_Az := true; finish_A; d_Bz := true; finish_B
          {(Sync, C)}                            (Conseq, Assign, Assign, finish_A, Assign, finish_B, Seq)
      and the same for the cx rendezvous with d_Ax, d_Bx, j, m2. **)

  Lemma step_III_B : Sig ⊢ {{ GB }} finishB {{ Inv }}.
  Proof.
    unfold finishB. apply If.
    - apply (Conseq Sig _ GX Inv Inv); [exact qC_effect | exact both_to_GX | exact step_II | apply entails_refl].
    - apply (Conseq Sig _ Inv Inv Inv);
        [exact qC_effect | exact one_to_Inv | apply (Skip Sig Inv); exact qC_effect | apply entails_refl].
  Qed.

  Lemma step_III_AZ : Sig ⊢ {{ GAz }} finishA {{ GBz }}.
  Proof.
    unfold finishA. apply If.
    - apply (Conseq Sig _ GBz_pA GBz GBz); [wf_c | exact alice_both_Z | | apply entails_refl].
      unfold joinA. apply (Seq Sig _ GBz_pA GBz). { apply (Skip Sig GBz_pA). wf_c. }
      apply (Assign Sig GBz pA (e_nat 1)). wf_c.
    - apply (Conseq Sig _ GBz GBz GBz);
        [wf_c | exact alice_one_Z | apply (Skip Sig GBz); wf_c | apply entails_refl].
  Qed.

  Lemma step_III_AX : Sig ⊢ {{ GAx }} finishA {{ GBx }}.
  Proof.
    unfold finishA. apply If.
    - apply (Conseq Sig _ GBx_pA GBx GBx); [wf_c | exact alice_both_X | | apply entails_refl].
      unfold joinA. apply (Seq Sig _ GBx_pA GBx). { apply (Skip Sig GBx_pA). wf_c. }
      apply (Assign Sig GBx pA (e_nat 1)). wf_c.
    - apply (Conseq Sig _ GBx GBx GBx);
        [wf_c | exact alice_one_X | apply (Skip Sig GBx); wf_c | apply entails_refl].
  Qed.

  Lemma step_III_Z :
      Sig ⊢ {{ mk_assertion (pair_guard Sync sendZ recvZ) qC }} comm_block sendZ recvZ i (e_var m1) {{ Inv }}.
  Proof.
    unfold comm_block. cbn [br_body sendZ recvZ].
    apply (Conseq Sig _ (assertion_subst GAz_dAz i (e_var m1)) Inv Inv);
      [exact qC_effect | exact guard_to_GAz | | apply entails_refl].
    apply (Seq Sig _ GAz_dAz Inv). { apply (Assign Sig GAz_dAz i (e_var m1)). wf_c. }
    apply (Seq Sig _ GBz Inv).
    - apply (Seq Sig _ GAz GBz). { apply (Assign Sig GAz dAz e_true). wf_c. }
      exact step_III_AZ.
    - apply (Seq Sig _ GB Inv). { apply (Assign Sig GB dBz e_true). wf_c. }
      exact step_III_B.
  Qed.

  Lemma step_III_X :
      Sig ⊢ {{ mk_assertion (pair_guard Sync sendX recvX) qC }} comm_block sendX recvX j (e_var m2) {{ Inv }}.
  Proof.
    unfold comm_block. cbn [br_body sendX recvX].
    apply (Conseq Sig _ (assertion_subst GAx_dAx j (e_var m2)) Inv Inv);
      [exact qC_effect | exact guard_to_GAx | | apply entails_refl].
    apply (Seq Sig _ GAx_dAx Inv). { apply (Assign Sig GAx_dAx j (e_var m2)). wf_c. }
    apply (Seq Sig _ GBx Inv).
    - apply (Seq Sig _ GAx GBx). { apply (Assign Sig GAx dAx e_true). wf_c. }
      exact step_III_AX.
    - apply (Seq Sig _ GB Inv). { apply (Assign Sig GB dBx e_true). wf_c. }
      exact step_III_B.
  Qed.

  (** The communication premise of Distributed, for every matching pair. **)
  Lemma step_III : forall k l bra brb x e, matching_pair tele k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (pair_guard Sync bra brb) qC }} comm_block bra brb x e {{ Inv }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (tele_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact step_III_Z | exact step_III_X].
  Qed.

  (** ** Step III′ — The bound-function premises of Distributed-tot

        ⊢ {(Sync ∧ p_A = 0 ∧ ¬d_Az ∧ p_B = 0 ∧ ¬d_Bz ∧ pending(d_Az, d_Ax) = ξ, I)}
            i := m1; d_Az := true; finish_A; d_Bz := true; finish_B
          {(pending(d_Az, d_Ax) < ξ, I)}         (Conseq, Assign, Assign, If + Skip + Assign,
                                                  Assign, If + Unitary/Skip + Assign, Seq)
      and the same for the cx rendezvous.  The bound does not mention the
      variables finish_A and finish_B assign. **)

  Lemma step_III'_A : Sig ⊢ {{ Bpost }} finishA {{ Bpost }}.
  Proof.
    unfold finishA. apply if_skip_same; [wf_id |].
    unfold joinA. apply (Seq Sig _ Bpost Bpost). { apply (Skip Sig Bpost). wf_id. }
    apply assign_same; [reflexivity | wf_id].
  Qed.

  Lemma step_III'_B : Sig ⊢ {{ Bpost }} finishB {{ Bpost }}.
  Proof.
    unfold finishB. apply if_skip_same; [wf_id |].
    unfold joinB.
    apply (Seq Sig _ Bpost Bpost). { unfold fixX, Bpost. apply (fix_id 3 Sig tele_wf_interp). }
    apply (Seq Sig _ Bpost Bpost). { unfold fixZ, Bpost. apply (fix_id 3 Sig tele_wf_interp). }
    apply assign_same; [reflexivity | wf_id].
  Qed.

  Lemma step_III'_Z :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard Sync sendZ recvZ) (f_eq t_pend (e_var xi))) q_id }}
            comm_block sendZ recvZ i (e_var m1) {{ Bpost }}.
  Proof.
    unfold comm_block. cbn [br_body sendZ recvZ].
    apply (Conseq Sig _ (assertion_subst B_dAz i (e_var m1)) Bpost Bpost);
      [wf_id | exact bound_guard_Z | | apply entails_refl].
    apply (Seq Sig _ B_dAz Bpost). { apply (Assign Sig B_dAz i (e_var m1)). wf_id. }
    apply (Seq Sig _ Bpost Bpost).
    - apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost dAz e_true). wf_id. }
      exact step_III'_A.
    - apply (Seq Sig _ Bpost Bpost). { apply assign_same; [reflexivity | wf_id]. }
      exact step_III'_B.
  Qed.

  Lemma step_III'_X :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard Sync sendX recvX) (f_eq t_pend (e_var xi))) q_id }}
            comm_block sendX recvX j (e_var m2) {{ Bpost }}.
  Proof.
    unfold comm_block. cbn [br_body sendX recvX].
    apply (Conseq Sig _ (assertion_subst B_dAx j (e_var m2)) Bpost Bpost);
      [wf_id | exact bound_guard_X | | apply entails_refl].
    apply (Seq Sig _ B_dAx Bpost). { apply (Assign Sig B_dAx j (e_var m2)). wf_id. }
    apply (Seq Sig _ Bpost Bpost).
    - apply (Seq Sig _ Bpost Bpost). { apply (Assign Sig Bpost dAx e_true). wf_id. }
      exact step_III'_A.
    - apply (Seq Sig _ Bpost Bpost). { apply assign_same; [reflexivity | wf_id]. }
      exact step_III'_B.
  Qed.

  Lemma step_III' : forall k l bra brb x e, matching_pair tele k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (f_and (pair_guard Sync bra brb) (f_eq t_pend (e_var xi))) q_id }}
            comm_block bra brb x e {{ Bpost }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (tele_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact step_III'_Z | exact step_III'_X].
  Qed.

  (** ** Step IV — Distributed / Distributed-tot

        Step I    Step III (every matching pair)
        ─────────────────────────────────────────── (Distributed)
        ⊢ {(true, ρψ ⊗ Φ⁺)} tele {(Sync ∧ TERM, C)}

        Step I    Sync → t ≥ 0    Sync ∧ ⋀ ¬(b_ia ∧ b_jb) → TERM    Step III    Step III′
        ───────────────────────────────────────────────────────────────── (Distributed-tot)
        ⊢tot {(true, ρψ ⊗ Φ⁺)} tele {(Sync ∧ TERM, C)}                                       **)

  Lemma step_IV_par : Sig ⊢ Par {{ tele_pre }} tele {{ mk_assertion (f_and Sync (term_formula tele)) qC }}.
  Proof. exact (Distributed Sig tele_pre Sync qC tele qC_effect step_I step_III). Qed.

  Lemma step_IV_tot : Sig ⊢ Tot {{ tele_pre }} tele {{ mk_assertion (f_and Sync (term_formula tele)) qC }}.
  Proof.
    exact (Distributed_tot Sig tele_pre Sync qC tele t_pend xi qC_effect
             xi_fresh t_pend_int term_when_blocked step_I step_III step_III').
  Qed.

  (** ** Step V — Obtain the target state

        Step IV    (Sync ∧ TERM, C) ⊨ (true, I ⊗ I ⊗ ρψ)
        ───────────────────────────────────────────── (Conseq)
        ⊢ {(true, ρψ ⊗ Φ⁺)} tele {(true, I ⊗ I ⊗ ρψ)}                                          **)

  Lemma tele_derivable_par : Sig ⊢ Par {{ tele_pre }} tele {{ tele_post }}.
  Proof.
    exact (Conseq_prog Sig Par tele_pre tele_pre _ tele_post tele post_effect (entails_refl Sig tele_pre)
             step_IV_par final_entails).
  Qed.

  Lemma tele_derivable_tot : Sig ⊢ Tot {{ tele_pre }} tele {{ tele_post }}.
  Proof.
    exact (Conseq_prog Sig Tot tele_pre tele_pre _ tele_post tele post_effect (entails_refl Sig tele_pre)
             step_IV_tot final_entails).
  Qed.

  (** ****************************************************************** **)
  (** * Part 6 — Theorem 6.1, by soundness                               **)
  (** ****************************************************************** **)

  (** Theorem 5.1 (1) applied to the derivation: the triple is valid for
      partial correctness. **)
  Theorem teleportation_par : Sig ⊨ₚ {{ tele_pre }} tele {{ tele_post }}.
  Proof.
    exact (soundness_par 3 Sig tele_wf_interp tele_standard_rels tele_pre tele_post tele
             tele_well_formed tele_separated tele_derivable_par).
  Qed.

  (** Theorem 6.1 (correctness of teleportation), by Theorem 5.1 (2): from
      ρψ ⊗ Φ⁺, every computation terminates with probability one and
      leaves ψ in B. **)
  Theorem teleportation : Sig ⊨ₜ {{ tele_pre }} tele {{ tele_post }}.
  Proof.
    exact (soundness_tot 3 Sig tele_wf_interp tele_standard_rels tele_pre tele_post tele
             tele_well_formed tele_separated tele_derivable_tot).
  Qed.

End Spec.
