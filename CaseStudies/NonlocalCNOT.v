(** * Non-local CNOT (Appendix C.1).

    Alice owns the control qubit C and her half A of a shared Bell pair,
    Bob owns the target T and his half B.  Alice entangles C into A and
    measures A; Bob entangles B into T, applies H to B and measures B.  Each
    sends its bit to the other, in either order: Alice's bit enables Bob's
    X[T] correction and Bob's bit enables Alice's Z[C] correction.  The
    result is CNOT[C, T] applied to the input, which may be entangled
    across C and T.

           Alice                                Bob
      ──────────────────────────────────    ──────────────────────────────────
      CNOT[C, A]; m1 := M[A];               CNOT[B, T]; H[B]; m2 := M[B];
      pA := 0; dA := false;                 pB := 0; dB := false;
      do ¬dA; c1!m1 → dA := true            do pB = 0; c1?i →
       □ pA = 0; c2?j →                         if i = 1 then X[T] fi; pB := 1
          if j = 1 then Z[C] fi; pA := 1     □ ¬dB; c2!m2 → dB := true
      od                                    od

    This is the program RCNOTProgram of Figure 10.  The file proves, in the proof
    system of Figure 4, for |ψ⟩ = α|00⟩ + β|01⟩ + γ|10⟩ + δ|11⟩ normalized
    and |χ₀⟩ = α|00⟩ + β|01⟩ + γ|11⟩ + δ|10⟩ = CNOT |ψ⟩,
        ⊢tot {(true, |Φ⁺⟩_{AB} |ψ⟩_{CT})} RCNOT {(true, |χ₀⟩_{CT})}
    and then, by Theorem 5.1, Theorem C.1.

    Shape of the derivation.  The qubits are ordered A, B, C, T.  The
    invariant of the main loops is (θ, C) with C = I ⊗ I ⊗ Corr(px, pz),
    Corr(u, v) = (Z_C^v X_T^u) |χ₀⟩⟨χ₀| (Z_C^v X_T^u)† the frame with the
    corrections still pending, px read from pB and m1, pz from pA and m2.
    Both measurements happen in the initialization block, Alice's before
    Bob's gates; the branch precondition the rules produce interleaves
    Alice's projector with Bob's gates, and equals U† (|u⟩⟨u| ⊗ |v⟩⟨v| ⊗
    Corr u v) U because a projector on A commutes with gates on B and T
    (equation (79)).  The matrix content is Lemma C.2
    (CaseStudies/NonlocalCNOTComplete.v). **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia.
From QuantumLib Require Import Matrix Quantum Pad.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
From Locqhl.CaseStudies Require Import Common.
From Locqhl.CaseStudies Require NonlocalCNOTComplete.
Import ListNotations.
Open Scope com_scope.
Open Scope proc_scope.
Local Open Scope nat_scope.

(** ****************************************************************** **)
(** * Part 1 — The protocol                                            **)
(** ****************************************************************** **)

(** Quantum variables: A and B the shared pair, C Alice's control, T Bob's
    target. **)
Definition A : qvar := qv_name 0.
Definition B : qvar := qv_name 1.
Definition C : qvar := qv_name 2.
Definition T : qvar := qv_name 3.
Definition qA : reg := r_qvar A.
Definition qB : reg := r_qvar B.
Definition qC : reg := r_qvar C.
Definition qT : reg := r_qvar T.

(** Classical variables: outcomes m1 (Alice), m2 (Bob); received bits i
    (Bob) and j (Alice); sent flags dA, dB; completion bits pA, pB. **)
Definition m1 : var := 0.
Definition m2 : var := 1.
Definition i  : var := 2.
Definition j  : var := 3.
Definition dA : var := 4.
Definition dB : var := 5.
Definition pA : var := 6.
Definition pB : var := 7.

(** Channels: c1 from Alice to Bob, c2 from Bob to Alice. **)
Definition c1 : chan := 0.
Definition c2 : chan := 1.

Definition CNOT : usym := 0.
Definition H    : usym := 1.
Definition Z    : usym := 2.
Definition X    : usym := 3.
Definition Meas : msym := 0.

Definition fixX : lblock := <{ if (b_eq (e_var i) (e_nat 1)) then X @ [qT] else skip fi }>.
Definition fixZ : lblock := <{ if (b_eq (e_var j) (e_nat 1)) then Z @ [qC] else skip fi }>.

Definition alice : gproc :=
  <{ CNOT @ [qC; qA] ; m1 <- Meas @ [qA] ; pA := (e_nat 0) ; dA := e_false }>
  ⨾ [ b_not (b_var dA) ;; c1 ‼ e_var m1 ⟶ <{ dA := e_true }> ;
      b_eq (e_var pA) (e_nat 0) ;; c2 ⁇ j ⟶ <{ fixZ ; pA := (e_nat 1) }> ].

Definition bob : gproc :=
  <{ CNOT @ [qB; qT] ; H @ [qB] ; m2 <- Meas @ [qB] ; pB := (e_nat 0) ; dB := e_false }>
  ⨾ [ b_eq (e_var pB) (e_nat 0) ;; c1 ⁇ i ⟶ <{ fixX ; pB := (e_nat 1) }> ;
      b_not (b_var dB) ;; c2 ‼ e_var m2 ⟶ <{ dB := e_true }> ].

Definition rcnot : program := [alice; bob].

(** Named pieces of [rcnot], definitionally equal to its subterms. **)
Definition sendA : branch := b_not (b_var dA) ;; c1 ‼ e_var m1 ⟶ <{ dA := e_true }>.
Definition recvA : branch := b_eq (e_var pA) (e_nat 0) ;; c2 ⁇ j ⟶ <{ fixZ ; pA := (e_nat 1) }>.
Definition recvB : branch := b_eq (e_var pB) (e_nat 0) ;; c1 ⁇ i ⟶ <{ fixX ; pB := (e_nat 1) }>.
Definition sendB : branch := b_not (b_var dB) ;; c2 ‼ e_var m2 ⟶ <{ dB := e_true }>.

(** ****************************************************************** **)
(** * Part 2 — The structure Σ                                         **)
(** ****************************************************************** **)

(** Four qubits: A at position 0, B at 1, C at 2, T at 3. **)
Definition pos : qvar -> nat := name_pos 4.

Lemma pos_lt4 : forall u, (pos u < 4)%nat.
Proof. intro u. apply name_pos_lt. lia. Qed.

Local Open Scope matrix_scope.

Definition rc_uu (U : usym) (vs : list val) (qs : list qvar) : Square (2 ^ 4) :=
  match U, qs with
  | 0, [a; b] => if pos a =? pos b then I (2 ^ 4) else pad_ctrl 4 (pos a) (pos b) σx
  | 1, [a]    => pad_u 4 (pos a) hadamard
  | 2, [a]    => pad_u 4 (pos a) σz
  | 3, [a]    => pad_u 4 (pos a) σx
  | _, _      => I (2 ^ 4)
  end.

Definition Sig : interp 4 :=
  {| i_fn := std_fn; i_rl := std_rl; i_pos := pos; i_uu := rc_uu; i_mm := std_mm 4 pos |}.

Lemma rc_standard_rels : standard_rels Sig.
Proof. apply (std_rl_standard 4 Sig). reflexivity. Qed.

Lemma rc_gates_padded : forall U vs qs, padded 4 (rc_uu U vs qs) (map pos qs).
Proof.
  intros U vs qs. unfold rc_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; cbn [map];
    try (apply pd_I); try (apply pd_u; [auto with wf_db | left; reflexivity]).
  destruct (pos a =? pos b) eqn:E; [apply pd_I |].
  apply pd_ctrl; [auto with wf_db | apply Nat.eqb_neq; exact E | left; reflexivity | right; left; reflexivity].
Qed.

Lemma rc_wf_interp : wf_interp Sig.
Proof.
  apply (wf_interp_of 4 Sig); [| exact pos_lt4 | reflexivity | exact rc_gates_padded].
  intros U vs qs. simpl. unfold rc_uu.
  destruct U as [| [| [| [| U]]]]; destruct qs as [| a [| b [| c qs]]]; simpl;
    try apply id_unitary;
    try (apply (pad_u_unitary 4); [apply pos_lt4 | first [apply H_unitary | apply σz_unitary | apply σx_unitary]]).
  destruct (pos a =? pos b) eqn:E; [apply id_unitary |].
  apply (pad_ctrl_unitary 4); [apply Nat.eqb_neq; exact E | apply pos_lt4 | apply pos_lt4 | apply σx_unitary].
Qed.

Lemma rc_well_formed : well_formed rcnot.
Proof. prove_well_formed rcnot. Qed.

Lemma rc_separated : separated Sig rcnot.
Proof. prove_separated rcnot. Qed.

(** ****************************************************************** **)
(** * Part 3 — The specification                                       **)
(** ****************************************************************** **)

(** The matrices stay folded under [cbn]. **)
Local Arguments NonlocalCNOTComplete.psi : simpl never.
Local Arguments NonlocalCNOTComplete.chi0 : simpl never.
Local Arguments NonlocalCNOTComplete.U : simpl never.

(** The branch preconditions the rules produce interleave Alice's outcome
    projector with Bob's gates.  Two conjugations by commuting operators
    may be exchanged ... **)
Lemma comm_adj : forall n (K L : Square n), K † = K -> K × L = L × K -> K × L † = L † × K.
Proof.
  intros n K L HK HKL. transitivity (K † × L †); [rewrite HK; reflexivity |].
  rewrite <- Mmult_adjoint, <- HKL, Mmult_adjoint, HK. reflexivity.
Qed.

Lemma dual_swap : forall dim (K L M : Square (2 ^ dim)),
    K † = K -> K × L = L × K -> dual K (dual L M) = dual L (dual K M).
Proof.
  intros dim K L M HK HKL. unfold dual. rewrite HK.
  pose proof (comm_adj _ K L HK HKL) as HKL'.
  rewrite !Mmult_assoc, <- (Mmult_assoc K (L †)), HKL', Mmult_assoc, <- HKL. reflexivity.
Qed.

(** ... so Alice's projector moves inward past Bob's gates (79), and the
    branch precondition is U† (P ⊗ Q ⊗ C) U with U = H[B] CNOT[B,T] CNOT[C,A]. **)
Lemma chain : forall (P Q : Square 2) (Cm : Square 4),
    WF_Matrix P -> WF_Matrix Q -> WF_Matrix Cm ->
    P † = P -> P × P = P -> Q † = Q -> Q × Q = Q ->
    dual (pad_ctrl 4 2 0 σx)
      (dual (pad_u 4 0 P)
         (dual (pad_ctrl 4 1 3 σx)
            (dual (pad_u 4 1 hadamard)
               (dual (pad_u 4 1 Q) (I 2 ⊗ I 2 ⊗ Cm)))))
    = NonlocalCNOTComplete.U † × (P ⊗ Q ⊗ Cm) × NonlocalCNOTComplete.U.
Proof.
  intros P Q Cm WFP WFQ WFC HPh HPi HQh HQi.
  (* Bob's projector collapses onto the B factor *)
  assert (HQ : dual (pad_u 4 1 Q) (I 2 ⊗ I 2 ⊗ Cm) = I 2 ⊗ Q ⊗ Cm).
  { unfold dual, pad_u, pad. cbn. restore_dims.
    rewrite !kron_adjoint, !id_adjoint_eq, HQh. restore_dims.
    rewrite !kron_mixed_product. Msimpl. rewrite HQi. reflexivity. }
  rewrite HQ.
  (* Alice's projector commutes with Bob's two gates *)
  assert (HK : (pad_u 4 0 P) † = pad_u 4 0 P) by (rewrite pad_u_adjoint, HPh; reflexivity).
  assert (HKBT : pad_u 4 0 P × pad_ctrl 4 1 3 σx = pad_ctrl 4 1 3 σx × pad_u 4 0 P)
    by (apply pad_A_ctrl_commutes; auto with wf_db).
  assert (HKHB : pad_u 4 0 P × pad_u 4 1 hadamard = pad_u 4 1 hadamard × pad_u 4 0 P)
    by (apply pad_A_B_commutes; auto with wf_db).
  rewrite (dual_swap _ (pad_u 4 0 P) (pad_ctrl 4 1 3 σx) _ HK HKBT).
  rewrite (dual_swap _ (pad_u 4 0 P) (pad_u 4 1 hadamard) _ HK HKHB).
  (* and then collapses onto the A factor *)
  assert (HP : dual (pad_u 4 0 P) (I 2 ⊗ Q ⊗ Cm) = P ⊗ Q ⊗ Cm).
  { unfold dual, pad_u, pad. cbn. rewrite kron_1_l by assumption.
    assert (E : P ⊗ I 8 = P ⊗ I 2 ⊗ I 4).
    { replace (I 8) with (I 2 ⊗ I 4) by (rewrite id_kron; reflexivity).
      restore_dims. rewrite kron_assoc by auto with wf_db. reflexivity. }
    rewrite E. restore_dims.
    rewrite !kron_adjoint, !id_adjoint_eq, HPh. restore_dims.
    rewrite !kron_mixed_product. Msimpl. rewrite HPi. reflexivity. }
  rewrite HP.
  unfold dual, NonlocalCNOTComplete.U, NonlocalCNOTComplete.HB, NonlocalCNOTComplete.BT,
    NonlocalCNOTComplete.CA.
  rewrite !Mmult_adjoint, !Mmult_assoc. reflexivity.
Qed.

Section Input.

  (** The input |ψ⟩ = α|00⟩ + β|01⟩ + γ|10⟩ + δ|11⟩ on (C, T), normalized. **)
  Variable α β γ δ : Complex.C.
  Hypothesis norm_psi : (NonlocalCNOTComplete.psi α β γ δ) † × NonlocalCNOTComplete.psi α β γ δ = I 1.

  (** The frame "χ₀ with Z_C^v X_T^u still pending" (NonlocalCNOTComplete.v). **)
  Definition Corr (u v : nat) : Square 4 := NonlocalCNOTComplete.Corr α β γ δ u v.
  Local Arguments Corr : simpl never.

  Lemma WF_Corr : forall u v, WF_Matrix (Corr u v).
  Proof. exact (NonlocalCNOTComplete.WF_Corr α β γ δ). Qed.
  #[local] Hint Resolve WF_Corr : wf_db.

  Lemma Corr_herm : forall u v, (Corr u v) † = Corr u v.
  Proof. exact (NonlocalCNOTComplete.Corr_herm α β γ δ). Qed.

  Lemma Corr_idem : forall u v, Corr u v × Corr u v = Corr u v.
  Proof. exact (NonlocalCNOTComplete.Corr_idem α β γ δ norm_psi). Qed.

  (** X on T undoes a pending X, Z on C a pending Z, and with no pending
      correction the frame is |χ₀⟩⟨χ₀|. **)
  Lemma corr_X : forall v, Corr 1 v = (I 2 ⊗ σx) † × Corr 0 v × (I 2 ⊗ σx).
  Proof. exact (NonlocalCNOTComplete.corr_X α β γ δ). Qed.

  Lemma corr_Z : forall u, Corr u 1 = (σz ⊗ I 2) † × Corr u 0 × (σz ⊗ I 2).
  Proof. exact (NonlocalCNOTComplete.corr_Z α β γ δ). Qed.

  Lemma corr_00 : Corr 0 0 = NonlocalCNOTComplete.chi0 α β γ δ × (NonlocalCNOTComplete.chi0 α β γ δ) †.
  Proof. exact (NonlocalCNOTComplete.corr_00 α β γ δ). Qed.

  Lemma WF_chi0 : WF_Matrix (NonlocalCNOTComplete.chi0 α β γ δ).
  Proof. exact (NonlocalCNOTComplete.WF_chi0 α β γ δ). Qed.
  #[local] Hint Resolve WF_chi0 NonlocalCNOTComplete.WF_U NonlocalCNOTComplete.WF_Sblk : wf_db.

  (** ** Effects **)

  Lemma is_effect_ct : forall Cm : Square 4,
      WF_Matrix Cm -> Cm † = Cm -> Cm × Cm = Cm -> is_effect (dim := 4) (I 2 ⊗ I 2 ⊗ Cm).
  Proof.
    intros Cm WC Hh Hi. apply herm_idem_effect; [auto with wf_db | |].
    - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq, Hh. reflexivity.
    - restore_dims. rewrite !kron_mixed_product, !Mmult_1_l, Hi by auto with wf_db. reflexivity.
  Qed.

  Lemma is_effect_corr : forall u v, is_effect (dim := 4) (I 2 ⊗ I 2 ⊗ Corr u v).
  Proof. intros u v. apply is_effect_ct; auto using Corr_herm, Corr_idem with wf_db. Qed.

  Lemma is_effect_chi :
      is_effect (dim := 4) (I 2 ⊗ I 2 ⊗ (NonlocalCNOTComplete.chi0 α β γ δ × (NonlocalCNOTComplete.chi0 α β γ δ) †)).
  Proof. rewrite <- corr_00. apply is_effect_corr. Qed.

  (** ** Conjugation by the corrections **)

  Lemma padT_dual : forall (M : Square 2) (Cm : Square 4),
      WF_Matrix M -> WF_Matrix Cm ->
      dual (pad_u 4 3 M) (I 2 ⊗ I 2 ⊗ Cm) = I 2 ⊗ I 2 ⊗ ((I 2 ⊗ M) † × Cm × (I 2 ⊗ M)).
  Proof. intros M Cm WM WC. exact (NonlocalCNOTComplete.padT_conj M Cm WM WC). Qed.

  Lemma padC_dual : forall (M : Square 2) (Cm : Square 4),
      WF_Matrix M -> WF_Matrix Cm ->
      dual (pad_u 4 2 M) (I 2 ⊗ I 2 ⊗ Cm) = I 2 ⊗ I 2 ⊗ ((M ⊗ I 2) † × Cm × (M ⊗ I 2)).
  Proof. intros M Cm WM WC. exact (NonlocalCNOTComplete.padC_conj M Cm WM WC). Qed.

  (** ** Pre- and postcondition (Theorem C.1) **)

  Definition rc_pre : assertion 4 :=
    mk_assertion f_true
      (q_sym (fun _ => Some ((∣Φ+⟩ × ∣Φ+⟩ †) ⊗ (NonlocalCNOTComplete.psi α β γ δ × (NonlocalCNOTComplete.psi α β γ δ) †))) []).

  Definition qChi : qpred 4 :=
    q_sym (fun _ => Some (I 2 ⊗ I 2 ⊗ (NonlocalCNOTComplete.chi0 α β γ δ × (NonlocalCNOTComplete.chi0 α β γ δ) †))) [].

  Definition rc_post : assertion 4 := mk_assertion f_true qChi.

  (** ** The invariant of the main loops **)

  (** C = I ⊗ I ⊗ Corr(px, pz): the X correction on T is pending while
      pB ≠ 1 (bit m1), the Z correction on C while pA ≠ 1 (bit m2).  The
      symbol takes the parameters pA, pB, m1, m2. **)
  Definition corr_op (vs : list val) : option (Square (2 ^ 4)) :=
    Some (I 2 ⊗ I 2 ⊗ Corr (pendi (nth 1 vs dflt) (nth 2 vs dflt))
                           (pendi (nth 0 vs dflt) (nth 3 vs dflt))).

  Definition qCorr : qpred 4 := q_sym corr_op [e_var pA; e_var pB; e_var m1; e_var m2].

  Lemma corr_sym_effect : forall es, is_qpred Sig (q_sym corr_op es).
  Proof. intros es σ M HM. cbn in HM. injection HM as <-. apply is_effect_corr. Qed.

  Lemma qCorr_effect : is_qpred Sig qCorr.
  Proof. apply corr_sym_effect. Qed.

  Definition bv (x : var) : formula := f_bexp (b_var x).
  Definition is1 (x : var) : formula := f_eq (e_var x) (e_nat 1).
  Definition isbit (x : var) : formula := f_or (f_eq (e_var x) (e_nat 0)) (is1 x).

  (** The bookkeeping part of θ: each sent flag agrees with the completion
      bit of its receiver, and the completion bits are bits. **)
  Definition flags_ok : formula :=
    f_and (f_and (f_iff (bv dA) (is1 pB)) (f_iff (bv dB) (is1 pA)))
          (f_and (isbit pA) (isbit pB)).

  Definition y1 : var := 8.
  Definition y2 : var := 9.

  Definition chi (u v : expr) : formula :=
    f_and (f_and (f_and f_true (f_eq (e_var m1) u)) (f_eq (e_var m2) v)) flags_ok.

  (** The precondition of the initialization block for symbolic outcomes
      y1, y2: Alice's CNOT and projector, Bob's CNOT, H and projector,
      and C with the completion bits 0. **)
  Definition Apre : qpred 4 :=
    q_gate CNOT [] [qC; qA]
      (q_meas Meas (e_var y1) [qA]
         (q_gate CNOT [] [qB; qT]
            (q_gate H [] [qB]
               (q_meas Meas (e_var y2) [qB]
                  (q_sym corr_op [e_nat 0; e_nat 0; e_var y1; e_var y2]))))).

  Definition at_uv (Q : assertion 4) (u v : BinInt.Z) : assertion 4 :=
    assertion_subst (assertion_subst Q y1 (e_int u)) y2 (e_int v).

  Definition br (u v : BinInt.Z) : qpred 4 * formula :=
    (quantum_part (at_uv (mk_assertion f_true Apre) u v),
     classical_part (at_uv (mk_assertion (chi (e_var y1) (e_var y2)) qCorr) u v)).

  Definition four : list (qpred 4 * formula) := [br 0 0; br 0 1; br 1 0; br 1 1].

  Definition theta : formula := fdisj (map snd four).

  Definition Inv : assertion 4 := mk_assertion theta qCorr.

  (** ** The branch preconditions, as matrices **)

  Lemma denote_br : forall σ u v,
      (u = 0 \/ u = 1)%Z -> (v = 0 \/ v = 1)%Z ->
      qpred_denote Sig σ (fst (br u v))
      = Some (NonlocalCNOTComplete.U † × (Pi (bit (v_int u)) ⊗ Pi (bit (v_int v)) ⊗ Corr (bit (v_int u)) (bit (v_int v)))
              × NonlocalCNOTComplete.U).
  Proof.
    intros σ u v Hu Hv.
    destruct Hu as [-> | ->]; destruct Hv as [-> | ->]; cbn; f_equal;
      apply chain; auto using braket0_herm, braket1_herm, braket0_idem, braket1_idem with wf_db.
  Qed.

  Definition Ssum : Square (2 ^ 4) :=
    NonlocalCNOTComplete.U † × (Pi 0 ⊗ Pi 0 ⊗ Corr 0 0) × NonlocalCNOTComplete.U
    .+ (NonlocalCNOTComplete.U † × (Pi 0 ⊗ Pi 1 ⊗ Corr 0 1) × NonlocalCNOTComplete.U
    .+ (NonlocalCNOTComplete.U † × (Pi 1 ⊗ Pi 0 ⊗ Corr 1 0) × NonlocalCNOTComplete.U
    .+ NonlocalCNOTComplete.U † × (Pi 1 ⊗ Pi 1 ⊗ Corr 1 1) × NonlocalCNOTComplete.U)).

  Lemma denote_sum : forall σ, qpred_denote Sig σ (qsum (map fst four)) = Some Ssum.
  Proof.
    intro σ.
    change (qsum (map fst four))
      with (q_add (fst (br 0 0)) (q_add (fst (br 0 1)) (q_add (fst (br 1 0)) (q_add (fst (br 1 1)) q_zero)))).
    cbn [qpred_denote].
    rewrite (denote_br σ 0 0), (denote_br σ 0 1), (denote_br σ 1 0), (denote_br σ 1 1) by auto.
    f_equal. rewrite Mplus_0_r. reflexivity.
  Qed.

  Lemma Ssum_eq : Ssum = NonlocalCNOTComplete.U † × NonlocalCNOTComplete.Sblk α β γ δ × NonlocalCNOTComplete.U.
  Proof.
    unfold Ssum, NonlocalCNOTComplete.Sblk.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mplus_assoc. reflexivity.
  Qed.

  Lemma proj_effect : is_effect (dim := 4) Ssum.
  Proof.
    rewrite Ssum_eq. apply herm_idem_effect.
    - auto with wf_db.
    - rewrite !Mmult_adjoint, adjoint_involutive, (NonlocalCNOTComplete.Sblk_herm α β γ δ), !Mmult_assoc.
      reflexivity.
    - rewrite !Mmult_assoc, <- (Mmult_assoc NonlocalCNOTComplete.U), NonlocalCNOTComplete.U_flip, Mmult_1_l
        by auto with wf_db.
      rewrite <- (Mmult_assoc (NonlocalCNOTComplete.Sblk α β γ δ)), (NonlocalCNOTComplete.Sblk_idem α β γ δ norm_psi).
      reflexivity.
  Qed.

  Lemma sum_effect : is_qpred Sig (qsum (map fst four)).
  Proof. intros σ M HM. rewrite denote_sum in HM. injection HM as <-. exact proj_effect. Qed.

  (** The mathematical content: Lemma C.2, the input is below the sum of
      the four branch preconditions. **)
  Lemma bell :
      (∣Φ+⟩ × ∣Φ+⟩ †) ⊗ (NonlocalCNOTComplete.psi α β γ δ × (NonlocalCNOTComplete.psi α β γ δ) †) ⊑ Ssum.
  Proof. exact (NonlocalCNOTComplete.rcnot_completeness α β γ δ norm_psi). Qed.

  (** **************************************************************** **)
  (** * Part 4 — The assertions of the derivation, and its side conditions **)
  (** **************************************************************** **)

  (** The derivation (Part 5) consists of rule applications only; every
      premise that is not a triple is discharged here, by name. **)

  Ltac wf_q :=
    unfold wf_assertion;
    cbn [quantum_part pre_unitary pre_meas post_meas assertion_subst assertion_restrict
         qpred_subst expr_subst reg_subst map Nat.eqb];
    repeat (first [apply is_qpred_gate | apply is_qpred_meas]; [exact rc_wf_interp |]);
    apply corr_sym_effect.

  (** ** The assertions of the initialization block, for symbolic outcomes y1, y2 **)

  (** After the block: (χ(y1, y2), C). **)
  Definition Post0 : assertion 4 := mk_assertion (chi (e_var y1) (e_var y2)) qCorr.

  (** Bob's Meas postcondition without the bookkeeping: Alice's outcome and
      her assignments (pA = 0, dA false), C read at pB = 0. **)
  Definition Gm : assertion 4 :=
    mk_assertion (f_and (f_and f_true (f_eq (e_var m1) (e_var y1)))
                        (f_and (f_eq (e_var pA) (e_nat 0)) (f_not (bv dA))))
                 (q_sym corr_op [e_var pA; e_nat 0; e_var m1; e_var m2]).

  (** Alice's Meas postcondition: C with both completion bits 0 and Bob's
      block conjugated in. **)
  Definition G1 : assertion 4 :=
    mk_assertion f_true
      (q_gate CNOT [] [qB; qT]
         (q_gate H [] [qB]
            (q_meas Meas (e_var y2) [qB] (q_sym corr_op [e_nat 0; e_nat 0; e_var m1; e_var y2])))).

  (** Reading S_init = CNOT[C,A]; m1 := M[A]; pA := 0; dA := false;
      CNOT[B,T]; H[B]; m2 := M[B]; pB := 0; dB := false forwards, the
      assertion before each command: **)
  Definition I_meas1 : assertion 4 := pre_meas G1 m1 y1 Meas [qA].
  Definition I_H     : assertion 4 := pre_unitary (pre_meas Gm m2 y2 Meas [qB]) H [] [qB].
  Definition I_bob   : assertion 4 := pre_unitary I_H CNOT [] [qB; qT].
  Definition I_dA    : assertion 4 := assertion_subst I_bob dA e_false.
  Definition I_pA    : assertion 4 := assertion_subst I_dA pA (e_nat 0).
  Definition I_meas2 : assertion 4 := pre_meas Gm m2 y2 Meas [qB].
  Definition I_dB    : assertion 4 := assertion_subst Post0 dB e_false.
  Definition I_pB    : assertion 4 := assertion_subst I_dB pB (e_nat 0).

  Lemma Apre_pre : mk_assertion f_true Apre = pre_unitary I_meas1 CNOT [] [qC; qA].
  Proof. reflexivity. Qed.

  (** ** The assertions of the communication bodies **)

  (** c1: the invariant with pB read as 1, and the assertion before Bob's
      conditional X: i = m1 and pB still not 1. **)
  Definition Inv1 : assertion 4 := assertion_subst Inv pB (e_nat 1).
  Definition GifX : assertion 4 :=
    mk_assertion (f_and (classical_part Inv1) (f_and (f_eq (e_var i) (e_var m1)) (f_not (is1 pB)))) qCorr.
  Definition GifX_d : assertion 4 := assertion_subst GifX dA e_true.

  (** c2: the invariant with dB read as true and then pA as 1, and the
      assertion before Alice's conditional Z. **)
  Definition InvB : assertion 4 := assertion_subst Inv dB e_true.
  Definition Inv2 : assertion 4 := assertion_subst InvB pA (e_nat 1).
  Definition GifZ : assertion 4 :=
    mk_assertion (f_and (classical_part Inv2) (f_and (f_eq (e_var j) (e_var m2)) (f_not (is1 pA)))) qCorr.

  (** ** The assertions of the bound-function premises **)

  Definition t_pend : expr := e_app pending [e_var dA; e_var dB].
  Definition xi : var := 10.

  Definition Bpost : assertion 4 := mk_assertion (f_bexp (b_lt t_pend (e_var xi))) q_id.
  Definition B_pB  : assertion 4 := mk_assertion (formula_subst (classical_part Bpost) pB (e_nat 1)) q_id.
  Definition B_dA  : assertion 4 := assertion_subst B_pB dA e_true.
  Definition B_dB  : assertion 4 := mk_assertion (formula_subst (classical_part Bpost) dB e_true) q_id.
  Definition B_pA  : assertion 4 := mk_assertion (formula_subst (classical_part B_dB) pA (e_nat 1)) q_id.

  Ltac wf_id :=
    unfold wf_assertion;
    cbn [quantum_part assertion_subst assertion_restrict pre_unitary qpred_subst Bpost B_pB B_dB B_pA];
    try (apply is_qpred_gate; [exact rc_wf_interp |]); exact (id_effect 4 Sig).

  (** ** Side conditions of Meas and Aux-Subst: fresh variables **)

  Lemma y1_fresh : ~ In y1 (assertion_vars G1).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_fresh : ~ In y2 (assertion_vars Gm).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y1_aux : ~ In y1 (lblock_read (init_block rcnot) ++ lblock_change (init_block rcnot)).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma y2_aux : ~ In y2 (lblock_read (init_block rcnot) ++ lblock_change (init_block rcnot)).
  Proof. vm_compute. intuition congruence. Qed.

  Lemma xi_fresh : ~ In xi (formula_vars theta ++ expr_vars t_pend ++ program_cv rcnot).
  Proof. vm_compute. intuition congruence. Qed.

  (** ** Side condition of Branch-Accum **)

  Lemma four_exclusive : forall k l Ak ψk Al ψl, k <> l ->
      nth_error four k = Some (Ak, ψk) -> nth_error four l = Some (Al, ψl) -> exclusive Sig ψk ψl.
  Proof.
    intros k l Ak ψk Al ψl Hkl Hk Hl.
    assert (Hk4 : k < length four) by (apply nth_error_Some; rewrite Hk; discriminate).
    assert (Hl4 : l < length four) by (apply nth_error_Some; rewrite Hl; discriminate).
    cbn in Hk4, Hl4.
    destruct k as [| [| [| [| k]]]]; destruct l as [| [| [| [| l]]]]; try lia;
      cbn [four nth_error] in Hk, Hl; unfold br in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
      intros σ [H1 H2]; unfold holds in H1, H2; cbn in H1, H2;
      repeat match goal with Hx : andb _ _ = true |- _ => apply andb_true_iff in Hx; destruct Hx end;
      match goal with
      | Ha : val_eqb ?v (v_int ?a) = true, Hb : val_eqb ?v (v_int ?b) = true |- _ =>
          pose proof (val_eqb_int_inj _ _ _ Ha Hb) as Hab; discriminate Hab
      end.
  Qed.

  (** ** The entailments of the Conseq steps **)

  (** Step I: Alice's Meas postcondition entails the assertion before her
      assignments; Bob's entails the bookkeeping conjunct. **)
  Lemma meas1_to_pA : post_meas G1 m1 y1 ⊨[Sig] I_pA.
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *. rewrite Hs. reflexivity.
    - intros σ _. split; intro Hd; exact Hd.
    - intros σ M N _ HM HN. cbn in HM, HN. rewrite HM in HN. injection HN as <-. apply lowner_refl.
  Qed.

  Lemma meas2_to_flags : post_meas Gm m2 y2 ⊨[Sig] I_pB.
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hm2]. apply andb_true_iff in Hs as [Hm1 Hs].
      apply andb_true_iff in Hs as [HpA HdA]. apply negb_true_iff in HdA.
      rewrite Hm1, Hm2, HpA, HdA, (val_eqb_0_not_1 _ HpA). reflexivity.
    - intros σ _. split; intro Hd; exact Hd.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step I: Lemma C.2, the input is below the sum of the four branch
      preconditions. **)
  Lemma pre_to_sum : rc_pre ⊨[Sig] mk_assertion f_true (qsum (map fst four)).
  Proof.
    split; [| split].
    - intros σ Hs. exact Hs.
    - intros σ _. split; intros _; eexists; [apply denote_sum | reflexivity].
    - intros σ M N _ HM HN. cbn in HM. injection HM as <-. rewrite denote_sum in HN. injection HN as <-.
      exact bell.
  Qed.

  Local Arguments pendi : simpl never.
  Local Arguments bit : simpl never.

  (** Step II: with i = m1 = 1 the pending X on T is X† C X, with i = 0
      nothing is pending; the same for Z on C with j, m2. **)
  Lemma X_fires : assertion_restrict GifX (b_eq (e_var i) (e_nat 1)) ⊨[Sig] pre_unitary Inv1 X [] [qT].
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [Hs Hi1]. apply andb_true_iff in Hs as [_ Hs].
      apply andb_true_iff in Hs as [Him HpB]. apply negb_true_iff in HpB.
      rewrite (pendi_unset _ _ HpB), pendi_one.
      rewrite (bit_1 (σ m1)) by (rewrite (val_eqb_bit _ _ Him); exact Hi1).
      rewrite padT_dual by auto with wf_db. rewrite <- corr_X. apply lowner_refl.
  Qed.

  Lemma X_skipped : assertion_restrict GifX (b_not (b_eq (e_var i) (e_nat 1))) ⊨[Sig] Inv1.
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [Hs Hi1]. apply andb_true_iff in Hs as [_ Hs].
      apply andb_true_iff in Hs as [Him HpB]. apply negb_true_iff in HpB. apply negb_true_iff in Hi1.
      rewrite (pendi_unset _ _ HpB), pendi_one.
      rewrite (bit_0 (σ m1)) by (rewrite (val_eqb_bit _ _ Him); exact Hi1).
      apply lowner_refl.
  Qed.

  Lemma Z_fires : assertion_restrict GifZ (b_eq (e_var j) (e_nat 1)) ⊨[Sig] pre_unitary Inv2 Z [] [qC].
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [Hs Hj1]. apply andb_true_iff in Hs as [_ Hs].
      apply andb_true_iff in Hs as [Hjm HpA]. apply negb_true_iff in HpA.
      rewrite (pendi_unset _ _ HpA), pendi_one.
      rewrite (bit_1 (σ m2)) by (rewrite (val_eqb_bit _ _ Hjm); exact Hj1).
      rewrite padC_dual by auto with wf_db. rewrite <- corr_Z. apply lowner_refl.
  Qed.

  Lemma Z_skipped : assertion_restrict GifZ (b_not (b_eq (e_var j) (e_nat 1))) ⊨[Sig] Inv2.
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [Hs Hj1]. apply andb_true_iff in Hs as [_ Hs].
      apply andb_true_iff in Hs as [Hjm HpA]. apply negb_true_iff in HpA. apply negb_true_iff in Hj1.
      rewrite (pendi_unset _ _ HpA), pendi_one.
      rewrite (bit_0 (σ m2)) by (rewrite (val_eqb_bit _ _ Hjm); exact Hj1).
      apply lowner_refl.
  Qed.

  (** Step III: the guards give the assertions before the bodies. **)
  Lemma theta_ints : forall σ, formula_holds Sig σ theta = true ->
      (exists u, val_eqb (σ m1) (v_int u) = true) /\ (exists v, val_eqb (σ m2) (v_int v) = true).
  Proof.
    intros σ Hs. cbn in Hs. rewrite !orb_true_iff, !andb_true_iff in Hs.
    destruct Hs as [[[Hm Hm'] _] | [[[Hm Hm'] _] | [[[Hm Hm'] _] | [[[Hm Hm'] _] | Hf]]]];
      try discriminate Hf; split; eexists; eassumption.
  Qed.

  Lemma guard_to_GifX :
      mk_assertion (pair_guard theta sendA recvB) qCorr ⊨[Sig] assertion_subst GifX_d i (e_var m1).
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds, pair_guard in Hs. cbn [formula_holds] in Hs.
      apply andb_true_iff in Hs as [Hθ Hg].
      destruct (theta_ints σ Hθ) as [[u Hu] _].
      unfold holds. cbn in Hθ, Hg |- *.
      apply andb_true_iff in Hg as [_ HpB].
      apply andb_true_iff. split;
        [| apply andb_true_iff; split; [exact (val_eqb_self _ _ Hu) | apply negb_true_iff; exact (val_eqb_0_not_1 _ HpB)]].
      revert Hθ. rewrite !orb_true_iff, !andb_true_iff. tauto.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  Lemma guard_to_GifZ :
      mk_assertion (pair_guard theta recvA sendB) qCorr ⊨[Sig] assertion_subst GifZ j (e_var m2).
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds, pair_guard in Hs. cbn [formula_holds] in Hs.
      apply andb_true_iff in Hs as [Hθ Hg].
      destruct (theta_ints σ Hθ) as [_ [v Hv]].
      unfold holds. cbn in Hθ, Hg |- *.
      apply andb_true_iff in Hg as [HpA _].
      apply andb_true_iff. split;
        [| apply andb_true_iff; split; [exact (val_eqb_self _ _ Hv) | apply negb_true_iff; exact (val_eqb_0_not_1 _ HpA)]].
      revert Hθ. rewrite !orb_true_iff, !andb_true_iff. tauto.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step III′: each body sets the sent flag that is false under its
      guard, so pending(dA, dB) drops below its old value ξ. **)
  Lemma bound_guard_1 :
      mk_assertion (f_and (pair_guard theta sendA recvB) (f_eq t_pend (e_var xi))) q_id
      ⊨[Sig] assertion_subst B_dA i (e_var m1).
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
      apply andb_true_iff in Hg as [HdA _]. apply negb_true_iff in HdA.
      unfold flag in Hxi |- *. rewrite HdA in Hxi.
      destruct (σ xi) as [| z |]; cbn in Hxi |- *; try discriminate.
      apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt.
      destruct (val_eqb (σ dB) (v_bool true)); lia.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  Lemma bound_guard_2 :
      mk_assertion (f_and (pair_guard theta recvA sendB) (f_eq t_pend (e_var xi))) q_id
      ⊨[Sig] assertion_subst B_pA j (e_var m2).
  Proof.
    split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
      apply andb_true_iff in Hg as [_ HdB]. apply negb_true_iff in HdB.
      unfold flag in Hxi |- *. rewrite HdB in Hxi.
      destruct (σ xi) as [| z |]; cbn in Hxi |- *; try discriminate.
      apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt.
      destruct (val_eqb (σ dA) (v_bool true)); lia.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step V: at termination both bits have been sent, both corrections
      are done and C is I ⊗ I ⊗ |χ₀⟩⟨χ₀|. **)
  Lemma post_effect : wf_assertion Sig rc_post.
  Proof. intros σ M HM. cbn in HM. injection HM as <-. exact is_effect_chi. Qed.

  Lemma theta_flags : forall σ, formula_holds Sig σ theta = true ->
      (val_eqb (σ dA) (v_bool true) = val_eqb (σ pB) (v_int 1)
       /\ val_eqb (σ dB) (v_bool true) = val_eqb (σ pA) (v_int 1))
      /\ ((val_eqb (σ pA) (v_int 0) = true \/ val_eqb (σ pA) (v_int 1) = true)
          /\ (val_eqb (σ pB) (v_int 0) = true \/ val_eqb (σ pB) (v_int 1) = true)).
  Proof.
    intros σ Hs. cbn in Hs. rewrite !orb_true_iff, !andb_true_iff in Hs.
    destruct Hs as [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]]
                   | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | [[_ [[[Ha Hb] [Hc Hd]] [He Hf]]] | Hz]]]];
      try discriminate Hz;
      (split; [split; apply implb_both; assumption | split; [revert He | revert Hf]; rewrite orb_true_iff; tauto]).
  Qed.

  Lemma final_entails : mk_assertion (f_and theta (term_formula rcnot)) qCorr ⊨[Sig] rc_post.
  Proof.
    split; [| split].
    - intros σ _. reflexivity.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [Hθ Ht]. rewrite !negb_involutive in Ht.
      apply andb_true_iff in Ht as [HdA Ht]. apply andb_true_iff in Ht as [_ Ht].
      apply andb_true_iff in Ht as [_ Ht]. apply andb_true_iff in Ht as [HdB _].
      destruct (theta_flags σ Hθ) as [[HF1 HF2] _]. rewrite HdA in HF1. rewrite HdB in HF2.
      rewrite (pendi_set _ _ (eq_sym HF1)), (pendi_set _ _ (eq_sym HF2)), corr_00. apply lowner_refl.
  Qed.

  (** ** The matching pairs, and the remaining side conditions of
      Distributed-tot **)

  Lemma rc_pairs : forall k l bra brb x e,
      matching_pair rcnot k l bra brb x e ->
      (bra = sendA /\ brb = recvB /\ x = i /\ e = e_var m1)
      \/ (bra = recvA /\ brb = sendB /\ x = j /\ e = e_var m2).
  Proof. enum_pairs rcnot. Qed.

  Lemma mp_1 : matching_pair rcnot 0 1 sendA recvB i (e_var m1).
  Proof. apply (mk_matching_pair rcnot 0 1 alice bob 0 0); reflexivity || lia. Qed.

  Lemma mp_2 : matching_pair rcnot 0 1 recvA sendB j (e_var m2).
  Proof. apply (mk_matching_pair rcnot 0 1 alice bob 1 1); reflexivity || lia. Qed.

  Lemma t_pend_int : forall σ, holds Sig σ theta -> exists z, eval Sig σ t_pend = v_int z /\ (0 <= z)%Z.
  Proof.
    intros σ _. eexists. split; [reflexivity |]. cbn. unfold flag.
    destruct (val_eqb (σ dA) (v_bool true)), (val_eqb (σ dB) (v_bool true)); lia.
  Qed.

  Lemma term_when_blocked : forall σ,
      holds Sig σ theta -> no_pair_enabled Sig rcnot σ -> holds Sig σ (term_formula rcnot).
  Proof.
    intros σ Hθ Hnp.
    pose proof (Hnp 0 1 sendA recvB i (e_var m1) mp_1) as H1.
    pose proof (Hnp 0 1 recvA sendB j (e_var m2) mp_2) as H2.
    destruct (theta_flags σ Hθ) as [[HF1 HF2] [HbA HbB]].
    pose proof (bit_not1_0 _ HbA) as HbA'. pose proof (bit_not1_0 _ HbB) as HbB'. clear HbA HbB.
    unfold holds in *. cbn in H1, H2 |- *. rewrite !negb_involutive.
    revert H1 H2 HF1 HF2 HbA' HbB'.
    destruct (val_eqb (σ dA) (v_bool true)), (val_eqb (σ dB) (v_bool true)),
             (val_eqb (σ pA) (v_int 1)) eqn:EA, (val_eqb (σ pB) (v_int 1)) eqn:EB;
      cbn; intros H1 H2 HF1 HF2 HbA' HbB'; try discriminate;
      try rewrite (val_eqb_int_ne _ 1 0 one_ne_zero EA);
      try rewrite (val_eqb_int_ne _ 1 0 one_ne_zero EB);
      cbn; try reflexivity;
      exfalso;
      first [ apply H1; split; [reflexivity | exact (HbB' eq_refl)]
            | apply H2; split; [exact (HbA' eq_refl) | reflexivity] ].
  Qed.

  (** **************************************************************** **)
  (** * Part 5 — The derivation (Figure 11)                            **)
  (** **************************************************************** **)

  (** From here on every step is a rule of Figure 4, in the order of the
      paper's derivation for the non-local CNOT (Fig. 11). **)

  (** ** Step I — Initialization

        ⊢ {(true, F_CNOT[C,A](F_M(y1)[A](F_CNOT[B,T](F_H[B](F_M(y2)[B](C[0, 0, y1, y2]))))))}
            CNOT[C,A]; m1 := M[A]; pA := 0; dA := false;
            CNOT[B,T]; H[B]; m2 := M[B]; pB := 0; dB := false
          {(χ(y1, y2), C)}            (Unitary, Meas + Conseq, Assign ×2, Unitary, Unitary, Meas + Conseq, Assign ×2, Seq)
        ───────────────────────────────────────── (Aux-Subst, y1 := u, y2 := v)
        ⊢ {(true, A_uv)} S_init {(χ_uv, C)}
        ───────────────────────────────────────── (Branch-Accum over the four pairs)
        ⊢ {(true, ∑_uv A_uv)} S_init {(⋁_uv χ_uv, C)}
        ───────────────────────────────────────── (Conseq, Lemma C.2: NonlocalCNOTComplete.v)
        ⊢ {(true, |Φ⁺⟩_{AB} |ψ⟩_{CT})} S_init {(θ, C)}                                           **)

  Lemma step_I_sym : Sig ⊢ {{ mk_assertion f_true Apre }} init_block rcnot {{ Post0 }}.
  Proof.
    change (init_block rcnot) with (l_seq (p_init alice) (p_init bob)).
    unfold alice, bob. cbn [p_init]. rewrite Apre_pre.
    apply (Seq Sig _ I_bob Post0).
    - (* Alice: CNOT[C,A] ; m1 := M[A] ; pA := 0 ; dA := false *)
      apply (Seq Sig _ I_meas1 I_bob). { apply (Unitary Sig I_meas1 CNOT [] [qC; qA]). wf_q. }
      apply (Seq Sig _ I_pA I_bob).
      { apply (Conseq Sig I_meas1 I_meas1 (post_meas G1 m1 y1) I_pA); [wf_q | apply entails_refl | | exact meas1_to_pA].
        apply (Rules.Meas Sig G1 m1 Meas [qA] y1); [wf_q | exact y1_fresh | discriminate]. }
      apply (Seq Sig _ I_dA I_bob).
      { apply (Assign Sig I_dA pA (e_nat 0)). wf_q. }
      { apply (Assign Sig I_bob dA e_false). wf_q. }
    - (* Bob: CNOT[B,T] ; H[B] ; m2 := M[B] ; pB := 0 ; dB := false *)
      apply (Seq Sig _ I_H Post0).     { apply (Unitary Sig I_H CNOT [] [qB; qT]). wf_q. }
      apply (Seq Sig _ I_meas2 Post0). { apply (Unitary Sig I_meas2 H [] [qB]). wf_q. }
      apply (Seq Sig _ I_pB Post0).
      { apply (Conseq Sig I_meas2 I_meas2 (post_meas Gm m2 y2) I_pB); [wf_q | apply entails_refl | | exact meas2_to_flags].
        apply (Rules.Meas Sig Gm m2 Meas [qB] y2); [wf_q | exact y2_fresh | discriminate]. }
      apply (Seq Sig _ I_dB Post0).
      { apply (Assign Sig I_dB pB (e_nat 0)). wf_q. }
      { apply (Assign Sig Post0 dB e_false). wf_q. }
  Qed.

  Lemma step_I_outcome : forall u v,
      Sig ⊢ {{ at_uv (mk_assertion f_true Apre) u v }} init_block rcnot {{ at_uv Post0 u v }}.
  Proof.
    intros u v. unfold at_uv.
    apply (Aux_Subst Sig _ _ _ y2 (v_int v)); [exact y2_aux |].
    apply (Aux_Subst Sig _ _ _ y1 (v_int u)); [exact y1_aux |].
    exact step_I_sym.
  Qed.

  Lemma step_I_accum : Sig ⊢ {{ mk_assertion f_true (qsum (map fst four)) }} init_block rcnot {{ Inv }}.
  Proof.
    apply (Branch_Accum Sig f_true qCorr (init_block rcnot) four); [| exact four_exclusive | exact sum_effect].
    intros Ai ψi Hin. cbn [four In] in Hin.
    destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]]; unfold br in Hin; injection Hin as <- <-;
      [exact (step_I_outcome 0 0) | exact (step_I_outcome 0 1) | exact (step_I_outcome 1 0) | exact (step_I_outcome 1 1)].
  Qed.

  Lemma step_I : Sig ⊢ {{ rc_pre }} init_block rcnot {{ Inv }}.
  Proof.
    apply (Conseq Sig rc_pre (mk_assertion f_true (qsum (map fst four))) Inv Inv);
      [exact qCorr_effect | exact pre_to_sum | exact step_I_accum | apply entails_refl].
  Qed.

  (** ** Step II — Pauli corrections

        ⊢ {(φ ∧ i = 1, C)} X[T] {(θ, C)[1/pB]}     (Conseq + Unitary)
        ⊢ {(φ ∧ i ≠ 1, C)} skip {(θ, C)[1/pB]}    (Conseq + Skip)
        ─────────────────────────────────────────── (If)
        ⊢ {(φ, C)} if i = 1 then X[T] else skip fi {(θ, C)[1/pB]}
      with φ ≡ θ[1/pB] ∧ i = m1 ∧ pB ≠ 1, and the same for Z[C] with j, pA. **)

  Lemma step_II_X : Sig ⊢ {{ GifX }} fixX {{ Inv1 }}.
  Proof.
    unfold fixX. apply If.
    - apply (Conseq Sig _ (pre_unitary Inv1 X [] [qT]) Inv1 Inv1);
        [wf_q | exact X_fires | apply (Unitary Sig Inv1 X [] [qT]); wf_q | apply entails_refl].
    - apply (Conseq Sig _ Inv1 Inv1 Inv1);
        [wf_q | exact X_skipped | apply (Skip Sig Inv1); wf_q | apply entails_refl].
  Qed.

  Lemma step_II_Z : Sig ⊢ {{ GifZ }} fixZ {{ Inv2 }}.
  Proof.
    unfold fixZ. apply If.
    - apply (Conseq Sig _ (pre_unitary Inv2 Z [] [qC]) Inv2 Inv2);
        [wf_q | exact Z_fires | apply (Unitary Sig Inv2 Z [] [qC]); wf_q | apply entails_refl].
    - apply (Conseq Sig _ Inv2 Inv2 Inv2);
        [wf_q | exact Z_skipped | apply (Skip Sig Inv2); wf_q | apply entails_refl].
  Qed.

  (** ** Step III — Communication

        ⊢ {(θ ∧ ¬dA ∧ pB = 0, C)}
            i := m1; dA := true; if i = 1 then X[T] else skip fi; pB := 1
          {(θ, C)}                               (Conseq, Assign, Assign, Step II, Assign, Seq)
        ⊢ {(θ ∧ pA = 0 ∧ ¬dB, C)}
            j := m2; (if j = 1 then Z[C] else skip fi; pA := 1); dB := true
          {(θ, C)}                               (Conseq, Assign, Step II, Assign, Assign, Seq)   **)

  Lemma step_III_1 :
      Sig ⊢ {{ mk_assertion (pair_guard theta sendA recvB) qCorr }} comm_block sendA recvB i (e_var m1) {{ Inv }}.
  Proof.
    unfold comm_block, sendA, recvB. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst GifX_d i (e_var m1)) Inv Inv);
      [exact qCorr_effect | exact guard_to_GifX | | apply entails_refl].
    apply (Seq Sig _ GifX_d Inv). { apply (Assign Sig GifX_d i (e_var m1)). wf_q. }
    apply (Seq Sig _ GifX Inv).   { apply (Assign Sig GifX dA e_true). wf_q. }
    apply (Seq Sig _ Inv1 Inv).   { exact step_II_X. }
    apply (Assign Sig Inv pB (e_nat 1)). exact qCorr_effect.
  Qed.

  Lemma step_III_2 :
      Sig ⊢ {{ mk_assertion (pair_guard theta recvA sendB) qCorr }} comm_block recvA sendB j (e_var m2) {{ Inv }}.
  Proof.
    unfold comm_block, recvA, sendB. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst GifZ j (e_var m2)) Inv Inv);
      [exact qCorr_effect | exact guard_to_GifZ | | apply entails_refl].
    apply (Seq Sig _ GifZ Inv). { apply (Assign Sig GifZ j (e_var m2)). wf_q. }
    apply (Seq Sig _ InvB Inv).
    { apply (Seq Sig _ Inv2 InvB). { exact step_II_Z. }
      apply (Assign Sig InvB pA (e_nat 1)). wf_q. }
    apply (Assign Sig Inv dB e_true). exact qCorr_effect.
  Qed.

  Lemma step_III : forall k l bra brb x e, matching_pair rcnot k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (pair_guard theta bra brb) qCorr }} comm_block bra brb x e {{ Inv }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (rc_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact step_III_1 | exact step_III_2].
  Qed.

  (** ** Step III′ — The bound-function premises of Distributed-tot
        (t ≡ 2 − dA − dB = pending(dA, dB))                                                     **)

  Lemma step_III'_1 :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta sendA recvB) (f_eq t_pend (e_var xi))) q_id }}
            comm_block sendA recvB i (e_var m1) {{ Bpost }}.
  Proof.
    unfold comm_block, sendA, recvB. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst B_dA i (e_var m1)) Bpost Bpost);
      [wf_id | exact bound_guard_1 | | apply entails_refl].
    apply (Seq Sig _ B_dA Bpost). { apply (Assign Sig B_dA i (e_var m1)). wf_id. }
    apply (Seq Sig _ B_pB Bpost). { apply (Assign Sig B_pB dA e_true). wf_id. }
    apply (Seq Sig _ B_pB Bpost). { unfold fixX. apply (fix_id 4 Sig rc_wf_interp). }
    apply (Assign Sig Bpost pB (e_nat 1)). wf_id.
  Qed.

  Lemma step_III'_2 :
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta recvA sendB) (f_eq t_pend (e_var xi))) q_id }}
            comm_block recvA sendB j (e_var m2) {{ Bpost }}.
  Proof.
    unfold comm_block, recvA, sendB. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst B_pA j (e_var m2)) Bpost Bpost);
      [wf_id | exact bound_guard_2 | | apply entails_refl].
    apply (Seq Sig _ B_pA Bpost). { apply (Assign Sig B_pA j (e_var m2)). wf_id. }
    apply (Seq Sig _ B_dB Bpost).
    { apply (Seq Sig _ B_pA B_dB). { unfold fixZ. apply (fix_id 4 Sig rc_wf_interp). }
      apply (Assign Sig B_dB pA (e_nat 1)). wf_id. }
    apply (Assign Sig Bpost dB e_true). wf_id.
  Qed.

  Lemma step_III' : forall k l bra brb x e, matching_pair rcnot k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq t_pend (e_var xi))) q_id }}
            comm_block bra brb x e {{ Bpost }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (rc_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)];
      [exact step_III'_1 | exact step_III'_2].
  Qed.

  (** ** Step IV — Distributed / Distributed-tot **)

  Lemma step_IV_par : Sig ⊢ Par {{ rc_pre }} rcnot {{ mk_assertion (f_and theta (term_formula rcnot)) qCorr }}.
  Proof. exact (Distributed Sig rc_pre theta qCorr rcnot qCorr_effect step_I step_III). Qed.

  Lemma step_IV_tot : Sig ⊢ Tot {{ rc_pre }} rcnot {{ mk_assertion (f_and theta (term_formula rcnot)) qCorr }}.
  Proof.
    exact (Distributed_tot Sig rc_pre theta qCorr rcnot t_pend xi qCorr_effect
             xi_fresh t_pend_int term_when_blocked step_I step_III step_III').
  Qed.

  (** ** Step V — Obtain the CNOT output state

        Step IV    (θ ∧ TERM, C) ⊨ (true, |χ₀⟩_{CT})
        ──────────────────────────────────────────── (Conseq)
        ⊢ {(true, |Φ⁺⟩_{AB} |ψ⟩_{CT})} RCNOT {(true, |χ₀⟩_{CT})}                                  **)

  Lemma rc_derivable_par : Sig ⊢ Par {{ rc_pre }} rcnot {{ rc_post }}.
  Proof.
    exact (Conseq_prog Sig Par rc_pre rc_pre _ rc_post rcnot post_effect (entails_refl Sig rc_pre)
             step_IV_par final_entails).
  Qed.

  Lemma rc_derivable_tot : Sig ⊢ Tot {{ rc_pre }} rcnot {{ rc_post }}.
  Proof.
    exact (Conseq_prog Sig Tot rc_pre rc_pre _ rc_post rcnot post_effect (entails_refl Sig rc_pre)
             step_IV_tot final_entails).
  Qed.

  (** **************************************************************** **)
  (** * Part 6 — Theorem C.1, by soundness                             **)
  (** **************************************************************** **)

  Theorem nonlocal_cnot_par : Sig ⊨ₚ {{ rc_pre }} rcnot {{ rc_post }}.
  Proof.
    exact (soundness_par 4 Sig rc_wf_interp rc_standard_rels rc_pre rc_post rcnot
             rc_well_formed rc_separated rc_derivable_par).
  Qed.

  (** Theorem C.1 (correctness of non-local CNOT), by Theorem 5.1 (2): from
      |Φ⁺⟩_{AB} |ψ⟩_{CT}, every computation terminates with probability one
      and leaves CNOT |ψ⟩ = |χ₀⟩ on (C, T). **)
  Theorem nonlocal_cnot : Sig ⊨ₜ {{ rc_pre }} rcnot {{ rc_post }}.
  Proof.
    exact (soundness_tot 4 Sig rc_wf_interp rc_standard_rels rc_pre rc_post rcnot
             rc_well_formed rc_separated rc_derivable_tot).
  Qed.

End Input.
