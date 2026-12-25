(** * PhaseChoice — scheduler-selected phase rotations (Appendix C.3).

    Alice and Bob share the Bell state |Φ⁺⟩_{AB}.  Alice may send either 0
    or 1 on the channel c, and the scheduler chooses which; after receiving
    s, Bob applies the phase rotation U(s) = √q_s I + i √(1 − q_s) Z to B,
    with q_0 = 0.9 and q_1 = 0.7.  The quantum output depends on the
    scheduler's choice, and the postcondition relates the classical record
    s of that choice to the resulting state |χ_s⟩ = U(s)_B |Φ⁺⟩.

           Alice                          Bob
      ───────────────────────────    ────────────────────────────────
      a := false;                    b := false;
      do ¬a; c!0 → a := true         do ¬b; c?s → U(s)[B]; b := true od
       □ ¬a; c!1 → a := true
      od

    The file proves, in the proof system of Figure 4,
        ⊢tot {(true, |Φ⁺⟩_{AB})} PhaseChoice {(true, |χ_s⟩_{AB})}
    and then, by Theorem 5.1, Theorem C.4: the triple is valid.  Alice's
    two branches share the guard ¬a and the channel c, so the program does
    not have compatible branches (Definition 5.2); soundness covers every
    well-formed program, so nothing more is needed.

    The invariant of the main loops is (a ↔ b, C) with
    C = U(s)_B^a |Φ⁺⟩⟨Φ⁺| (U(s)_B^a)†, the Bell state before Bob's gate
    and |χ_s⟩ after it.  The two communication premises are the same
    derivation for the two values Alice may send: the assignment s := v
    records the choice, and U(s)_B† |χ_s⟩ = |Φ⁺⟩ closes the Unitary step
    for either value.  The gate parameters are kept general: q_0 and q_1
    are any reals in [0, 1], and the paper's values are substituted in the
    final theorem. **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia Reals.Reals Lra.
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

(** Quantum variables: Alice's A at position 0, Bob's B at position 1. **)
Definition A : qvar := qv_name 0.
Definition B : qvar := qv_name 1.
Definition qA : reg := r_qvar A.
Definition qB : reg := r_qvar B.

(** Classical variables: Alice's sent flag a, Bob's received flag b and
    the received choice s. **)
Definition a : var := 0.
Definition b : var := 1.
Definition s : var := 2.

Definition c : chan := 0.

(** The parameterized gate symbol U(s). **)
Definition U : usym := 0.

Definition alice : gproc :=
  <{ a := e_false }>
  ⨾ [ b_not (b_var a) ;; c ‼ (e_nat 0) ⟶ <{ a := e_true }> ;
      b_not (b_var a) ;; c ‼ (e_nat 1) ⟶ <{ a := e_true }> ].

Definition bob : gproc :=
  <{ b := e_false }>
  ⨾ [ b_not (b_var b) ;; c ⁇ s ⟶ <{ U @ [e_var s] @ [qB] ; b := e_true }> ].

Definition phase_choice : program := [alice; bob].

(** Named pieces of [phase_choice], definitionally equal to its subterms. **)
Definition send (v : nat) : branch := b_not (b_var a) ;; c ‼ (e_nat v) ⟶ <{ a := e_true }>.
Definition recv : branch := b_not (b_var b) ;; c ⁇ s ⟶ <{ U @ [e_var s] @ [qB] ; b := e_true }>.

(** ****************************************************************** **)
(** * Part 2 — The gate, and the structure Σ                           **)
(** ****************************************************************** **)

Local Open Scope matrix_scope.

(** U(q) = √q I + i √(1 − q) Z, for a fidelity parameter q. **)
Definition Uq (q : R) : Square 2 :=
  RtoC (sqrt q) .* I 2 .+ (Ci * RtoC (sqrt (1 - q)%R))%C .* σz.

(** |Φ⁻⟩, and |χ_q⟩ = √q |Φ⁺⟩ + i √(1 − q) |Φ⁻⟩. **)
Definition phi_minus : Vector 4 := / (√ 2) .* (∣0,0⟩ .+ (- C1) .* ∣1,1⟩).
Definition chi (q : R) : Vector 4 :=
  RtoC (sqrt q) .* ∣Φ+⟩ .+ (Ci * RtoC (sqrt (1 - q)%R))%C .* phi_minus.

Lemma WF_Uq : forall q, WF_Matrix (Uq q).
Proof. intro q; unfold Uq; auto with wf_db. Qed.
#[export] Hint Resolve WF_Uq : wf_db.

Lemma WF_phi_minus : WF_Matrix phi_minus.
Proof. unfold phi_minus; auto with wf_db. Qed.
#[export] Hint Resolve WF_phi_minus : wf_db.

Lemma WF_chi : forall q, WF_Matrix (chi q).
Proof. intro q; unfold chi; auto with wf_db. Qed.
#[export] Hint Resolve WF_chi : wf_db.

(** x I + i y Z is unitary when x² + y² = 1. **)
Lemma xy_unitary : forall x y : R, (x * x + y * y = 1)%R ->
    (RtoC x .* I 2 .+ (Ci * RtoC y)%C .* σz) † × (RtoC x .* I 2 .+ (Ci * RtoC y)%C .* σz) = I 2.
Proof.
  intros x y Hxy. apply mat_equiv_eq; [auto with wf_db | auto with wf_db |].
  by_cell; unfold Mmult, adjoint, scale, Mplus, I, σz, big_sum, Cconj, Cmult, Cplus, RtoC, Ci;
    cbn; apply c_proj_eq; cbn; lra.
Qed.

Lemma Uq_unitary : forall q, (0 <= q <= 1)%R -> WF_Unitary (Uq q).
Proof.
  intros q [Hq0 Hq1]. split; [auto with wf_db |].
  apply xy_unitary. rewrite !sqrt_sqrt by lra. lra.
Qed.

(** (94): U(q)_B |Φ⁺⟩ = |χ_q⟩. **)
Lemma Uq_phi : forall q, (I 2 ⊗ Uq q) × ∣Φ+⟩ = chi q.
Proof.
  intro q. unfold Uq, chi, phi_minus, EPRpair.
  apply mat_equiv_eq; [auto 10 with wf_db | auto 10 with wf_db |].
  by_cell; unfold Mmult, kron, adjoint, scale, Mplus, I, σz, big_sum, ket, qubit0, qubit1,
                   Cconj, Cmult, Cplus, RtoC, Ci, Cinv; cbn; apply c_proj_eq; cbn; lra.
Qed.

(** (96): U(q)_B† |χ_q⟩ = |Φ⁺⟩. **)
Lemma Uq_chi : forall q, (0 <= q <= 1)%R -> (I 2 ⊗ Uq q) † × chi q = ∣Φ+⟩.
Proof.
  intros q Hq. rewrite <- Uq_phi, <- Mmult_assoc.
  destruct (Uq_unitary q Hq) as [_ HU].
  restore_dims. rewrite kron_adjoint, kron_mixed_product, id_adjoint_eq, HU, Mmult_1_l, id_kron
    by auto with wf_db.
  apply Mmult_1_l; auto with wf_db.
Qed.

(** |χ_q⟩ is a unit vector. **)
Lemma chi_norm : forall q, (0 <= q <= 1)%R -> (chi q) † × chi q = I 1.
Proof.
  intros q Hq. rewrite <- Uq_phi, Mmult_adjoint, Mmult_assoc, <- (Mmult_assoc _ (I 2 ⊗ Uq q)).
  destruct (Uq_unitary q Hq) as [_ HU].
  restore_dims. rewrite kron_adjoint, kron_mixed_product, id_adjoint_eq, HU, Mmult_1_l, id_kron
    by auto with wf_db.
  rewrite Mmult_1_l by auto with wf_db. exact BellComplete.EPR_inner.
Qed.

(** The two qubits, and the gate symbol read as U(q_s), q_s chosen by the
    integer parameter s (any other value gives the identity). **)
Definition pos : qvar -> nat := name_pos 2.

Lemma pos_lt2 : forall u, (pos u < 2)%nat.
Proof. intro u. apply name_pos_lt. lia. Qed.

Section Params.

  Variable q0 q1 : R.
  Hypothesis Hq0 : (0 <= q0 <= 1)%R.
  Hypothesis Hq1 : (0 <= q1 <= 1)%R.

  Definition qsel (z : Z) : R := if BinInt.Z.eqb z 1 then q1 else q0.

  Lemma qsel_bounds : forall z, (0 <= qsel z <= 1)%R.
  Proof. intro z. unfold qsel. destruct (BinInt.Z.eqb z 1); assumption. Qed.

  Definition Ug (v : val) : Square 2 :=
    match v with v_int z => Uq (qsel z) | _ => I 2 end.

  Definition pc_uu (Us : usym) (vs : list val) (qs : list qvar) : Square (2 ^ 2) :=
    match Us, qs with
    | 0, [q] => pad_u 2 (pos q) (Ug (nth 0 vs dflt))
    | _, _   => I (2 ^ 2)
    end.

  Definition Sig : interp 2 :=
    {| i_fn := std_fn; i_rl := std_rl; i_pos := pos; i_uu := pc_uu; i_mm := std_mm 2 pos |}.

  Lemma pc_standard_rels : standard_rels Sig.
  Proof. apply (std_rl_standard 2 Sig). reflexivity. Qed.

  Lemma Ug_unitary : forall v, WF_Unitary (Ug v).
  Proof. intros [x | z | r]; cbn; [apply id_unitary | apply Uq_unitary, qsel_bounds | apply id_unitary]. Qed.

  Lemma WF_Ug : forall v, WF_Matrix (Ug v).
  Proof. intro v. destruct (Ug_unitary v) as [W _]. exact W. Qed.

  Lemma pc_gates_padded : forall Us vs qs, padded 2 (pc_uu Us vs qs) (map pos qs).
  Proof.
    intros Us vs qs. unfold pc_uu.
    destruct Us as [| Us]; destruct qs as [| q [| q' qs]]; cbn [map]; try apply pd_I.
    apply pd_u; [apply WF_Ug | left; reflexivity].
  Qed.

  Lemma pc_wf_interp : wf_interp Sig.
  Proof.
    apply (wf_interp_of 2 Sig); [| exact pos_lt2 | reflexivity | exact pc_gates_padded].
    intros Us vs qs. simpl. unfold pc_uu.
    destruct Us as [| Us]; destruct qs as [| q [| q' qs]]; try apply id_unitary.
    apply (pad_u_unitary 2); [apply pos_lt2 | apply Ug_unitary].
  Qed.

  Lemma pc_well_formed : well_formed phase_choice.
  Proof. prove_well_formed phase_choice. Qed.

  Lemma pc_separated : separated Sig phase_choice.
  Proof. prove_separated phase_choice. Qed.

  (** **************************************************************** **)
  (** * Part 3 — The specification                                     **)
  (** **************************************************************** **)

  Local Arguments Uq : simpl never.
  Local Arguments chi : simpl never.
  Local Arguments qsel : simpl never.

  Definition EPR : Square 4 := ∣Φ+⟩ × ∣Φ+⟩ †.

  (** |χ_s⟩⟨χ_s| for the recorded choice s (the Bell state for a value
      that is not an integer). **)
  Definition chi_op (v : val) : Square 4 :=
    match v with v_int z => chi (qsel z) × (chi (qsel z)) † | _ => EPR end.

  Lemma EPR_effect : is_effect (dim := 2) EPR.
  Proof.
    apply herm_idem_effect; [unfold EPR; auto with wf_db | apply outer_herm |].
    apply outer_idem; [auto with wf_db | exact BellComplete.EPR_inner].
  Qed.

  Lemma chi_op_effect : forall v, is_effect (dim := 2) (chi_op v).
  Proof.
    intros [x | z | r]; cbn; try exact EPR_effect.
    apply herm_idem_effect; [auto with wf_db | apply outer_herm |].
    apply outer_idem; [auto with wf_db | apply chi_norm, qsel_bounds].
  Qed.

  (** ** Pre- and postcondition (Theorem C.4) **)

  Definition pc_pre : assertion 2 := mk_assertion f_true (q_sym (fun _ => Some EPR) []).

  Definition pc_post : assertion 2 :=
    mk_assertion f_true (q_sym (fun vs => Some (chi_op (nth 0 vs dflt))) [e_var s]).

  (** ** The invariant of the main loops **)

  (** C = U(s)_B^a |Φ⁺⟩⟨Φ⁺| (U(s)_B^a)†, a symbol with the parameters a, s. **)
  Definition pc_op (vs : list val) : option (Square (2 ^ 2)) :=
    Some (if flag (nth 0 vs dflt) then chi_op (nth 1 vs dflt) else EPR).

  Definition qC : qpred 2 := q_sym pc_op [e_var a; e_var s].

  Lemma pc_sym_effect : forall es, is_qpred Sig (q_sym pc_op es).
  Proof.
    intros es σ M HM. cbn in HM. injection HM as <-.
    destruct (flag _); [apply chi_op_effect | exact EPR_effect].
  Qed.

  Lemma qC_effect : is_qpred Sig qC.
  Proof. apply pc_sym_effect. Qed.

  Definition bv (x : var) : formula := f_bexp (b_var x).

  (** θ: the flags agree. **)
  Definition theta : formula := f_iff (bv a) (bv b).

  Definition Inv : assertion 2 := mk_assertion theta qC.

  (** The Unitary step of the communication premises: after s := v and
      a := true, C is |χ_v⟩⟨χ_v|, and U(v)_B conjugates it back to the Bell
      state. **)
  Lemma dual_chi : forall z, dual (pad_u 2 1 (Uq (qsel z))) (chi (qsel z) × (chi (qsel z)) †) = EPR.
  Proof.
    intro z. unfold dual, pad_u, pad. cbn.
    rewrite kron_1_r. restore_dims.
    transitivity (((I 2 ⊗ Uq (qsel z)) † × chi (qsel z)) × ((I 2 ⊗ Uq (qsel z)) † × chi (qsel z)) †).
    - rewrite Mmult_adjoint, adjoint_involutive, !Mmult_assoc. reflexivity.
    - rewrite (Uq_chi _ (qsel_bounds z)). reflexivity.
  Qed.

  (** **************************************************************** **)
  (** * Part 4 — The assertions of the derivation, and its side conditions **)
  (** **************************************************************** **)

  (** The derivation (Part 5) consists of rule applications only; every
      premise that is not a triple is discharged here, by name. **)

  Ltac wf_q :=
    unfold wf_assertion;
    cbn [quantum_part pre_unitary assertion_subst assertion_restrict qpred_subst expr_subst reg_subst map Nat.eqb];
    repeat (apply is_qpred_gate; [exact pc_wf_interp |]);
    apply pc_sym_effect.

  (** ** The assertions of the initialization block
      a := false; b := false, read forwards: **)
  Definition I_b : assertion 2 := assertion_subst Inv b e_false.
  Definition I_a : assertion 2 := assertion_subst I_b a e_false.

  (** ** The assertions of the communication bodies
      s := v; a := true; U(s)[B]; b := true, read forwards: **)
  Definition C_b : assertion 2 := assertion_subst Inv b e_true.
  Definition C_U : assertion 2 := pre_unitary C_b U [e_var s] [qB].
  Definition C_a : assertion 2 := assertion_subst C_U a e_true.

  (** ** The assertions of the bound-function premises (t ≡ 1 − a) **)
  Definition t_a : expr := e_app pending [e_var a].
  Definition xi : var := 3.

  Definition Bpost : assertion 2 := mk_assertion (f_bexp (b_lt t_a (e_var xi))) q_id.
  Definition B_b : assertion 2 := assertion_subst Bpost b e_true.
  Definition B_U : assertion 2 := pre_unitary B_b U [e_var s] [qB].
  Definition B_a : assertion 2 := assertion_subst B_U a e_true.

  Ltac wf_id :=
    unfold wf_assertion;
    cbn [quantum_part assertion_subst assertion_restrict pre_unitary qpred_subst Bpost B_b B_U B_a];
    try (apply is_qpred_gate; [exact pc_wf_interp |]); exact (id_effect 2 Sig).

  (** ** Side condition of Distributed-tot: ξ is fresh **)
  Lemma xi_fresh : ~ In xi (formula_vars theta ++ expr_vars t_a ++ program_cv phase_choice).
  Proof. vm_compute. intuition congruence. Qed.

  (** ** The entailments of the Conseq steps **)

  (** Step I: (Sync, C)[false/b][false/a] ≡ (false ↔ false, |Φ⁺⟩). **)
  Lemma pre_to_init : pc_pre ⊨[Sig] I_a.
  Proof.
    split; [| split].
    - intros σ _. reflexivity.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
  Qed.

  (** Step III: under the guard a is false, so C is |Φ⁺⟩, which U(v)_B
      conjugates back from |χ_v⟩ (96). **)
  Lemma guard_to_body : forall v,
      mk_assertion (pair_guard theta (send v) recv) qC ⊨[Sig] assertion_subst C_a s (e_nat v).
  Proof.
    intro v. split; [| split].
    - intros σ _. reflexivity.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Hg]. apply andb_true_iff in Hg as [Ha _].
      apply negb_true_iff in Ha. unfold flag. rewrite Ha. cbn.
      rewrite dual_chi. apply lowner_refl.
  Qed.

  (* Keep the integer comparisons of the bound folded under [cbn]. *)
  Local Arguments BinInt.Z.eqb : simpl never.
  Local Arguments BinInt.Z.ltb : simpl never.

  (** Step III′: under ¬a the assignment a := true drops 1 − a below ξ, and
      U(s)_B† I U(s)_B = I. **)
  Lemma bound_guard : forall v,
      mk_assertion (f_and (pair_guard theta (send v) recv) (f_eq t_a (e_var xi))) q_id
      ⊨[Sig] assertion_subst B_a s (e_nat v).
  Proof.
    intro v. split; [| split].
    - intros σ Hs. unfold holds in *. cbn in Hs |- *.
      apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
      apply andb_true_iff in Hg as [Ha _]. apply negb_true_iff in Ha.
      unfold flag in Hxi |- *. rewrite Ha in Hxi.
      destruct (σ xi) as [| z |]; cbn in Hxi |- *; try discriminate.
      apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt. lia.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-.
      apply lowner_padI. apply (pad_u_unitary 2); [lia | apply Uq_unitary, qsel_bounds].
  Qed.

  (** Step V: at termination a holds, so C is |χ_s⟩⟨χ_s|. **)
  Lemma post_effect : wf_assertion Sig pc_post.
  Proof. intros σ M HM. cbn in HM. injection HM as <-. apply chi_op_effect. Qed.

  Lemma final_entails : mk_assertion (f_and theta (term_formula phase_choice)) qC ⊨[Sig] pc_post.
  Proof.
    split; [| split].
    - intros σ _. reflexivity.
    - intros σ _. split; intros _; eexists; cbn; reflexivity.
    - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
      apply andb_true_iff in Hs as [_ Ht]. rewrite !negb_involutive in Ht.
      apply andb_true_iff in Ht as [Ha _]. unfold flag. rewrite Ha. apply lowner_refl.
  Qed.

  (** ** The matching pairs, and the remaining side conditions of
      Distributed-tot **)

  (** The matching pairs are Alice's two sends with Bob's receive. **)
  Lemma pc_pairs : forall k l bra brb x e,
      matching_pair phase_choice k l bra brb x e ->
      (bra = send 0 /\ brb = recv /\ x = s /\ e = e_nat 0)
      \/ (bra = send 1 /\ brb = recv /\ x = s /\ e = e_nat 1).
  Proof. enum_pairs phase_choice. Qed.

  Lemma mp_0 : matching_pair phase_choice 0 1 (send 0) recv s (e_nat 0).
  Proof. apply (mk_matching_pair phase_choice 0 1 alice bob 0 0); reflexivity || lia. Qed.

  Lemma t_a_int : forall σ, holds Sig σ theta -> exists z, eval Sig σ t_a = v_int z /\ (0 <= z)%Z.
  Proof.
    intros σ _. eexists. split; [reflexivity |]. cbn. unfold flag.
    destruct (val_eqb (σ a) (v_bool true)); lia.
  Qed.

  (** When no rendezvous is enabled, a or b holds, hence both by θ. **)
  Lemma term_when_blocked : forall σ,
      holds Sig σ theta -> no_pair_enabled Sig phase_choice σ -> holds Sig σ (term_formula phase_choice).
  Proof.
    intros σ Hθ Hnp.
    pose proof (Hnp 0 1 (send 0) recv s (e_nat 0) mp_0) as H1.
    unfold holds in *. cbn in Hθ, H1 |- *. rewrite !negb_involutive.
    revert Hθ H1.
    destruct (val_eqb (σ a) (v_bool true)), (val_eqb (σ b) (v_bool true)); cbn; intros Hθ H1;
      try reflexivity; try discriminate.
    exfalso. apply H1. split; reflexivity.
  Qed.

  (** **************************************************************** **)
  (** * Part 5 — The derivation (Appendix C.3, (95)–(101))               **)
  (** **************************************************************** **)

  (** ** Step I — Initialization, (95)

        ⊢ {(Sync, C)[false/b][false/a]} a := false; b := false {(Sync, C)}   (Assign, Assign, Seq)
        ─────────────────────────────────────────────── (Conseq, (Sync, C)[false/b][false/a] ≡ (true, |Φ⁺⟩))
        ⊢ {(true, |Φ⁺⟩_{AB})} S_init {(Sync, C)}                                                **)

  Lemma step_I : Sig ⊢ {{ pc_pre }} init_block phase_choice {{ Inv }}.
  Proof.
    change (init_block phase_choice) with (l_seq (p_init alice) (p_init bob)).
    unfold alice, bob. cbn [p_init].
    apply (Conseq Sig pc_pre I_a Inv Inv); [exact qC_effect | exact pre_to_init | | apply entails_refl].
    apply (Seq Sig _ I_b Inv).
    { apply (Assign Sig I_b a e_false). wf_q. }
    { apply (Assign Sig Inv b e_false). exact qC_effect. }
  Qed.

  (** ** Step II — Bob's block, (97)–(98)

        ⊢ {(a, |Φ⁺⟩)} U(s)[B] {(a, |χ_s⟩)}  (Unitary, (96))     ⊢ {(a, |χ_s⟩)} b := true {(Sync, C)}  (Assign)
        ───────────────────────────────────────────────────────────────────────────────────── (Seq)
        ⊢ {(a, |Φ⁺⟩)} U(s)[B]; b := true {(Sync, C)}

      here as the last two steps of Step III, with the assertion (a, |Φ⁺⟩)
      in the form F_U(s)[B]((Sync, C)[true/b]).                                                  **)

  (** ** Step III — Communication, (99), for v ∈ {0, 1}

        ⊢ {(Sync ∧ ¬a ∧ ¬b, C)} s := v; a := true; U(s)[B]; b := true {(Sync, C)}
                                                   (Conseq, Assign, Assign, Unitary, Assign, Seq) **)

  Lemma step_III_v : forall v,
      Sig ⊢ {{ mk_assertion (pair_guard theta (send v) recv) qC }} comm_block (send v) recv s (e_nat v) {{ Inv }}.
  Proof.
    intro v. unfold comm_block, send, recv. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst C_a s (e_nat v)) Inv Inv);
      [exact qC_effect | exact (guard_to_body v) | | apply entails_refl].
    apply (Seq Sig _ C_a Inv). { apply (Assign Sig C_a s (e_nat v)). wf_q. }
    apply (Seq Sig _ C_U Inv). { apply (Assign Sig C_U a e_true). wf_q. }
    apply (Seq Sig _ C_b Inv). { apply (Unitary Sig C_b U [e_var s] [qB]). wf_q. }
    apply (Assign Sig Inv b e_true). exact qC_effect.
  Qed.

  Lemma step_III : forall k l bra brb x e, matching_pair phase_choice k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (pair_guard theta bra brb) qC }} comm_block bra brb x e {{ Inv }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (pc_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)]; apply step_III_v.
  Qed.

  (** ** Step III′ — The bound-function premises, (101)

        ⊢ {(Sync ∧ ¬a ∧ ¬b ∧ 1 − a = ξ, I)} s := v; a := true; U(s)[B]; b := true {(1 − a < ξ, I)}
                                                   (Conseq, Assign, Assign, Unitary, Assign, Seq) **)

  Lemma step_III'_v : forall v,
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta (send v) recv) (f_eq t_a (e_var xi))) q_id }}
            comm_block (send v) recv s (e_nat v) {{ Bpost }}.
  Proof.
    intro v. unfold comm_block, send, recv. cbn [br_body].
    apply (Conseq Sig _ (assertion_subst B_a s (e_nat v)) Bpost Bpost);
      [wf_id | exact (bound_guard v) | | apply entails_refl].
    apply (Seq Sig _ B_a Bpost). { apply (Assign Sig B_a s (e_nat v)). wf_id. }
    apply (Seq Sig _ B_U Bpost). { apply (Assign Sig B_U a e_true). wf_id. }
    apply (Seq Sig _ B_b Bpost). { apply (Unitary Sig B_b U [e_var s] [qB]). wf_id. }
    apply (Assign Sig Bpost b e_true). wf_id.
  Qed.

  Lemma step_III' : forall k l bra brb x e, matching_pair phase_choice k l bra brb x e ->
      Sig ⊢ {{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq t_a (e_var xi))) q_id }}
            comm_block bra brb x e {{ Bpost }}.
  Proof.
    intros k l bra brb x e Hm.
    destruct (pc_pairs k l bra brb x e Hm) as [(-> & -> & -> & ->) | (-> & -> & -> & ->)]; apply step_III'_v.
  Qed.

  (** ** Step IV — Distributed / Distributed-tot **)

  Lemma step_IV_par : Sig ⊢ Par {{ pc_pre }} phase_choice {{ mk_assertion (f_and theta (term_formula phase_choice)) qC }}.
  Proof. exact (Distributed Sig pc_pre theta qC phase_choice qC_effect step_I step_III). Qed.

  Lemma step_IV_tot : Sig ⊢ Tot {{ pc_pre }} phase_choice {{ mk_assertion (f_and theta (term_formula phase_choice)) qC }}.
  Proof.
    exact (Distributed_tot Sig pc_pre theta qC phase_choice t_a xi qC_effect
             xi_fresh t_a_int term_when_blocked step_I step_III step_III').
  Qed.

  (** ** Step V — Obtain the target state, (100)

        Step IV    (Sync ∧ TERM, C) ⊨ (true, |χ_s⟩_{AB})
        ───────────────────────────────────────────────── (Conseq)
        ⊢ {(true, |Φ⁺⟩_{AB})} PhaseChoice {(true, |χ_s⟩_{AB})}                                   **)

  Lemma pc_derivable_par : Sig ⊢ Par {{ pc_pre }} phase_choice {{ pc_post }}.
  Proof.
    exact (Conseq_prog Sig Par pc_pre pc_pre _ pc_post phase_choice post_effect (entails_refl Sig pc_pre)
             step_IV_par final_entails).
  Qed.

  Lemma pc_derivable_tot : Sig ⊢ Tot {{ pc_pre }} phase_choice {{ pc_post }}.
  Proof.
    exact (Conseq_prog Sig Tot pc_pre pc_pre _ pc_post phase_choice post_effect (entails_refl Sig pc_pre)
             step_IV_tot final_entails).
  Qed.

  (** **************************************************************** **)
  (** * Part 6 — Theorem C.4, by soundness                             **)
  (** **************************************************************** **)

  Theorem phase_choice_par : Sig ⊨ₚ {{ pc_pre }} phase_choice {{ pc_post }}.
  Proof.
    exact (soundness_par 2 Sig pc_wf_interp pc_standard_rels pc_pre pc_post phase_choice
             pc_well_formed pc_separated pc_derivable_par).
  Qed.

  (** Theorem C.4 for any fidelities q_0, q_1 ∈ [0, 1]. **)
  Theorem phase_choice_tot : Sig ⊨ₜ {{ pc_pre }} phase_choice {{ pc_post }}.
  Proof.
    exact (soundness_tot 2 Sig pc_wf_interp pc_standard_rels pc_pre pc_post phase_choice
             pc_well_formed pc_separated pc_derivable_tot).
  Qed.

End Params.

(** Theorem C.4 (correctness of PhaseChoice) with the paper's values
    q_0 = 0.9 and q_1 = 0.7: from |Φ⁺⟩_{AB}, every computation terminates
    with probability one, and the state is |χ_s⟩ for the recorded choice
    s, whichever branch the scheduler selected. **)
Theorem phase_choice_correct :
    Sig (9/10) (7/10) ⊨ₜ {{ pc_pre }} phase_choice {{ pc_post (9/10) (7/10) }}.
Proof. apply phase_choice_tot; lra. Qed.
