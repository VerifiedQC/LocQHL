(** * Remote state preparation (Appendix C.2).

    Alice holds a real classical variable α with 0 ≤ α < 2π, which no
    command changes, and shares the Bell state |Φ⁺⟩_{AB} with Bob.  She
    applies the parameterized gate R(α) = |0⟩⟨0| + e^{iα} |1⟩⟨1| and then H
    to A, measures A, and sends the outcome on c; Bob applies Z to B when
    the outcome is 1.  At the end B holds |ψ_α⟩ = (|0⟩ + e^{iα} |1⟩)/√2:
    one triple covers a continuum of target states.

           Alice                                Bob
      ─────────────────────────────────    ─────────────────────────
      R(α)[A]; H[A]; m := M[A];            p := 0;
      d := false;                          do p = 0; c?r →
      do ¬d; c!m → d := true od               if r = 1 then Z[B] fi;
                                              p := 1
                                           od

    The file proves, in the proof system of Figure 4,
        ⊢tot {(0 ≤ α < 2π, |Φ⁺⟩_{AB})} RSP {(0 ≤ α < 2π, |ψ_α⟩_B)}
    and then, by Theorem 5.1, Theorem C.3: the triple is valid.

    Shape of the derivation, as for teleportation with one outcome bit.
    The invariant of the main loop is (θ, C) with C = I ⊗ Z^pz |ψ_α⟩⟨ψ_α| Z^pz,
    the pending Z correction read from the completion bit p and the
    outcome m; θ carries the range of α, that m and p are bits, and that
    the sent flag agrees with p.  The initialization block is derived
    through Meas with an auxiliary outcome variable, Aux-Subst and
    Branch-Accum over the two outcomes, and the matrix fact is (87):
    |Φ⁺⟩⟨Φ⁺| ⊑ V† Π_α V with V = H_A R(α)_A and Π_α = ∑_u |u⟩⟨u| ⊗ Z^u |ψ_α⟩⟨ψ_α| Z^u,
    which follows from the identity (86) V |Φ⁺⟩ = (|0⟩|ψ_α⟩ + |1⟩ Z|ψ_α⟩)/√2.
    The gate parameter is evaluated in the classical state: the structure
    Σ reads R(t) as the phase shift by the real value of t. **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia Reals.Reals.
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

Definition A : qvar := qv_name 0.
Definition B : qvar := qv_name 1.
Definition qA : reg := r_qvar A.
Definition qB : reg := r_qvar B.

(** Classical variables: Alice's angle α, outcome m and sent flag d;
    Bob's received bit r and completion bit p. **)
Definition alpha : var := 0.
Definition m     : var := 1.
Definition d     : var := 2.
Definition r     : var := 3.
Definition p     : var := 4.

Definition c : chan := 0.

(** Gate and measurement symbols: the parameterized R(t), H and Z. **)
Definition R    : usym := 0.
Definition H    : usym := 1.
Definition Z    : usym := 2.
Definition Meas : msym := 0.

Definition fixZ : lblock := <{ if (b_eq (e_var r) (e_nat 1)) then Z @ [qB] else skip fi }>.

Definition alice : gproc :=
  <{ R @ [e_var alpha] @ [qA] ; H @ [qA] ; m <- Meas @ [qA] ; d := e_false }>
  ⨾ [ b_not (b_var d) ;; c ‼ e_var m ⟶ <{ d := e_true }> ].

Definition bob : gproc :=
  <{ p := (e_nat 0) }>
  ⨾ [ b_eq (e_var p) (e_nat 0) ;; c ⁇ r ⟶ <{ fixZ ; p := (e_nat 1) }> ].

Definition rsp : program := [alice; bob].

Definition send : branch := b_not (b_var d) ;; c ‼ e_var m ⟶ <{ d := e_true }>.
Definition recv : branch := b_eq (e_var p) (e_nat 0) ;; c ⁇ r ⟶ <{ fixZ ; p := (e_nat 1) }>.

(** ****************************************************************** **)
(** * Part 2 — The structure Σ                                         **)
(** ****************************************************************** **)

Definition pos : qvar -> nat := name_pos 2.

Lemma pos_lt2 : forall u, (pos u < 2)%nat.
Proof. intro u. apply name_pos_lt. lia. Qed.

Local Open Scope matrix_scope.

(** The real value of a classical value (0 for a non-real). **)
Definition rval (v : val) : Reals.Rdefinitions.R :=
  match v with v_real t => t | _ => 0%R end.

(** R(t) is the phase shift by the real value of t. **)
Definition rsp_uu (U : usym) (vs : list val) (qs : list qvar) : Square (2 ^ 2) :=
  match U, qs with
  | 0, [q] => pad_u 2 (pos q) (phase_shift (rval (nth 0 vs dflt)))
  | 1, [q] => pad_u 2 (pos q) hadamard
  | 2, [q] => pad_u 2 (pos q) σz
  | _, _   => I (2 ^ 2)
  end.

Definition Sig : interp 2 :=
  {| i_fn := std_fn; i_rl := std_rl; i_pos := pos; i_uu := rsp_uu; i_mm := std_mm 2 pos |}.

Lemma rsp_standard_rels : standard_rels Sig.
Proof. apply (std_rl_standard 2 Sig). reflexivity. Qed.

Lemma rsp_gates_padded : forall U vs qs, padded 2 (rsp_uu U vs qs) (map pos qs).
Proof.
  intros U vs qs. unfold rsp_uu.
  destruct U as [| [| [| U]]]; destruct qs as [| q [| q' qs]]; cbn [map]; try apply pd_I;
    (apply pd_u; [auto with wf_db | left; reflexivity]).
Qed.

Lemma rsp_wf_interp : wf_interp Sig.
Proof.
  apply (wf_interp_of 2 Sig); [| exact pos_lt2 | reflexivity | exact rsp_gates_padded].
  intros U vs qs. simpl. unfold rsp_uu.
  destruct U as [| [| [| U]]]; destruct qs as [| q [| q' qs]]; try apply id_unitary;
    (apply (pad_u_unitary 2); [apply pos_lt2 | first [apply phase_unitary | apply H_unitary | apply σz_unitary]]).
Qed.

Lemma rsp_well_formed : well_formed rsp.
Proof. prove_well_formed rsp. Qed.

Lemma rsp_separated : separated Sig rsp.
Proof. prove_separated rsp. Qed.

(** ****************************************************************** **)
(** * Part 3 — The matrices, and the specification                     **)
(** ****************************************************************** **)

(** |ψ_t⟩ = R(t) |+⟩, the pending correction Z^u, the frame
    Z^u |ψ_t⟩⟨ψ_t| Z^u, Alice's unitary V(t) = H_A R(t)_A and the state
    (|0⟩ |ψ_t⟩ + |1⟩ Z |ψ_t⟩)/√2 it produces from the Bell state. **)
Definition psi (t : Reals.Rdefinitions.R) : Vector 2 := phase_shift t × ∣+⟩.
Definition Zp (u : nat) : Square 2 := if Nat.eqb u 1 then σz else I 2.
Definition Corr (u : nat) (t : Reals.Rdefinitions.R) : Square 2 := (Zp u) † × (psi t × (psi t) †) × Zp u.
Definition V (t : Reals.Rdefinitions.R) : Square 4 := (hadamard ⊗ I 2) × (phase_shift t ⊗ I 2).
Definition w (t : Reals.Rdefinitions.R) : Vector 4 := / (√ 2) .* (∣0⟩ ⊗ psi t .+ ∣1⟩ ⊗ (σz × psi t)).
Definition EPR : Square 4 := ∣Φ+⟩ × ∣Φ+⟩ †.

Local Arguments psi : simpl never.
Local Arguments Corr : simpl never.
Local Arguments V : simpl never.
Local Arguments EPR : simpl never.

Lemma WF_psi : forall t, WF_Matrix (psi t).
Proof. intro t; unfold psi; auto with wf_db. Qed.
#[local] Hint Resolve WF_psi : wf_db.

Lemma WF_Zp : forall u, WF_Matrix (Zp u).
Proof. intro u; unfold Zp; destruct (Nat.eqb u 1); auto with wf_db. Qed.
#[local] Hint Resolve WF_Zp : wf_db.

Lemma WF_Corr : forall u t, WF_Matrix (Corr u t).
Proof. intros u t; unfold Corr; auto with wf_db. Qed.
#[local] Hint Resolve WF_Corr : wf_db.

Lemma WF_V : forall t, WF_Matrix (V t).
Proof. intro t; unfold V; auto with wf_db. Qed.
#[local] Hint Resolve WF_V : wf_db.

Lemma WF_w : forall t, WF_Matrix (w t).
Proof. intro t; unfold w; auto with wf_db. Qed.
#[local] Hint Resolve WF_w : wf_db.

Lemma WF_EPR : WF_Matrix EPR.
Proof. unfold EPR; auto with wf_db. Qed.
#[local] Hint Resolve WF_EPR : wf_db.

(** ** Unit vectors and projectors **)

Lemma plus_norm : ∣+⟩ † × ∣+⟩ = I 1.
Proof.
  unfold xbasis_plus.
  rewrite Mscale_adj, Mscale_mult_dist_l, Mscale_mult_dist_r, Mscale_assoc.
  assert (Hc : ((/ √ 2) ^* = / √ 2)%C) by lca.
  rewrite Hc, Cinv_sqrt2_sqrt.
  apply mat_equiv_eq; [auto with wf_db | auto with wf_db |].
  by_cell; unfold Mmult, adjoint, scale, Mplus, big_sum, qubit0, qubit1; cbn; lca.
Qed.

Lemma psi_norm : forall t, (psi t) † × psi t = I 1.
Proof.
  intro t. unfold psi. destruct (phase_unitary t) as [_ HU].
  rewrite Mmult_adjoint, Mmult_assoc, <- (Mmult_assoc _ (phase_shift t)), HU, Mmult_1_l by auto with wf_db.
  exact plus_norm.
Qed.

Lemma Zp_herm : forall u, (Zp u) † = Zp u.
Proof. intro u; unfold Zp; destruct (Nat.eqb u 1); lma'. Qed.

Lemma Zp_sq : forall u, Zp u × Zp u = I 2.
Proof. intro u; unfold Zp; destruct (Nat.eqb u 1); lma'. Qed.

Lemma zpsi_norm : forall u t, (Zp u × psi t) † × (Zp u × psi t) = I 1.
Proof.
  intros u t. rewrite Mmult_adjoint, Zp_herm, Mmult_assoc, <- (Mmult_assoc (Zp u)), Zp_sq.
  rewrite Mmult_1_l by auto with wf_db. apply psi_norm.
Qed.

(** The frame is the projector onto Z^u |ψ_t⟩. **)
Lemma corr_outer : forall u t, Corr u t = (Zp u × psi t) × (Zp u × psi t) †.
Proof. intros u t. unfold Corr. rewrite Mmult_adjoint, Zp_herm, !Mmult_assoc. reflexivity. Qed.

Lemma Corr_herm : forall u t, (Corr u t) † = Corr u t.
Proof. intros u t. rewrite corr_outer. apply outer_herm. Qed.

Lemma Corr_idem : forall u t, Corr u t × Corr u t = Corr u t.
Proof. intros u t. rewrite corr_outer. apply outer_idem; [auto with wf_db | apply zpsi_norm]. Qed.

Lemma corr_fix : forall u t, Corr u t × (Zp u × psi t) = Zp u × psi t.
Proof.
  intros u t. rewrite corr_outer, Mmult_assoc, zpsi_norm. apply Mmult_1_r; auto with wf_db.
Qed.

Lemma corr_fix0 : forall t, Corr 0 t × psi t = psi t.
Proof.
  intro t. pose proof (corr_fix 0 t) as E. unfold Zp in E. cbn [Nat.eqb] in E.
  rewrite Mmult_1_l in E by auto with wf_db. exact E.
Qed.

Lemma corr_fix1 : forall t, Corr 1 t × (σz × psi t) = σz × psi t.
Proof. intro t. exact (corr_fix 1 t). Qed.

Lemma corr_0 : forall t, Corr 0 t = psi t × (psi t) †.
Proof.
  intro t. unfold Corr, Zp. cbn [Nat.eqb].
  rewrite id_adjoint_eq, Mmult_1_l, Mmult_1_r by auto with wf_db. reflexivity.
Qed.

(** Z undoes the pending Z. **)
Lemma corr_Z : forall t, Corr 1 t = σz † × Corr 0 t × σz.
Proof.
  intro t. rewrite corr_0. unfold Corr, Zp. cbn [Nat.eqb]. reflexivity.
Qed.

(** ** The effects of the case study **)

Lemma is_effect_frame : forall C : Square 2,
    WF_Matrix C -> C † = C -> C × C = C -> is_effect (dim := 2) (I 2 ⊗ C).
Proof.
  intros C WC Hh Hi. apply herm_idem_effect; [auto with wf_db | |].
  - restore_dims. rewrite kron_adjoint, id_adjoint_eq, Hh. reflexivity.
  - restore_dims. rewrite kron_mixed_product, Mmult_1_l, Hi by auto with wf_db. reflexivity.
Qed.

Lemma is_effect_corr : forall u t, is_effect (dim := 2) (I 2 ⊗ Corr u t).
Proof. intros u t. apply is_effect_frame; auto using Corr_herm, Corr_idem with wf_db. Qed.

Lemma is_effect_psi : forall t, is_effect (dim := 2) (I 2 ⊗ (psi t × (psi t) †)).
Proof. intro t. rewrite <- corr_0. apply is_effect_corr. Qed.

(** ** Conjugation by the gates **)

(** A gate on B conjugates the frame. **)
Lemma padB_dual : forall (M C : Square 2),
    WF_Matrix M -> WF_Matrix C ->
    dual (pad_u 2 1 M) (I 2 ⊗ C) = I 2 ⊗ (M † × C × M).
Proof.
  intros M C WM WC. unfold dual, pad_u, pad. cbn. rewrite kron_1_r. restore_dims.
  rewrite kron_adjoint, id_adjoint_eq, !kron_mixed_product, !Mmult_1_l by auto with wf_db.
  reflexivity.
Qed.

(** The two branch preconditions the rules produce, in matrix form: R(t)
    and H conjugated in, then the outcome projector on A. **)
Lemma chain : forall t (P C : Square 2),
    WF_Matrix P -> WF_Matrix C -> P † = P -> P × P = P ->
    dual (pad_u 2 0 (phase_shift t)) (dual (pad_u 2 0 hadamard) (dual (pad_u 2 0 P) (I 2 ⊗ C)))
    = (V t) † × (P ⊗ C) × V t.
Proof.
  intros t P C WFP WFC HPh HPi.
  assert (Hmid : dual (pad_u 2 0 P) (I 2 ⊗ C) = P ⊗ C).
  { unfold dual, pad_u, pad. cbn. rewrite kron_1_l by auto with wf_db. restore_dims.
    rewrite kron_adjoint, id_adjoint_eq, HPh, !kron_mixed_product, !Mmult_1_l, !Mmult_1_r, HPi
      by auto with wf_db.
    reflexivity. }
  rewrite Hmid. unfold dual, pad_u, pad. cbn. rewrite !kron_1_l by auto with wf_db.
  unfold V. restore_dims. rewrite Mmult_adjoint, !Mmult_assoc. reflexivity.
Qed.

(** ** (86) and (87): the Bell state is below the sum of the branch
    preconditions **)

Lemma V_phi : forall t, V t × ∣Φ+⟩ = w t.
Proof.
  intro t. unfold V, w, psi, EPRpair, xbasis_plus.
  apply mat_equiv_eq; [auto 10 with wf_db | auto 10 with wf_db |].
  by_cell; unfold Mmult, kron, adjoint, scale, Mplus, I, big_sum, ket, qubit0, qubit1, hadamard,
                   phase_shift, Cexp, Cconj, Cmult, Cplus, Cinv, RtoC; cbn; apply c_proj_eq; cbn; lra.
Qed.

Definition Pi_a (t : Reals.Rdefinitions.R) : Square 4 := Pi 0 ⊗ Corr 0 t .+ Pi 1 ⊗ Corr 1 t.

Lemma WF_Pi_a : forall t, WF_Matrix (Pi_a t).
Proof. intro t; unfold Pi_a; auto with wf_db. Qed.
#[local] Hint Resolve WF_Pi_a : wf_db.

Lemma Pi_orth : forall u v, u <> v -> (u = 0 \/ u = 1) -> (v = 0 \/ v = 1) -> Pi u × Pi v = Zero.
Proof.
  intros u v Huv Hu Hv. destruct Hu as [-> | ->]; destruct Hv as [-> | ->]; try congruence; unfold Pi; cbn; lma'.
Qed.

Lemma Pi_a_herm : forall t, (Pi_a t) † = Pi_a t.
Proof.
  intro t. unfold Pi_a. rewrite Mplus_adjoint, !kron_adjoint, !Pi_herm, !Corr_herm. reflexivity.
Qed.

Lemma Pi_a_idem : forall t, Pi_a t × Pi_a t = Pi_a t.
Proof.
  intro t. unfold Pi_a.
  rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r, !kron_mixed_product, !Pi_idem, !Corr_idem.
  rewrite (Pi_orth 0 1), (Pi_orth 1 0) by auto.
  restore_dims. rewrite ?kron_0_l. restore_dims. rewrite ?kron_0_l.
  rewrite ?Mplus_0_r, ?Mplus_0_l. reflexivity.
Qed.

Lemma ket_Pi : forall u v, (u = 0 \/ u = 1) -> (v = 0 \/ v = 1) ->
    Pi u × ket v = if Nat.eqb u v then ket v else Zero.
Proof.
  intros u v Hu Hv. destruct Hu as [-> | ->]; destruct Hv as [-> | ->]; unfold Pi, ket; cbn; lma'.
Qed.

Lemma Pi_a_w : forall t, Pi_a t × w t = w t.
Proof.
  intro t. unfold Pi_a, w. rewrite Mscale_mult_dist_r. f_equal.
  rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r, !kron_mixed_product.
  change ∣0⟩ with (ket 0). change ∣1⟩ with (ket 1).
  rewrite !ket_Pi by auto. cbn [Nat.eqb].
  rewrite corr_fix0, corr_fix1.
  restore_dims. rewrite ?kron_0_l. restore_dims. rewrite ?kron_0_l.
  rewrite ?Mplus_0_r, ?Mplus_0_l. reflexivity.
Qed.

Lemma V_unitary : forall t, WF_Unitary (V t).
Proof.
  intro t. unfold V. apply Mmult_unitary; apply kron_unitary;
    auto using H_unitary, phase_unitary, id_unitary.
Qed.

Lemma V_flip : forall t, V t × (V t) † = I 4.
Proof. intro t. destruct (V_unitary t) as [WV HV]. apply Minv_flip; auto with wf_db. Qed.

Lemma phi_norm : ⟨ ∣Φ+⟩, ∣Φ+⟩ ⟩ = C1.
Proof. unfold inner_product. rewrite BellComplete.EPR_inner. reflexivity. Qed.

(** (87). **)
Lemma rsp_fact : forall t, EPR ⊑ (V t) † × Pi_a t × V t.
Proof.
  intro t. destruct (V_unitary t) as [WV HV].
  unfold EPR. apply BellComplete.outer_le_proj; auto with wf_db.
  - rewrite !Mmult_adjoint, adjoint_involutive, Pi_a_herm, !Mmult_assoc. reflexivity.
  - rewrite !Mmult_assoc, <- (Mmult_assoc (V t)), V_flip, Mmult_1_l by auto with wf_db.
    rewrite <- (Mmult_assoc (Pi_a t)), Pi_a_idem. reflexivity.
  - rewrite !Mmult_assoc, V_phi, Pi_a_w, <- V_phi, <- Mmult_assoc, HV. apply Mmult_1_l; auto with wf_db.
  - exact phi_norm.
Qed.

(** ** Pre- and postcondition (Theorem C.3) **)

(** 0 ≤ α < 2π. **)
Definition range : formula :=
  f_and (f_not (f_bexp (b_lt (e_var alpha) (e_val (v_real 0)))))
        (f_bexp (b_lt (e_var alpha) (e_val (v_real (2 * PI))))).

Definition rsp_pre : assertion 2 := mk_assertion range (q_sym (fun _ => Some EPR) []).

(** |ψ_α⟩⟨ψ_α| on B, for the value of α. **)
Definition psi_op (vs : list val) : option (Square (2 ^ 2)) :=
  Some (I 2 ⊗ (psi (rval (nth 0 vs dflt)) × (psi (rval (nth 0 vs dflt))) †)).

Definition rsp_post : assertion 2 := mk_assertion range (q_sym psi_op [e_var alpha]).

(** ** The invariant of the main loops **)

(** C = I ⊗ Z^pz |ψ_α⟩⟨ψ_α| Z^pz, a symbol with the parameters p, m, α. **)
Definition corr_op (vs : list val) : option (Square (2 ^ 2)) :=
  Some (I 2 ⊗ Corr (pendi (nth 0 vs dflt) (nth 1 vs dflt)) (rval (nth 2 vs dflt))).

Definition qC : qpred 2 := q_sym corr_op [e_var p; e_var m; e_var alpha].

Lemma corr_sym_effect : forall es, is_qpred Sig (q_sym corr_op es).
Proof. intros es σ M HM. cbn in HM. injection HM as <-. apply is_effect_corr. Qed.

Lemma qC_effect : is_qpred Sig qC.
Proof. apply corr_sym_effect. Qed.

Definition bv (x : var) : formula := f_bexp (b_var x).
Definition is1 (x : var) : formula := f_eq (e_var x) (e_nat 1).
Definition isbit (x : var) : formula := f_or (f_eq (e_var x) (e_nat 0)) (is1 x).

(** The bookkeeping part of θ: the range of α, p a bit, and the sent flag
    agreeing with p. **)
Definition book : formula := f_and range (f_and (f_iff (bv d) (is1 p)) (isbit p)).

(** The auxiliary outcome variable of Meas. **)
Definition y : var := 5.

Definition chi (u : expr) : formula := f_and (f_and f_true (f_eq (e_var m) u)) book.

(** The precondition of the initialization block for the symbolic outcome
    y: R(α) and H conjugated in, the outcome projector, and C with the
    completion bit 0 and the outcome y. **)
Definition Apre : qpred 2 :=
  q_gate R [e_var alpha] [qA]
    (q_gate H [] [qA]
       (q_meas Meas (e_var y) [qA] (q_sym corr_op [e_nat 0; e_var y; e_var alpha]))).

Definition at_u (Q : assertion 2) (u : BinInt.Z) : assertion 2 := assertion_subst Q y (e_int u).

Definition br (u : BinInt.Z) : qpred 2 * formula :=
  (quantum_part (at_u (mk_assertion range Apre) u),
   classical_part (at_u (mk_assertion (chi (e_var y)) qC) u)).

Definition two : list (qpred 2 * formula) := [br 0; br 1].

Definition theta : formula := fdisj (map snd two).

Definition Inv : assertion 2 := mk_assertion theta qC.

(** ** The branch preconditions, as matrices **)

Lemma denote_br : forall σ u, (u = 0 \/ u = 1)%Z ->
    qpred_denote Sig σ (fst (br u))
    = Some ((V (rval (σ alpha))) † × (Pi (bit (v_int u)) ⊗ Corr (bit (v_int u)) (rval (σ alpha))) × V (rval (σ alpha))).
Proof.
  intros σ u Hu.
  destruct Hu as [-> | ->]; cbn; f_equal;
    apply chain; auto using braket0_herm, braket1_herm, braket0_idem, braket1_idem with wf_db.
Qed.

Lemma denote_sum : forall σ,
    qpred_denote Sig σ (qsum (map fst two)) = Some ((V (rval (σ alpha))) † × Pi_a (rval (σ alpha)) × V (rval (σ alpha))).
Proof.
  intro σ.
  change (qsum (map fst two)) with (q_add (fst (br 0)) (q_add (fst (br 1)) q_zero)).
  cbn [qpred_denote].
  rewrite (denote_br σ 0), (denote_br σ 1) by auto.
  f_equal. rewrite Mplus_0_r. unfold Pi_a.
  rewrite Mmult_plus_distr_l, Mmult_plus_distr_r. reflexivity.
Qed.

Lemma proj_effect : forall t, is_effect (dim := 2) ((V t) † × Pi_a t × V t).
Proof.
  intro t. apply herm_idem_effect; [auto with wf_db | |].
  - rewrite !Mmult_adjoint, adjoint_involutive, Pi_a_herm, !Mmult_assoc. reflexivity.
  - rewrite !Mmult_assoc, <- (Mmult_assoc (V t)), V_flip, Mmult_1_l by auto with wf_db.
    rewrite <- (Mmult_assoc (Pi_a t)), Pi_a_idem. reflexivity.
Qed.

Lemma sum_effect : is_qpred Sig (qsum (map fst two)).
Proof. intros σ M HM. rewrite denote_sum in HM. injection HM as <-. apply proj_effect. Qed.

(** ****************************************************************** **)
(** * Part 4 — The assertions of the derivation, and its side conditions **)
(** ****************************************************************** **)

(** The derivation (Part 5) consists of rule applications only; every
    premise that is not a triple is discharged here, by name. **)

Ltac wf_q :=
  unfold wf_assertion;
  cbn [quantum_part pre_unitary pre_meas post_meas assertion_subst assertion_restrict
       qpred_subst expr_subst reg_subst map Nat.eqb];
  repeat (first [apply is_qpred_gate | apply is_qpred_meas]; [exact rsp_wf_interp |]);
  apply corr_sym_effect.

(** ** The assertions of the initialization block, for the symbolic outcome y **)

(** After the block: (χ(y), C). **)
Definition Post0 : assertion 2 := mk_assertion (chi (e_var y)) qC.

(** The Meas postcondition without the bookkeeping: the range of α, C read
    at p = 0. **)
Definition Gm : assertion 2 :=
  mk_assertion range (q_sym corr_op [e_nat 0; e_var m; e_var alpha]).

(** Reading S_init = R(α)[A]; H[A]; m := M[A]; d := false; p := 0 forwards,
    the assertion before each command: **)
Definition I_H    : assertion 2 := pre_unitary (pre_meas Gm m y Meas [qA]) H [] [qA].
Definition I_meas : assertion 2 := pre_meas Gm m y Meas [qA].
Definition I_p    : assertion 2 := assertion_subst Post0 p (e_nat 0).
Definition I_d    : assertion 2 := assertion_subst I_p d e_false.

Lemma Apre_pre : mk_assertion range Apre = pre_unitary I_H R [e_var alpha] [qA].
Proof. reflexivity. Qed.

(** ** The assertions of the communication body **)

Definition Inv1 : assertion 2 := assertion_subst Inv p (e_nat 1).
Definition GifZ : assertion 2 :=
  mk_assertion (f_and (classical_part Inv1) (f_and (f_eq (e_var r) (e_var m)) (f_not (is1 p)))) qC.
Definition GifZ_d : assertion 2 := assertion_subst GifZ d e_true.

(** ** The assertions of the bound-function premise (t ≡ 1 − d) **)

Definition t_d : expr := e_app pending [e_var d].
Definition xi : var := 6.

Definition Bpost : assertion 2 := mk_assertion (f_bexp (b_lt t_d (e_var xi))) q_id.
Definition B_p   : assertion 2 := mk_assertion (formula_subst (classical_part Bpost) p (e_nat 1)) q_id.
Definition B_d   : assertion 2 := assertion_subst B_p d e_true.

Ltac wf_id :=
  unfold wf_assertion;
  cbn [quantum_part assertion_subst assertion_restrict pre_unitary qpred_subst Bpost B_p];
  try (apply is_qpred_gate; [exact rsp_wf_interp |]); exact (id_effect 2 Sig).

(** ** Side conditions of Meas and Aux-Subst: fresh variables **)

Lemma y_fresh : ~ In y (assertion_vars Gm).
Proof. vm_compute. intuition congruence. Qed.

Lemma y_aux : ~ In y (lblock_read (init_block rsp) ++ lblock_change (init_block rsp)).
Proof. vm_compute. intuition congruence. Qed.

Lemma xi_fresh : ~ In xi (formula_vars theta ++ expr_vars t_d ++ program_cv rsp).
Proof. vm_compute. intuition congruence. Qed.

(** ** Side condition of Branch-Accum **)

Lemma two_exclusive : forall k l Ak ψk Al ψl, k <> l ->
    nth_error two k = Some (Ak, ψk) -> nth_error two l = Some (Al, ψl) -> exclusive Sig ψk ψl.
Proof.
  intros k l Ak ψk Al ψl Hkl Hk Hl.
  assert (Hk2 : k < length two) by (apply nth_error_Some; rewrite Hk; discriminate).
  assert (Hl2 : l < length two) by (apply nth_error_Some; rewrite Hl; discriminate).
  cbn in Hk2, Hl2.
  destruct k as [| [| k]]; destruct l as [| [| l]]; try lia;
    cbn [two nth_error] in Hk, Hl; unfold br in Hk, Hl; injection Hk as _ <-; injection Hl as _ <-;
    intros σ [H1 H2]; unfold holds in H1, H2; cbn in H1, H2;
    repeat match goal with Hx : andb _ _ = true |- _ => apply andb_true_iff in Hx; destruct Hx end;
    match goal with
    | Ha : val_eqb ?v (v_int ?a) = true, Hb : val_eqb ?v (v_int ?b) = true |- _ =>
        pose proof (val_eqb_int_inj _ _ _ Ha Hb) as Hab; discriminate Hab
    end.
Qed.

(** ** The entailments of the Conseq steps **)

(** Step I: the bookkeeping holds once d is false and p is 0. **)
Lemma meas_to_book : post_meas Gm m y ⊨[Sig] I_d.
Proof.
  split; [| split].
  - intros σ Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hr Hm]. rewrite Hr, Hm. reflexivity.
  - intros σ _. split; intro Hd; exact Hd.
  - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** Step I: (87), |Φ⁺⟩⟨Φ⁺| ⊑ V† Π_α V. **)
Lemma pre_to_sum : rsp_pre ⊨[Sig] mk_assertion range (qsum (map fst two)).
Proof.
  split; [| split].
  - intros σ Hs. exact Hs.
  - intros σ _. split; intros _; eexists; [apply denote_sum | reflexivity].
  - intros σ M N _ HM HN. cbn in HM. injection HM as <-. rewrite denote_sum in HN. injection HN as <-.
    apply rsp_fact.
Qed.

Local Arguments pendi : simpl never.
Local Arguments bit : simpl never.

(** Step II: with r = m = 1 the pending Z is Z† C Z; with r = 0 nothing is
    pending. **)
Lemma Z_fires : assertion_restrict GifZ (b_eq (e_var r) (e_nat 1)) ⊨[Sig] pre_unitary Inv1 Z [] [qB].
Proof.
  split; [| split].
  - intros σ Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros σ _. split; intros _; eexists; cbn; reflexivity.
  - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hr1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Hrm Hp]. apply negb_true_iff in Hp.
    rewrite (pendi_unset _ _ Hp), pendi_one.
    rewrite (bit_1 (σ m)) by (rewrite (val_eqb_bit _ _ Hrm); exact Hr1).
    rewrite padB_dual by auto with wf_db. rewrite <- corr_Z. apply lowner_refl.
Qed.

Lemma Z_skipped : assertion_restrict GifZ (b_not (b_eq (e_var r) (e_nat 1))) ⊨[Sig] Inv1.
Proof.
  split; [| split].
  - intros σ Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs _]. apply andb_true_iff in Hs as [Hs _]. exact Hs.
  - intros σ _. split; intros _; eexists; cbn; reflexivity.
  - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hs Hr1]. apply andb_true_iff in Hs as [_ Hs].
    apply andb_true_iff in Hs as [Hrm Hp]. apply negb_true_iff in Hp. apply negb_true_iff in Hr1.
    rewrite (pendi_unset _ _ Hp), pendi_one.
    rewrite (bit_0 (σ m)) by (rewrite (val_eqb_bit _ _ Hrm); exact Hr1).
    apply lowner_refl.
Qed.

(** Step III: the guard θ ∧ ¬d ∧ p = 0 gives the assertion before the
    body (θ says in particular that m is an integer). **)
Lemma theta_int : forall σ, formula_holds Sig σ theta = true -> exists u, val_eqb (σ m) (v_int u) = true.
Proof.
  intros σ Hs. cbn in Hs. rewrite !orb_true_iff, !andb_true_iff in Hs.
  destruct Hs as [[Hm _] | [[Hm _] | Hf]]; try discriminate Hf; eexists; eassumption.
Qed.

Lemma guard_to_GifZ :
    mk_assertion (pair_guard theta send recv) qC ⊨[Sig] assertion_subst GifZ_d r (e_var m).
Proof.
  split; [| split].
  - intros σ Hs. unfold holds, pair_guard in Hs. cbn [formula_holds] in Hs.
    apply andb_true_iff in Hs as [Hθ Hg].
    destruct (theta_int σ Hθ) as [u Hu].
    unfold holds. cbn in Hθ, Hg |- *.
    apply andb_true_iff in Hg as [_ Hp].
    apply andb_true_iff. split;
      [| apply andb_true_iff; split; [exact (val_eqb_self _ _ Hu) | apply negb_true_iff; exact (val_eqb_0_not_1 _ Hp)]].
    revert Hθ. rewrite !orb_true_iff, !andb_true_iff. tauto.
  - intros σ _. split; intros _; eexists; cbn; reflexivity.
  - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

Local Arguments BinInt.Z.eqb : simpl never.
Local Arguments BinInt.Z.ltb : simpl never.

(** Step III′: under ¬d the assignment d := true drops 1 − d below ξ. **)
Lemma bound_guard :
    mk_assertion (f_and (pair_guard theta send recv) (f_eq t_d (e_var xi))) q_id
    ⊨[Sig] assertion_subst B_d r (e_var m).
Proof.
  split; [| split].
  - intros σ Hs. unfold holds in *. cbn in Hs |- *.
    apply andb_true_iff in Hs as [Hs Hxi]. apply andb_true_iff in Hs as [_ Hg].
    apply andb_true_iff in Hg as [Hd _]. apply negb_true_iff in Hd.
    unfold flag in Hxi |- *. rewrite Hd in Hxi.
    destruct (σ xi) as [| z |]; cbn in Hxi |- *; try discriminate.
    apply BinInt.Z.eqb_eq in Hxi. apply BinInt.Z.ltb_lt. lia.
  - intros σ _. split; intros _; eexists; cbn; reflexivity.
  - intros σ M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** Step V: θ gives the range of α and the agreement of the flag with p;
    at termination p = 1 and C is I ⊗ |ψ_α⟩⟨ψ_α|. **)
Lemma post_effect : wf_assertion Sig rsp_post.
Proof. intros σ M HM. cbn in HM. injection HM as <-. apply is_effect_psi. Qed.

Lemma theta_book : forall σ, formula_holds Sig σ theta = true ->
    formula_holds Sig σ range = true
    /\ val_eqb (σ d) (v_bool true) = val_eqb (σ p) (v_int 1)
    /\ (val_eqb (σ p) (v_int 0) = true \/ val_eqb (σ p) (v_int 1) = true).
Proof.
  intros σ Hs. cbn in Hs |- *. rewrite !orb_true_iff, !andb_true_iff in Hs.
  destruct Hs as [[_ [[Hr1 Hr2] [[Ha Hb] Hp]]] | [[_ [[Hr1 Hr2] [[Ha Hb] Hp]]] | Hf]]; try discriminate Hf;
    (split; [apply andb_true_iff; split; assumption
            | split; [apply implb_both; assumption | revert Hp; rewrite orb_true_iff; tauto]]).
Qed.

Lemma final_entails : mk_assertion (f_and theta (term_formula rsp)) qC ⊨[Sig] rsp_post.
Proof.
  split; [| split].
  - intros σ Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hθ _].
    exact (proj1 (theta_book σ Hθ)).
  - intros σ _. split; intros _; eexists; cbn; reflexivity.
  - intros σ M N Hs HM HN. unfold holds in Hs. cbn in Hs, HM, HN. injection HM as <-. injection HN as <-.
    apply andb_true_iff in Hs as [Hθ Ht]. rewrite !negb_involutive in Ht.
    apply andb_true_iff in Ht as [Hd _].
    destruct (theta_book σ Hθ) as [_ [HF _]]. rewrite Hd in HF.
    rewrite (pendi_set _ _ (eq_sym HF)), corr_0. apply lowner_refl.
Qed.

(** ** The matching pair, and the remaining side conditions of
    Distributed-tot **)

Lemma rsp_pairs : forall k l bra brb x e,
    matching_pair rsp k l bra brb x e -> bra = send /\ brb = recv /\ x = r /\ e = e_var m.
Proof. enum_pairs rsp. Qed.

Lemma mp : matching_pair rsp 0 1 send recv r (e_var m).
Proof. apply (mk_matching_pair rsp 0 1 alice bob 0 0); reflexivity || lia. Qed.

Lemma t_d_int : forall σ, holds Sig σ theta -> exists z, eval Sig σ t_d = v_int z /\ (0 <= z)%Z.
Proof.
  intros σ _. eexists. split; [reflexivity |]. cbn. unfold flag.
  destruct (val_eqb (σ d) (v_bool true)); lia.
Qed.

Lemma term_when_blocked : forall σ,
    holds Sig σ theta -> no_pair_enabled Sig rsp σ -> holds Sig σ (term_formula rsp).
Proof.
  intros σ Hθ Hnp.
  pose proof (Hnp 0 1 send recv r (e_var m) mp) as H1.
  destruct (theta_book σ Hθ) as [_ [HF Hb]].
  pose proof (bit_not1_0 _ Hb) as Hb'. clear Hb.
  unfold holds in *. cbn in H1 |- *. rewrite !negb_involutive.
  revert H1 HF Hb'.
  destruct (val_eqb (σ d) (v_bool true)), (val_eqb (σ p) (v_int 1)) eqn:EP;
    cbn; intros H1 HF Hb'; try discriminate.
  - rewrite (val_eqb_int_ne _ 1 0 one_ne_zero EP). reflexivity.
  - exfalso. apply H1. split; [reflexivity | exact (Hb' eq_refl)].
Qed.

(** ****************************************************************** **)
(** * Part 5 — The derivation (Appendix C.2, (88)–(93))                 **)
(** ****************************************************************** **)

(** ** Step I — Initialization, (88)–(90)

      ⊢ {(0 ≤ α < 2π, F_R(α)(F_H(F_M(y)(C[0, y, α]))))}
          R(α)[A]; H[A]; m := M[A]; d := false; p := 0
        {(χ(y), C)}                             (Unitary, Unitary, Meas + Conseq, Assign ×2, Seq)
      ───────────────────────────────────────── (Aux-Subst, y := u, for u ∈ {0, 1})
      ⊢ {(0 ≤ α < 2π, A_u)} S_init {(χ_u, C)}
      ───────────────────────────────────────── (Branch-Accum over the two outcomes)
      ⊢ {(0 ≤ α < 2π, A_0 + A_1)} S_init {(χ_0 ∨ χ_1, C)}
      ───────────────────────────────────────── (Conseq, (87): |Φ⁺⟩ ⊑ V† Π_α V)
      ⊢ {(0 ≤ α < 2π, |Φ⁺⟩_{AB})} S_init {(θ, C)}                                             **)

Lemma step_I_sym : Sig ⊢ {{ mk_assertion range Apre }} init_block rsp {{ Post0 }}.
Proof.
  change (init_block rsp) with (l_seq (p_init alice) (p_init bob)).
  unfold alice, bob. cbn [p_init]. rewrite Apre_pre.
  apply (Seq Sig _ I_p Post0).
  - (* Alice: R(α)[A] ; H[A] ; m := M[A] ; d := false *)
    apply (Seq Sig _ I_H I_p).    { apply (Unitary Sig I_H R [e_var alpha] [qA]). wf_q. }
    apply (Seq Sig _ I_meas I_p). { apply (Unitary Sig I_meas H [] [qA]). wf_q. }
    apply (Seq Sig _ I_d I_p).
    { apply (Conseq Sig I_meas I_meas (post_meas Gm m y) I_d); [wf_q | apply entails_refl | | exact meas_to_book].
      apply (Rules.Meas Sig Gm m Meas [qA] y); [wf_q | exact y_fresh | discriminate]. }
    apply (Assign Sig I_p d e_false). wf_q.
  - (* Bob: p := 0 *)
    apply (Assign Sig Post0 p (e_nat 0)). wf_q.
Qed.

Lemma step_I_outcome : forall u,
    Sig ⊢ {{ at_u (mk_assertion range Apre) u }} init_block rsp {{ at_u Post0 u }}.
Proof.
  intro u. unfold at_u.
  apply (Aux_Subst Sig _ _ _ y (v_int u)); [exact y_aux |].
  exact step_I_sym.
Qed.

Lemma step_I_accum : Sig ⊢ {{ mk_assertion range (qsum (map fst two)) }} init_block rsp {{ Inv }}.
Proof.
  apply (Branch_Accum Sig range qC (init_block rsp) two); [| exact two_exclusive | exact sum_effect].
  intros Ai ψi Hin. cbn [two In] in Hin.
  destruct Hin as [Hin | [Hin | []]]; unfold br in Hin; injection Hin as <- <-;
    [exact (step_I_outcome 0) | exact (step_I_outcome 1)].
Qed.

Lemma step_I : Sig ⊢ {{ rsp_pre }} init_block rsp {{ Inv }}.
Proof.
  apply (Conseq Sig rsp_pre (mk_assertion range (qsum (map fst two))) Inv Inv);
    [exact qC_effect | exact pre_to_sum | exact step_I_accum | apply entails_refl].
Qed.

(** ** Step II — Bob's correction

      ⊢ {(φ ∧ r = 1, C)} Z[B] {(θ, C)[1/p]}     (Conseq + Unitary)
      ⊢ {(φ ∧ r ≠ 1, C)} skip {(θ, C)[1/p]}    (Conseq + Skip)
      ────────────────────────────────────────── (If)
      ⊢ {(φ, C)} if r = 1 then Z[B] else skip fi {(θ, C)[1/p]}
    with φ ≡ θ[1/p] ∧ r = m ∧ p ≠ 1. **)

Lemma step_II : Sig ⊢ {{ GifZ }} fixZ {{ Inv1 }}.
Proof.
  unfold fixZ. apply If.
  - apply (Conseq Sig _ (pre_unitary Inv1 Z [] [qB]) Inv1 Inv1);
      [wf_q | exact Z_fires | apply (Unitary Sig Inv1 Z [] [qB]); wf_q | apply entails_refl].
  - apply (Conseq Sig _ Inv1 Inv1 Inv1);
      [wf_q | exact Z_skipped | apply (Skip Sig Inv1); wf_q | apply entails_refl].
Qed.

(** ** Step III — Communication, (91)

      ⊢ {(θ ∧ ¬d ∧ p = 0, C)} r := m; d := true; if r = 1 then Z[B] else skip fi; p := 1 {(θ, C)}
                                               (Conseq, Assign, Assign, Step II, Assign, Seq) **)

Lemma step_III_c :
    Sig ⊢ {{ mk_assertion (pair_guard theta send recv) qC }} comm_block send recv r (e_var m) {{ Inv }}.
Proof.
  unfold comm_block, send, recv. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst GifZ_d r (e_var m)) Inv Inv);
    [exact qC_effect | exact guard_to_GifZ | | apply entails_refl].
  apply (Seq Sig _ GifZ_d Inv). { apply (Assign Sig GifZ_d r (e_var m)). wf_q. }
  apply (Seq Sig _ GifZ Inv).   { apply (Assign Sig GifZ d e_true). wf_q. }
  apply (Seq Sig _ Inv1 Inv).   { exact step_II. }
  apply (Assign Sig Inv p (e_nat 1)). exact qC_effect.
Qed.

Lemma step_III : forall k l bra brb x e, matching_pair rsp k l bra brb x e ->
    Sig ⊢ {{ mk_assertion (pair_guard theta bra brb) qC }} comm_block bra brb x e {{ Inv }}.
Proof.
  intros k l bra brb x e Hm.
  destruct (rsp_pairs k l bra brb x e Hm) as (-> & -> & -> & ->). exact step_III_c.
Qed.

(** ** Step III′ — The bound-function premise, (93)

      ⊢ {(θ ∧ ¬d ∧ p = 0 ∧ 1 − d = ξ, I)} r := m; d := true; if r = 1 then Z[B] else skip fi; p := 1 {(1 − d < ξ, I)}
                                               (Conseq, Assign, Assign, If + Unitary/Skip, Assign, Seq) **)

Lemma step_III'_c :
    Sig ⊢ {{ mk_assertion (f_and (pair_guard theta send recv) (f_eq t_d (e_var xi))) q_id }}
          comm_block send recv r (e_var m) {{ Bpost }}.
Proof.
  unfold comm_block, send, recv. cbn [br_body].
  apply (Conseq Sig _ (assertion_subst B_d r (e_var m)) Bpost Bpost);
    [wf_id | exact bound_guard | | apply entails_refl].
  apply (Seq Sig _ B_d Bpost). { apply (Assign Sig B_d r (e_var m)). wf_id. }
  apply (Seq Sig _ B_p Bpost). { apply (Assign Sig B_p d e_true). wf_id. }
  apply (Seq Sig _ B_p Bpost). { unfold fixZ. apply (fix_id 2 Sig rsp_wf_interp). }
  apply (Assign Sig Bpost p (e_nat 1)). wf_id.
Qed.

Lemma step_III' : forall k l bra brb x e, matching_pair rsp k l bra brb x e ->
    Sig ⊢ {{ mk_assertion (f_and (pair_guard theta bra brb) (f_eq t_d (e_var xi))) q_id }}
          comm_block bra brb x e {{ Bpost }}.
Proof.
  intros k l bra brb x e Hm.
  destruct (rsp_pairs k l bra brb x e Hm) as (-> & -> & -> & ->). exact step_III'_c.
Qed.

(** ** Step IV — Distributed / Distributed-tot **)

Lemma step_IV_par : Sig ⊢ Par {{ rsp_pre }} rsp {{ mk_assertion (f_and theta (term_formula rsp)) qC }}.
Proof. exact (Distributed Sig rsp_pre theta qC rsp qC_effect step_I step_III). Qed.

Lemma step_IV_tot : Sig ⊢ Tot {{ rsp_pre }} rsp {{ mk_assertion (f_and theta (term_formula rsp)) qC }}.
Proof.
  exact (Distributed_tot Sig rsp_pre theta qC rsp t_d xi qC_effect
           xi_fresh t_d_int term_when_blocked step_I step_III step_III').
Qed.

(** ** Step V — Obtain the target state, (92)

      Step IV    (θ ∧ TERM, C) ⊨ (0 ≤ α < 2π, |ψ_α⟩_B)
      ───────────────────────────────────────────────── (Conseq)
      ⊢ {(0 ≤ α < 2π, |Φ⁺⟩_{AB})} RSP {(0 ≤ α < 2π, |ψ_α⟩_B)}                                 **)

Lemma rsp_derivable_par : Sig ⊢ Par {{ rsp_pre }} rsp {{ rsp_post }}.
Proof.
  exact (Conseq_prog Sig Par rsp_pre rsp_pre _ rsp_post rsp post_effect (entails_refl Sig rsp_pre)
           step_IV_par final_entails).
Qed.

Lemma rsp_derivable_tot : Sig ⊢ Tot {{ rsp_pre }} rsp {{ rsp_post }}.
Proof.
  exact (Conseq_prog Sig Tot rsp_pre rsp_pre _ rsp_post rsp post_effect (entails_refl Sig rsp_pre)
           step_IV_tot final_entails).
Qed.

(** ****************************************************************** **)
(** * Part 6 — Theorem C.3, by soundness                               **)
(** ****************************************************************** **)

Theorem rsp_par : Sig ⊨ₚ {{ rsp_pre }} rsp {{ rsp_post }}.
Proof.
  exact (soundness_par 2 Sig rsp_wf_interp rsp_standard_rels rsp_pre rsp_post rsp
           rsp_well_formed rsp_separated rsp_derivable_par).
Qed.

(** Theorem C.3 (correctness of RSP), by Theorem 5.1 (2): from |Φ⁺⟩_{AB}
    with 0 ≤ α < 2π, every computation terminates with probability one and
    leaves |ψ_α⟩ in B, for every α in the range. **)
Theorem remote_state_preparation : Sig ⊨ₜ {{ rsp_pre }} rsp {{ rsp_post }}.
Proof.
  exact (soundness_tot 2 Sig rsp_wf_interp rsp_standard_rels rsp_pre rsp_post rsp
           rsp_well_formed rsp_separated rsp_derivable_tot).
Qed.
