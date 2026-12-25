(** * Completeness of the two measurements of the non-local CNOT — the
      matrix facts behind the case study (Appendix C.1, Lemma C.2).

    Like BellComplete.v and SwapComplete.v this file depends on QuantumLib
    alone: no notion of the logic appears, and the case study closes its
    obligations against it by conversion.

    Qubit order A(0), B(1), C(2), T(3): (A, B) is the shared Bell pair,
    C Alice's control and T Bob's target, so the input |Φ⁺⟩_{AB} |ψ⟩_{CT}
    is a tensor product and the postcondition I ⊗ I ⊗ |χ₀⟩⟨χ₀| is one too.

    Statement.  For |ψ⟩ = α|00⟩ + β|01⟩ + γ|10⟩ + δ|11⟩ normalized, with
    U = H_B CNOT[B,T] CNOT[C,A] and
        A_{uv} := U† (|u⟩⟨u| ⊗ |v⟩⟨v| ⊗ Corr u v) U,
        Corr u v := (Z_C^v X_T^u) |χ₀⟩⟨χ₀| (Z_C^v X_T^u)†,
    the four branch pre-effects, we prove
        |Φ⁺⟩⟨Φ⁺| ⊗ |ψ⟩⟨ψ|  ⊑  ∑_{u,v} A_{uv}.

    Proof shape, the same four steps as BellComplete.v:
      1.  S := ∑ |u⟩⟨u| ⊗ |v⟩⟨v| ⊗ Corr u v is an orthogonal projector;
      2.  U is unitary, so U† S U is an orthogonal projector;
      3.  Lemma C.2: U (|Φ⁺⟩ ⊗ |ψ⟩) = ½ ∑ (−1)^{uv} |uv⟩ ⊗ Z^v X^u |χ₀⟩,
          hence S fixes U (|Φ⁺⟩ ⊗ |ψ⟩);
      4.  a unit vector in the range of a projector satisfies q q† ⊑ P.
    Step 3 is computed in three stages, one gate at a time, since a direct
    evaluation of the three-gate product is out of reach of the matrix
    tactics. **)

From Stdlib Require Import Arith.PeanoNat.
From QuantumLib Require Import Matrix Quantum Pad VecSet CauchySchwarz.
From Locqhl.CaseStudies Require BellComplete.

Local Open Scope matrix_scope.

(* The Löwner order, written exactly as in Locqhl.Core.Assertions. *)
Definition lowner {n} (M N : Square n) : Prop :=
  positive_semidefinite (N .+ (- C1) .* M)%M.

Notation "M ⊑ N" := (lowner M N) (at level 70).

(* ---- The gates ------------------------------------------------------- *)

Definition CA : Square (2 ^ 4) := pad_ctrl 4 2 0 σx.     (* CNOT[C, A] *)
Definition BT : Square (2 ^ 4) := pad_ctrl 4 1 3 σx.     (* CNOT[B, T] *)
Definition HB : Square (2 ^ 4) := pad_u 4 1 hadamard.    (* H[B] *)
Definition U  : Square (2 ^ 4) := HB × BT × CA.

Lemma U_unitary : WF_Unitary U.
Proof.
  apply Mmult_unitary; [apply Mmult_unitary |].
  - apply pad_u_unitary; [lia | apply H_unitary].
  - apply pad_ctrl_unitary; [lia | lia | lia | apply σx_unitary].
  - apply pad_ctrl_unitary; [lia | lia | lia | apply σx_unitary].
Qed.

Lemma WF_U : WF_Matrix U.
Proof. destruct U_unitary; assumption. Qed.
#[export] Hint Resolve WF_U : wf_db.

Lemma U_flip : U × U † = I (2 ^ 4).
Proof. destruct U_unitary as [WFU HU]. apply Minv_flip; auto with wf_db. Qed.

Section Input.

  Variable α β γ δ : C.

  (** The input on (C, T), and its image under CNOT[C, T]. **)
  Definition psi  : Vector 4 := α .* ∣0,0⟩ .+ β .* ∣0,1⟩ .+ γ .* ∣1,0⟩ .+ δ .* ∣1,1⟩.
  Definition chi0 : Vector 4 := α .* ∣0,0⟩ .+ β .* ∣0,1⟩ .+ γ .* ∣1,1⟩ .+ δ .* ∣1,0⟩.

  Hypothesis norm_psi : psi † × psi = I 1.

  Lemma WF_psi : WF_Matrix psi.
  Proof. unfold psi; restore_dims; auto 10 with wf_db. Qed.
  #[local] Hint Resolve WF_psi : wf_db.

  Lemma WF_chi0 : WF_Matrix chi0.
  Proof. unfold chi0; restore_dims; auto 10 with wf_db. Qed.
  #[local] Hint Resolve WF_chi0 : wf_db.

  Lemma chi0_cnot : chi0 = cnot × psi.
  Proof. unfold chi0, psi. lma'. Qed.

  Lemma norm_chi0 : chi0 † × chi0 = I 1.
  Proof.
    rewrite chi0_cnot, Mmult_adjoint, Mmult_assoc, <- (Mmult_assoc (cnot †)).
    destruct cnot_unitary as [_ Hc]. rewrite Hc, Mmult_1_l by auto with wf_db. exact norm_psi.
  Qed.

  (** Z_C^v X_T^u, and the frame "χ₀ with the corrections still pending". **)
  Definition XZ (u v : nat) : Square 4 :=
    (if Nat.eqb v 1%nat then σz else I 2) ⊗ (if Nat.eqb u 1%nat then σx else I 2).
  Definition rho_chi : Square 4 := chi0 × chi0 †.
  Definition Corr (u v : nat) : Square 4 := XZ u v × rho_chi × (XZ u v) †.

  Lemma WF_XZ : forall u v, WF_Matrix (XZ u v).
  Proof. intros u v; unfold XZ; destruct (Nat.eqb v 1%nat), (Nat.eqb u 1%nat); auto with wf_db. Qed.
  #[local] Hint Resolve WF_XZ : wf_db.

  Lemma WF_rho : WF_Matrix rho_chi.
  Proof. unfold rho_chi; auto with wf_db. Qed.
  #[local] Hint Resolve WF_rho : wf_db.

  Lemma WF_Corr : forall u v, WF_Matrix (Corr u v).
  Proof. intros u v; unfold Corr; auto with wf_db. Qed.
  #[local] Hint Resolve WF_Corr : wf_db.

  Lemma XZ_herm : forall u v, (XZ u v) † = XZ u v.
  Proof. intros u v; unfold XZ; destruct (Nat.eqb v 1%nat), (Nat.eqb u 1%nat); lma'. Qed.

  Lemma XZ_sq : forall u v, XZ u v × XZ u v = I 4.
  Proof. intros u v; unfold XZ; destruct (Nat.eqb v 1%nat), (Nat.eqb u 1%nat); lma'. Qed.

  Lemma rho_herm : rho_chi † = rho_chi.
  Proof. unfold rho_chi. rewrite Mmult_adjoint, adjoint_involutive. reflexivity. Qed.

  Lemma rho_idem : rho_chi × rho_chi = rho_chi.
  Proof.
    unfold rho_chi. rewrite Mmult_assoc, <- (Mmult_assoc (chi0 †)), norm_chi0.
    rewrite Mmult_1_l; auto with wf_db.
  Qed.

  Lemma Corr_herm : forall u v, (Corr u v) † = Corr u v.
  Proof.
    intros u v; unfold Corr.
    rewrite !Mmult_adjoint, adjoint_involutive, rho_herm, !Mmult_assoc. reflexivity.
  Qed.

  Lemma Corr_idem : forall u v, Corr u v × Corr u v = Corr u v.
  Proof.
    intros u v; unfold Corr. rewrite XZ_herm.
    rewrite !Mmult_assoc, <- (Mmult_assoc (XZ u v) (XZ u v)), XZ_sq, Mmult_1_l by auto with wf_db.
    rewrite <- (Mmult_assoc rho_chi), rho_idem. reflexivity.
  Qed.

  (** The frame fixes its own vector Z^v X^u |χ₀⟩. **)
  Lemma corr_fix : forall u v, Corr u v × (XZ u v × chi0) = XZ u v × chi0.
  Proof.
    intros u v. unfold Corr, rho_chi. rewrite XZ_herm.
    rewrite !Mmult_assoc, <- (Mmult_assoc (XZ u v) (XZ u v)), XZ_sq, Mmult_1_l by auto with wf_db.
    rewrite norm_chi0, Mmult_1_r by auto with wf_db. reflexivity.
  Qed.

  (* ---- The block projector S ---------------------------------------- *)

  Definition Sblk : Square (2 ^ 4) :=
    ∣0⟩⟨0∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 0 0
    .+ ∣0⟩⟨0∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 0 1
    .+ ∣1⟩⟨1∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 1 0
    .+ ∣1⟩⟨1∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 1 1.

  Lemma WF_Sblk : WF_Matrix Sblk.
  Proof. unfold Sblk; restore_dims; auto 10 with wf_db. Qed.
  #[local] Hint Resolve WF_Sblk : wf_db.

  Lemma blk_mult : forall (P Q P' Q' : Square 2) (C C' : Square 4),
      (P ⊗ Q ⊗ C) × (P' ⊗ Q' ⊗ C') = (P × P') ⊗ (Q × Q') ⊗ (C × C').
  Proof. intros. restore_dims. rewrite !kron_mixed_product. reflexivity. Qed.

  Lemma Sblk_herm : Sblk † = Sblk.
  Proof.
    unfold Sblk.
    rewrite !Mplus_adjoint, !kron_adjoint, !BellComplete.braket0_herm, !BellComplete.braket1_herm,
            !Corr_herm.
    reflexivity.
  Qed.

  Lemma Sblk_idem : Sblk × Sblk = Sblk.
  Proof.
    unfold Sblk.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !blk_mult.
    rewrite !BellComplete.braket00, !BellComplete.braket11, !BellComplete.braket01,
            !BellComplete.braket10, !Corr_idem.
    restore_dims. rewrite ?kron_0_l, ?kron_0_r.
    restore_dims. rewrite ?kron_0_l, ?kron_0_r.
    rewrite ?Mplus_0_l, ?Mplus_0_r.
    reflexivity.
  Qed.

  (* ---- Lemma C.2: the state after the three gates ------------------- *)

  Definition Psi0 : Vector (2 ^ 4) := ∣Φ+⟩ ⊗ psi.

  (** After CNOT[C, A]: A is flipped on the components with C = 1. **)
  Definition Psi1 : Vector (2 ^ 4) :=
    / (√ 2) .* (α .* ∣0,0,0,0⟩ .+ β .* ∣0,0,0,1⟩ .+ γ .* ∣1,0,1,0⟩ .+ δ .* ∣1,0,1,1⟩
                .+ α .* ∣1,1,0,0⟩ .+ β .* ∣1,1,0,1⟩ .+ γ .* ∣0,1,1,0⟩ .+ δ .* ∣0,1,1,1⟩).

  (** After CNOT[B, T]: T is flipped on the components with B = 1. **)
  Definition Psi2 : Vector (2 ^ 4) :=
    / (√ 2) .* (α .* ∣0,0,0,0⟩ .+ β .* ∣0,0,0,1⟩ .+ γ .* ∣1,0,1,0⟩ .+ δ .* ∣1,0,1,1⟩
                .+ α .* ∣1,1,0,1⟩ .+ β .* ∣1,1,0,0⟩ .+ γ .* ∣0,1,1,1⟩ .+ δ .* ∣0,1,1,0⟩).

  (** After H[B]: the decomposition over the four outcome branches, the
      (C, T) register holding Z^v X^u |χ₀⟩ in branch (u, v) with the
      relative phase (−1)^{uv}. **)
  Definition W : Vector (2 ^ 4) :=
    / (√ 2) .* (/ (√ 2) .*
      (ket 0 ⊗ ket 0 ⊗ (XZ 0 0 × chi0)
       .+ ket 0 ⊗ ket 1 ⊗ (XZ 0 1 × chi0)
       .+ ket 1 ⊗ ket 0 ⊗ (XZ 1 0 × chi0)
       .+ (- C1) .* (ket 1 ⊗ ket 1 ⊗ (XZ 1 1 × chi0)))).

  Lemma WF_Psi0 : WF_Matrix Psi0.
  Proof. unfold Psi0; auto with wf_db. Qed.
  #[local] Hint Resolve WF_Psi0 : wf_db.

  Lemma WF_Psi1 : WF_Matrix Psi1.
  Proof. unfold Psi1; restore_dims; auto 20 with wf_db. Qed.
  #[local] Hint Resolve WF_Psi1 : wf_db.

  Lemma WF_Psi2 : WF_Matrix Psi2.
  Proof. unfold Psi2; restore_dims; auto 20 with wf_db. Qed.
  #[local] Hint Resolve WF_Psi2 : wf_db.

  Lemma WF_W : WF_Matrix W.
  Proof. unfold W; restore_dims; auto 20 with wf_db. Qed.
  #[local] Hint Resolve WF_W : wf_db.

  Lemma CA_Psi0 : CA × Psi0 = Psi1.
  Proof.
    unfold CA, Psi0, Psi1, psi, EPRpair. unfold pad_ctrl, pad; cbn.
    apply mat_equiv_eq; [restore_dims; auto 20 with wf_db .. |].
    by_cell;
      unfold Mmult, kron, adjoint, scale, Mplus, big_sum, ket, qubit0, qubit1, σx, I; cbn; lca.
  Qed.

  Lemma BT_Psi1 : BT × Psi1 = Psi2.
  Proof.
    unfold BT, Psi1, Psi2. unfold pad_ctrl, pad; cbn.
    apply mat_equiv_eq; [restore_dims; auto 20 with wf_db .. |].
    by_cell;
      unfold Mmult, kron, adjoint, scale, Mplus, big_sum, ket, qubit0, qubit1, σx, I; cbn; lca.
  Qed.

  Lemma HB_Psi2 : HB × Psi2 = W.
  Proof.
    unfold HB, Psi2, W, XZ, chi0. unfold pad_u, pad; cbn.
    apply mat_equiv_eq; [restore_dims; auto 20 with wf_db .. |].
    by_cell;
      unfold Mmult, kron, adjoint, scale, Mplus, big_sum, ket, qubit0, qubit1, hadamard, σx, σz, I;
      cbn; C_field_simplify; try nonzero; try lca.
  Qed.

  (** Lemma C.2. **)
  Lemma U_Psi0 : U × Psi0 = W.
  Proof. unfold U. rewrite !Mmult_assoc, CA_Psi0, BT_Psi1, HB_Psi2. reflexivity. Qed.

  (* ---- S fixes W ----------------------------------------------------- *)

  Lemma blk_apply : forall (P Q : Square 2) (C : Square 4) (x y : Vector 2) (v : Vector 4),
      (P ⊗ Q ⊗ C) × (x ⊗ y ⊗ v) = (P × x) ⊗ (Q × y) ⊗ (C × v).
  Proof. intros. restore_dims. rewrite !kron_mixed_product. reflexivity. Qed.

  Lemma Sblk_W : Sblk × W = W.
  Proof.
    unfold Sblk, W.
    rewrite !Mscale_mult_dist_r. f_equal. f_equal.
    rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mscale_mult_dist_r, !blk_apply.
    rewrite !BellComplete.ketbra00, !BellComplete.ketbra01, !BellComplete.ketbra10,
            !BellComplete.ketbra11, !corr_fix.
    restore_dims. rewrite ?kron_0_l, ?kron_0_r.
    restore_dims. rewrite ?kron_0_l, ?kron_0_r.
    rewrite ?Mscale_0_r, ?Mplus_0_l, ?Mplus_0_r.
    reflexivity.
  Qed.

  (* ---- Assembly ------------------------------------------------------ *)

  Lemma Psi0_norm : ⟨ Psi0 , Psi0 ⟩ = C1.
  Proof.
    unfold inner_product, Psi0.
    restore_dims. rewrite kron_adjoint. restore_dims.
    rewrite kron_mixed_product, norm_psi, BellComplete.EPR_inner, id_kron. reflexivity.
  Qed.

  Theorem rcnot_completeness :
    (∣Φ+⟩ × ∣Φ+⟩ †) ⊗ (psi × psi †)
    ⊑ U † × (∣0⟩⟨0∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 0 0) × U
      .+ (U † × (∣0⟩⟨0∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 0 1) × U
      .+ (U † × (∣1⟩⟨1∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 1 0) × U
      .+ U † × (∣1⟩⟨1∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 1 1) × U)).
  Proof.
    destruct U_unitary as [WFU HU].
    assert (Hq : Psi0 × Psi0 † = (∣Φ+⟩ × ∣Φ+⟩ †) ⊗ (psi × psi †)).
    { unfold Psi0. restore_dims. rewrite kron_adjoint. restore_dims.
      rewrite kron_mixed_product. reflexivity. }
    rewrite <- Hq.
    replace (U † × (∣0⟩⟨0∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 0 0) × U
             .+ (U † × (∣0⟩⟨0∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 0 1) × U
             .+ (U † × (∣1⟩⟨1∣ ⊗ ∣0⟩⟨0∣ ⊗ Corr 1 0) × U
             .+ U † × (∣1⟩⟨1∣ ⊗ ∣1⟩⟨1∣ ⊗ Corr 1 1) × U)))
      with (U † × Sblk × U).
    2:{ unfold Sblk. rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r, !Mplus_assoc. reflexivity. }
    apply BellComplete.outer_le_proj; auto with wf_db.
    - rewrite !Mmult_adjoint, adjoint_involutive, Sblk_herm, !Mmult_assoc. reflexivity.
    - rewrite !Mmult_assoc, <- (Mmult_assoc U), U_flip, Mmult_1_l by auto with wf_db.
      rewrite <- (Mmult_assoc Sblk), Sblk_idem. reflexivity.
    - rewrite !Mmult_assoc, U_Psi0, Sblk_W, <- U_Psi0, <- Mmult_assoc, HU.
      apply Mmult_1_l; auto with wf_db.
    - exact Psi0_norm.
  Qed.

  (** ** The matrix side of the case study's Conseq steps **)

  (** Conjugation by a gate on T, resp. on C, in the raw shape [cbn]
      produces for [pad_u 4 3 _] and [pad_u 4 2 _]: both act inside the
      (C, T) factor. **)
  Lemma conj_ct : forall (K C : Square 4),
      WF_Matrix K -> WF_Matrix C ->
      (I 2 ⊗ I 2 ⊗ K) † × (I 2 ⊗ I 2 ⊗ C) × (I 2 ⊗ I 2 ⊗ K) = I 2 ⊗ I 2 ⊗ (K † × C × K).
  Proof.
    intros K C WK WC. restore_dims.
    rewrite !kron_adjoint, !id_adjoint_eq. restore_dims.
    rewrite !kron_mixed_product. Msimpl. reflexivity.
  Qed.

  Lemma padT_conj : forall (M : Square 2) (C : Square 4),
      WF_Matrix M -> WF_Matrix C ->
      adjoint (I 8 ⊗ M ⊗ I 1) × (I 2 ⊗ I 2 ⊗ C) × (I 8 ⊗ M ⊗ I 1)
      = I 2 ⊗ I 2 ⊗ ((I 2 ⊗ M) † × C × (I 2 ⊗ M)).
  Proof.
    intros M C WM WC.
    assert (E : I 8 ⊗ M ⊗ I 1 = I 2 ⊗ I 2 ⊗ (I 2 ⊗ M)).
    { rewrite kron_1_r.
      replace (I 8) with (I 2 ⊗ I 2 ⊗ I 2) by (rewrite !id_kron; reflexivity).
      restore_dims. rewrite (kron_assoc (I 2 ⊗ I 2) (I 2) M) by auto with wf_db. reflexivity. }
    rewrite E. apply conj_ct; auto with wf_db.
  Qed.

  Lemma padC_conj : forall (M : Square 2) (C : Square 4),
      WF_Matrix M -> WF_Matrix C ->
      adjoint (I 4 ⊗ M ⊗ I 2) × (I 2 ⊗ I 2 ⊗ C) × (I 4 ⊗ M ⊗ I 2)
      = I 2 ⊗ I 2 ⊗ ((M ⊗ I 2) † × C × (M ⊗ I 2)).
  Proof.
    intros M C WM WC.
    assert (E : I 4 ⊗ M ⊗ I 2 = I 2 ⊗ I 2 ⊗ (M ⊗ I 2)).
    { replace (I 4) with (I 2 ⊗ I 2) by (rewrite id_kron; reflexivity).
      restore_dims. rewrite (kron_assoc (I 2 ⊗ I 2) M (I 2)) by auto with wf_db. reflexivity. }
    rewrite E. apply conj_ct; auto with wf_db.
  Qed.

  (** How the corrections move the frame: X on T undoes a pending X, Z on
      C undoes a pending Z; the two act on different qubits and commute. **)
  Lemma xz_X : forall v, XZ 1 v = (I 2 ⊗ σx) × XZ 0 v.
  Proof.
    intro v. unfold XZ. cbn [Nat.eqb]. restore_dims. rewrite kron_mixed_product.
    rewrite Mmult_1_l, Mmult_1_r by (destruct (Nat.eqb v 1%nat); auto with wf_db). reflexivity.
  Qed.

  Lemma xz_Z : forall u, XZ u 1 = (σz ⊗ I 2) × XZ u 0.
  Proof.
    intro u. unfold XZ. cbn [Nat.eqb]. restore_dims. rewrite kron_mixed_product.
    rewrite Mmult_1_l, Mmult_1_r by (destruct (Nat.eqb u 1%nat); auto with wf_db). reflexivity.
  Qed.

  Lemma IX_herm : (I 2 ⊗ σx) † = I 2 ⊗ σx.
  Proof. lma'. Qed.

  Lemma ZI_herm : (σz ⊗ I 2) † = σz ⊗ I 2.
  Proof. lma'. Qed.

  Lemma corr_X : forall v, Corr 1 v = (I 2 ⊗ σx) † × Corr 0 v × (I 2 ⊗ σx).
  Proof.
    intro v. unfold Corr. rewrite xz_X, Mmult_adjoint. restore_dims.
    rewrite !IX_herm, !Mmult_assoc. reflexivity.
  Qed.

  Lemma corr_Z : forall u, Corr u 1 = (σz ⊗ I 2) † × Corr u 0 × (σz ⊗ I 2).
  Proof.
    intro u. unfold Corr. rewrite xz_Z, Mmult_adjoint. restore_dims.
    rewrite !ZI_herm, !Mmult_assoc. reflexivity.
  Qed.

  Lemma corr_00 : Corr 0 0 = rho_chi.
  Proof.
    unfold Corr, XZ. cbn [Nat.eqb]. rewrite id_kron. cbn.
    rewrite id_adjoint_eq, Mmult_1_l, Mmult_1_r by auto with wf_db. reflexivity.
  Qed.

End Input.
