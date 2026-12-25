(** * Operators on one attempt of a register of attempts

    A register of n + 1 attempts of four qubits each has 4(n + 1) qubits,
    with attempt k on positions 4k, …, 4k + 3.  The block of attempt k is
        blk k A = I(2^(4k)) ⊗ A ⊗ I(2^(4(n − k))),
    for a 16 × 16 operator A on the four qubits of the attempt, which is
    QuantumLib's [pad] at position 4k.  This file proves that the operators
    of the Core at positions 4k + c are blocks, that blocks of one attempt
    multiply and conjugate locally, and that blocks of different attempts
    commute. **)

From Stdlib Require Import Arith.PeanoNat Lia.
From QuantumLib Require Import Matrix Quantum Pad VectorStates.
From Locqhl.Core Require Import QuantumActions.
Local Open Scope nat_scope.

(** ** Dimension arithmetic, with abstract sizes **)

Lemma f_to_vec_split3 : forall a b c f,
    f_to_vec (a + b + c) f = (f_to_vec a f ⊗ f_to_vec b (shift f a) ⊗ f_to_vec c (shift f (a + b)))%M.
Proof.
  intros a b c f.
  rewrite f_to_vec_merge. restore_dims. rewrite f_to_vec_merge.
  apply f_to_vec_eq. intros i Hi. unfold shift.
  bdestruct (i <? a + b); bdestruct (i <? a); f_equal; lia.
Qed.

(** Two blocks of four qubits at disjoint positions a and a + 4 + g commute. **)
Lemma pad4_comm : forall a g e (A B : Square (2^4)), WF_Matrix A -> WF_Matrix B ->
    (@pad 4 a (a + 4 + g + 4 + e) A × @pad 4 (a + 4 + g) (a + 4 + g + 4 + e) B
     = @pad 4 (a + 4 + g) (a + 4 + g + 4 + e) B × @pad 4 a (a + 4 + g + 4 + e) A)%M.
Proof.
  intros a g e A B WA WB. unfold pad.
  bdestruct_all; try lia.
  replace (a + 4 + g + 4 + e - (a + 4)) with (g + 4 + e) by lia.
  replace (a + 4 + g + 4 + e - (a + 4 + g + 4)) with e by lia.
  rewrite !Nat.pow_add_r. rewrite <- !id_kron.
  restore_dims. rewrite <- !kron_assoc by auto with wf_db.
  restore_dims. rewrite !kron_mixed_product.
  Msimpl_light. reflexivity.
Qed.

(** A one-qubit operator at position a + c is the block at a of the local
    one-qubit operator at c. **)
Lemma pad1_in_block : forall a e c (P : Square 2), WF_Matrix P -> c < 4 ->
    @pad 1 (a + c) (a + 4 + e) P = @pad 4 a (a + 4 + e) (@pad 1 c 4 P).
Proof.
  intros a e c P WP Hc. unfold pad.
  bdestruct_all; try lia.
  replace (a + 4 + e - (a + 4)) with e by lia.
  replace (a + 4 + e - (a + c + 1)) with ((4 - (c + 1)) + e) by lia.
  assert (E : 2 ^ 4 = 2 ^ c * 2 ^ 1 * 2 ^ (4 - (c + 1))) by (rewrite <- !Nat.pow_add_r; f_equal; lia).
  rewrite E.
  rewrite !Nat.pow_add_r. rewrite <- !id_kron.
  rewrite <- !kron_assoc by auto with wf_db.
  reflexivity.
Qed.

Section Blocks.

  Variable n : nat.

  Local Open Scope matrix_scope.

  (** The block of attempt j in the register of 4(n + 1) qubits. **)
  Definition blk (j : nat) (A : Square (2 ^ 4)) : Square (2 ^ (4 * (n + 1))) :=
    @pad 4 (4 * j) (4 * (n + 1)) A.

  Lemma WF_blk : forall j A, WF_Matrix A -> WF_Matrix (blk j A).
  Proof. intros j A HA. apply WF_pad. exact HA. Qed.

  Lemma blk_mult : forall j A B, blk j A × blk j B = blk j (A × B).
  Proof. intros. apply pad_mult. Qed.

  Lemma blk_adjoint : forall j A, (blk j A) † = blk j (A †).
  Proof.
    intros j A. unfold blk, pad. bdestruct_all.
    - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq. reflexivity.
    - apply zero_adjoint_eq.
  Qed.

  Lemma blk_plus : forall j A B, blk j (A .+ B) = blk j A .+ blk j B.
  Proof.
    intros j A B. unfold blk, pad. bdestruct_all.
    - rewrite kron_plus_distr_l, kron_plus_distr_r. reflexivity.
    - rewrite Mplus_0_l. reflexivity.
  Qed.

  Lemma blk_scale : forall j c A, blk j (c .* A) = c .* blk j A.
  Proof.
    intros j c A. unfold blk, pad. bdestruct_all.
    - rewrite Mscale_kron_dist_r, Mscale_kron_dist_l. reflexivity.
    - rewrite Mscale_0_r. reflexivity.
  Qed.

  Lemma blk_zero : forall j, blk j Zero = Zero.
  Proof.
    intro j. unfold blk, pad. bdestruct_all; [| reflexivity].
    rewrite kron_0_r, kron_0_l. reflexivity.
  Qed.

  Lemma blk_id : forall j, j <= n -> blk j (I (2 ^ 4)) = I (2 ^ (4 * (n + 1))).
  Proof.
    intros j Hj. unfold blk, pad. bdestruct_all; try lia.
    rewrite !id_kron. f_equal. rewrite <- !Nat.pow_add_r. f_equal. lia.
  Qed.

  (** Blocks of different attempts commute. **)
  Lemma blk_comm : forall j j' A B, j < j' -> WF_Matrix A -> WF_Matrix B ->
      blk j A × blk j' B = blk j' B × blk j A.
  Proof.
    intros j j' A B Hj WA WB. destruct (Nat.le_gt_cases j' n) as [Hj' | Hj'].
    - unfold blk.
      replace (4 * j') with (4 * j + 4 + 4 * (j' - j - 1)) by lia.
      replace (4 * (n + 1)) with (4 * j + 4 + 4 * (j' - j - 1) + 4 + 4 * (n - j')) by lia.
      apply pad4_comm; assumption.
    - assert (Hz : blk j' B = Zero). { unfold blk, pad. bdestruct_all; try lia; reflexivity. }
      rewrite Hz, Mmult_0_l, Mmult_0_r. reflexivity.
  Qed.

  (** CNOT between two qubits of attempt k. **)
  Lemma cnot_blk : forall k c1 c2, k <= n -> c1 < 4 -> c2 < 4 -> c1 <> c2 ->
      pad_ctrl (4 * (n + 1)) (4 * k + c1) (4 * k + c2) σx = blk k (pad_ctrl 4 c1 c2 σx).
  Proof.
    intros k c1 c2 Hk H1 H2 H12.
    assert (Hd : 4 * (n + 1) = 4 * k + 4 + 4 * (n - k)) by lia.
    unfold blk, pad at 1. bdestruct_all; try lia.
    replace (4 * (n + 1) - (4 * k + 4)) with (4 * (n - k)) by lia.
    apply (@equal_on_basis_states_implies_equal (2 ^ (4 * (n + 1))) (4 * (n + 1))).
    - apply WF_pad_ctrl. auto with wf_db.
    - rewrite Hd, !Nat.pow_add_r. auto with wf_db.
    - intro f. rewrite f_to_vec_cnot by lia.
      rewrite Hd. rewrite !f_to_vec_split3.
      restore_dims. rewrite !kron_mixed_product. rewrite !Mmult_1_l by auto with wf_db.
      rewrite f_to_vec_cnot by lia.
      f_equal; [f_equal |]; apply f_to_vec_eq; intros i Hi; unfold shift, update.
      + bdestruct (i =? 4 * k + c2); [lia | reflexivity].
      + bdestruct (i =? c2); bdestruct (i + 4 * k =? 4 * k + c2); try lia; [| reflexivity].
        subst. replace (c2 + 4 * k) with (4 * k + c2) by lia. replace (c1 + 4 * k) with (4 * k + c1) by lia.
        reflexivity.
      + bdestruct (i + (4 * k + 4) =? 4 * k + c2); [lia | reflexivity].
  Qed.

  (** A one-qubit operator on a qubit of attempt k. **)
  Lemma padu_blk : forall k c P, k <= n -> c < 4 -> WF_Matrix P ->
      pad_u (4 * (n + 1)) (4 * k + c) P = blk k (pad_u 4 c P).
  Proof.
    intros k c P Hk Hc WP. unfold blk, pad_u.
    replace (4 * (n + 1)) with (4 * k + 4 + 4 * (n - k)) by lia.
    apply pad1_in_block; assumption.
  Qed.

  (** Conjugation of a block by a block of the same attempt is local. **)
  Lemma dual_blk : forall j K L, dual (blk j K) (blk j L) = blk j (dual (dim := 4) K L).
  Proof. intros j K L. unfold dual. rewrite blk_adjoint, !blk_mult. reflexivity. Qed.

  (** An operator R commutes with the blocks of attempt j when it acts on
      other attempts. **)
  Definition commutes_at (j : nat) (R : Square (2 ^ (4 * (n + 1)))) : Prop :=
    forall K, WF_Matrix K -> blk j K × R = R × blk j K.

  Lemma dual_blk_R : forall j K L R, commutes_at j R -> WF_Matrix K ->
      dual (blk j K) (blk j L × R) = blk j (dual (dim := 4) K L) × R.
  Proof.
    intros j K L R HR WK. unfold dual. rewrite blk_adjoint.
    rewrite !Mmult_assoc. rewrite <- (HR K WK). rewrite <- !Mmult_assoc.
    rewrite !blk_mult. reflexivity.
  Qed.

  Lemma commutes_at_id : forall j, commutes_at j (I (2 ^ (4 * (n + 1)))).
  Proof.
    intros j K WK. rewrite Mmult_1_l, Mmult_1_r by (apply WF_blk; exact WK). reflexivity.
  Qed.

  Lemma commutes_at_zero : forall j, commutes_at j Zero.
  Proof. intros j K WK. rewrite Mmult_0_l, Mmult_0_r. reflexivity. Qed.

  Lemma commutes_at_plus : forall j R1 R2, commutes_at j R1 -> commutes_at j R2 -> commutes_at j (R1 .+ R2).
  Proof.
    intros j R1 R2 H1 H2 K WK. rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, (H1 K WK), (H2 K WK).
    reflexivity.
  Qed.

  Lemma commutes_at_mult : forall j R1 R2, commutes_at j R1 -> commutes_at j R2 -> commutes_at j (R1 × R2).
  Proof.
    intros j R1 R2 H1 H2 K WK. rewrite <- Mmult_assoc, (H1 K WK), Mmult_assoc, (H2 K WK), Mmult_assoc.
    reflexivity.
  Qed.

  Lemma commutes_at_blk : forall j j' B, j <> j' -> WF_Matrix B -> commutes_at j (blk j' B).
  Proof.
    intros j j' B Hj WB K WK. destruct (proj1 (Nat.lt_gt_cases j j') Hj) as [H | H].
    - apply blk_comm; assumption.
    - symmetry. apply blk_comm; [lia | assumption | assumption].
  Qed.

End Blocks.
