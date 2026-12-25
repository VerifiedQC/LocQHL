(* ---- Normal form of the operators of one attempt j ----
   vb_nf j A B T = A_j + B_j ⊗ T, where T acts on later attempts. *)
Local Open Scope nat_scope.

Definition vb_at (k c : nat) : nat := (@B@ * k + c)%nat.
Arguments vb_at : simpl never.

Lemma vb_position_cell : forall a i, (i <= N)%nat -> position (qv_cell a i) = vb_at i (a mod @B@).
Proof. intros a i Hi. unfold position, vb_at. rewrite Nat.min_l by exact Hi. reflexivity. Qed.

Lemma vb_at_eqb : forall k c c', Nat.eqb (vb_at k c) (vb_at k c') = Nat.eqb c c'.
Proof.
  intros k c c'. unfold vb_at. destruct (Nat.eqb_spec c c') as [-> | Hc].
  - rewrite !Nat.eqb_refl. reflexivity.
  - rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity.
Qed.

Local Open Scope matrix_scope.

Definition vb_nf (j : nat) (A B : Square (2 ^ @B@)) (T : Square (2 ^ dim)) : Square (2 ^ dim) :=
  vb_blk N j A .+ vb_blk N j B × T.

Lemma vb_nf_leaf : forall j T L, vb_blk N j L = vb_nf j L Zero T.
Proof. intros j T L. unfold vb_nf. rewrite vb_blk_zero, Mmult_0_l, Mplus_0_r. reflexivity. Qed.

Lemma vb_nf_tail : forall j T, (j <= N)%nat -> WF_Matrix T -> T = vb_nf j Zero (I (2 ^ @B@)) T.
Proof.
  intros j T Hj WT. unfold vb_nf. rewrite vb_blk_zero, Mplus_0_l, vb_blk_id by exact Hj.
  rewrite Mmult_1_l by exact WT. reflexivity.
Qed.

Lemma vb_nf_id : forall j, (j <= N)%nat -> I (2 ^ dim) = vb_nf j (I (2 ^ @B@)) Zero Zero.
Proof.
  intros j Hj. unfold vb_nf. rewrite vb_blk_id by exact Hj. rewrite Mmult_0_r, Mplus_0_r. reflexivity.
Qed.

Lemma vb_nf_idT : forall j T, (j <= N)%nat -> I (2 ^ dim) = vb_nf j (I (2 ^ @B@)) Zero T.
Proof.
  intros j T Hj. unfold vb_nf. rewrite vb_blk_id by exact Hj. rewrite vb_blk_zero, Mmult_0_l, Mplus_0_r.
  reflexivity.
Qed.

Lemma vb_nf_plus : forall j A1 B1 A2 B2 T,
    vb_nf j A1 B1 T .+ vb_nf j A2 B2 T = vb_nf j (A1 .+ A2) (B1 .+ B2) T.
Proof.
  intros. unfold vb_nf. rewrite !vb_blk_plus, Mmult_plus_distr_r.
  prep_matrix_equality. unfold Mplus. lca.
Qed.

Lemma vb_dual_plus : forall (K A A' : Square (2 ^ dim)), dual K (A .+ A') = dual K A .+ dual K A'.
Proof. intros K A A'. unfold dual. rewrite Mmult_plus_distr_l, Mmult_plus_distr_r. reflexivity. Qed.

Lemma vb_dual_zero : forall (K : Square (2 ^ dim)), dual K Zero = Zero.
Proof. intro K. unfold dual. rewrite Mmult_0_r, Mmult_0_l. reflexivity. Qed.

Lemma vb_nf_dual_blk : forall j K A B T, vb_commutes N j T -> WF_Matrix K ->
    dual (vb_blk N j K) (vb_nf j A B T) = vb_nf j (@dual @B@ K A) (@dual @B@ K B) T.
Proof.
  intros j K A B T HT WK. unfold vb_nf. rewrite vb_dual_plus.
  rewrite vb_dual_blk, (vb_dual_blk_R N j K B T HT WK). reflexivity.
Qed.

Lemma vb_nf_dual_cnot : forall j c1 c2 A B T, (j <= N)%nat -> (c1 < @B@)%nat -> (c2 < @B@)%nat -> c1 <> c2 ->
    vb_commutes N j T ->
    dual (pad_ctrl dim (vb_at j c1) (vb_at j c2) σx) (vb_nf j A B T)
    = vb_nf j (@dual @B@ (pad_ctrl @B@ c1 c2 σx) A) (@dual @B@ (pad_ctrl @B@ c1 c2 σx) B) T.
Proof.
  intros j c1 c2 A B T Hj H1 H2 H12 HT. unfold vb_at.
  rewrite (vb_cnot_blk N j c1 c2 Hj H1 H2 H12). apply vb_nf_dual_blk; [exact HT | auto with wf_db].
Qed.

Lemma vb_nf_dual_u : forall j c P A B T, (j <= N)%nat -> (c < @B@)%nat -> WF_Matrix P -> vb_commutes N j T ->
    dual (pad_u dim (vb_at j c) P) (vb_nf j A B T)
    = vb_nf j (@dual @B@ (pad_u @B@ c P) A) (@dual @B@ (pad_u @B@ c P) B) T.
Proof.
  intros j c P A B T Hj Hc WP HT. unfold vb_at.
  rewrite (vb_padu_blk N j c P Hj Hc WP). apply vb_nf_dual_blk; [exact HT | auto with wf_db].
Qed.

Lemma vb_nf_le : forall j H R A B T, H = A -> R = B -> vb_nf j H R T ⊑ vb_nf j A B T.
Proof. intros j H R A B T -> ->. apply vl_lowner_refl. Qed.

Lemma vb_I_effect : is_effect (dim := dim) (I (2 ^ dim)).
Proof. apply vb_projector_effect; [auto with wf_db | apply id_adjoint_eq | apply Mmult_1_l; auto with wf_db]. Qed.

Local Open Scope R_scope.
