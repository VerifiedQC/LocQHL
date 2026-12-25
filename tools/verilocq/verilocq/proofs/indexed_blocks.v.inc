(* ---- Protocol-independent block library (complete indexed export) ----
   The register holds N + 1 attempts of @B@ qubits; attempt j occupies the
   positions @B@*j, ..., @B@*j + @B@ - 1, in the order of the declared
   arrays.  vb_blk j A = I(2^(@B@ j)) ⊗ A ⊗ I(2^(@B@ (N - j))).  Nothing
   here mentions a protocol: the block size is read from the program. *)

Local Open Scope nat_scope.

(* Well-formedness of a matrix given by a finite table of entries. *)
Ltac vb_wf_table :=
  let i := fresh "i" in let j := fresh "j" in let H := fresh "H" in
  intros i j H; unfold WF_Matrix in *; simpl in H; destruct H as [H | H];
  [ do @R@ (destruct i as [| i]; [lia |]); reflexivity
  | do @R@ (destruct i as [| i]; [do @R@ (destruct j as [| j]; [lia |]); reflexivity |]); reflexivity ].

(* Some a = Some b without normalizing the types of a and b. *)
Lemma vb_some : forall (A : Type) (a b : A), Some a = Some b -> a = b.
Proof. intros A a b H. injection H. auto. Qed.

Lemma vb_split3 : forall a b c f,
    f_to_vec (a + b + c) f = (f_to_vec a f ⊗ f_to_vec b (shift f a) ⊗ f_to_vec c (shift f (a + b)))%M.
Proof.
  intros a b c f.
  rewrite f_to_vec_merge. restore_dims. rewrite f_to_vec_merge.
  apply f_to_vec_eq. intros i Hi. unfold shift.
  bdestruct (i <? a + b); bdestruct (i <? a); f_equal; lia.
Qed.

Lemma vb_pad_comm : forall a g e (A B : Square (2^@B@)), WF_Matrix A -> WF_Matrix B ->
    (@pad @B@ a (a + @B@ + g + @B@ + e) A × @pad @B@ (a + @B@ + g) (a + @B@ + g + @B@ + e) B
     = @pad @B@ (a + @B@ + g) (a + @B@ + g + @B@ + e) B × @pad @B@ a (a + @B@ + g + @B@ + e) A)%M.
Proof.
  intros a g e A B WA WB. unfold pad.
  bdestruct_all; try lia.
  replace (a + @B@ + g + @B@ + e - (a + @B@)) with (g + @B@ + e) by lia.
  replace (a + @B@ + g + @B@ + e - (a + @B@ + g + @B@)) with e by lia.
  rewrite !Nat.pow_add_r. rewrite <- !id_kron.
  restore_dims. rewrite <- !kron_assoc by auto with wf_db.
  restore_dims. rewrite !kron_mixed_product.
  Msimpl_light. reflexivity.
Qed.

Lemma vb_pad1_in_block : forall a e c (P : Square 2), WF_Matrix P -> (c < @B@)%nat ->
    @pad 1 (a + c) (a + @B@ + e) P = @pad @B@ a (a + @B@ + e) (@pad 1 c @B@ P).
Proof.
  intros a e c P WP Hc. unfold pad.
  bdestruct_all; try lia.
  replace (a + @B@ + e - (a + @B@)) with e by lia.
  replace (a + @B@ + e - (a + c + 1)) with ((@B@ - (c + 1)) + e) by lia.
  assert (E : 2 ^ @B@ = 2 ^ c * 2 ^ 1 * 2 ^ (@B@ - (c + 1))) by (rewrite <- !Nat.pow_add_r; f_equal; lia).
  rewrite E.
  rewrite !Nat.pow_add_r. rewrite <- !id_kron.
  rewrite <- !kron_assoc by auto with wf_db.
  reflexivity.
Qed.

Lemma vb_projector_effect {m} (A : Square (2^m)) :
  WF_Matrix A -> A† = A -> (A × A = A)%M -> is_effect (dim:=m) A.
Proof.
  intros HW HH HI.
  assert (Hpsd : forall X : Square (2^m), X† = X -> (X × X = X)%M -> positive_semidefinite X).
  { intros X HX HXX. replace X with (X × X†)%M at 1 by now rewrite HX, HXX.
    apply positive_semidefinite_AAadjoint. }
  split; [apply Hpsd; assumption |].
  unfold lowner. apply Hpsd.
  - rewrite Mplus_adjoint, Mscale_adj, id_adjoint_eq, HH.
    replace (Cconj (- C1)) with (- C1)%C by lca. reflexivity.
  - rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r.
    Msimpl. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r, HI, Mscale_assoc. lma.
Qed.


(* ---- Entries of the operators of one attempt (2^@B@ × 2^@B@) ----
   CNOT, X and the measurement projectors map each basis vector to a
   multiple of a basis vector, so conjugating by them moves entries. *)

Lemma vb_sum_if_l : forall m c (a : C) (g : nat -> C), (c < m)%nat ->
    big_sum (fun k => (if k =? c then a else C0) * g k)%C m = (a * g c)%C.
Proof.
  induction m as [| m IH]; intros c a g Hc; [lia |].
  rewrite <- big_sum_extend_r. bdestruct (c =? m).
  - subst. rewrite Nat.eqb_refl. rewrite big_sum_0_bounded; [lca |].
    intros i Hi. bdestruct (i =? m); [lia | lca].
  - rewrite IH by lia. bdestruct (m =? c); [lia | lca].
Qed.

Lemma vb_sum_if_r : forall m c (a : C) (g : nat -> C), (c < m)%nat ->
    big_sum (fun k => g k * (if k =? c then a else C0))%C m = (g c * a)%C.
Proof.
  intros m c a g Hc. rewrite (big_sum_eq_bounded _ (fun k => (if k =? c then a else C0) * g k)%C).
  - rewrite (vb_sum_if_l _ _ _ g) by exact Hc. lca.
  - intros k Hk. lca.
Qed.

Definition vb_mono (p : nat -> nat) (w : nat -> C) (K : Square (2 ^ @B@)) : Prop :=
  forall i j, (i < 2 ^ @B@)%nat -> (j < 2 ^ @B@)%nat -> K i j = if i =? p j then w j else C0.

Definition vb_pbound (p : nat -> nat) : Prop := forall j, (j < 2 ^ @B@)%nat -> (p j < 2 ^ @B@)%nat.

Lemma vb_dual_mono : forall K X p w, vb_mono p w K -> vb_pbound p ->
    forall i j, (i < 2 ^ @B@)%nat -> (j < 2 ^ @B@)%nat ->
    @dual @B@ K X i j = (Cconj (w i) * X (p i) (p j) * w j)%C.
Proof.
  intros K X p w HK Hp i j Hi Hj. unfold dual, Mmult, adjoint. cbv beta.
  rewrite (big_sum_eq_bounded _ (fun y => (Cconj (w i) * X (p i) y) * (if y =? p j then w j else C0))%C).
  - apply (vb_sum_if_r _ _ _ (fun k => Cconj (w i) * X (p i) k)%C). apply Hp. exact Hj.
  - intros y Hy. rewrite (HK y j) by assumption. f_equal.
    rewrite (big_sum_eq_bounded _ (fun y0 => (if y0 =? p i then Cconj (w i) else C0) * X y0 y)%C).
    + apply (vb_sum_if_l _ _ _ (fun k => X k y)). apply Hp. exact Hi.
    + intros y0 Hy0. rewrite (HK y0 i) by assumption. destruct (y0 =? p i); [reflexivity | lca].
Qed.

Lemma vb_entry_basis : forall (K : Square (2 ^ @B@)) i j, (j < 2 ^ @B@)%nat ->
    K i j = (K × basis_vector (2 ^ @B@) j) i 0%nat.
Proof.
  intros K i j Hj. unfold Mmult, basis_vector.
  rewrite (big_sum_eq_bounded _ (fun y => K i y * (if y =? j then C1 else C0))%C).
  - rewrite (vb_sum_if_r _ _ _ (fun y => K i y)) by exact Hj. lca.
  - intros y Hy. destruct (y =? j); reflexivity.
Qed.

Definition vb_bit (j q : nat) : bool := nat_to_funbool @B@ j q.

Definition vb_cnot_map (c t j : nat) : nat :=
  funbool_to_nat @B@ (update (nat_to_funbool @B@ j) t (xorb (vb_bit j t) (vb_bit j c))).
Definition vb_flip_map (q j : nat) : nat :=
  funbool_to_nat @B@ (update (nat_to_funbool @B@ j) q (negb (vb_bit j q))).
Definition vb_proj_w (q : nat) (b : bool) (j : nat) : C := if Bool.eqb (vb_bit j q) b then C1 else C0.

Lemma vb_cnot_bound : forall c t, vb_pbound (vb_cnot_map c t).
Proof. intros c t j _. apply funbool_to_nat_bound. Qed.
Lemma vb_flip_bound : forall q, vb_pbound (vb_flip_map q).
Proof. intros q j _. apply funbool_to_nat_bound. Qed.
Lemma vb_id_bound : vb_pbound (fun j => j).
Proof. intros j Hj. exact Hj. Qed.

Lemma vb_cnot_mono : forall c t, (c < @B@)%nat -> (t < @B@)%nat -> c <> t ->
    vb_mono (vb_cnot_map c t) (fun _ => C1) (pad_ctrl @B@ c t σx).
Proof.
  intros c t Hc Ht Hct i j Hi Hj.
  rewrite vb_entry_basis by exact Hj. rewrite (basis_f_to_vec_alt @B@ j Hj).
  rewrite f_to_vec_cnot by lia. rewrite basis_f_to_vec.
  unfold basis_vector, vb_cnot_map, vb_bit. destruct (i =? _); reflexivity.
Qed.

Lemma vb_x_mono : forall q, (q < @B@)%nat -> vb_mono (vb_flip_map q) (fun _ => C1) (pad_u @B@ q σx).
Proof.
  intros q Hq i j Hi Hj.
  rewrite vb_entry_basis by exact Hj. rewrite (basis_f_to_vec_alt @B@ j Hj).
  rewrite f_to_vec_σx by exact Hq. rewrite basis_f_to_vec.
  unfold basis_vector, vb_flip_map, vb_bit. destruct (i =? _); reflexivity.
Qed.

Lemma vb_proj_mono : forall q b, (q < @B@)%nat ->
    vb_mono (fun j => j) (vb_proj_w q b) (pad_u @B@ q (bool_to_matrix b)).
Proof.
  intros q b Hq i j Hi Hj.
  rewrite vb_entry_basis by exact Hj. rewrite (basis_f_to_vec_alt @B@ j Hj).
  rewrite f_to_vec_proj by exact Hq.
  unfold vb_proj_w, vb_bit. destruct (Bool.eqb _ b).
  - rewrite basis_f_to_vec, nat_to_funbool_inverse by exact Hj. unfold basis_vector.
    destruct (i =? j); reflexivity.
  - destruct (i =? j); reflexivity.
Qed.

Lemma vb_proj0_mono : forall q, (q < @B@)%nat -> vb_mono (fun j => j) (vb_proj_w q false) (pad_u @B@ q ∣0⟩⟨0∣).
Proof. intros q Hq. exact (vb_proj_mono q false Hq). Qed.
Lemma vb_proj1_mono : forall q, (q < @B@)%nat -> vb_mono (fun j => j) (vb_proj_w q true) (pad_u @B@ q ∣1⟩⟨1∣).
Proof. intros q Hq. exact (vb_proj_mono q true Hq). Qed.

(* 0/1 weights: conjugation selects entries without multiplying. *)
Definition vb_mono01 (p : nat -> nat) (w : nat -> bool) (K : Square (2 ^ @B@)) : Prop :=
  forall i j, (i < 2 ^ @B@)%nat -> (j < 2 ^ @B@)%nat -> K i j = if (i =? p j) && w j then C1 else C0.

Lemma vb_mono01_mono : forall p w K, vb_mono01 p w K -> vb_mono p (fun j => if w j then C1 else C0) K.
Proof. intros p w K H i j Hi Hj. rewrite (H i j Hi Hj). destruct (i =? p j), (w j); reflexivity. Qed.

Lemma vb_dual_mono01 : forall K X p w, vb_mono01 p w K -> vb_pbound p ->
    forall i j, (i < 2 ^ @B@)%nat -> (j < 2 ^ @B@)%nat ->
    @dual @B@ K X i j = if w i && w j then X (p i) (p j) else C0.
Proof.
  intros K X p w HK Hp i j Hi Hj. rewrite (vb_dual_mono K X p _ (vb_mono01_mono p w K HK) Hp i j Hi Hj).
  destruct (w i), (w j); cbn [andb]; lca.
Qed.

Definition vb_proj_b (q : nat) (b : bool) (j : nat) : bool := Bool.eqb (vb_bit j q) b.

Lemma vb_cnot_mono01 : forall c t, (c < @B@)%nat -> (t < @B@)%nat -> c <> t ->
    vb_mono01 (vb_cnot_map c t) (fun _ => true) (pad_ctrl @B@ c t σx).
Proof. intros c t Hc Ht Hct i j Hi Hj. rewrite (vb_cnot_mono c t Hc Ht Hct i j Hi Hj). rewrite andb_true_r. reflexivity. Qed.

Lemma vb_x_mono01 : forall q, (q < @B@)%nat -> vb_mono01 (vb_flip_map q) (fun _ => true) (pad_u @B@ q σx).
Proof. intros q Hq i j Hi Hj. rewrite (vb_x_mono q Hq i j Hi Hj). rewrite andb_true_r. reflexivity. Qed.

Lemma vb_proj_mono01 : forall q b, (q < @B@)%nat -> vb_mono01 (fun j => j) (vb_proj_b q b) (pad_u @B@ q (bool_to_matrix b)).
Proof.
  intros q b Hq i j Hi Hj. rewrite (vb_proj_mono q b Hq i j Hi Hj). unfold vb_proj_w, vb_proj_b.
  destruct (i =? j), (Bool.eqb (vb_bit j q) b); reflexivity.
Qed.

Lemma vb_proj0_mono01 : forall q, (q < @B@)%nat -> vb_mono01 (fun j => j) (vb_proj_b q false) (pad_u @B@ q ∣0⟩⟨0∣).
Proof. intros q Hq. exact (vb_proj_mono01 q false Hq). Qed.
Lemma vb_proj1_mono01 : forall q, (q < @B@)%nat -> vb_mono01 (fun j => j) (vb_proj_b q true) (pad_u @B@ q ∣1⟩⟨1∣).
Proof. intros q Hq. exact (vb_proj_mono01 q true Hq). Qed.

Lemma vb_WF_dual : forall (K X : Square (2 ^ @B@)), WF_Matrix K -> WF_Matrix X -> WF_Matrix (@dual @B@ K X).
Proof. intros K X HK HX. unfold dual. auto with wf_db. Qed.
#[export] Hint Resolve vb_WF_dual : wf_db.

Ltac vb_bound := repeat first [ assumption | apply vb_cnot_bound | apply vb_flip_bound | apply vb_id_bound ].

Ltac vb_dual_step :=
  match goal with
  | |- context [@dual @B@ (pad_ctrl @B@ ?c ?t σx) ?X ?a ?b] =>
      rewrite (vb_dual_mono01 (pad_ctrl @B@ c t σx) X _ _ (vb_cnot_mono01 c t ltac:(lia) ltac:(lia) ltac:(lia)) (vb_cnot_bound c t) a b)
        by vb_bound
  | |- context [@dual @B@ (pad_u @B@ ?q σx) ?X ?a ?b] =>
      rewrite (vb_dual_mono01 (pad_u @B@ q σx) X _ _ (vb_x_mono01 q ltac:(lia)) (vb_flip_bound q) a b) by vb_bound
  | |- context [@dual @B@ (pad_u @B@ ?q ∣0⟩⟨0∣) ?X ?a ?b] =>
      rewrite (vb_dual_mono01 (pad_u @B@ q ∣0⟩⟨0∣) X _ _ (vb_proj0_mono01 q ltac:(lia)) vb_id_bound a b) by vb_bound
  | |- context [@dual @B@ (pad_u @B@ ?q ∣1⟩⟨1∣) ?X ?a ?b] =>
      rewrite (vb_dual_mono01 (pad_u @B@ q ∣1⟩⟨1∣) X _ _ (vb_proj1_mono01 q ltac:(lia)) vb_id_bound a b) by vb_bound
  end; cbv beta.

Ltac vb_entry_fin :=
  cbv -[IZR Rmult Rplus Ropp Rinv Rdiv Rminus Cmult Cplus Copp Cconj Cminus RtoC Cinv Cdiv];
  first [reflexivity | lca].

(* An identity of operators of one attempt, checked entry by entry. *)
Ltac vb_local_eq :=
  apply mat_equiv_eq; [auto 50 with wf_db | auto 50 with wf_db |];
  let i := fresh "i" in let j := fresh "j" in let Hi := fresh "Hi" in let Hj := fresh "Hj" in
  intros i j Hi Hj; repeat (unfold Mplus, scale); cbv beta; repeat vb_dual_step;
  revert i j Hi Hj;
  intros i j Hi Hj;
  do @R@ (destruct i as [| i]; [do @R@ (destruct j as [| j]; [vb_entry_fin |]); exfalso; cbn in Hj; lia |]);
  exfalso; cbn in Hi; lia.

Section VBBlocks.

  Variable N : nat.

  Local Open Scope matrix_scope.

  Definition vb_blk (j : nat) (A : Square (2 ^ @B@)) : Square (2 ^ (@B@ * (N + 1))) :=
    @pad @B@ (@B@ * j) (@B@ * (N + 1)) A.

  Lemma vb_WF_blk : forall j A, WF_Matrix A -> WF_Matrix (vb_blk j A).
  Proof. intros j A HA. apply WF_pad. exact HA. Qed.

  Lemma vb_blk_mult : forall j A B, vb_blk j A × vb_blk j B = vb_blk j (A × B).
  Proof. intros. apply pad_mult. Qed.

  Lemma vb_blk_adjoint : forall j A, (vb_blk j A) † = vb_blk j (A †).
  Proof.
    intros j A. unfold vb_blk, pad. bdestruct_all.
    - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq. reflexivity.
    - apply zero_adjoint_eq.
  Qed.

  Lemma vb_blk_plus : forall j A B, vb_blk j (A .+ B) = vb_blk j A .+ vb_blk j B.
  Proof.
    intros j A B. unfold vb_blk, pad. bdestruct_all.
    - rewrite kron_plus_distr_l, kron_plus_distr_r. reflexivity.
    - rewrite Mplus_0_l. reflexivity.
  Qed.

  Lemma vb_blk_scale : forall j c A, vb_blk j (c .* A) = c .* vb_blk j A.
  Proof.
    intros j c A. unfold vb_blk, pad. bdestruct_all.
    - rewrite Mscale_kron_dist_r, Mscale_kron_dist_l. reflexivity.
    - rewrite Mscale_0_r. reflexivity.
  Qed.

  Lemma vb_blk_zero : forall j, vb_blk j Zero = Zero.
  Proof.
    intro j. unfold vb_blk, pad. bdestruct_all; [| reflexivity].
    rewrite kron_0_r, kron_0_l. reflexivity.
  Qed.

  Lemma vb_blk_id : forall j, (j <= N)%nat -> vb_blk j (I (2 ^ @B@)) = I (2 ^ (@B@ * (N + 1))).
  Proof.
    intros j Hj. unfold vb_blk, pad. bdestruct_all; try lia.
    rewrite !id_kron. f_equal. rewrite <- !Nat.pow_add_r. f_equal. lia.
  Qed.

  Lemma vb_blk_comm : forall j j' A B, (j < j')%nat -> WF_Matrix A -> WF_Matrix B ->
      vb_blk j A × vb_blk j' B = vb_blk j' B × vb_blk j A.
  Proof.
    intros j j' A B Hj WA WB. destruct (Nat.le_gt_cases j' N) as [Hj' | Hj'].
    - unfold vb_blk.
      replace (@B@ * j') with (@B@ * j + @B@ + @B@ * (j' - j - 1)) by lia.
      replace (@B@ * (N + 1)) with (@B@ * j + @B@ + @B@ * (j' - j - 1) + @B@ + @B@ * (N - j')) by lia.
      apply vb_pad_comm; assumption.
    - assert (Hz : vb_blk j' B = Zero). { unfold vb_blk, pad. bdestruct_all; try lia; reflexivity. }
      rewrite Hz, Mmult_0_l, Mmult_0_r. reflexivity.
  Qed.

  (** A CNOT between two qubits of attempt k is a block of attempt k. **)
  Lemma vb_cnot_blk : forall k c1 c2, (k <= N)%nat -> (c1 < @B@)%nat -> (c2 < @B@)%nat -> c1 <> c2 ->
      pad_ctrl (@B@ * (N + 1)) (@B@ * k + c1) (@B@ * k + c2) σx = vb_blk k (pad_ctrl @B@ c1 c2 σx).
  Proof.
    intros k c1 c2 Hk H1 H2 H12.
    assert (Hd : @B@ * (N + 1) = @B@ * k + @B@ + @B@ * (N - k)) by lia.
    unfold vb_blk, pad at 1. bdestruct_all; try lia.
    replace (@B@ * (N + 1) - (@B@ * k + @B@)) with (@B@ * (N - k)) by lia.
    apply (@equal_on_basis_states_implies_equal (2 ^ (@B@ * (N + 1))) (@B@ * (N + 1))).
    - apply WF_pad_ctrl. auto with wf_db.
    - rewrite Hd, !Nat.pow_add_r. auto with wf_db.
    - intro f. rewrite f_to_vec_cnot by lia.
      rewrite Hd. rewrite !vb_split3.
      restore_dims. rewrite !kron_mixed_product. rewrite !Mmult_1_l by auto with wf_db.
      rewrite f_to_vec_cnot by lia.
      f_equal; [f_equal |]; apply f_to_vec_eq; intros i Hi; unfold shift, update.
      + bdestruct (i =? @B@ * k + c2); [lia | reflexivity].
      + bdestruct (i =? c2); bdestruct (i + @B@ * k =? @B@ * k + c2); try lia; [| reflexivity].
        subst. replace (c2 + @B@ * k) with (@B@ * k + c2) by lia.
        replace (c1 + @B@ * k) with (@B@ * k + c1) by lia. reflexivity.
      + bdestruct (i + (@B@ * k + @B@) =? @B@ * k + c2); [lia | reflexivity].
  Qed.

  (** A one-qubit operator on a qubit of attempt k is a block of attempt k. **)
  Lemma vb_padu_blk : forall k c P, (k <= N)%nat -> (c < @B@)%nat -> WF_Matrix P ->
      pad_u (@B@ * (N + 1)) (@B@ * k + c) P = vb_blk k (pad_u @B@ c P).
  Proof.
    intros k c P Hk Hc WP. unfold vb_blk, pad_u.
    replace (@B@ * (N + 1)) with (@B@ * k + @B@ + @B@ * (N - k)) by lia.
    apply vb_pad1_in_block; assumption.
  Qed.

  Lemma vb_dual_blk : forall j K L, dual (vb_blk j K) (vb_blk j L) = vb_blk j (dual (dim := @B@) K L).
  Proof. intros j K L. unfold dual. rewrite vb_blk_adjoint, !vb_blk_mult. reflexivity. Qed.

  (** R commutes with the blocks of attempt j. **)
  Definition vb_commutes (j : nat) (R : Square (2 ^ (@B@ * (N + 1)))) : Prop :=
    forall K, WF_Matrix K -> vb_blk j K × R = R × vb_blk j K.

  Lemma vb_dual_blk_R : forall j K L R, vb_commutes j R -> WF_Matrix K ->
      dual (vb_blk j K) (vb_blk j L × R) = vb_blk j (dual (dim := @B@) K L) × R.
  Proof.
    intros j K L R HR WK. unfold dual. rewrite vb_blk_adjoint.
    rewrite !Mmult_assoc. rewrite <- (HR K WK). rewrite <- !Mmult_assoc.
    rewrite !vb_blk_mult. reflexivity.
  Qed.

  Lemma vb_commutes_id : forall j, vb_commutes j (I (2 ^ (@B@ * (N + 1)))).
  Proof. intros j K WK. rewrite Mmult_1_l, Mmult_1_r by (apply vb_WF_blk; exact WK). reflexivity. Qed.

  Lemma vb_commutes_zero : forall j, vb_commutes j Zero.
  Proof. intros j K WK. rewrite Mmult_0_l, Mmult_0_r. reflexivity. Qed.

  Lemma vb_commutes_plus : forall j R1 R2, vb_commutes j R1 -> vb_commutes j R2 -> vb_commutes j (R1 .+ R2).
  Proof.
    intros j R1 R2 H1 H2 K WK. rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, (H1 K WK), (H2 K WK).
    reflexivity.
  Qed.

  Lemma vb_commutes_mult : forall j R1 R2, vb_commutes j R1 -> vb_commutes j R2 -> vb_commutes j (R1 × R2).
  Proof.
    intros j R1 R2 H1 H2 K WK. rewrite <- Mmult_assoc, (H1 K WK), Mmult_assoc, (H2 K WK), Mmult_assoc.
    reflexivity.
  Qed.

  Lemma vb_commutes_blk : forall j j' B, j <> j' -> WF_Matrix B -> vb_commutes j (vb_blk j' B).
  Proof.
    intros j j' B Hj WB K WK. destruct (proj1 (Nat.lt_gt_cases j j') Hj) as [H | H].
    - apply vb_blk_comm; assumption.
    - symmetry. apply vb_blk_comm; [lia | assumption | assumption].
  Qed.

  (** ** First-acceptance families
      vb_fa H R m j = H_j + R_j ⊗ vb_fa H R (m - 1) (j + 1), for local
      operators H (accept) and R (reject) of one attempt. **)
  Fixpoint vb_fa (H R : Square (2 ^ @B@)) (m j : nat) : Square (2 ^ (@B@ * (N + 1))) :=
    match m with
    | O => Zero
    | S m' => vb_blk j H .+ vb_blk j R × vb_fa H R m' (S j)
    end.

  Fixpoint vb_prod (R : Square (2 ^ @B@)) (j i : nat) : Square (2 ^ (@B@ * (N + 1))) :=
    match i with
    | O => I (2 ^ (@B@ * (N + 1)))
    | S i' => vb_blk j R × vb_prod R (S j) i'
    end.

  Lemma vb_fa_S : forall H R m j, vb_fa H R (S m) j = vb_blk j H .+ vb_blk j R × vb_fa H R m (S j).
  Proof. reflexivity. Qed.

  (** The family is the sum ∑_{i<m} (∏_{l<i} R_{j+l}) H_{j+i}. **)
  Lemma vb_fa_sum : forall H R m j, WF_Matrix H ->
      vb_fa H R m j = big_sum (fun i => vb_prod R j i × vb_blk (j + i) H) m.
  Proof.
    intros H R m. induction m as [| m IH]; intros j WH; [reflexivity |].
    rewrite big_sum_shift. cbn [vb_fa vb_prod]. rewrite IH by exact WH. rewrite Mmult_Msum_distr_l.
    rewrite Nat.add_0_r, Mmult_1_l by (apply vb_WF_blk; exact WH).
    change (?a + ?b)%G with (a .+ b). f_equal.
    apply big_sum_eq_bounded. intros i Hi. cbn [vb_prod]. rewrite Mmult_assoc.
    replace (j + S i) with (S j + i) by lia. reflexivity.
  Qed.

  Lemma vb_WF_fa : forall H R m j, WF_Matrix H -> WF_Matrix R -> WF_Matrix (vb_fa H R m j).
  Proof.
    intros H R m. induction m; intros j WH WR; cbn [vb_fa]; [auto with wf_db |].
    apply WF_plus; [apply vb_WF_blk; exact WH | apply WF_mult; [apply vb_WF_blk; exact WR | apply IHm; assumption]].
  Qed.

  Lemma vb_fa_comm : forall H R m j' j, WF_Matrix H -> WF_Matrix R -> (j < j')%nat ->
      vb_commutes j (vb_fa H R m j').
  Proof.
    intros H R m. induction m as [| m IH]; intros j' j WH WR Hj; cbn [vb_fa]; [apply vb_commutes_zero |].
    apply vb_commutes_plus; [apply vb_commutes_blk; [lia | exact WH] |].
    apply vb_commutes_mult; [apply vb_commutes_blk; [lia | exact WR] | apply IH; [exact WH | exact WR | lia]].
  Qed.

  Lemma vb_fa_adj : forall H R m j, WF_Matrix H -> WF_Matrix R -> H † = H -> R † = R ->
      (vb_fa H R m j) † = vb_fa H R m j.
  Proof.
    intros H R m. induction m as [| m IH]; intros j WH WR HH HR; cbn [vb_fa]; [apply zero_adjoint_eq |].
    rewrite Mplus_adjoint, Mmult_adjoint, !vb_blk_adjoint, HH, HR, IH by assumption.
    f_equal. symmetry. apply vb_fa_comm; [exact WH | exact WR | lia | exact WR].
  Qed.

  Lemma vb_fa_idem : forall H R m j, WF_Matrix H -> WF_Matrix R ->
      H × H = H -> R × R = R -> H × R = Zero -> R × H = Zero ->
      vb_fa H R m j × vb_fa H R m j = vb_fa H R m j.
  Proof.
    intros H R m. induction m as [| m IH]; intros j WH WR HH RR HR RH; cbn [vb_fa]; [apply Mmult_0_l |].
    set (T := vb_fa H R m (S j)).
    assert (IT : T × T = T) by (apply IH; assumption).
    assert (CG : vb_blk j H × T = T × vb_blk j H) by (apply vb_fa_comm; [exact WH | exact WR | lia | exact WH]).
    assert (CR : vb_blk j R × T = T × vb_blk j R) by (apply vb_fa_comm; [exact WH | exact WR | lia | exact WR]).
    assert (F1 : vb_blk j H × vb_blk j H = vb_blk j H) by (rewrite vb_blk_mult, HH; reflexivity).
    assert (F2 : vb_blk j R × T × vb_blk j H = Zero).
    { rewrite Mmult_assoc, <- CG, <- Mmult_assoc, vb_blk_mult, RH, vb_blk_zero. apply Mmult_0_l. }
    assert (F3 : vb_blk j H × (vb_blk j R × T) = Zero).
    { rewrite <- Mmult_assoc, vb_blk_mult, HR, vb_blk_zero. apply Mmult_0_l. }
    assert (F4 : vb_blk j R × T × (vb_blk j R × T) = vb_blk j R × T).
    { rewrite !Mmult_assoc, <- (Mmult_assoc T), <- CR, Mmult_assoc, IT, <- Mmult_assoc, vb_blk_mult, RR.
      reflexivity. }
    rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r, F1, F2, F3, F4.
    rewrite Mplus_0_r, Mplus_0_l. reflexivity.
  Qed.

  Lemma vb_fa_effect : forall H R m j, WF_Matrix H -> WF_Matrix R -> H † = H -> R † = R ->
      H × H = H -> R × R = R -> H × R = Zero -> R × H = Zero ->
      is_effect (dim := @B@ * (N + 1)) (vb_fa H R m j).
  Proof.
    intros H R m j WH WR AH AR HH RR HR RH.
    apply vb_projector_effect; [apply vb_WF_fa; assumption | apply vb_fa_adj; assumption | apply vb_fa_idem; assumption].
  Qed.

  Lemma vb_blk_effect : forall j L, WF_Matrix L -> L † = L -> L × L = L ->
      is_effect (dim := @B@ * (N + 1)) (vb_blk j L).
  Proof.
    intros j L WL AL LL. apply vb_projector_effect.
    - apply vb_WF_blk. exact WL.
    - rewrite vb_blk_adjoint, AL. reflexivity.
    - rewrite vb_blk_mult, LL. reflexivity.
  Qed.

End VBBlocks.
#[export] Hint Resolve vb_WF_blk vb_WF_fa : wf_db.
Local Open Scope R_scope.
(* ---- end of the block library ---- *)
