(** * Diagonal predicates on a register of d qubits

    An operator that is diagonal in the computational basis, with real
    value g(x) on the basis state |x⟩ of a bit string x.  It is built bit
    by bit, so that its action on the basis states f_to_vec d f follows
    by induction on d.  CNOT and computational-basis projectors map such
    operators to such operators under conjugation, so every predicate of
    the Pass derivation for distillation stays diagonal, and its matrix
    identities become identities between functions of bit strings. **)

From Stdlib Require Import Reals Lra Lia Bool Arith.PeanoNat.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum Pad VectorStates.
From Locqhl.Core Require Import QuantumActions Assertions TraceFacts.
From Locqhl.CaseStudies Require Import Common.

Local Open Scope nat_scope.

(** The first d bits of x, then false. **)
Definition trunc (d : nat) (x : nat -> bool) : nat -> bool :=
  fun i => if i <? d then x i else false.

Fixpoint dg (d : nat) (g : (nat -> bool) -> R) : Square (2 ^ d) :=
  match d with
  | O => RtoC (g (fun _ => false)) .* I 1
  | S d' => (dg d' (fun x => g (update x d' false)) ⊗ ∣0⟩⟨0∣
             .+ dg d' (fun x => g (update x d' true)) ⊗ ∣1⟩⟨1∣)%M
  end.

Lemma WF_dg : forall d g, WF_Matrix (dg d g).
Proof.
  induction d; intro g; cbn [dg]; [auto with wf_db |].
  replace (2 ^ S d) with (2 ^ d * 2) by (cbn; lia).
  apply WF_plus; apply WF_kron; auto with wf_db.
Qed.
#[export] Hint Resolve WF_dg : wf_db.

Lemma trunc_S_update : forall d f,
    update (trunc d f) d (f d) = trunc (S d) f.
Proof.
  intros d f. apply functional_extensionality. intro i. unfold update, trunc.
  destruct (Nat.eq_dec i d) as [-> | Hne].
  - rewrite Nat.eqb_refl. replace (d <? S d) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - replace (i =? d) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
    destruct (i <? d) eqn:E1.
    + apply Nat.ltb_lt in E1. replace (i <? S d) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
    + apply Nat.ltb_ge in E1. replace (i <? S d) with false by (symmetry; apply Nat.ltb_ge; lia). reflexivity.
Qed.

(** dg d g |f⟩ = g(f↾d) |f⟩. **)
Lemma dg_basis : forall d g f,
    (dg d g × f_to_vec d f = RtoC (g (trunc d f)) .* f_to_vec d f)%M.
Proof.
  induction d; intros g f.
  - cbn [dg f_to_vec]. rewrite Mscale_mult_dist_l, Mmult_1_l by auto with wf_db. reflexivity.
  - cbn [dg f_to_vec]. restore_dims. distribute_plus. restore_dims.
    rewrite !kron_mixed_product. rewrite !IHd.
    rewrite <- (trunc_S_update d f).
    destruct (f d); cbn [Nat.b2n].
    + replace (∣0⟩⟨0∣ × ∣ 1 ⟩)%M with (@Zero 2 1) by lma'.
      replace (∣1⟩⟨1∣ × ∣ 1 ⟩)%M with (∣ 1 ⟩) by lma'.
      rewrite kron_0_r, Mplus_0_l. rewrite Mscale_kron_dist_l. reflexivity.
    + replace (∣0⟩⟨0∣ × ∣ 0 ⟩)%M with (∣ 0 ⟩) by lma'.
      replace (∣1⟩⟨1∣ × ∣ 0 ⟩)%M with (@Zero 2 1) by lma'.
      rewrite kron_0_r, Mplus_0_r. rewrite Mscale_kron_dist_l. reflexivity.
Qed.

Lemma dg_ext : forall d g h, (forall x, g (trunc d x) = h (trunc d x)) -> dg d g = dg d h.
Proof.
  intros d g h H. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite !dg_basis, H. reflexivity.
Qed.

Lemma dg_plus : forall d g h, (dg d g .+ dg d h = dg d (fun x => g x + h x)%R)%M.
Proof.
  intros d g h. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite Mmult_plus_distr_r, !dg_basis, <- Mscale_plus_distr_l, RtoC_plus. reflexivity.
Qed.

Lemma dg_zero : forall d, dg d (fun _ => 0%R) = Zero.
Proof.
  intro d. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite dg_basis, Mmult_0_l, Mscale_0_l. reflexivity.
Qed.

Lemma dg_one : forall d, dg d (fun _ => 1%R) = I (2 ^ d).
Proof.
  intro d. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite dg_basis, Mmult_1_l, Mscale_1_l by auto with wf_db. reflexivity.
Qed.

Lemma dg_mult : forall d g h, (dg d g × dg d h = dg d (fun x => g x * h x)%R)%M.
Proof.
  intros d g h. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite Mmult_assoc, !dg_basis, Mscale_mult_dist_r, dg_basis, Mscale_assoc, <- RtoC_mult.
  rewrite Rmult_comm. reflexivity.
Qed.

Lemma dg_adjoint : forall d g, (dg d g) † = dg d g.
Proof.
  induction d; intro g; cbn [dg].
  - rewrite Mscale_adj, id_adjoint_eq. f_equal. lca.
  - restore_dims. rewrite Mplus_adjoint. restore_dims. rewrite !kron_adjoint, !IHd.
    replace (∣0⟩⟨0∣ †) with ∣0⟩⟨0∣ by lma'. replace (∣1⟩⟨1∣ †) with ∣1⟩⟨1∣ by lma'. reflexivity.
Qed.

Lemma dg_scale_neg : forall d g, ((- C1) .* dg d g = dg d (fun x => - g x)%R)%M.
Proof.
  intros d g. apply equal_on_basis_states_implies_equal; auto with wf_db.
  intro f. rewrite Mscale_mult_dist_l, !dg_basis, Mscale_assoc. f_equal. lca.
Qed.

(** A 0/1-valued diagonal predicate is an orthogonal projector, hence an
    effect; and one below another in every bit string lies below it. **)
Definition zero_one (g : (nat -> bool) -> R) : Prop := forall x, g x = 0%R \/ g x = 1%R.

Lemma dg_effect : forall d g, zero_one g -> is_effect (dim := d) (dg d g).
Proof.
  intros d g Hg. apply herm_idem_effect; auto with wf_db.
  - apply dg_adjoint.
  - rewrite dg_mult. apply dg_ext. intro x. destruct (Hg (trunc d x)) as [-> | ->]; lra.
Qed.

Lemma dg_lowner : forall d g h, zero_one g -> zero_one h ->
    (forall x, g x <= h x)%R -> dg d g ⊑ dg d h.
Proof.
  intros d g h Hg Hh Hle. unfold lowner.
  rewrite dg_scale_neg, dg_plus.
  apply herm_idem_psd; auto with wf_db.
  - apply dg_adjoint.
  - rewrite dg_mult. apply dg_ext. intro x. specialize (Hle (trunc d x)).
    destruct (Hg (trunc d x)) as [Eg | Eg]; destruct (Hh (trunc d x)) as [Eh | Eh];
      rewrite Eg, Eh in *; lra.
Qed.

(** ** Conjugation by CNOT and by computational-basis projectors **)

Lemma trunc_update : forall d x q b, q < d -> trunc d (update x q b) = update (trunc d x) q b.
Proof.
  intros d x q b Hq. apply functional_extensionality. intro i. unfold trunc, update.
  destruct (Nat.eq_dec i q) as [-> | Hne].
  - rewrite Nat.eqb_refl. replace (q <? d) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - replace (i =? q) with false by (symmetry; apply Nat.eqb_neq; exact Hne). reflexivity.
Qed.

Lemma trunc_lt : forall d x i, i < d -> trunc d x i = x i.
Proof. intros d x i Hi. unfold trunc. replace (i <? d) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity. Qed.

Lemma dg_conj_cnot : forall d p q g, p < d -> q < d -> p <> q ->
    dual (pad_ctrl d p q σx) (dg d g) = dg d (fun x => g (update x q (xorb (x q) (x p)))).
Proof.
  intros d p q g Hp Hq Hpq.
  assert (HU : WF_Unitary (pad_ctrl d p q σx)) by (apply pad_ctrl_unitary; auto; apply σx_unitary).
  destruct HU as [HW HUU].
  apply equal_on_basis_states_implies_equal; unfold dual; auto with wf_db.
  intro f. rewrite !Mmult_assoc, f_to_vec_cnot by assumption.
  rewrite dg_basis, Mscale_mult_dist_r.
  assert (Hback : ((pad_ctrl d p q σx) † × f_to_vec d (update f q (f q ⊕ f p)) = f_to_vec d f)%M).
  { rewrite <- (f_to_vec_cnot d p q f) by assumption. rewrite <- Mmult_assoc, HUU, Mmult_1_l by auto with wf_db.
    reflexivity. }
  rewrite Hback, dg_basis. f_equal. f_equal. f_equal.
  rewrite trunc_update by assumption. rewrite !trunc_lt by assumption. reflexivity.
Qed.

Lemma bool_to_matrix_ket : forall b c,
    (bool_to_matrix b × ∣ Nat.b2n c ⟩ = if Bool.eqb c b then ∣ Nat.b2n c ⟩ else Zero)%M.
Proof. intros [] []; cbn; lma'. Qed.

Lemma f_to_vec_proj : forall n i b f, i < n ->
    (pad_u n i (bool_to_matrix b) × f_to_vec n f = if Bool.eqb (f i) b then f_to_vec n f else Zero)%M.
Proof.
  intros n i b f Hi. unfold pad_u, pad.
  rewrite (f_to_vec_split 0 n i f Hi).
  repad.
  replace (i + 1 + x - 1 - i) with x by lia.
  Msimpl.
  rewrite bool_to_matrix_ket.
  destruct (Bool.eqb (f i) b); [reflexivity |].
  rewrite kron_0_r, kron_0_l. reflexivity.
Qed.

Lemma bool_to_matrix_adjoint : forall b, (bool_to_matrix b) † = bool_to_matrix b.
Proof. intros []; cbn; lma'. Qed.

Lemma dg_conj_proj : forall d p b g, p < d ->
    dual (pad_u d p (bool_to_matrix b)) (dg d g)
    = dg d (fun x => if Bool.eqb (x p) b then g x else 0%R).
Proof.
  intros d p b g Hp.
  apply equal_on_basis_states_implies_equal; unfold dual; auto with wf_db.
  intro f. rewrite pad_u_adjoint, bool_to_matrix_adjoint.
  rewrite !Mmult_assoc, f_to_vec_proj by assumption.
  rewrite (dg_basis d (fun x => if Bool.eqb (x p) b then g x else 0%R)).
  rewrite trunc_lt by assumption.
  destruct (Bool.eqb (f p) b) eqn:E.
  - rewrite dg_basis, Mscale_mult_dist_r, f_to_vec_proj, E by assumption. reflexivity.
  - rewrite !Mmult_0_r, Mscale_0_l. reflexivity.
Qed.
