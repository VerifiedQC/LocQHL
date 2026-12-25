(** * The 16 × 16 identities of one attempt of distillation

    On the four qubits a_c, b_c, a_t, b_t of one attempt (positions 0, 1,
    2, 3), the bilateral test is CNOT[0, 2], the measurement of 2, CNOT[1, 3]
    and the measurement of 3.  This file proves the Kraus identities
    (61) of Appendix B.3 ([kraus_pass], [kraus_rej],
    [kraus_good]), and that Good_k, Rej_k and
    |β00⟩⟨β00| ⊗ I are projectors.

    The CNOTs and the measurement projectors map each basis vector to a
    multiple of a basis vector.  Conjugation by such an operator moves the
    entries of a matrix (Lemma [dual_mono]), so every identity reduces to
    finitely many equalities of numbers, which are checked entry by entry. **)

From Stdlib Require Import Arith.PeanoNat Lia Reals Lra Bool.
From QuantumLib Require Import Matrix Quantum Pad VectorStates.
From Locqhl.Core Require Import QuantumActions.
From Locqhl.CaseStudies Require Import Common DiagPred.
From Locqhl.CaseStudies Require Distillation.
Local Open Scope nat_scope.

(** ** Sums with one nonzero term **)

Lemma sum_if_l : forall m c (a : C) (g : nat -> C), c < m ->
    big_sum (fun k => (if k =? c then a else C0) * g k)%C m = (a * g c)%C.
Proof.
  induction m as [| m IH]; intros c a g Hc; [lia |].
  rewrite <- big_sum_extend_r. bdestruct (c =? m).
  - subst. rewrite Nat.eqb_refl. rewrite big_sum_0_bounded; [lca |].
    intros i Hi. bdestruct (i =? m); [lia | lca].
  - rewrite IH by lia. bdestruct (m =? c); [lia | lca].
Qed.

Lemma sum_if_r : forall m c (a : C) (g : nat -> C), c < m ->
    big_sum (fun k => g k * (if k =? c then a else C0))%C m = (g c * a)%C.
Proof.
  intros m c a g Hc. rewrite (big_sum_eq_bounded _ (fun k => (if k =? c then a else C0) * g k)%C).
  - rewrite (sum_if_l _ _ _ g) by exact Hc. lca.
  - intros k Hk. lca.
Qed.

(** ** Operators with at most one nonzero entry per column **)

(** K e_j = w(j) e_{p(j)} on the 16-dimensional space of one attempt. **)
Definition mono (p : nat -> nat) (w : nat -> C) (K : Square (2 ^ 4)) : Prop :=
  forall i j, i < 2 ^ 4 -> j < 2 ^ 4 -> K i j = if i =? p j then w j else C0.

Definition pbound (p : nat -> nat) : Prop := forall j, j < 2 ^ 4 -> p j < 2 ^ 4.

(** Conjugation by such an operator moves the entries. **)
Lemma dual_mono : forall K X p w, mono p w K -> pbound p ->
    forall i j, i < 2 ^ 4 -> j < 2 ^ 4 -> @dual 4 K X i j = (Cconj (w i) * X (p i) (p j) * w j)%C.
Proof.
  intros K X p w HK Hp i j Hi Hj. unfold dual, Mmult, adjoint. cbv beta.
  rewrite (big_sum_eq_bounded _ (fun y => (Cconj (w i) * X (p i) y) * (if y =? p j then w j else C0))%C).
  - apply (sum_if_r _ _ _ (fun k => Cconj (w i) * X (p i) k)%C). apply Hp. exact Hj.
  - intros y Hy. rewrite (HK y j) by assumption. f_equal.
    rewrite (big_sum_eq_bounded _ (fun y0 => (if y0 =? p i then Cconj (w i) else C0) * X y0 y)%C).
    + apply (sum_if_l _ _ _ (fun k => X k y)). apply Hp. exact Hi.
    + intros y0 Hy0. rewrite (HK y0 i) by assumption. destruct (y0 =? p i); [reflexivity | lca].
Qed.

Lemma entry_basis : forall (K : Square (2 ^ 4)) i j, j < 2 ^ 4 -> K i j = (K × basis_vector (2 ^ 4) j) i 0.
Proof.
  intros K i j Hj. unfold Mmult, basis_vector.
  rewrite (big_sum_eq_bounded _ (fun y => K i y * (if y =? j then C1 else C0))%C).
  - rewrite (sum_if_r _ _ _ (fun y => K i y)) by exact Hj. lca.
  - intros y Hy. destruct (y =? j); reflexivity.
Qed.

(** The bits of a basis index: bit q of j is qubit q of e_j. **)
Definition bit (j q : nat) : bool := nat_to_funbool 4 j q.

Definition cnot_map (c t j : nat) : nat :=
  funbool_to_nat 4 (update (nat_to_funbool 4 j) t (xorb (bit j t) (bit j c))).

Lemma cnot_bound : forall c t, pbound (cnot_map c t).
Proof. intros c t j _. apply funbool_to_nat_bound. Qed.

Lemma id_bound : pbound (fun j => j).
Proof. intros j Hj. exact Hj. Qed.

Lemma cnot_mono : forall c t, c < 4 -> t < 4 -> c <> t -> mono (cnot_map c t) (fun _ => C1) (pad_ctrl 4 c t σx).
Proof.
  intros c t Hc Ht Hct i j Hi Hj.
  rewrite entry_basis by exact Hj.
  rewrite (basis_f_to_vec_alt 4 j Hj).
  rewrite f_to_vec_cnot by lia.
  rewrite basis_f_to_vec.
  unfold basis_vector, cnot_map, bit. destruct (i =? _); reflexivity.
Qed.

Definition proj_w (q : nat) (b : bool) (j : nat) : C := if Bool.eqb (bit j q) b then C1 else C0.

Lemma proj_mono : forall q b, q < 4 -> mono (fun j => j) (proj_w q b) (pad_u 4 q (bool_to_matrix b)).
Proof.
  intros q b Hq i j Hi Hj.
  rewrite entry_basis by exact Hj.
  rewrite (basis_f_to_vec_alt 4 j Hj).
  rewrite f_to_vec_proj by exact Hq.
  unfold proj_w, bit. destruct (Bool.eqb _ b).
  - rewrite basis_f_to_vec, nat_to_funbool_inverse by exact Hj. unfold basis_vector.
    destruct (i =? j); reflexivity.
  - destruct (i =? j); reflexivity.
Qed.

(** ** The test of one attempt **)

Local Open Scope matrix_scope.

Definition cxa : Square (2 ^ 4) := pad_ctrl 4 0 2 σx.
Definition cxb : Square (2 ^ 4) := pad_ctrl 4 1 3 σx.
Definition pa (b : bool) : Square (2 ^ 4) := pad_u 4 2 (bool_to_matrix b).
Definition pb (b : bool) : Square (2 ^ 4) := pad_u 4 3 (bool_to_matrix b).

Lemma cxa_mono : mono (cnot_map 0 2) (fun _ => C1) cxa.
Proof. apply cnot_mono; lia. Qed.
Lemma cxb_mono : mono (cnot_map 1 3) (fun _ => C1) cxb.
Proof. apply cnot_mono; lia. Qed.
Lemma pa_mono : forall b, mono (fun j => j) (proj_w 2 b) (pa b).
Proof. intro b. apply proj_mono. lia. Qed.
Lemma pb_mono : forall b, mono (fun j => j) (proj_w 3 b) (pb b).
Proof. intro b. apply proj_mono. lia. Qed.

(** T_{uw}† L T_{uw} with T_{uw} = V^B_w V^A_u, V^A_u = |u⟩⟨u|_{a_t} CNOT[a_c, a_t],
    V^B_w = |w⟩⟨w|_{b_t} CNOT[b_c, b_t], in the order in which the
    precondition of the test is computed backwards. **)
Definition chain (u w : bool) (L : Square (2 ^ 4)) : Square (2 ^ 4) :=
  dual (dim := 4) cxa (dual (dim := 4) (pa u) (dual (dim := 4) cxb (dual (dim := 4) (pb w) L))).

Definition cA := cnot_map 0 2.
Definition cB := cnot_map 1 3.

Lemma chain_entry : forall u w L i j, i < 2 ^ 4 -> j < 2 ^ 4 ->
    chain u w L i j =
    (Cconj C1 * (Cconj (proj_w 2 u (cA i)) *
       (Cconj C1 * (Cconj (proj_w 3 w (cB (cA i))) * L (cB (cA i)) (cB (cA j)) * proj_w 3 w (cB (cA j))) * C1)
       * proj_w 2 u (cA j)) * C1)%C.
Proof.
  intros u w L i j Hi Hj. unfold chain.
  pose proof (cnot_bound 0 2 i Hi) as Ai. pose proof (cnot_bound 0 2 j Hj) as Aj.
  pose proof (cnot_bound 1 3 _ Ai) as Bi. pose proof (cnot_bound 1 3 _ Aj) as Bj.
  rewrite (dual_mono _ _ _ _ cxa_mono (cnot_bound 0 2) i j Hi Hj). cbv beta.
  rewrite (dual_mono _ _ _ _ (pa_mono u) id_bound _ _ Ai Aj). cbv beta.
  rewrite (dual_mono _ _ _ _ cxb_mono (cnot_bound 1 3) _ _ Ai Aj). cbv beta.
  rewrite (dual_mono _ _ _ _ (pb_mono w) id_bound _ _ Bi Bj). cbv beta.
  reflexivity.
Qed.

(** ** Bell projectors with explicit entries **)

Definition amp (x z : bool) (i : nat) : R :=
  if i =? (if x then 1 else 0) then 1%R
  else if i =? (if x then 2 else 3) then (if z then (-1)%R else 1%R) else 0%R.

Definition bellE (x z : bool) : Square 4 :=
  fun i j => if (i <? 4) && (j <? 4) then RtoC (amp x z i * amp x z j / 2)%R else C0.

Lemma bellP_E : forall x z, Distillation.bellP x z = bellE x z.
Proof.
  intros [] []; unfold Distillation.bellP, Distillation.bell, Distillation.ket, bellE, amp;
    solve_matrix; try (rewrite <- RtoC_mult; rewrite Cinv_sqrt2_sqrt; lca).
Qed.

(** |β00⟩⟨β00| on (a_c, b_c), Good, Pass and Rej of one attempt. **)
Definition B00 : Square (2 ^ 4) := Distillation.bellP false false ⊗ I 4.

Definition Good16 : Square (2 ^ 4) :=
  Distillation.bellP false false ⊗ Distillation.bellP false false
  .+ Distillation.bellP false true ⊗ Distillation.bellP false true.

(** Compute the indices and the entries of a concrete position, keeping
    the arithmetic of the reals symbolic. **)
Ltac entry_fin :=
  cbv -[IZR Rmult Rplus Ropp Rinv Rdiv Rminus Cmult Cplus Copp Cconj Cminus RtoC Cinv Cdiv]; lca.

Ltac by_entry16 :=
  let i := fresh "i" in let j := fresh "j" in let Hi := fresh "Hi" in let Hj := fresh "Hj" in
  intros i j Hi Hj;
  do 16 (destruct i as [| i]; [do 16 (destruct j as [| j]; [entry_fin |]); exfalso; cbn in Hj; lia |]);
  exfalso; cbn in Hi; lia.

Lemma kraus_good : chain false false B00 .+ chain true true B00 = Good16.
Proof.
  apply mat_equiv_eq.
  - unfold chain, dual, cxa, cxb, pa, pb, B00, Distillation.bellP, Distillation.bell. auto 20 with wf_db.
  - unfold Good16, Distillation.bellP, Distillation.bell. auto 20 with wf_db.
  - intros i j Hi Hj. unfold Mplus. rewrite !chain_entry by assumption.
    unfold B00, Good16. unfold Mplus. rewrite !bellP_E. revert i j Hi Hj.
    by_entry16.
Qed.

(** Pass and Rej of one attempt, as in Section 6.3. **)
Definition Pass16 : Square (2 ^ 4) :=
  Distillation.bellP false false ⊗ Distillation.bellP false false .+ Distillation.bellP false false ⊗ Distillation.bellP false true
  .+ Distillation.bellP false true ⊗ Distillation.bellP false false .+ Distillation.bellP false true ⊗ Distillation.bellP false true
  .+ Distillation.bellP true false ⊗ Distillation.bellP true false .+ Distillation.bellP true false ⊗ Distillation.bellP true true
  .+ Distillation.bellP true true ⊗ Distillation.bellP true false .+ Distillation.bellP true true ⊗ Distillation.bellP true true.

Definition Rej16 : Square (2 ^ 4) := I (2 ^ 4) .+ (- C1) .* Pass16.

Lemma WF_ket : forall b, WF_Matrix (Distillation.ket b).
Proof. intros []; unfold Distillation.ket; auto with wf_db. Qed.
#[export] Hint Resolve WF_ket : wf_db.

Lemma WF_bellP : forall x z, WF_Matrix (Distillation.bellP x z).
Proof. intros x z. unfold Distillation.bellP, Distillation.bell. auto 20 with wf_db. Qed.
#[export] Hint Resolve WF_bellP : wf_db.

Lemma WF_B00 : WF_Matrix B00.
Proof. unfold B00. auto with wf_db. Qed.
Lemma WF_Good16 : WF_Matrix Good16.
Proof. unfold Good16. auto with wf_db. Qed.
Lemma WF_Pass16 : WF_Matrix Pass16.
Proof. unfold Pass16. auto 20 with wf_db. Qed.
Lemma WF_Rej16 : WF_Matrix Rej16.
Proof. unfold Rej16. apply WF_plus; [auto with wf_db | apply WF_scale; exact WF_Pass16]. Qed.

(** ** Pass16 is the parity projector of the first triple
    Grouping the Bell projectors by their bit-flip label x gives
    Pass16 = ∑_x Par_x ⊗ Par_x ([Distillation.bell_pair_sum]), and this is
    the diagonal operator with value 1 exactly when the control pair and
    the target pair have the same parity: the predicate [Distillation.Pass]
    of the first triple, on a register of one attempt.  So the two triples
    speak of the same Pass_k. **)
Lemma Pass16_par :
  Pass16 = Distillation.par false ⊗ Distillation.par false .+ Distillation.par true ⊗ Distillation.par true.
Proof.
  unfold Pass16. rewrite <- !Distillation.bell_pair_sum.
  rewrite !kron_plus_distr_l, !kron_plus_distr_r.
  prep_matrix_equality. unfold Mplus. lca.
Qed.

Lemma Pass16_diag : Pass16 = dg 4 (Distillation.Pass 0).
Proof.
  rewrite Pass16_par.
  unfold Distillation.par, Distillation.ket, Distillation.Pass, Distillation.passb,
    Distillation.xac, Distillation.xbc, Distillation.xat, Distillation.xbt, Distillation.ind, Distillation.cellpos.
  cbn. lma'; auto 20 with wf_db.
Qed.

Lemma Rej16_diag : Rej16 = dg 4 (Distillation.Rej 0).
Proof.
  unfold Rej16. rewrite Pass16_diag.
  unfold Distillation.Pass, Distillation.Rej, Distillation.passb,
    Distillation.xac, Distillation.xbc, Distillation.xat, Distillation.xbt, Distillation.ind, Distillation.cellpos.
  cbn. lma'; auto 20 with wf_db.
Qed.
#[export] Hint Resolve WF_B00 WF_Good16 WF_Pass16 WF_Rej16 : wf_db.

(** Sums over the outcomes u ≠ w of Rej: (61). **)
Lemma kraus_rej : chain false true (I (2 ^ 4)) .+ chain true false (I (2 ^ 4)) = Rej16.
Proof.
  apply mat_equiv_eq.
  - unfold chain, dual, cxa, cxb, pa, pb. auto 20 with wf_db.
  - auto with wf_db.
  - intros i j Hi Hj. unfold Mplus. rewrite !chain_entry by assumption.
    unfold Rej16, Pass16. unfold Mplus, scale. rewrite !bellP_E. revert i j Hi Hj.
    by_entry16.
Qed.

(** The sum over the outcomes u = w: the first identity of
    (61).  The Good derivation does not use it. **)
Lemma kraus_pass : chain false false (I (2 ^ 4)) .+ chain true true (I (2 ^ 4)) = Pass16.
Proof.
  apply mat_equiv_eq.
  - unfold chain, dual, cxa, cxb, pa, pb. auto 20 with wf_db.
  - auto with wf_db.
  - intros i j Hi Hj. unfold Mplus. rewrite !chain_entry by assumption.
    unfold Pass16. unfold Mplus. rewrite !bellP_E. revert i j Hi Hj.
    by_entry16.
Qed.

(** ** Good, Rej and |β00⟩⟨β00| ⊗ I are projectors **)

Lemma bellP_adj : forall x z, (Distillation.bellP x z) † = Distillation.bellP x z.
Proof. intros x z. unfold Distillation.bellP. rewrite Mmult_adjoint, adjoint_involutive. reflexivity. Qed.

Ltac by_entry4 :=
  let i := fresh "i" in let j := fresh "j" in let Hi := fresh "Hi" in let Hj := fresh "Hj" in
  intros i j Hi Hj;
  do 4 (destruct i as [| i]; [do 4 (destruct j as [| j]; [entry_fin |]); exfalso; lia |]);
  exfalso; lia.

(** The Bell projectors are mutually orthogonal. **)
Lemma bellP_orth : forall x z x' z', Distillation.bellP x z × Distillation.bellP x' z' =
    if Bool.eqb x x' && Bool.eqb z z' then Distillation.bellP x z else Zero.
Proof.
  intros [] [] [] []; cbn [Bool.eqb andb]; apply mat_equiv_eq; auto with wf_db;
    rewrite ?bellP_E; unfold Mmult; by_entry4.
Qed.

Ltac kron_reduce :=
  repeat (rewrite Mmult_plus_distr_l || rewrite Mmult_plus_distr_r);
  restore_dims; rewrite ?kron_mixed_product; rewrite ?bellP_orth; cbn [Bool.eqb andb];
  rewrite ?kron_0_l, ?kron_0_r; rewrite ?Mplus_0_l, ?Mplus_0_r.

Lemma Good16_idem : Good16 × Good16 = Good16.
Proof. unfold Good16. kron_reduce. reflexivity. Qed.

Lemma Pass16_idem : Pass16 × Pass16 = Pass16.
Proof. unfold Pass16. kron_reduce. reflexivity. Qed.

Lemma Good16_Pass16 : Good16 × Pass16 = Good16.
Proof. unfold Good16, Pass16. kron_reduce. reflexivity. Qed.

Lemma Pass16_Good16 : Pass16 × Good16 = Good16.
Proof. unfold Good16, Pass16. kron_reduce. reflexivity. Qed.

Lemma lin_zero : forall m (A : Square m), A .+ (- C1) .* A = Zero.
Proof. intros m A. prep_matrix_equality. unfold Mplus, scale, Zero. lca. Qed.

Lemma lin_compl : forall m (A B : Square m),
    A .+ (- C1) .* B .+ ((- C1) .* B .+ (- C1) .* ((- C1) .* B)) = A .+ (- C1) .* B.
Proof. intros m A B. prep_matrix_equality. unfold Mplus, scale. lca. Qed.

Lemma Rej16_idem : Rej16 × Rej16 = Rej16.
Proof.
  unfold Rej16. rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r.
  repeat (rewrite Mmult_1_l by auto with wf_db || rewrite Mmult_1_r by auto with wf_db).
  rewrite !Mscale_mult_dist_l, !Mscale_mult_dist_r, Pass16_idem.
  rewrite Mmult_1_r by auto with wf_db.
  generalize (I (2 ^ 4)) Pass16. intros J P. prep_matrix_equality. unfold Mplus, scale. lca.
Qed.

Lemma Good16_Rej16 : Good16 × Rej16 = Zero.
Proof.
  unfold Rej16. rewrite Mmult_plus_distr_l, Mmult_1_r by auto with wf_db.
  rewrite Mscale_mult_dist_r, Good16_Pass16. apply lin_zero.
Qed.

Lemma Rej16_Good16 : Rej16 × Good16 = Zero.
Proof.
  unfold Rej16. rewrite Mmult_plus_distr_r, Mmult_1_l by auto with wf_db.
  rewrite Mscale_mult_dist_l, Pass16_Good16. apply lin_zero.
Qed.

Lemma Good16_adj : Good16 † = Good16.
Proof. unfold Good16. rewrite Mplus_adjoint, !kron_adjoint, !bellP_adj. reflexivity. Qed.

Lemma Pass16_adj : Pass16 † = Pass16.
Proof. unfold Pass16. rewrite !Mplus_adjoint, !kron_adjoint, !bellP_adj. reflexivity. Qed.

Lemma Rej16_adj : Rej16 † = Rej16.
Proof.
  unfold Rej16. rewrite Mplus_adjoint, Mscale_adj, id_adjoint_eq, Pass16_adj.
  replace (Cconj (- C1)) with (- C1)%C by lca. reflexivity.
Qed.

Lemma B00_adj : B00 † = B00.
Proof. unfold B00. restore_dims. rewrite kron_adjoint, bellP_adj, id_adjoint_eq. reflexivity. Qed.

Lemma B00_idem : B00 × B00 = B00.
Proof.
  unfold B00. restore_dims. rewrite kron_mixed_product, bellP_orth. cbn [Bool.eqb andb].
  rewrite Mmult_1_l by auto with wf_db. reflexivity.
Qed.

(** ** |β00⟩⟨β00| on two arbitrary qubits **)

(** |a⟩⟨b| on one qubit. **)
Definition mu (a b : bool) : Square 2 := bool_to_ket a × (bool_to_ket b) †.

Lemma WF_mu : forall a b, WF_Matrix (mu a b).
Proof. intros [] []; unfold mu, bool_to_ket; auto with wf_db. Qed.
#[export] Hint Resolve WF_mu : wf_db.

Lemma mu_mult : forall a b c e, mu a b × mu c e = if Bool.eqb b c then mu a e else Zero.
Proof. intros [] [] [] []; cbn [Bool.eqb]; unfold mu, bool_to_ket; solve_matrix. Qed.

Lemma mu_adj : forall a b, (mu a b) † = mu b a.
Proof. intros a b. unfold mu. rewrite Mmult_adjoint, adjoint_involutive. reflexivity. Qed.

(** |β00⟩⟨β00| = ½ ∑_{a,b} |a⟩⟨b| ⊗ |a⟩⟨b| on the qubits p and q of a
    register of d qubits, extended by the identity. **)
Definition bell00_at (d p q : nat) : Square (2 ^ d) :=
  (/ C2)%C .* (pad_u d p (mu false false) × pad_u d q (mu false false)
              .+ pad_u d p (mu false true) × pad_u d q (mu false true)
              .+ pad_u d p (mu true false) × pad_u d q (mu true false)
              .+ pad_u d p (mu true true) × pad_u d q (mu true true)).

Lemma pad_u_zero : forall d p, pad_u d p Zero = Zero.
Proof. intros d p. unfold pad_u, pad. bdestruct_all; [| reflexivity]. rewrite kron_0_r, kron_0_l. reflexivity. Qed.

Lemma bell00_units : forall d p q a b c e, p <> q ->
    (pad_u d p (mu a b) × pad_u d q (mu a b)) × (pad_u d p (mu c e) × pad_u d q (mu c e))
    = if Bool.eqb b c then pad_u d p (mu a e) × pad_u d q (mu a e) else Zero.
Proof.
  intros d p q a b c e Hpq.
  rewrite Mmult_assoc, <- (Mmult_assoc (pad_u d q (mu a b))).
  rewrite (pad_A_B_commutes d q p) by auto with wf_db.
  rewrite <- !Mmult_assoc, <- pad_u_mmult by auto with wf_db.
  rewrite Mmult_assoc, <- pad_u_mmult by auto with wf_db.
  rewrite !mu_mult. destruct (Bool.eqb b c); [reflexivity |].
  rewrite pad_u_zero, Mmult_0_l. reflexivity.
Qed.

Lemma bell00_lin_idem : forall m (F : bool -> bool -> Square m),
    (forall a b c e, F a b × F c e = if Bool.eqb b c then F a e else Zero) ->
    ((/ C2)%C .* (F false false .+ F false true .+ F true false .+ F true true))
    × ((/ C2)%C .* (F false false .+ F false true .+ F true false .+ F true true))
    = (/ C2)%C .* (F false false .+ F false true .+ F true false .+ F true true).
Proof.
  intros m F HF. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r.
  repeat (rewrite Mmult_plus_distr_l || rewrite Mmult_plus_distr_r).
  rewrite !HF. cbn [Bool.eqb].
  prep_matrix_equality. unfold Mplus, scale, Zero. lca.
Qed.

Lemma bell00_at_idem : forall d p q, p <> q -> bell00_at d p q × bell00_at d p q = bell00_at d p q.
Proof.
  intros d p q Hpq. unfold bell00_at.
  exact (bell00_lin_idem _ (fun a b => pad_u d p (mu a b) × pad_u d q (mu a b))
           (fun a b c e => bell00_units d p q a b c e Hpq)).
Qed.

Lemma bell00_at_adj : forall d p q, p <> q -> (bell00_at d p q) † = bell00_at d p q.
Proof.
  intros d p q Hpq. unfold bell00_at.
  rewrite Mscale_adj, !Mplus_adjoint, !Mmult_adjoint, !pad_u_adjoint, !mu_adj.
  rewrite !(pad_A_B_commutes d q p) by auto with wf_db.
  replace (Cconj (/ C2)%C) with (/ C2)%C by lca.
  prep_matrix_equality. unfold Mplus, scale. lca.
Qed.

Lemma WF_bell00_at : forall d p q, WF_Matrix (bell00_at d p q).
Proof. intros d p q. unfold bell00_at. auto 20 with wf_db. Qed.

Lemma padu01 : forall (X Y : Square 2), WF_Matrix X -> WF_Matrix Y ->
    pad_u 4 0 X × pad_u 4 1 Y = (X ⊗ Y) ⊗ I 4.
Proof.
  intros X Y WX WY. unfold pad_u, pad. bdestruct_all; try lia.
  cbn [Nat.sub Nat.add Nat.pow Nat.mul].
  rewrite kron_1_l by auto with wf_db.
  replace (I 8) with (I 2 ⊗ I 4) by (rewrite id_kron; reflexivity).
  restore_dims. rewrite <- kron_assoc by auto with wf_db.
  restore_dims. rewrite !kron_mixed_product.
  Msimpl. reflexivity.
Qed.

(** On a_c, b_c of one attempt, the general form is |β00⟩⟨β00| ⊗ I. **)
Lemma bell00_loc : bell00_at 4 0 1 = B00.
Proof.
  unfold bell00_at. rewrite !padu01 by auto with wf_db. unfold B00.
  apply mat_equiv_eq; [auto 20 with wf_db | auto with wf_db |].
  rewrite bellP_E. unfold mu, bool_to_ket. by_entry16.
Qed.
