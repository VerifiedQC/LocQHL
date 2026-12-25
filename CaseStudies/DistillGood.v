(** * Entanglement distillation — Theorem 6.3, second triple.

    For every proof parameter n ≥ 1 this file proves, in the proof system
    of Figure 4,
        ⊢tot {(true, E_n^good)} DistillProgram {(Acc_n, |β00⟩_{a_c[k_A] b_c[k_B]})}
    in the structure Σ_n of Distillation.v, and obtains its validity from
    Theorem 5.1, the last theorem of the file.

    The program, Σ_n, θ, the bound function and the derivation are those
    of the first triple ("the same θ, the same bound function and the same
    rule steps", Appendix B.3): Part 6 of Distillation.v derives the triple
    for every predicate symbol C of the invariant (θ, C(k_A, k_B, m_A, m_B)[q̄])
    from the quantum side conditions it lists, and this file discharges
    them for C = Distill^good.

    Unlike in the first triple, the predicates are not diagonal: Good_k and
    |β00⟩ act on the Bell basis of an attempt.  They are written with the
    blocks of Blocks.v, blk k A = I(2^(4k)) ⊗ A ⊗ I(2^(4(n − k))), and the
    16 × 16 identities of one attempt are those of GoodLocal.v.

    Correspondence with the paper.
    - Good_k, Pass_k, Rej_k are [blk k Good16], [blk k Pass16], [blk k Rej16]
      with Good16 = ∑_z |β0z⟩⟨β0z| ⊗ |β0z⟩⟨β0z| and Pass16 =
      ∑_{x,z,z'} |β_xz⟩⟨β_xz| ⊗ |β_xz'⟩⟨β_xz'| on (a_c, b_c) ⊗ (a_t, b_t).
    - E_n^good and Pass^good_{>k} are written in the recursive form
      [TG m j] = Good_j + Rej_j ⊗ TG (m − 1) (j + 1), TG 0 j = 0, where the
      tensor product of operators on different attempts is their product.
      [TG_sum] proves that TG m j is the sum of the paper,
      ∑_{i<m} (∏_{l<i} Rej_{j+l}) Good_{j+i}, so E_n^good = TG n 0 and
      Pass^good_{>k} = TG (n − k − 1) (k + 1).
    - Distill^good has the cases of Appendix B.3, with the domain
      conditions of [Distillation.Distill].
    - |β00⟩_{a_c[k_A] b_c[k_B]} is the projector ½ ∑_{a,b} |a⟩⟨b| ⊗ |a⟩⟨b| on
      the positions of a_c[k_A] and b_c[k_B] in the current store
      ([bell00_at], GoodLocal.v), a predicate symbol with the classical
      parameters k_A, k_B.  On a_c[k], b_c[k] it is |β00⟩⟨β00| ⊗ I
      ([bell00_blk]).
    - The paper bounds Pass^good_{>k} by I through Good_ℓ ≤ Pass_ℓ.  Here
      TG m j is shown to be a projector ([TG_idem], [TG_adj]), from
      Good·Pass = Good (GoodLocal.v), which gives the same bound. **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia Lra Reals.Reals.
From QuantumLib Require Import Matrix Quantum Pad VectorStates.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
From Locqhl.CaseStudies Require Import Common DiagPred Distillation Blocks GoodLocal.
Import ListNotations.
Open Scope com_scope.
Open Scope proc_scope.
Open Scope reg_scope.
Local Open Scope nat_scope.

Section Good.

  (** ** The proof parameter **)
  Variable n : nat.
  Hypothesis Hn : 1 <= n.

  Local Open Scope matrix_scope.

  Local Notation D := (4 * (n + 1)).
  Local Notation blk := (blk n).

  (** ****************************************************************** **)
  (** * Part 1 — The predicates                                          **)
  (** ****************************************************************** **)

  (** TG m j: the first-acceptance effect with a Bell control pair of the
      attempts j, …, j + m − 1. **)
  Fixpoint TG (m j : nat) : Square (2 ^ D) :=
    match m with
    | O => Zero
    | S m' => blk j Good16 .+ blk j Rej16 × TG m' (S j)
    end.

  Lemma TG_S : forall m j, TG (S m) j = blk j Good16 .+ blk j Rej16 × TG m (S j).
  Proof. reflexivity. Qed.

  (** E_n^good and Pass^good_{>k}. **)
  Definition Egood : Square (2 ^ D) := TG n 0.
  Definition Pgood (k : nat) : Square (2 ^ D) := TG (n - S k) (S k).

  (** The sum of the paper. **)
  Fixpoint prodRej (j i : nat) : Square (2 ^ D) :=
    match i with
    | O => I (2 ^ D)
    | S i' => blk j Rej16 × prodRej (S j) i'
    end.

  Lemma TG_sum : forall m j, TG m j = big_sum (fun i => prodRej j i × blk (j + i) Good16) m.
  Proof.
    induction m as [| m IH]; intro j; [reflexivity |].
    rewrite big_sum_shift. cbn [TG prodRej]. rewrite IH, Mmult_Msum_distr_l.
    rewrite Nat.add_0_r, Mmult_1_l by (apply WF_blk; auto with wf_db).
    change (?a + ?b)%G with (a .+ b). f_equal.
    apply big_sum_eq_bounded. intros i Hi. cbn [prodRej]. rewrite Mmult_assoc.
    replace (j + S i) with (S j + i) by lia. reflexivity.
  Qed.

  Lemma WF_TG : forall m j, WF_Matrix (TG m j).
  Proof.
    induction m; intro j; cbn [TG]; [auto with wf_db |].
    apply WF_plus; [apply WF_blk; auto with wf_db | apply WF_mult; [apply WF_blk; auto with wf_db | apply IHm]].
  Qed.
  #[local] Hint Resolve WF_TG : wf_db.

  (** TG m j acts on the attempts j, j + 1, …, so it commutes with the
      blocks of earlier attempts. **)
  Lemma TG_comm : forall m j' j, j < j' -> commutes_at n j (TG m j').
  Proof.
    induction m as [| m IH]; intros j' j Hj; cbn [TG]; [apply commutes_at_zero |].
    apply commutes_at_plus; [apply commutes_at_blk; [lia | auto with wf_db] |].
    apply commutes_at_mult; [apply commutes_at_blk; [lia | auto with wf_db] | apply IH; lia].
  Qed.

  Lemma TG_adj : forall m j, (TG m j) † = TG m j.
  Proof.
    induction m as [| m IH]; intro j; cbn [TG]; [apply zero_adjoint_eq |].
    rewrite Mplus_adjoint, Mmult_adjoint, !blk_adjoint, Good16_adj, Rej16_adj, IH.
    f_equal. symmetry. apply TG_comm; [lia | auto with wf_db].
  Qed.

  Lemma TG_idem : forall m j, TG m j × TG m j = TG m j.
  Proof.
    induction m as [| m IH]; intro j; cbn [TG]; [apply Mmult_0_l |].
    set (T := TG m (S j)).
    assert (IT : T × T = T) by apply IH.
    assert (CG : blk j Good16 × T = T × blk j Good16) by (apply TG_comm; [lia | auto with wf_db]).
    assert (CR : blk j Rej16 × T = T × blk j Rej16) by (apply TG_comm; [lia | auto with wf_db]).
    assert (F1 : blk j Good16 × blk j Good16 = blk j Good16) by (rewrite blk_mult, Good16_idem; reflexivity).
    assert (F2 : blk j Rej16 × T × blk j Good16 = Zero).
    { rewrite Mmult_assoc, <- CG, <- Mmult_assoc, blk_mult, Rej16_Good16, blk_zero. apply Mmult_0_l. }
    assert (F3 : blk j Good16 × (blk j Rej16 × T) = Zero).
    { rewrite <- Mmult_assoc, blk_mult, Good16_Rej16, blk_zero. apply Mmult_0_l. }
    assert (F4 : blk j Rej16 × T × (blk j Rej16 × T) = blk j Rej16 × T).
    { rewrite !Mmult_assoc, <- (Mmult_assoc T), <- CR, Mmult_assoc, IT, <- Mmult_assoc, blk_mult, Rej16_idem.
      reflexivity. }
    rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r, F1, F2, F3, F4.
    rewrite Mplus_0_r, Mplus_0_l. reflexivity.
  Qed.

  (** TG m j is a projector, hence an effect: the paper's bound
      Pass^good_{>k} ≤ I. **)
  Lemma TG_effect : forall m j, is_effect (dim := D) (TG m j).
  Proof. intros m j. apply herm_idem_effect; [auto with wf_db | apply TG_adj | apply TG_idem]. Qed.

  Lemma blkB00_effect : forall j, is_effect (dim := D) (blk j B00).
  Proof.
    intro j. apply herm_idem_effect.
    - apply WF_blk. auto with wf_db.
    - rewrite blk_adjoint, B00_adj. reflexivity.
    - rewrite blk_mult, B00_idem. reflexivity.
  Qed.

  (** ** Distill^good **)

  (** V^B_{k,w} = |w⟩⟨w|_{b_t[k]} CNOT[b_c[k], b_t[k]]: the Kraus operator
      of Bob's test of attempt k with outcome w. **)
  Definition VB (k : nat) (w : bool) : Square (2 ^ D) :=
    pad_u D (cellpos k 3) (bool_to_matrix w) × pad_ctrl D (cellpos k 1) (cellpos k 3) σx.

  (** Distill^good at the loop position (k, k): |β00⟩ on the control pair
      of attempt k if the outcomes agree, Pass^good_{>k} otherwise. **)
  Definition DG1 (k : nat) (u v : Z) : Square (2 ^ D) :=
    if (u =? v)%Z then blk k B00 else Pgood k.

  (** Distill^good(k_A, k_B, m_A, m_B) of Appendix B.3: the loop position,
      and the position (k + 1, k) during a retry, where Bob's test of
      attempt k + 1 is still to come. **)
  Definition DistillG (k k' u v : Z) : Square (2 ^ D) :=
    if ((k =? k') && (0 <=? k) && (k <? Z.of_nat n))%Z then DG1 (Z.to_nat k) u v
    else if ((k =? k' + 1) && (1 <=? k) && (k <? Z.of_nat n))%Z then
      dual (VB (Z.to_nat k) false) (DG1 (Z.to_nat k) u 0) .+ dual (VB (Z.to_nat k) true) (DG1 (Z.to_nat k) u 1)
    else Zero.

  Lemma DG1_effect : forall k u v, is_effect (dim := D) (DG1 k u v).
  Proof. intros k u v. unfold DG1. destruct (u =? v)%Z; [apply blkB00_effect | apply TG_effect]. Qed.

  Lemma bool_matrix_idem : forall w, bool_to_matrix w × bool_to_matrix w = bool_to_matrix w.
  Proof. intros []; cbn; lma'. Qed.

  Lemma bool_matrix_sum : bool_to_matrix false .+ bool_to_matrix true = I 2.
  Proof. cbn. lma'. Qed.

  (** ∑_w (V^B_{k,w})† V^B_{k,w} = I. **)
  Lemma VB_complete : forall k, k < n ->
      (VB k false) † × VB k false .+ (VB k true) † × VB k true = I (2 ^ D).
  Proof.
    intros k Hk. unfold VB.
    assert (H13 : cellpos k 1 <> cellpos k 3) by (unfold cellpos; lia).
    assert (B1 : cellpos k 1 < D) by (unfold cellpos; lia).
    assert (B3 : cellpos k 3 < D) by (unfold cellpos; lia).
    set (CX := pad_ctrl D (cellpos k 1) (cellpos k 3) σx).
    assert (HP : forall w, (pad_u D (cellpos k 3) (bool_to_matrix w)) † × pad_u D (cellpos k 3) (bool_to_matrix w)
                           = pad_u D (cellpos k 3) (bool_to_matrix w)).
    { intro w. rewrite pad_u_adjoint, bool_to_matrix_adjoint, <- pad_u_mmult by auto with wf_db.
      rewrite bool_matrix_idem. reflexivity. }
    rewrite !Mmult_adjoint.
    rewrite !Mmult_assoc, <- !(Mmult_assoc _ _ CX), !HP.
    rewrite <- Mmult_plus_distr_r, <- Mmult_plus_distr_l, <- pad_u_plus, bool_matrix_sum.
    unfold pad_u. rewrite (pad_id (cellpos k 3) D B3).
    rewrite Mmult_1_r by (apply WF_adjoint; apply WF_pad_ctrl; auto with wf_db).
    destruct (pad_ctrl_unitary D _ _ σx H13 B1 B3 σx_unitary) as [_ HU]. exact HU.
  Qed.

  Lemma DistillG_effect : forall k k' u v, is_effect (dim := D) (DistillG k k' u v).
  Proof.
    intros k k' u v. unfold DistillG.
    destruct ((k =? k') && (0 <=? k) && (k <? Z.of_nat n))%Z; [apply DG1_effect |].
    destruct ((k =? k' + 1) && (1 <=? k) && (k <? Z.of_nat n))%Z eqn:E.
    - apply andb_true_iff in E as [E1 E]. apply andb_true_iff in E1 as [_ E1].
      apply Z.leb_le in E1. apply Z.ltb_lt in E.
      apply (binary_effect n).
      + unfold VB. apply WF_mult; [apply WF_pad_u | apply WF_pad_ctrl]; auto with wf_db.
      + unfold VB. apply WF_mult; [apply WF_pad_u | apply WF_pad_ctrl]; auto with wf_db.
      + apply VB_complete. lia.
      + apply DG1_effect.
      + apply DG1_effect.
    - split; [apply psd_zero | apply lowner_zero_l, psd_I].
  Qed.

  (** ****************************************************************** **)
  (** * Part 2 — The specification and the invariant                    **)
  (** ****************************************************************** **)

  Definition good_op (vs : list val) : option (Square (2 ^ d n)) :=
    Some (DistillG (toZ (nth 0 vs dflt)) (toZ (nth 1 vs dflt)) (toZ (nth 2 vs dflt)) (toZ (nth 3 vs dflt))).

  (** C^good = Distill^good(k_A, k_B, m_A, m_B)[q̄] is [Cq n good_op], and
      the invariant (θ, C^good) is [Inv n good_op]. **)
  Lemma good_sym_effect : forall es, is_qpred (Sig n) (q_sym good_op es).
  Proof. intros es s M HM. cbn in HM. injection HM as <-. apply DistillG_effect. Qed.

  Definition good_pre_op (_ : list val) : option (Square (2 ^ d n)) := Some Egood.

  (** (true, E_n^good). **)
  Definition good_pre : assertion (d n) := mk_assertion f_true (q_sym good_pre_op []).

  (** |β00⟩ on a_c[k_A] and b_c[k_B], at the positions these registers
      denote in the current store. **)
  Definition post_op (vs : list val) : option (Square (2 ^ d n)) :=
    Some (bell00_at (d n) (pos n (qv_cell aC (val_index (nth 0 vs dflt))))
                          (pos n (qv_cell bC (val_index (nth 1 vs dflt))))).

  Definition qPost : qpred (d n) := q_sym post_op [e_var kA; e_var kB].

  (** (Acc_n, |β00⟩_{a_c[k_A] b_c[k_B]}). **)
  Definition good_post : assertion (d n) := mk_assertion (Acc n) qPost.

  Lemma pos_ne : forall i i', pos n (qv_cell aC i) <> pos n (qv_cell bC i').
  Proof.
    intros i i' E.
    pose proof (pos_even_alice n Hn aC i (or_introl eq_refl)) as E1.
    pose proof (pos_odd_bob n Hn bC i' (or_introl eq_refl)) as E2. congruence.
  Qed.

  Lemma post_wf_good : wf_assertion (Sig n) good_post.
  Proof.
    intros s M HM. cbn [good_post quantum_part qPost qpred_denote map] in HM. unfold post_op in HM.
    injection HM as <-. apply herm_idem_effect;
      [apply WF_bell00_at | apply bell00_at_adj, pos_ne | apply bell00_at_idem, pos_ne].
  Qed.

  (** ****************************************************************** **)
  (** * Part 3 — The quantum side conditions                             **)
  (** ****************************************************************** **)

  (** The facts about C^good that the derivation of Distillation.v
      assumes (its section [Derivation]), in the order it lists them. **)

  Local Arguments DistillG : simpl never.
  Local Arguments TG : simpl never.
  Local Arguments d : simpl never.
  Local Arguments pad_ctrl : simpl never.
  Local Arguments pad_u : simpl never.
  Local Arguments dual : simpl never.
  Local Arguments Blocks.blk : simpl never.
  Local Arguments bell00_at : simpl never.

  (** ** The bilateral test of an attempt, in matrix form **)

  (** The precondition of the bilateral test of attempt j with outcomes
      (u, v), as the rules Unitary and Meas compute it from the
      postconditions X_uv. **)
  Definition NEST (j : nat) (X00 X01 X10 X11 : Square (2 ^ d n)) : Square (2 ^ d n) :=
    dual (pad_ctrl (d n) (cellpos j 0) (cellpos j 2) σx)
      (dual (pad_u (d n) (cellpos j 2) ∣0⟩⟨0∣)
         (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx)
            (dual (pad_u (d n) (cellpos j 3) ∣0⟩⟨0∣) X00 .+ dual (pad_u (d n) (cellpos j 3) ∣1⟩⟨1∣) X01))
       .+ dual (pad_u (d n) (cellpos j 2) ∣1⟩⟨1∣)
            (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx)
               (dual (pad_u (d n) (cellpos j 3) ∣0⟩⟨0∣) X10 .+ dual (pad_u (d n) (cellpos j 3) ∣1⟩⟨1∣) X11))).

  Lemma dual_plus : forall (K A B : Square (2 ^ D)), dual K (A .+ B) = dual K A .+ dual K B.
  Proof. intros K A B. unfold dual. rewrite Mmult_plus_distr_l, Mmult_plus_distr_r. reflexivity. Qed.

  Lemma dual_zero' : forall (K : Square (2 ^ D)), dual K Zero = Zero.
  Proof. intro K. unfold dual. rewrite Mmult_0_r, Mmult_0_l. reflexivity. Qed.

  (** The four branches of Branch-Accum over a test, added up, are NEST. **)
  Lemma NEST_sum : forall j X00 X01 X10 X11,
      dual (pad_ctrl (d n) (cellpos j 0) (cellpos j 2) σx) (dual (pad_u (d n) (cellpos j 2) ∣0⟩⟨0∣)
        (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx) (dual (pad_u (d n) (cellpos j 3) ∣0⟩⟨0∣) X00)))
      .+ (dual (pad_ctrl (d n) (cellpos j 0) (cellpos j 2) σx) (dual (pad_u (d n) (cellpos j 2) ∣0⟩⟨0∣)
            (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx) (dual (pad_u (d n) (cellpos j 3) ∣1⟩⟨1∣) X01)))
      .+ (dual (pad_ctrl (d n) (cellpos j 0) (cellpos j 2) σx) (dual (pad_u (d n) (cellpos j 2) ∣1⟩⟨1∣)
            (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx) (dual (pad_u (d n) (cellpos j 3) ∣0⟩⟨0∣) X10)))
      .+ (dual (pad_ctrl (d n) (cellpos j 0) (cellpos j 2) σx) (dual (pad_u (d n) (cellpos j 2) ∣1⟩⟨1∣)
            (dual (pad_ctrl (d n) (cellpos j 1) (cellpos j 3) σx) (dual (pad_u (d n) (cellpos j 3) ∣1⟩⟨1∣) X11)))
      .+ Zero)))
      = NEST j X00 X01 X10 X11.
  Proof. intros. unfold NEST, d. rewrite !dual_plus, Mplus_0_r, <- !Mplus_assoc. reflexivity. Qed.

  Lemma WF_cxa : WF_Matrix cxa. Proof. unfold cxa. auto with wf_db. Qed.
  Lemma WF_cxb : WF_Matrix cxb. Proof. unfold cxb. auto with wf_db. Qed.
  Lemma WF_pa : forall b, WF_Matrix (pa b). Proof. intros []; unfold pa; auto with wf_db. Qed.
  Lemma WF_pb : forall b, WF_Matrix (pb b). Proof. intros []; unfold pb; auto with wf_db. Qed.
  #[local] Hint Resolve WF_cxa WF_cxb WF_pa WF_pb : wf_db.

  (** The operators of the test of attempt j ≤ n are blocks of attempt j. **)
  Lemma blocks_of_test : forall j, j <= n ->
      pad_ctrl D (cellpos j 0) (cellpos j 2) σx = blk j cxa /\
      pad_ctrl D (cellpos j 1) (cellpos j 3) σx = blk j cxb /\
      pad_u D (cellpos j 2) ∣0⟩⟨0∣ = blk j (pa false) /\ pad_u D (cellpos j 2) ∣1⟩⟨1∣ = blk j (pa true) /\
      pad_u D (cellpos j 3) ∣0⟩⟨0∣ = blk j (pb false) /\ pad_u D (cellpos j 3) ∣1⟩⟨1∣ = blk j (pb true).
  Proof.
    intros j Hj. unfold cellpos, cxa, cxb, pa, pb.
    repeat split; first [ apply cnot_blk; lia | apply padu_blk; [lia | lia | auto with wf_db] ].
  Qed.

  Lemma plus_rearr : forall (A B C E : Square (2 ^ D)), A .+ B .+ (C .+ E) = A .+ E .+ (B .+ C).
  Proof. intros. prep_matrix_equality. unfold Mplus. lca. Qed.

  (** ** The cases of Distill^good **)

  Lemma DistillG_diag : forall j u v, j < n -> DistillG (Z.of_nat j) (Z.of_nat j) u v = DG1 j u v.
  Proof.
    intros j u v Hj. unfold DistillG.
    replace ((Z.of_nat j =? Z.of_nat j) && (0 <=? Z.of_nat j) && (Z.of_nat j <? Z.of_nat n))%Z with true
      by (symmetry; rewrite Z.eqb_refl; cbn [andb]; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    rewrite Nat2Z.id. reflexivity.
  Qed.

  Lemma DistillG_out : forall j u v, n <= j -> DistillG (Z.of_nat j) (Z.of_nat j) u v = Zero.
  Proof.
    intros j u v Hj. unfold DistillG.
    replace ((Z.of_nat j =? Z.of_nat j) && (0 <=? Z.of_nat j) && (Z.of_nat j <? Z.of_nat n))%Z with false
      by (symmetry; rewrite Z.eqb_refl; cbn [andb]; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    replace (Z.of_nat j =? Z.of_nat j + 1)%Z with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  Qed.

  (** During a retry, (k + 1, k) with k + 1 < n: Bob's test of attempt
      k + 1 is still to come. **)
  Lemma DistillG_third : forall j u v, S j < n ->
      DistillG (Z.of_nat (S j)) (Z.of_nat j) u v
      = dual (VB (S j) false) (DG1 (S j) u 0) .+ dual (VB (S j) true) (DG1 (S j) u 1).
  Proof.
    intros j u v Hj. unfold DistillG.
    replace (Z.of_nat (S j) =? Z.of_nat j)%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
    replace ((Z.of_nat (S j) =? Z.of_nat j + 1) && (1 <=? Z.of_nat (S j)) && (Z.of_nat (S j) <? Z.of_nat n))%Z with true
      by (symmetry; apply andb_true_iff; split; [apply andb_true_iff; split; [apply Z.eqb_eq | apply Z.leb_le] | apply Z.ltb_lt]; lia).
    rewrite Nat2Z.id. reflexivity.
  Qed.

  (** For the integers of a store: k = k' + 1 ≥ n gives 0. **)
  Lemma DistillG_third_out : forall z z' u v, z = (z' + 1)%Z -> (Z.of_nat n <= z)%Z -> DistillG z z' u v = Zero.
  Proof.
    intros z z' u v Hz Hn'. unfold DistillG.
    replace (z =? z')%Z with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
    replace (z <? Z.of_nat n)%Z with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite andb_false_r. reflexivity.
  Qed.

  (** ** The identities of Appendix B.3 **)

  (** Branch-Accum over the bilateral test of attempt j < n:
      ∑_{u,v} T_{j,uv}† Distill^good(j, j, u, v) T_{j,uv} = Good_j + Rej_j ⊗ Pass^good_{>j}. **)
  Lemma test_step : forall j, j < n ->
      NEST j (DG1 j 0 0) (DG1 j 0 1) (DG1 j 1 0) (DG1 j 1 1) = TG (n - j) j.
  Proof.
    intros j Hj. unfold DG1. cbn [Z.eqb Pos.eqb].
    destruct (blocks_of_test j ltac:(lia)) as (E1 & E2 & E3 & E4 & E5 & E6).
    unfold NEST, d. rewrite E1, E2, E3, E4, E5, E6.
    assert (HT : commutes_at n j (Pgood j)) by (apply TG_comm; lia).
    replace (Pgood j) with (blk j (I (2 ^ 4)) × Pgood j)
      by (rewrite blk_id by lia; apply Mmult_1_l; apply WF_TG).
    rewrite !dual_plus.
    repeat rewrite (dual_blk_R n j _ _ (Pgood j) HT) by auto with wf_db.
    repeat rewrite dual_blk.
    replace (n - j) with (S (n - S j)) by lia. rewrite TG_S. fold (Pgood j).
    rewrite <- kraus_good, <- kraus_rej, !blk_plus, Mmult_plus_distr_r. unfold chain.
    apply plus_rearr.
  Qed.

  (** Step I: the four branches of the test of attempt 0 add up to
      E_n^good. **)
  Lemma init_step :
      NEST 0 (DistillG 0 0 0 0) (DistillG 0 0 0 1) (DistillG 0 0 1 0) (DistillG 0 0 1 1) = Egood.
  Proof.
    change (DistillG 0 0) with (DistillG (Z.of_nat 0) (Z.of_nat 0)). rewrite !DistillG_diag by lia.
    pose proof (test_step 0 ltac:(lia)) as H. rewrite Nat.sub_0_r in H. exact H.
  Qed.

  (** Alice's retry from attempt k: her two branches add up to
      Pass^good_{>k} (identity (63) with (62) at attempt k + 1), and to 0
      when k + 1 = n. **)
  Lemma retry_step : forall k w0, k < n ->
      dual (pad_ctrl (d n) (cellpos (S k) 0) (cellpos (S k) 2) σx)
        (dual (pad_u (d n) (cellpos (S k) 2) ∣0⟩⟨0∣) (DistillG (Z.of_nat (S k)) (Z.of_nat k) 0 w0))
      .+ (dual (pad_ctrl (d n) (cellpos (S k) 0) (cellpos (S k) 2) σx)
            (dual (pad_u (d n) (cellpos (S k) 2) ∣1⟩⟨1∣) (DistillG (Z.of_nat (S k)) (Z.of_nat k) 1 w0))
      .+ Zero)
      = Pgood k.
  Proof.
    intros k w0 Hk. destruct (Nat.lt_ge_cases (S k) n) as [Hlt | Hge].
    - rewrite !DistillG_third by exact Hlt. unfold VB. cbn [bool_to_matrix].
      unfold d. rewrite <- !(dual_dual n). rewrite Mplus_0_r, <- !dual_plus.
      unfold Pgood. rewrite <- (test_step (S k) Hlt). unfold NEST, d. reflexivity.
    - rewrite !(DistillG_third_out (Z.of_nat (S k)) (Z.of_nat k)) by lia.
      unfold d. rewrite !dual_zero', !Mplus_0_l.
      unfold Pgood. replace (n - S k) with 0 by lia. reflexivity.
  Qed.

  (** Bob's retry at (k + 1, k): his two branches add up to
      Distill^good(k + 1, k, m_A, m_B) (the third case). **)
  Lemma retryB_step : forall k u0 w0, S k < n ->
      dual (pad_ctrl (d n) (cellpos (S k) 1) (cellpos (S k) 3) σx)
        (dual (pad_u (d n) (cellpos (S k) 3) ∣0⟩⟨0∣) (DistillG (Z.of_nat (S k)) (Z.of_nat (S k)) u0 0))
      .+ (dual (pad_ctrl (d n) (cellpos (S k) 1) (cellpos (S k) 3) σx)
            (dual (pad_u (d n) (cellpos (S k) 3) ∣1⟩⟨1∣) (DistillG (Z.of_nat (S k)) (Z.of_nat (S k)) u0 1))
      .+ Zero)
      = DistillG (Z.of_nat (S k)) (Z.of_nat k) u0 w0.
  Proof.
    intros k u0 w0 Hk. rewrite DistillG_third by exact Hk. rewrite !DistillG_diag by lia.
    unfold VB. cbn [bool_to_matrix]. unfold d. rewrite <- !(dual_dual n). rewrite Mplus_0_r. reflexivity.
  Qed.

  (** ** The denotations of the branch sums **)

  (** Reduce a denotation: the register positions of attempt 0 (or k + 1)
      and the outcome indices. **)
  Ltac zlits :=
    repeat first [ rewrite (proj2 (Z.leb_le 0 0) ltac:(lia)) | rewrite (proj2 (Z.ltb_lt 0 2) ltac:(lia))
                 | rewrite (proj2 (Z.leb_le 0 1) ltac:(lia)) | rewrite (proj2 (Z.ltb_lt 1 2) ltac:(lia)) ].

  Ltac reduce_g :=
    cbn; rewrite ?(n_pos n Hn); zlits; cbn; change (PosDef.Pos.to_nat 1) with 1; cbn; zlits; cbn;
    repeat rewrite (proj2 (Nat.eqb_neq (cellpos _ _) (cellpos _ _))) by (unfold cellpos; lia); cbn; zlits; cbn.

  Ltac reduce_gk k :=
    cbn; replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia; rewrite ?Nat2Z.id;
    replace (S k <=? n) with true by (symmetry; apply Nat.leb_le; lia);
    zlits; cbn; change (PosDef.Pos.to_nat 1) with 1; cbn; zlits; cbn;
    repeat rewrite (proj2 (Nat.eqb_neq (cellpos _ _) (cellpos _ _))) by (unfold cellpos; lia); cbn; zlits; cbn;
    try change (Z.pos (PosDef.Pos.of_succ_nat k)) with (Z.of_nat (S k)).

  (** Step I: the four branch preconditions add up to E_n^good. **)
  Lemma denote_init : forall s, qpred_denote (Sig n) s (qsum (map fst (four n good_op))) = Some Egood.
  Proof. intro s. reduce_g. f_equal. rewrite NEST_sum. exact init_step. Qed.

  Lemma sum_effect_good : is_qpred (Sig n) (qsum (map fst (four n good_op))).
  Proof. intros s M HM. rewrite denote_init in HM. injection HM as <-. apply TG_effect. Qed.

  Lemma pre_to_sum_good : good_pre ⊨[Sig n] mk_assertion f_true (qsum (map fst (four n good_op))).
  Proof.
    split; [| split].
    - intros s Hs. exact Hs.
    - intros s _. split; intros _; eexists; [apply denote_init | reflexivity].
    - intros s X Y _ HX HY. cbn in HX. injection HX as <-. rewrite denote_init in HY. injection HY as <-.
      apply lowner_refl.
  Qed.

  (** Alice's retry from attempt k = k_A = k_B, with Bob's outcome w0. **)
  Lemma denote_retryA : forall s k w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n ->
      qpred_denote (Sig n) s (qsum (map fst (twoR_AB n good_op))) = Some (Pgood k).
  Proof.
    intros s k w0 EkA EkB EmB Hk. cbn. rewrite EkA, EkB, EmB. reduce_gk k. f_equal. apply retry_step. exact Hk.
  Qed.

  (** The quantum parts of the c_BA rendezvous are those of the c_AB one. **)
  Lemma denote_retryA_BA : forall s k w0,
      s kA = v_int (Z.of_nat k) -> s kB = v_int (Z.of_nat k) -> s mB = v_int w0 -> k < n ->
      qpred_denote (Sig n) s (qsum (map fst (twoR_BA n good_op))) = Some (Pgood k).
  Proof. intros s k w0 EkA EkB EmB Hk. exact (denote_retryA s k w0 EkA EkB EmB Hk). Qed.

  (** Bob's retry at (k + 1, k), with Alice's outcome u0. **)
  Lemma denote_retryB : forall s k u0 w0,
      s kA = v_int (Z.of_nat (S k)) -> s kB = v_int (Z.of_nat k) -> s mA = v_int u0 -> S k < n ->
      qpred_denote (Sig n) s (qsum (map fst (twoRB n good_op))) = Some (DistillG (Z.of_nat (S k)) (Z.of_nat k) u0 w0).
  Proof.
    intros s k u0 w0 EkA EkB EmA Hk. cbn. rewrite EkA, EkB, EmA. reduce_gk k. f_equal. apply retryB_step. exact Hk.
  Qed.

  (** ** The entailments the derivation assumes **)

  (** Alice's retry starts from Distill^good(k, k, m_A, m_B) with
      m_A ≠ m_B, which is Pass^good_{>k}. **)
  Lemma retryA_AB_pre_good :
      assertion_restrict (assertion_restrict (A2_AB n good_op) bA) (b_not eqA)
      ⊨[Sig n] mk_assertion (phiR_AB n good_op) (qsum (map fst (twoR_AB n good_op))).
  Proof.
    split; [| split].
    - exact (retryA_AB_cl n Hn good_op).
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY.
      destruct (retryA_AB_facts n Hn good_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k.
      rewrite Ek in EkA, EkB. assert (Hk : k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_retryA s k w0) in HY by assumption. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      rewrite DistillG_diag by exact Hk. unfold DG1.
      replace (u0 =? w0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hne). apply lowner_refl.
  Qed.

  (** Assert-Eq: at k_A = n the predicate is 0. **)
  Lemma retryA_AB_eq_good : PostR_AB_acc n good_op ≡V[Sig n] PostR_AB_lt n good_op.
  Proof.
    intros s ρ _. rewrite !expectation_eq. cbn [classical_part quantum_part PostR_AB_acc PostR_AB_lt].
    rewrite (holds_and n).
    destruct (formula_holds (Sig n) s (fdisj (map snd (twoR_AB n good_op)))) eqn:E1; [| reflexivity].
    destruct (formula_holds (Sig n) s (ltn n kA)) eqn:E2; [reflexivity |].
    cbn [andb].
    destruct (PostR_AB_out n good_op s E1 E2) as (zk & zk' & u & v & EkA & EkB & Hs & Hn' & EmA & EmB).
    cbn. rewrite EkA, EkB, EmA, EmB. cbn.
    rewrite DistillG_third_out by assumption. rewrite Mmult_0_l, trace_Zero. reflexivity.
  Qed.

  (** Bob's retry starts from Distill^good(k + 1, k, m_A, m_B), the sum
      of its two branch preconditions. **)
  Lemma retryB_AB_pre_good :
      assertion_restrict (assertion_restrict (A4_AB n good_op) bB) (b_not eqB)
      ⊨[Sig n] mk_assertion (phiRB n good_op) (qsum (map fst (twoRB n good_op))).
  Proof.
    split; [| split].
    - exact (retryB_AB_cl n Hn good_op).
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY.
      destruct (retryB_AB_facts n Hn good_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k.
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      assert (Hk : S k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_retryB s k u0 w0) in HY by assumption. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      apply lowner_refl.
  Qed.

  (** The same in the c_BA rendezvous. **)
  Lemma retryA_BA_pre_good :
      assertion_restrict (assertion_restrict (A2_BA n good_op) bA) (b_not eqA)
      ⊨[Sig n] mk_assertion (phiR_BA n good_op) (qsum (map fst (twoR_BA n good_op))).
  Proof.
    split; [| split].
    - exact (retryA_BA_cl n Hn good_op).
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY.
      destruct (retryA_BA_facts n Hn good_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw & Hne).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k.
      rewrite Ek in EkA, EkB. assert (Hk : k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_retryA_BA s k w0) in HY by assumption. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      rewrite DistillG_diag by exact Hk. unfold DG1.
      replace (u0 =? w0)%Z with false by (symmetry; apply Z.eqb_neq; exact Hne). apply lowner_refl.
  Qed.

  Lemma retryA_BA_eq_good : PostR_BA_acc n good_op ≡V[Sig n] PostR_BA_lt n good_op.
  Proof.
    intros s ρ _. rewrite !expectation_eq. cbn [classical_part quantum_part PostR_BA_acc PostR_BA_lt].
    rewrite (holds_and n).
    destruct (formula_holds (Sig n) s (fdisj (map snd (twoR_BA n good_op)))) eqn:E1; [| reflexivity].
    destruct (formula_holds (Sig n) s (ltn n kA)) eqn:E2; [reflexivity |].
    cbn [andb].
    destruct (PostR_BA_out n good_op s E1 E2) as (zk & zk' & u & v & EkA & EkB & Hs & Hn' & EmA & EmB).
    cbn. rewrite EkA, EkB, EmA, EmB. cbn.
    rewrite DistillG_third_out by assumption. rewrite Mmult_0_l, trace_Zero. reflexivity.
  Qed.

  Lemma retryB_BA_pre_good :
      assertion_restrict (assertion_restrict (A4_BA n good_op) bB) (b_not eqB)
      ⊨[Sig n] mk_assertion (phiRB n good_op) (qsum (map fst (twoRB n good_op))).
  Proof.
    split; [| split].
    - exact (retryB_BA_cl n Hn good_op).
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY.
      destruct (retryB_BA_facts n Hn good_op s Hs) as (zk & u0 & w0 & EkA & EkB & Hz0 & Hzn & EmA & EmB & Hu & Hw).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k.
      rewrite Ek in EkA, EkB. replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) in EkA by lia.
      assert (Hk : S k < n) by lia.
      cbn [quantum_part] in HY. rewrite (denote_retryB s k u0 w0) in HY by assumption. injection HY as <-.
      cbn in HX. rewrite EkA, EkB, EmA, EmB in HX. cbn in HX. injection HX as <-.
      apply lowner_refl.
  Qed.

  (** ** Exit **)

  (** On a_c[k], b_c[k] the general |β00⟩ is the block |β00⟩⟨β00| ⊗ I. **)
  Lemma bell00_blk : forall j, j <= n -> bell00_at D (cellpos j 0) (cellpos j 1) = blk j B00.
  Proof.
    intros j Hj. unfold bell00_at, cellpos.
    rewrite !(padu_blk n j 0), !(padu_blk n j 1) by (lia || auto with wf_db).
    rewrite !blk_mult, <- !blk_plus, <- blk_scale. rewrite <- bell00_loc. reflexivity.
  Qed.

  (** (θ ∧ TERM, C^good) ⊨ (Acc_n, |β00⟩_{a_c[k_A] b_c[k_B]}): both parties
      have accepted attempt k = k_A = k_B, so the outcomes agree and C^good
      is |β00⟩ on a_c[k], b_c[k]. **)
  Lemma exit_good : mk_assertion (f_and (theta n) (term_formula distill)) (Cq n good_op) ⊨[Sig n] good_post.
  Proof.
    split; [| split].
    - exact (exit_cl n).
    - intros s _. split; intros _; eexists; reflexivity.
    - intros s X Y Hs HX HY. destruct (exit_facts n Hn s Hs) as (zk & u0 & EkA & EkB & Hz0 & Hzn & EmA & EmB).
      set (k := Z.to_nat zk). assert (Ek : zk = Z.of_nat k) by (unfold k; rewrite Z2Nat.id; lia). clearbody k.
      rewrite Ek in EkA, EkB, Hzn.
      cbn in HX, HY. rewrite EkA, EkB, EmA, EmB in HX. rewrite EkA, EkB in HY. cbn in HX, HY.
      injection HX as <-.
      unfold post_op in HY. cbn [nth val_index] in HY. rewrite Nat2Z.id in HY.
      unfold pos in HY. cbn [aC bC aT bT Nat.eqb] in HY.
      replace (k <=? n) with true in HY by (symmetry; apply Nat.leb_le; lia).
      injection HY as <-.
      rewrite DistillG_diag by lia. unfold DG1. rewrite Z.eqb_refl.
      unfold d. rewrite bell00_blk by lia. apply lowner_refl.
  Qed.

  (** ****************************************************************** **)
  (** * Part 4 — The derivation                                          **)
  (** ****************************************************************** **)

  (** The derivation of Distillation.v, Part 6, with C = Distill^good. **)
  Lemma good_derivable_tot : Sig n ⊢ Tot {{ good_pre }} distill {{ good_post }}.
  Proof.
    apply (derivable_tot n Hn good_op good_sym_effect good_pre good_post);
      first [ exact post_wf_good | exact pre_to_sum_good | exact sum_effect_good
            | exact retryA_AB_pre_good | exact retryA_AB_eq_good | exact retryB_AB_pre_good
            | exact retryA_BA_pre_good | exact retryA_BA_eq_good | exact retryB_BA_pre_good | exact exit_good ].
  Qed.

  (** ****************************************************************** **)
  (** * Part 5 — Theorem 6.3, second triple, by soundness                 **)
  (** ****************************************************************** **)

  (** Theorem 6.3 (second triple), by Theorem 5.1 (2): from E_n^good,
      every computation terminates with probability one, and the mass of
      E_n^good is found in branches where both parties accept the same
      attempt k < n with the control pair a_c[k], b_c[k] in |β00⟩. **)
  Theorem distillation_good : Sig n ⊨ₜ {{ good_pre }} distill {{ good_post }}.
  Proof.
    exact (soundness_tot (d n) (Sig n) (dist_wf_interp n Hn) (dist_standard_rels n) good_pre good_post distill
             (dist_well_formed n Hn) (dist_separated n Hn) good_derivable_tot).
  Qed.

End Good.
