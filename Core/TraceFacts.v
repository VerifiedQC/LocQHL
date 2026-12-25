(** * TraceFacts — matrix and trace facts behind the soundness proof.

    Soundness compares expectations tr(⟦A⟧_σ ρ).  Everything it needs of
    linear algebra is collected here:

      0 ⊑ A,  ρ a state       ⟹  0 ≤ tr(A ρ)             [psd_trace_nonneg]
      A ⊑ B,  ρ a state       ⟹  tr(A ρ) ≤ tr(B ρ)       [lowner_trace_mono]
      tr(K† A K ρ) = tr(A K ρ K†)                          [trace_dual]
      ∑_m tr(M_m ρ M_m†) = tr(ρ) for a complete measurement [trace_meas_sum]
      the Kraus operators of q := |0⟩ are complete           [init_kraus_complete]
      legitimacy of states is closed under every action      [qstate_ok_*]
      commuting Kraus operators give commuting actions       [super_comm]
**)

From Stdlib Require Import Reals.Reals Lra Lia Lists.List.
From QuantumLib Require Import Matrix Quantum Pad RowColOps VecSet Eigenvectors.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics Assertions.
Import ListNotations.

Local Open Scope R_scope.
Local Open Scope matrix_scope.

(** ** Real parts of complex sums **)

Lemma fst_Cplus : forall a b : C, fst (a + b)%C = (fst a + fst b)%R.
Proof. intros [x1 y1] [x2 y2]. reflexivity. Qed.

Lemma fst_Cn1_mult : forall z : C, fst ((- C1)%C * z)%C = (- fst z)%R.
Proof. intros [x y]. simpl. lra. Qed.

(** ** The bridge from the Löwner order to traces **)

Lemma psd_diag_entry : forall {n} (A : Square n) (i : nat),
    positive_semidefinite A -> (i < n)%nat -> 0 <= fst (A i i).
Proof.
  intros n A i HA Hi.
  rewrite (get_entry_with_e_i A i i Hi Hi).
  apply Rge_le, HA, WF_e_i.
Qed.

Lemma trace_mult_diag : forall {n} (M D : Square n),
    (forall i j, i <> j -> D i j = C0) ->
    trace (M × D) = big_sum (fun i => (M i i * D i i)%C) n.
Proof.
  intros n M D HD. unfold trace, Mmult.
  apply big_sum_eq_bounded; intros i Hi.
  apply big_sum_unique.
  exists i. split; [exact Hi | split; [reflexivity |]].
  intros j _ Hne. rewrite HD; [lca | auto].
Qed.

(** tr(A ρ) ≥ 0 for A positive and ρ a genuine state: diagonalise ρ. **)
Lemma psd_trace_nonneg : forall {n} (A ρ : Square n),
    positive_semidefinite A ->
    WF_Matrix ρ -> hermitian ρ -> positive_semidefinite ρ ->
    0 <= fst (trace (A × ρ)).
Proof.
  intros n A ρ HA HWF Hherm Hρ.
  assert (Hnorm : (ρ† × ρ) = (ρ × ρ†)) by (rewrite Hherm; reflexivity).
  destruct (@Spectral_Theorem n ρ HWF Hnorm) as [U [HU HD]].
  set (D := (U† × ρ × U)) in *.
  pose proof (proj1 HU) as HUwf.
  assert (HDherm : hermitian D).
  { unfold D.
    replace (U† × ρ × U) with (U† × ρ × (U†)†)
      by (rewrite adjoint_involutive; reflexivity).
    apply unit_conj_hermitian; auto using adjoint_unitary. }
  assert (HDpsd : positive_semidefinite D).
  { unfold D. apply positive_semidefinite_unitary_conj; auto. }
  destruct (pos_semi_def_diag_implies_nonneg D HD HDherm HDpsd) as [HDwf HDnn].
  assert (HUflip : (U × U†) = I n)
    by (apply Minv_flip; auto with wf_db; apply (proj2 HU)).
  assert (Hρeq : ρ = (U × D × U†)).
  { unfold D. rewrite <- !Mmult_assoc. rewrite HUflip.
    rewrite Mmult_1_l; auto. rewrite Mmult_assoc, HUflip.
    rewrite Mmult_1_r; auto. }
  rewrite Hρeq.
  replace (A × (U × D × U†)) with ((A × U × D) × U†)
    by (rewrite !Mmult_assoc; reflexivity).
  rewrite trace_mmult_comm.
  replace (U† × (A × U × D)) with ((U† × A × U) × D)
    by (rewrite !Mmult_assoc; reflexivity).
  rewrite (trace_mult_diag _ D (proj2 HD)).
  apply big_sum_ge_0. intro i.
  destruct (HDnn i i) as [HRe HIm]. unfold Re, Im in HRe, HIm.
  bdestruct (i <? n)%nat.
  - assert (HAii : 0 <= fst ((U† × A × U) i i)).
    { apply psd_diag_entry; auto.
      apply positive_semidefinite_unitary_conj; auto. }
    unfold Cmult; simpl.
    rewrite HIm, Rmult_0_r, Rminus_0_r.
    apply Rmult_le_pos; [exact HAii | lra].
  - rewrite (HDwf i i); [| left; lia].
    rewrite Cmult_0_r. simpl. lra.
Qed.

Lemma lowner_trace_mono : forall {n} (A B ρ : Square n),
    A ⊑ B ->
    WF_Matrix ρ -> hermitian ρ -> positive_semidefinite ρ ->
    fst (trace (A × ρ)) <= fst (trace (B × ρ)).
Proof.
  intros n A B ρ Hle HWF Hherm Hρ. unfold lowner in Hle.
  pose proof (psd_trace_nonneg _ _ Hle HWF Hherm Hρ) as H0.
  rewrite Mmult_plus_distr_r, Mscale_mult_dist_l in H0.
  rewrite trace_plus_dist, trace_mult_dist in H0.
  rewrite fst_Cplus, fst_Cn1_mult in H0. lra.
Qed.

(** The same facts for legitimate states ([qstate_ok]). **)

Lemma qstate_ok_WF : forall {dim} (ρ : qstate dim), qstate_ok ρ -> WF_Matrix ρ.
Proof. intros dim ρ H; apply H. Qed.

Lemma qstate_ok_herm : forall {dim} (ρ : qstate dim), qstate_ok ρ -> hermitian ρ.
Proof. intros dim ρ H; apply H. Qed.

Lemma qstate_ok_psd : forall {dim} (ρ : qstate dim), qstate_ok ρ -> positive_semidefinite ρ.
Proof. intros dim ρ H; apply H. Qed.

Lemma psd_trace_nonneg_ok : forall {dim} (A : Square (2 ^ dim)) (ρ : qstate dim),
    positive_semidefinite A -> qstate_ok ρ -> 0 <= fst (trace (A × ρ)).
Proof.
  intros dim A ρ HA (HWF & Hh & Hp & _). apply psd_trace_nonneg; assumption.
Qed.

Lemma lowner_trace_mono_ok : forall {dim} (A B : Square (2 ^ dim)) (ρ : qstate dim),
    A ⊑ B -> qstate_ok ρ -> fst (trace (A × ρ)) <= fst (trace (B × ρ)).
Proof.
  intros dim A B ρ Hle (HWF & Hh & Hp & _). apply lowner_trace_mono; assumption.
Qed.

(** tr(ρ) ≥ 0 for a legitimate state. **)
Lemma trace_nonneg_ok : forall {dim} (ρ : qstate dim), qstate_ok ρ -> 0 <= fst (trace ρ).
Proof.
  intros dim ρ (HWF & _ & Hp & _). unfold trace.
  apply big_sum_ge_0. intro i.
  bdestruct (i <? 2 ^ dim)%nat.
  - apply psd_diag_entry; assumption.
  - rewrite HWF; [simpl; lra | left; lia].
Qed.

(** An effect has expectation between 0 and tr(ρ). **)
Lemma effect_trace_bounds : forall {dim} (X : Square (2 ^ dim)) (ρ : qstate dim),
    is_effect X -> qstate_ok ρ ->
    0 <= fst (trace (X × ρ)) /\ fst (trace (X × ρ)) <= fst (trace ρ).
Proof.
  intros dim X ρ (Hpsd & Hle) Hok. split.
  - apply psd_trace_nonneg_ok; assumption.
  - pose proof (lowner_trace_mono_ok _ _ _ Hle Hok) as H.
    rewrite Mmult_1_l in H; [exact H | apply Hok].
Qed.

(** ** Closure of state legitimacy under conjugation **)

Lemma super_WF : forall {n} (K ρ : Square n),
    WF_Matrix K -> WF_Matrix ρ -> WF_Matrix (super K ρ).
Proof. intros. unfold super. auto with wf_db. Qed.

Lemma super_hermitian : forall {n} (K ρ : Square n),
    hermitian ρ -> hermitian (super K ρ).
Proof.
  intros n K ρ Hρ. unfold super, hermitian.
  rewrite !Mmult_adjoint, adjoint_involutive, Hρ, Mmult_assoc.
  reflexivity.
Qed.

Lemma super_psd : forall {n} (K ρ : Square n),
    WF_Matrix K -> positive_semidefinite ρ -> positive_semidefinite (super K ρ).
Proof.
  intros n K ρ HK Hρ. unfold positive_semidefinite, super in *.
  intros z Hz.
  replace ((z† × (K × ρ × K†) × z)) with (((K† × z)† × ρ × (K† × z)))
    by (rewrite Mmult_adjoint, adjoint_involutive, !Mmult_assoc; reflexivity).
  apply Hρ. auto with wf_db.
Qed.

Lemma hermitian_plus : forall {n} (A B : Square n),
    hermitian A -> hermitian B -> hermitian (A .+ B).
Proof.
  intros n A B HA HB. unfold hermitian.
  rewrite Mplus_adjoint, HA, HB. reflexivity.
Qed.

Lemma psd_plus : forall {n} (A B : Square n),
    positive_semidefinite A -> positive_semidefinite B ->
    positive_semidefinite (A .+ B).
Proof.
  intros n A B HA HB. unfold positive_semidefinite in *.
  intros z Hz.
  replace ((z† × (A .+ B) × z)) with ((z† × A × z .+ z† × B × z))
    by (rewrite Mmult_plus_distr_l, Mmult_plus_distr_r; reflexivity).
  specialize (HA z Hz). specialize (HB z Hz).
  unfold Mplus. rewrite fst_Cplus. lra.
Qed.

Lemma psd_zero : forall {n}, positive_semidefinite (@Zero n n).
Proof.
  intros n z Hz. rewrite Mmult_0_r, Mmult_0_l. simpl. lra.
Qed.

Lemma psd_adjoint_mult : forall {n} (K : Square n), positive_semidefinite (K† × K).
Proof.
  intros n K.
  rewrite <- (adjoint_involutive _ _ K) at 2.
  apply positive_semidefinite_AAadjoint.
Qed.

(** ** Traces of conjugations **)

(** tr(K ρ K†) = tr(K†K ρ) **)
Lemma trace_super : forall {n} (K ρ : Square n),
    trace (super K ρ) = trace (K† × K × ρ).
Proof.
  intros n K ρ. unfold super.
  rewrite trace_mmult_comm, <- Mmult_assoc. reflexivity.
Qed.

(** tr((K† A K) ρ) = tr(A (K ρ K†)): the dual action is adjoint to the action. **)
Lemma trace_dual : forall {dim} (K A ρ : Square (2 ^ dim)),
    trace (dual K A × ρ) = trace (A × super K ρ).
Proof.
  intros dim K A ρ. unfold dual, super.
  rewrite !Mmult_assoc. rewrite trace_mmult_comm. rewrite !Mmult_assoc.
  reflexivity.
Qed.

Lemma super_plus : forall {n} (K : Square n) (ρ1 ρ2 : Square n),
    super K (ρ1 .+ ρ2) = super K ρ1 .+ super K ρ2.
Proof.
  intros n K ρ1 ρ2. unfold super.
  rewrite Mmult_plus_distr_l, Mmult_plus_distr_r. reflexivity.
Qed.

(** Commuting Kraus operators give commuting actions. **)
Lemma super_comm : forall {n} (K K' : Square n) (ρ : Square n),
    K × K' = K' × K -> super K (super K' ρ) = super K' (super K ρ).
Proof.
  intros n K K' ρ Hc. unfold super.
  assert (Hadj : K'† × K† = K† × K'†).
  { rewrite <- !Mmult_adjoint. rewrite Hc. reflexivity. }
  rewrite <- !Mmult_assoc. rewrite Hc.
  rewrite (Mmult_assoc (K' × K × ρ) (K'†) (K†)). rewrite Hadj.
  rewrite <- Mmult_assoc. reflexivity.
Qed.

(** ** Unitary evolution **)

Lemma trace_super_unitary : forall {n} (U ρ : Square n),
    WF_Unitary U -> WF_Matrix ρ -> trace (super U ρ) = trace ρ.
Proof.
  intros n U ρ (HWF & HU) Hρ.
  rewrite trace_super, HU, Mmult_1_l; [reflexivity | exact Hρ].
Qed.

Lemma qstate_ok_super : forall {dim} (K : Square (2 ^ dim)) (ρ : qstate dim),
    WF_Matrix K -> K† × K ⊑ I (2 ^ dim) -> qstate_ok ρ -> qstate_ok (super K ρ).
Proof.
  intros dim K ρ HK Hle Hok. pose proof Hok as (HWF & Hh & Hp & Htr).
  split; [| split; [| split]].
  - apply super_WF; assumption.
  - apply super_hermitian; assumption.
  - apply super_psd; assumption.
  - rewrite trace_super.
    pose proof (lowner_trace_mono_ok _ _ _ Hle Hok) as H.
    rewrite Mmult_1_l in H; [lra | exact HWF].
Qed.

Lemma unitary_le_I : forall {n} (U : Square n), WF_Unitary U -> U† × U ⊑ I n.
Proof.
  intros n U (HWF & HU). unfold lowner. rewrite HU.
  replace (I n .+ (- C1) .* I n) with (@Zero n n).
  - apply psd_zero.
  - prep_matrix_equality. unfold Mplus, scale, I. destruct (x =? y); simpl; lca.
Qed.

Lemma qstate_ok_unitary : forall {dim} (U : Square (2 ^ dim)) (ρ : qstate dim),
    WF_Unitary U -> qstate_ok ρ -> qstate_ok (super U ρ).
Proof.
  intros dim U ρ HU Hok. apply qstate_ok_super; [apply HU | apply unitary_le_I; exact HU | exact Hok].
Qed.

(** ** Initialization **)

Lemma WF_init_kraus : forall dim p n, WF_Matrix (@init_kraus dim p n).
Proof.
  intros dim p [| n]; unfold init_kraus; apply WF_pad_u; auto with wf_db.
Qed.

Lemma pad_u_adjoint : forall dim p (A : Square 2),
    (pad_u dim p A)† = pad_u dim p (A†).
Proof.
  intros dim p A. unfold pad_u, pad.
  destruct (p + 1 <=? dim)%nat; simpl.
  - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq. reflexivity.
  - apply zero_adjoint_eq.
Qed.

Lemma pad_u_plus : forall dim p (A B : Square 2),
    pad_u dim p A .+ pad_u dim p B = pad_u dim p (A .+ B).
Proof.
  intros dim p A B. unfold pad_u, pad.
  destruct (p + 1 <=? dim)%nat; simpl.
  - restore_dims. rewrite kron_plus_distr_l, kron_plus_distr_r. reflexivity.
  - apply Mplus_0_l.
Qed.

Lemma init_kraus_complete : forall dim p,
    (p < dim)%nat ->
    (@init_kraus dim p 0)† × init_kraus p 0 .+ (@init_kraus dim p 1)† × init_kraus p 1
    = I (2 ^ dim).
Proof.
  intros dim p Hp. unfold init_kraus.
  rewrite !pad_u_adjoint, <- !pad_u_mmult; auto with wf_db.
  rewrite pad_u_plus.
  replace ((∣0⟩⟨0∣)† × ∣0⟩⟨0∣ .+ (∣0⟩⟨1∣)† × ∣0⟩⟨1∣) with (I 2).
  - unfold pad_u. apply pad_id. exact Hp.
  - solve_matrix.
Qed.

Lemma trace_init : forall {dim} p (ρ : qstate dim),
    (p < dim)%nat -> WF_Matrix ρ -> trace (apply_init p ρ) = trace ρ.
Proof.
  intros dim p ρ Hp HWF. unfold apply_init.
  rewrite trace_plus_dist, !trace_super.
  rewrite <- trace_plus_dist, <- Mmult_plus_distr_r.
  rewrite init_kraus_complete; [| exact Hp].
  rewrite Mmult_1_l; [reflexivity | exact HWF].
Qed.

Lemma qstate_ok_init : forall {dim} p (ρ : qstate dim),
    (p < dim)%nat -> qstate_ok ρ -> qstate_ok (apply_init p ρ).
Proof.
  intros dim p ρ Hp Hok. pose proof Hok as (HWF & Hh & Hps & Htr).
  split; [| split; [| split]].
  - unfold apply_init. apply WF_plus; apply super_WF; auto using WF_init_kraus.
  - unfold apply_init. apply hermitian_plus; apply super_hermitian; assumption.
  - unfold apply_init. apply psd_plus; apply super_psd; auto using WF_init_kraus.
  - rewrite trace_init; assumption.
Qed.

(** ** Measurement **)

Definition meas_sum {dim} (M : measurement dim) (l : list nat) : Square (2 ^ dim) :=
  fold_right (fun m acc => (m_op M m) † × m_op M m .+ acc) Zero l.

Lemma meas_sum_app : forall {dim} (M : measurement dim) l1 l2,
    meas_sum M (l1 ++ l2) = meas_sum M l1 .+ meas_sum M l2.
Proof.
  intros dim M l1 l2. induction l1 as [| m l1 IH]; simpl.
  - rewrite Mplus_0_l. reflexivity.
  - unfold meas_sum in *. simpl. rewrite IH, Mplus_assoc. reflexivity.
Qed.

Lemma meas_sum_psd : forall {dim} (M : measurement dim) l, positive_semidefinite (meas_sum M l).
Proof.
  intros dim M l. induction l as [| m l IH]; simpl.
  - apply psd_zero.
  - unfold meas_sum in *. simpl. apply psd_plus; [apply psd_adjoint_mult | exact IH].
Qed.

(** M_m† M_m ⊑ I for every outcome of a complete measurement. **)
Lemma meas_op_le_I : forall {dim} (M : measurement dim) m,
    meas_complete M -> In m (m_outcomes M) ->
    (m_op M m) † × m_op M m ⊑ I (2 ^ dim).
Proof.
  intros dim M m Hc Hm. unfold lowner.
  unfold meas_complete in Hc. fold (meas_sum M (m_outcomes M)) in Hc.
  destruct (in_split _ _ Hm) as (l1 & l2 & Heq).
  rewrite Heq in Hc. rewrite meas_sum_app in Hc.
  replace (I (2 ^ dim) .+ (- C1) .* ((m_op M m) † × m_op M m))
    with (meas_sum M l1 .+ meas_sum M l2).
  - apply psd_plus; apply meas_sum_psd.
  - rewrite <- Hc. unfold meas_sum at 2. simpl. fold (meas_sum M l2).
    prep_matrix_equality. unfold Mplus, scale. lca.
Qed.

Lemma qstate_ok_meas : forall {dim} (M : measurement dim) m (ρ : qstate dim),
    meas_complete M -> WF_Matrix (m_op M m) -> In m (m_outcomes M) ->
    qstate_ok ρ -> qstate_ok (apply_meas M m ρ).
Proof.
  intros dim M m ρ Hc HWF Hm Hok. unfold apply_meas.
  apply qstate_ok_super; [exact HWF | apply meas_op_le_I; assumption | exact Hok].
Qed.

(** ∑_{m ∈ l} tr(M_m ρ M_m†) = tr((∑_{m ∈ l} M_m† M_m) ρ) **)
Lemma trace_meas_fold : forall {dim} (M : measurement dim) (ρ : qstate dim) l,
    fold_right Rplus 0 (map (fun m => fst (trace (apply_meas M m ρ))) l)
    = fst (trace (meas_sum M l × ρ)).
Proof.
  intros dim M ρ l. induction l as [| m l IH]; simpl.
  - unfold meas_sum. simpl. rewrite Mmult_0_l, trace_0_r. reflexivity.
  - rewrite IH. unfold meas_sum. simpl. fold (meas_sum M l).
    rewrite Mmult_plus_distr_r, trace_plus_dist, fst_Cplus.
    unfold apply_meas. rewrite trace_super. reflexivity.
Qed.

(** ∑_{m ∈ T_M} tr(M_m ρ M_m†) = tr(ρ) **)
Lemma trace_meas_sum : forall {dim} (M : measurement dim) (ρ : qstate dim),
    meas_complete M -> WF_Matrix ρ ->
    fold_right Rplus 0 (map (fun m => fst (trace (apply_meas M m ρ))) (m_outcomes M))
    = fst (trace ρ).
Proof.
  intros dim M ρ Hc HWF. rewrite trace_meas_fold.
  unfold meas_complete in Hc. fold (meas_sum M (m_outcomes M)) in Hc.
  rewrite Hc, Mmult_1_l; [reflexivity | exact HWF].
Qed.
