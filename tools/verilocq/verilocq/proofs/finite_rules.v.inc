(* Reusable derivations for the finite exporter, proved with the current Core. *)
Lemma vl_lowner_refl {n} (M : Square n) : M ⊑ M.
Proof.
 unfold lowner. replace (M .+ (- C1) .* M)%M with (@Zero n n) by lma.
 apply psd_zero.
Qed.

Lemma vl_entails_same {n} (S : interp n) (P Q : assertion n) :
 (forall s, holds S s (classical_part P) -> holds S s (classical_part Q)) ->
 (forall s, holds S s (classical_part P) ->
   qpred_denote S s (quantum_part P) = qpred_denote S s (quantum_part Q)) ->
 entails S P Q.
Proof.
 intros HC HQ. split; [exact HC | split].
 - intros s H. unfold defined_in. rewrite (HQ s H). tauto.
 - intros s X Y H HX HY. rewrite (HQ s H), HY in HX.
   inversion HX; subst; apply vl_lowner_refl.
Qed.

Definition vl_total {n} (S : interp n) (Q : assertion n) :=
 forall s, exists X, qpred_denote S s (quantum_part Q) = Some X.

Lemma vl_cond_then {n} (S : interp n) b (T F : assertion n) :
 vl_total S T -> entails S (assertion_restrict (conditional_pre b T F) b) T.
Proof.
 intros HT. apply vl_entails_same.
 - intros s H. cbn [assertion_restrict conditional_pre classical_part holds formula_holds] in H.
   unfold holds in *. cbn [assertion_restrict conditional_pre classical_part formula_holds] in H.
   destruct (evalb S s b); cbn in H; [now rewrite !andb_true_r in H | rewrite andb_false_r in H; discriminate].
 - intros s H. destruct (HT s) as [X HX].
   unfold holds in H. cbn [assertion_restrict conditional_pre classical_part formula_holds] in H.
   destruct (evalb S s b) eqn:E; [|cbn in H; rewrite andb_false_r in H; discriminate].
   cbn [assertion_restrict conditional_pre quantum_part qpred_denote formula_holds].
   rewrite E, HX. cbn. rewrite Mplus_0_r. reflexivity.
Qed.

Lemma vl_cond_else {n} (S : interp n) b (T F : assertion n) :
 vl_total S F -> entails S (assertion_restrict (conditional_pre b T F) (b_not b)) F.
Proof.
 intros HF. apply vl_entails_same.
 - intros s H. unfold holds in *. cbn [assertion_restrict conditional_pre classical_part formula_holds] in H.
   change ((implb (evalb S s b) (formula_holds S s (classical_part T)) &&
     implb (negb (evalb S s b)) (formula_holds S s (classical_part F))) && negb (evalb S s b) = true) in H.
   destruct (evalb S s b); cbn in H; [rewrite andb_false_r in H; discriminate |].
   now rewrite andb_true_r in H.
 - intros s H. destruct (HF s) as [X HX].
   unfold holds in H. cbn [assertion_restrict conditional_pre classical_part formula_holds] in H.
   change ((implb (evalb S s b) (formula_holds S s (classical_part T)) &&
     implb (negb (evalb S s b)) (formula_holds S s (classical_part F))) && negb (evalb S s b) = true) in H.
   destruct (evalb S s b) eqn:E; [cbn in H; rewrite andb_false_r in H; discriminate |].
   cbn [assertion_restrict conditional_pre quantum_part qpred_denote formula_holds].
   rewrite E, HX. cbn. rewrite Mplus_0_l. reflexivity.
Qed.

Lemma vl_wf_subst {n} (S : interp n) Q x t :
 wf_assertion S Q -> wf_assertion S (assertion_subst Q x t).
Proof.
 intros HQ s X H. cbn [assertion_subst quantum_part] in H.
 rewrite qpred_denote_subst in H. exact (HQ _ _ H).
Qed.

Lemma vl_effect_zero {n} : @is_effect n Zero.
Proof.
 split; [apply psd_zero |]. unfold lowner.
 rewrite Mscale_0_r, Mplus_0_r. replace (I (2^n)) with ((I (2^n)) × (I (2^n))†)%M.
 - apply positive_semidefinite_AAadjoint.
 - rewrite id_adjoint_eq, Mmult_1_l by auto with wf_db. reflexivity.
Qed.

Lemma vl_wf_cond {n} (S : interp n) b T F :
 wf_assertion S T -> wf_assertion S F -> wf_assertion S (conditional_pre b T F).
Proof.
 intros HT HF s X H. cbn [conditional_pre quantum_part qpred_denote formula_holds] in H.
 destruct (evalb S s b);
 destruct (qpred_denote S s (quantum_part T)) eqn:ET;
 destruct (qpred_denote S s (quantum_part F)) eqn:EF;
 cbn in H; inversion H; subst; rewrite ?Mplus_0_r, ?Mplus_0_l;
 eauto using vl_effect_zero.
Qed.

Lemma vl_wf_quantitative {n} (S : interp n) Q :
 wf_assertion S Q -> wf_assertion S (quantitative_assertion Q).
Proof.
 intros HQ s X H. cbn [quantitative_assertion quantum_part qpred_denote] in H.
 destruct (formula_holds S s (classical_part Q));
 destruct (qpred_denote S s (quantum_part Q)) eqn:E;
 inversion H; subst; eauto using vl_effect_zero.
Qed.

Lemma vl_quantitative_equiv {n} (S : interp n) Q :
 quantitative_assertion Q ≡V[S] Q.
Proof.
 intros s rho _. rewrite !expectation_eq.
 cbn [quantitative_assertion classical_part quantum_part qpred_denote formula_holds f_true].
 destruct (formula_holds S s (classical_part Q));
 destruct (qpred_denote S s (quantum_part Q));
 rewrite ?Mmult_0_l, ?trace_0_r; reflexivity.
Qed.

Definition vl_measure_before {n} (Q : assertion n) x M qs (k : Z) :=
 mk_assertion (formula_subst (classical_part Q) x (e_int k))
 (q_meas M (e_int k) qs (qpred_subst (quantum_part Q) x (e_int k))).
Definition vl_measure_after {n} (Q : assertion n) x (k : Z) :=
 mk_assertion (f_and (classical_part Q) (f_eq (e_var x) (e_int k))) (quantum_part Q).

Lemma vl_binary_measure_unguarded {n} (S : interp n) (Q : assertion n) x M qs :
 wf_assertion S Q -> wf_assertion S (binary_measure_pre_unguarded Q x M qs) ->
 exclusive S (f_eq (e_var x) (e_int 0)) (f_eq (e_var x) (e_int 1)) ->
 seq_derives S (vl_measure_before Q x M qs 0) (l_meas x M qs) (vl_measure_after Q x 0) ->
 seq_derives S (vl_measure_before Q x M qs 1) (l_meas x M qs) (vl_measure_after Q x 1) ->
 seq_derives S (binary_measure_pre_unguarded Q x M qs) (l_meas x M qs) Q.
Proof.
 intros HQ Hpre Hex H0 H1.
 set (A0 := quantum_part (vl_measure_before Q x M qs 0)).
 set (A1 := quantum_part (vl_measure_before Q x M qs 1)).
 set (p0 := classical_part (vl_measure_after Q x 0)).
 set (p1 := classical_part (vl_measure_after Q x 1)).
 set (phi := classical_part (binary_measure_pre_unguarded Q x M qs)).
 assert (HS : forall s, qpred_denote S s (qsum [A0;A1]) =
                      qpred_denote S s (quantum_part (binary_measure_pre_unguarded Q x M qs))).
 { intro s. change (qpred_denote S s (q_add A0 (q_add A1 q_zero)) = qpred_denote S s (q_add A0 A1)).
   cbn [qpred_denote]. destruct (qpred_denote S s A0); destruct (qpred_denote S s A1);
   cbn; try reflexivity. now rewrite Mplus_0_r. }
 eapply Conseq with (Γ := mk_assertion phi (qsum [A0; A1]))
   (Δ := mk_assertion (fdisj [p0;p1]) (quantum_part Q)).
 - exact HQ.
 - apply vl_entails_same; [auto |]. intros s _. symmetry. apply HS.
 - eapply Branch_Accum with (fam := [(A0,p0); (A1,p1)]).
   + intros Ai pi Hin. cbn in Hin. destruct Hin as [H|[H|H]]; try contradiction; inversion H; subst.
     * eapply Conseq with (Γ := vl_measure_before Q x M qs 0) (Δ := vl_measure_after Q x 0).
       -- exact HQ.
       -- apply vl_entails_same; [|intros; reflexivity].
          intros s HC. unfold holds in *.
          change (formula_holds S s (formula_subst (classical_part Q) x (e_int 0)) &&
                  formula_holds S s (formula_subst (classical_part Q) x (e_int 1)) = true) in HC.
          apply andb_true_iff in HC. exact (proj1 HC).
       -- exact H0.
       -- apply entails_self.
     * eapply Conseq with (Γ := vl_measure_before Q x M qs 1) (Δ := vl_measure_after Q x 1).
       -- exact HQ.
       -- apply vl_entails_same; [|intros; reflexivity].
          intros s HC. unfold holds in *.
          change (formula_holds S s (formula_subst (classical_part Q) x (e_int 0)) &&
                  formula_holds S s (formula_subst (classical_part Q) x (e_int 1)) = true) in HC.
          apply andb_true_iff in HC. exact (proj2 HC).
       -- exact H1.
       -- apply entails_self.
   + intros i j Ai pi Aj pj Hne Hi Hj.
     destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; cbn in Hi,Hj; try discriminate; try congruence;
     inversion Hi; inversion Hj; subst; clear Hi Hj;
     intros s [Hi Hj]; apply (Hex s); unfold holds in *;
     cbn [p0 p1 vl_measure_after classical_part formula_holds] in Hi,Hj;
     apply andb_true_iff in Hi; apply andb_true_iff in Hj;
     split; tauto.
   + intros s X H. rewrite HS in H. exact (Hpre _ _ H).
 - apply vl_entails_same; [|intros; reflexivity].
   intros s H. unfold holds in *.
   cbn [fdisj fold_right p0 p1 vl_measure_after classical_part formula_holds f_false] in H.
   apply orb_true_iff in H. destruct H as [H|H];
   [|rewrite orb_false_r in H]; apply andb_true_iff in H; tauto.
Qed.

Lemma vl_binary_measure {n} (S : interp n) (Q : assertion n) x M qs :
 wf_assertion S Q -> wf_assertion S (binary_measure_pre Q x M qs) ->
 exclusive S (f_eq (e_var x) (e_int 0)) (f_eq (e_var x) (e_int 1)) ->
 seq_derives S (vl_measure_before (quantitative_assertion Q) x M qs 0) (l_meas x M qs) (vl_measure_after (quantitative_assertion Q) x 0) ->
 seq_derives S (vl_measure_before (quantitative_assertion Q) x M qs 1) (l_meas x M qs) (vl_measure_after (quantitative_assertion Q) x 1) ->
 seq_derives S (binary_measure_pre Q x M qs) (l_meas x M qs) Q.
Proof.
 intros HQ HP Hex H0 H1.
 apply (Assert_Eq S (binary_measure_pre Q x M qs) (binary_measure_pre Q x M qs)
   (quantitative_assertion Q) Q (l_meas x M qs)).
 - apply vl_binary_measure_unguarded; eauto using vl_wf_quantitative.
 - intros s rho _; reflexivity.
 - apply vl_quantitative_equiv.
Qed.

Lemma vl_dual_psd {n} (K A : Square (2^n)) :
 WF_Matrix K -> positive_semidefinite A -> positive_semidefinite (dual K A).
Proof.
 intros HK HA. unfold dual. replace (K† × A × K)%M with (super K† A)
  by (unfold super; rewrite adjoint_involutive; reflexivity).
 apply super_psd; auto with wf_db.
Qed.

Lemma vl_binary_effect {n} (K0 K1 A0 A1 : Square (2^n)) :
 WF_Matrix K0 -> WF_Matrix K1 ->
 (K0† × K0 .+ K1† × K1)%M = I (2^n) ->
 is_effect A0 -> is_effect A1 -> is_effect (dual K0 A0 .+ dual K1 A1)%M.
Proof.
 intros HK0 HK1 HC [HA0 HB0] [HA1 HB1]. split.
 - apply psd_plus; apply vl_dual_psd; assumption.
 - unfold lowner in *.
   assert (E : (I (2^n) .+ (-C1) .* (dual K0 A0 .+ dual K1 A1))%M =
      (dual K0 (I (2^n) .+ (-C1) .* A0) .+ dual K1 (I (2^n) .+ (-C1) .* A1))%M).
   { unfold dual. rewrite !Mmult_plus_distr_l, !Mmult_plus_distr_r.
     repeat (rewrite Mscale_mult_dist_l || rewrite Mscale_mult_dist_r).
     rewrite !Mmult_1_r by auto with wf_db. rewrite <- HC. lma. }
   rewrite E. apply psd_plus; apply vl_dual_psd; assumption.
Qed.

Lemma vl_wf_binary_unguarded {n} (S : interp n) Q x M qs :
 wf_interp S -> (forall s, m_count (meas_of S s M qs) = 2%nat) ->
 wf_assertion S Q -> wf_assertion S (binary_measure_pre_unguarded Q x M qs).
Proof.
 intros HI HC HQ s X H.
 pose proof (proj1 (proj2 HI) M (resolve_regs S s qs)) as [HM HW].
 assert (Hcomplete : ((m_op (meas_of S s M qs) 0)† × m_op (meas_of S s M qs) 0 .+
    (m_op (meas_of S s M qs) 1)† × m_op (meas_of S s M qs) 1)%M = I (2^n)).
 { unfold meas_complete, m_outcomes in HM.
   change (fold_right (fun k acc => ((m_op (meas_of S s M qs) k)† × m_op (meas_of S s M qs) k .+ acc)%M)
     Zero (seq 0 (m_count (meas_of S s M qs))) = I (2^n)) in HM.
   rewrite HC in HM. cbn [seq fold_right] in HM. now rewrite Mplus_0_r in HM. }
 cbn [binary_measure_pre_unguarded quantum_part qpred_denote] in H.
 rewrite !qpred_denote_subst in H.
 destruct (qpred_denote S (s ⟪ x ↦ eval S s (e_int 0) ⟫) (quantum_part Q)) eqn:E0;
 destruct (qpred_denote S (s ⟪ x ↦ eval S s (e_int 1) ⟫) (quantum_part Q)) eqn:E1;
 rewrite ?HC in H; cbn [eval eval_expr e_int outcome_index] in H; try discriminate.
 inversion H; subst. apply vl_binary_effect; auto; eapply HQ; eauto.
Qed.

Lemma vl_wf_binary {n} (S : interp n) Q x M qs :
 wf_interp S -> (forall s, m_count (meas_of S s M qs) = 2%nat) ->
 wf_assertion S Q -> wf_assertion S (binary_measure_pre Q x M qs).
Proof.
 intros HI HC HQ. apply vl_wf_binary_unguarded; eauto using vl_wf_quantitative.
Qed.

Lemma vl_wf_gate {n} (S : interp n) Q U ts qs :
 wf_interp S -> wf_assertion S Q -> wf_assertion S (pre_unitary Q U ts qs).
Proof.
 intros HI HQ s X H. cbn [pre_unitary quantum_part qpred_denote] in H.
 destruct (qpred_denote S s (quantum_part Q)) eqn:E; try discriminate.
 inversion H; subst. pose proof (HQ _ _ E) as [HP HL].
 pose proof (proj1 HI U (map (eval S s) ts) (resolve_regs S s qs)) as HU.
 change (WF_Unitary (gate_op S s U ts qs)) in HU.
 split; [apply positive_semidefinite_unitary_conj; assumption |].
 unfold lowner in *. unfold dual.
 replace (I (2^n) .+ (-C1) .* ((gate_op S s U ts qs)† × m × gate_op S s U ts qs))%M
   with ((gate_op S s U ts qs)† × (I (2^n) .+ (-C1) .* m) × gate_op S s U ts qs)%M.
 - apply positive_semidefinite_unitary_conj; assumption.
 - rewrite Mmult_plus_distr_l, Mmult_plus_distr_r, Mscale_mult_dist_r, Mscale_mult_dist_l.
   rewrite Mmult_1_r by (apply WF_adjoint; apply HU). rewrite (proj2 HU). reflexivity.
Qed.

Lemma vl_total_subst {n} (S : interp n) Q x t :
 vl_total S Q -> vl_total S (assertion_subst Q x t).
Proof. intros HQ s. cbn [assertion_subst quantum_part]. rewrite qpred_denote_subst. apply HQ. Qed.
Lemma vl_total_gate {n} (S : interp n) Q U ts qs :
 vl_total S Q -> vl_total S (pre_unitary Q U ts qs).
Proof.
 intros HQ s. destruct (HQ s) as [X H]. cbn [pre_unitary quantum_part qpred_denote].
 rewrite H. eexists; reflexivity.
Qed.
Lemma vl_total_init {n} (S : interp n) Q q :
 vl_total S Q -> vl_total S (pre_init Q q).
Proof.
 intros HQ s. destruct (HQ s) as [X H]. cbn [pre_init quantum_part qpred_denote].
 rewrite H. eexists; reflexivity.
Qed.
Lemma vl_cond_defined {n} (S : interp n) s phi A :
 exists X, qpred_denote S s (@q_cond n phi A) = Some X.
Proof.
 cbn [qpred_denote]. destruct (formula_holds S s phi); destruct (qpred_denote S s A); eexists; reflexivity.
Qed.
Lemma vl_add_defined {n} (S : interp n) s A B :
 (exists X, qpred_denote S s A = Some X) -> (exists X, qpred_denote S s B = Some X) ->
 exists X, qpred_denote S s (@q_add n A B) = Some X.
Proof. intros [X HX] [Y HY]. cbn [qpred_denote]. rewrite HX,HY. eexists; reflexivity. Qed.
Ltac vl_total_base := unfold vl_total; intro;
 repeat first [apply vl_cond_defined | apply vl_add_defined | solve [eexists; reflexivity]].
Lemma vl_total_cond {n} (S : interp n) b T F : vl_total S (conditional_pre b T F).
Proof. vl_total_base. Qed.
Lemma vl_total_binary_unguarded {n} (S : interp n) Q x M qs :
 (forall s, m_count (meas_of S s M qs) = 2%nat) -> vl_total S Q ->
 vl_total S (binary_measure_pre_unguarded Q x M qs).
Proof.
 intros HC HQ s. cbn [binary_measure_pre_unguarded quantum_part qpred_denote].
 rewrite !qpred_denote_subst.
 destruct (HQ (s ⟪x ↦ eval S s (e_int 0)⟫)) as [X HX].
 destruct (HQ (s ⟪x ↦ eval S s (e_int 1)⟫)) as [Y HY].
 rewrite HX,HY,HC. eexists; reflexivity.
Qed.
Lemma vl_total_binary {n} (S : interp n) Q x M qs :
 (forall s, m_count (meas_of S s M qs) = 2%nat) -> vl_total S Q ->
 vl_total S (binary_measure_pre Q x M qs).
Proof.
 intros HC HQ. apply vl_total_binary_unguarded; [exact HC |].
 unfold vl_total, quantitative_assertion; intro s; apply vl_cond_defined.
Qed.
Lemma vl_wf_identity {n} (S : interp n) phi : wf_assertion S (mk_assertion phi q_id).
Proof.
 intros s X H. inversion H; subst. split.
 - replace (I (2^n)) with ((I (2^n)) × (I (2^n))†)%M.
   + apply positive_semidefinite_AAadjoint.
   + rewrite id_adjoint_eq, Mmult_1_l by auto with wf_db. reflexivity.
 - apply vl_lowner_refl.
Qed.
Lemma vl_outcomes_separate {n} (S : interp n) x :
 (forall a b, i_rl S r_eq [a;b] = value_eq a b) ->
 exclusive S (f_eq (e_var x) (e_int 0)) (f_eq (e_var x) (e_int 1)).
Proof.
 intros HE s [H0 H1].
 change (i_rl S r_eq [s x; v_int 0] = true) in H0.
 change (i_rl S r_eq [s x; v_int 1] = true) in H1.
 rewrite HE in H0,H1. destruct (s x); cbn [value_eq] in H0,H1; try discriminate.
 apply Z.eqb_eq in H0,H1. lia.
Qed.

Lemma vl_value_eq_true a b : value_eq a b = true <-> a = b.
Proof.
 destruct a, b; cbn [value_eq]; try (split; intro H; discriminate).
 - rewrite Bool.eqb_true_iff. split; intro H; congruence.
 - rewrite Z.eqb_eq. split; intro H; congruence.
 - destruct (Req_EM_T r r0); split; intro H; congruence.
Qed.

Lemma vl_value_eq_sym a b : value_eq a b = value_eq b a.
Proof.
 destruct (value_eq a b) eqn:E.
 - apply vl_value_eq_true in E. subst a. symmetry. apply vl_value_eq_true. reflexivity.
 - destruct (value_eq b a) eqn:F; [|reflexivity].
   apply vl_value_eq_true in F. subst b.
   assert (T : value_eq a a = true) by (apply vl_value_eq_true; reflexivity). congruence.
Qed.

(* Identity predicates remain identity through assignments, conditional
   choice, and unitary gates. Parameters range over arbitrary assertions. *)
Definition vl_identity {n} (S : interp n) (Q : assertion n) :=
 forall s, qpred_denote S s (quantum_part Q) = Some (I (2^n)).
Lemma vl_identity_base {n} (S : interp n) phi :
 vl_identity S (mk_assertion phi q_id).
Proof. intro s; reflexivity. Qed.
Lemma vl_identity_subst {n} (S : interp n) Q x t :
 vl_identity S Q -> vl_identity S (assertion_subst Q x t).
Proof. intros HQ s. cbn [assertion_subst quantum_part]. rewrite qpred_denote_subst. apply HQ. Qed.
Lemma vl_identity_cond {n} (S : interp n) b T F :
 vl_identity S T -> vl_identity S F -> vl_identity S (conditional_pre b T F).
Proof.
 intros HT HF s. cbn [conditional_pre quantum_part qpred_denote formula_holds].
 rewrite HT, HF. destruct (evalb S s b); cbn;
 rewrite ?Mplus_0_l, ?Mplus_0_r; reflexivity.
Qed.
Lemma vl_identity_gate {n} (S : interp n) Q U ts qs :
 wf_interp S -> vl_identity S Q -> vl_identity S (pre_unitary Q U ts qs).
Proof.
 intros HI HQ s. cbn [pre_unitary quantum_part qpred_denote]. rewrite HQ.
 pose proof (proj1 HI U (map (eval S s) ts) (resolve_regs S s qs)) as HU.
 change (WF_Unitary (gate_op S s U ts qs)) in HU.
 unfold dual. rewrite Mmult_1_r by (apply WF_adjoint; apply HU).
 rewrite (proj2 HU). reflexivity.
Qed.

(* Replay a projector positivity certificate, including zero and identity. *)
Lemma vl_projector_psd {n} (A : Square n) :
 A† = A -> A × A = A -> positive_semidefinite A.
Proof.
 intros HH HI. replace A with (A × A†)%M at 1 by now rewrite HH, HI.
 apply positive_semidefinite_AAadjoint.
Qed.
Lemma vl_projector_effect {n} (A : Square (2^n)) :
 WF_Matrix A -> A† = A -> A × A = A -> is_effect (dim:=n) A.
Proof.
 intros HW HH HI. split; [apply vl_projector_psd; assumption|].
 unfold lowner. apply vl_projector_psd.
 - rewrite Mplus_adjoint, Mscale_adj, id_adjoint_eq, HH.
   replace (Cconj (- C1)) with (- C1)%C by lca. reflexivity.
 - rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r.
   Msimpl. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r, HI, Mscale_assoc. lma.
Qed.
