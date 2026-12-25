(* Finite-prefix first-hit semantics for a local instrument on fresh cells.
   The operators are arbitrary: no Bell, Werner or protocol-specific axiom. *)
Fixpoint vl_accept_effect {d} (outcomes : list (Square d * bool)) (Q : Square d) : Square d :=
 match outcomes with
 | [] => Zero
 | (K,true)::rest => (K† × Q × K .+ vl_accept_effect rest Q)%M
 | (_,false)::rest => vl_accept_effect rest Q
 end.
Fixpoint vl_retry_effect {d} (outcomes : list (Square d * bool)) : Square d :=
 match outcomes with
 | [] => Zero
 | (_,true)::rest => vl_retry_effect rest
 | (K,false)::rest => (K† × K .+ vl_retry_effect rest)%M
 end.
Fixpoint vl_first_hit_effect {d} (A R : Square d) (n : nat) : Square (d^n) :=
 match n with
 | O => Zero
 | S k => (A ⊗ I (d^k) .+ R ⊗ vl_first_hit_effect A R k)%M
 end.
Definition vl_lifted_attempt {d e} (outcomes : list (Square d * bool))
    (Q : Square d) (tail : Square e) : Square (d*e) :=
 fold_right (fun (outcome : Square d * bool) (acc : Square (d*e)) =>
   let '(K,accept) := outcome in
   ((K ⊗ I e)† × (if accept then Q ⊗ I e else I d ⊗ tail) × (K ⊗ I e) .+ acc)%M)
   Zero outcomes.
Fixpoint vl_prefix_instrument {d} (outcomes : list (Square d * bool))
    (Q : Square d) (n : nat) : Square (d^n) :=
 match n with
 | O => Zero
 | S k => vl_lifted_attempt outcomes Q (vl_prefix_instrument outcomes Q k)
 end.

Lemma vl_fresh_accept_frame {d e} (K Q : Square d) :
 WF_Matrix K -> WF_Matrix Q ->
 ((K ⊗ I e)† × (Q ⊗ I e) × (K ⊗ I e))%M = ((K† × Q × K) ⊗ I e)%M.
Proof.
 intros HK HQ. rewrite kron_adjoint, id_adjoint_eq, !kron_mixed_product.
 rewrite !Mmult_1_l by auto with wf_db. reflexivity.
Qed.
Lemma vl_fresh_retry_frame {d e} (K : Square d) (tail : Square e) :
 WF_Matrix K -> WF_Matrix tail ->
 ((K ⊗ I e)† × (I d ⊗ tail) × (K ⊗ I e))%M = ((K† × K) ⊗ tail)%M.
Proof.
 intros HK HT. rewrite kron_adjoint, id_adjoint_eq, !kron_mixed_product.
 rewrite Mmult_1_l, !Mmult_1_r by auto with wf_db. reflexivity.
Qed.
Lemma vl_lifted_attempt_effect {d e} (outcomes : list (Square d * bool)) Q (tail : Square e) :
 (forall K b, In (K,b) outcomes -> WF_Matrix K) -> WF_Matrix Q -> WF_Matrix tail ->
 vl_lifted_attempt outcomes Q tail =
   (vl_accept_effect outcomes Q ⊗ I e .+ vl_retry_effect outcomes ⊗ tail)%M.
Proof.
 intros HW HQ HT. induction outcomes as [|[K b] rest IH].
 - cbn [vl_lifted_attempt vl_accept_effect vl_retry_effect fold_right].
   rewrite !kron_0_l, Mplus_0_l. reflexivity.
 - assert (HK : WF_Matrix K) by (apply (HW K b); left; reflexivity).
   assert (HR : forall K b, In (K,b) rest -> WF_Matrix K) by
     (intros K' b' Hin; apply (HW K' b'); right; exact Hin).
   specialize (IH HR). destruct b; cbn [vl_lifted_attempt vl_accept_effect vl_retry_effect fold_right].
   + rewrite vl_fresh_accept_frame by assumption.
     change ((K† × Q × K) ⊗ I e .+ vl_lifted_attempt rest Q tail =
       ((K† × Q × K .+ vl_accept_effect rest Q) ⊗ I e .+ vl_retry_effect rest ⊗ tail))%M.
     rewrite IH, kron_plus_distr_r. symmetry; apply Mplus_assoc.
   + rewrite vl_fresh_retry_frame by assumption.
     change ((K† × K) ⊗ tail .+ vl_lifted_attempt rest Q tail =
       (vl_accept_effect rest Q ⊗ I e .+ (K† × K .+ vl_retry_effect rest) ⊗ tail))%M.
     rewrite IH, kron_plus_distr_r. lma.
Qed.
Lemma vl_lifted_attempt_WF {d e} (outcomes : list (Square d * bool)) Q (tail : Square e) :
 (forall K b, In (K,b) outcomes -> WF_Matrix K) -> WF_Matrix Q -> WF_Matrix tail ->
 WF_Matrix (vl_lifted_attempt outcomes Q tail).
Proof.
 intros HW HQ HT. unfold vl_lifted_attempt.
 induction outcomes as [|[K b] rest IH]; cbn [fold_right]; auto with wf_db.
 apply WF_plus; [|apply IH; intros K' b' Hin; apply (HW K' b'); right; exact Hin].
 assert (HK : WF_Matrix K) by (apply (HW K b); left; reflexivity).
 destruct b; auto 12 with wf_db.
Qed.
Lemma vl_prefix_instrument_WF {d} (outcomes : list (Square d * bool)) Q n :
 (forall K b, In (K,b) outcomes -> WF_Matrix K) -> WF_Matrix Q ->
 WF_Matrix (vl_prefix_instrument outcomes Q n).
Proof.
 intros HW HQ. induction n; cbn [vl_prefix_instrument]; [auto with wf_db|].
 apply vl_lifted_attempt_WF; assumption.
Qed.
Theorem vl_first_hit_connection {d} (outcomes : list (Square d * bool)) Q :
 (forall K b, In (K,b) outcomes -> WF_Matrix K) -> WF_Matrix Q ->
 forall n, vl_prefix_instrument outcomes Q n =
   vl_first_hit_effect (vl_accept_effect outcomes Q) (vl_retry_effect outcomes) n.
Proof.
 intros HW HQ n. induction n; [reflexivity|].
 cbn [vl_prefix_instrument vl_first_hit_effect].
 rewrite vl_lifted_attempt_effect by (auto using vl_prefix_instrument_WF).
 rewrite IHn; reflexivity.
Qed.
Corollary vl_first_hit_mass_connection {d} (outcomes : list (Square d * bool)) Q :
 (forall K b, In (K,b) outcomes -> WF_Matrix K) -> WF_Matrix Q ->
 forall n (rho : Square (d^n)),
 trace (vl_prefix_instrument outcomes Q n × rho)%M =
 trace (vl_first_hit_effect (vl_accept_effect outcomes Q) (vl_retry_effect outcomes) n × rho)%M.
Proof. intros HW HQ n rho; rewrite (vl_first_hit_connection outcomes Q HW HQ n); reflexivity. Qed.

(* A finite controller may reach different classical restart states. The
   instrument of each state is checked separately; common head/retry effects
   suffice, even when their individual Kraus decompositions differ. *)
Fixpoint vl_controller_accept {d} (outcomes : list (Square d * option nat)) Q : Square d :=
 match outcomes with
 | [] => Zero
 | (K,None)::rest => (K† × Q × K .+ vl_controller_accept rest Q)%M
 | (_,Some _)::rest => vl_controller_accept rest Q
 end.
Fixpoint vl_controller_retry {d} (outcomes : list (Square d * option nat)) : Square d :=
 match outcomes with
 | [] => Zero
 | (_,None)::rest => vl_controller_retry rest
 | (K,Some _)::rest => (K† × K .+ vl_controller_retry rest)%M
 end.
Definition vl_controller_step {d e} (outcomes : list (Square d * option nat))
    (Q : Square d) (tails : nat -> Square e) : Square (d*e) :=
 fold_right (fun (outcome : Square d * option nat) (acc : Square (d*e)) =>
   let '(K,next) := outcome in
   ((K ⊗ I e)† × (match next with None => Q ⊗ I e | Some s => I d ⊗ tails s end)
       × (K ⊗ I e) .+ acc)%M) Zero outcomes.
Fixpoint vl_controller_prefix {d} (instruments : nat -> list (Square d * option nat))
    (Q : Square d) (n : nat) (state : nat) : Square (d^n) :=
 match n with
 | O => Zero
 | S k => vl_controller_step (instruments state) Q (vl_controller_prefix instruments Q k)
 end.
Lemma vl_controller_step_WF {d e} outcomes (Q : Square d) (tails : nat -> Square e) :
 (forall K next, In (K,next) outcomes -> WF_Matrix K) -> WF_Matrix Q ->
 (forall K state, In (K,Some state) outcomes -> WF_Matrix (tails state)) ->
 WF_Matrix (vl_controller_step outcomes Q tails).
Proof.
 intros HW HQ HT. unfold vl_controller_step.
 induction outcomes as [|[K next] rest IH]; cbn [fold_right]; auto with wf_db.
 assert (HK : WF_Matrix K) by (apply (HW K next); left; reflexivity).
 apply WF_plus.
 - destruct next as [state|]; [assert (HS : WF_Matrix (tails state)) by
       (apply (HT K state); left; reflexivity)|]; auto 12 with wf_db.
 - apply IH; [intros K' next' H; apply (HW K' next'); right; exact H|
             intros K' state H; apply (HT K' state); right; exact H].
Qed.
Lemma vl_controller_prefix_WF {d} instruments (Q : Square d) states :
 (forall s K next, (s < states)%nat -> In (K,next) (instruments s) -> WF_Matrix K) ->
 (forall s K next, (s < states)%nat -> In (K,Some next) (instruments s) -> (next < states)%nat) ->
 WF_Matrix Q -> forall n s, (s < states)%nat -> WF_Matrix (vl_controller_prefix instruments Q n s).
Proof.
 intros HW HC HQ n. induction n; intros s HS; cbn [vl_controller_prefix]; [auto with wf_db|].
 apply vl_controller_step_WF; [intros K next H; eapply HW; eauto|exact HQ|].
 intros K state Hin. apply IHn; eapply HC; eauto.
Qed.
Lemma vl_controller_step_constant {d e} outcomes (Q : Square d) (tails : nat -> Square e) E :
 (forall K next, In (K,next) outcomes -> WF_Matrix K) -> WF_Matrix Q -> WF_Matrix E ->
 (forall K state, In (K,Some state) outcomes -> tails state = E) ->
 vl_controller_step outcomes Q tails =
   (vl_controller_accept outcomes Q ⊗ I e .+ vl_controller_retry outcomes ⊗ E)%M.
Proof.
 intros HW HQ HE HT. induction outcomes as [|[K next] rest IH].
 - cbn [vl_controller_step vl_controller_accept vl_controller_retry fold_right].
   rewrite !kron_0_l, Mplus_0_l; reflexivity.
 - assert (HK : WF_Matrix K) by (apply (HW K next); left; reflexivity).
   assert (HR : forall K next, In (K,next) rest -> WF_Matrix K) by
     (intros K' n Hin; apply (HW K' n); right; exact Hin).
   assert (HTR : forall K state, In (K,Some state) rest -> tails state = E) by
     (intros K' state Hin; apply (HT K' state); right; exact Hin).
   specialize (IH HR HTR). destruct next as [state|];
     cbn [vl_controller_step vl_controller_accept vl_controller_retry fold_right].
   + rewrite (HT K state (or_introl eq_refl)).
     rewrite vl_fresh_retry_frame by assumption.
     change ((K† × K) ⊗ E .+ vl_controller_step rest Q tails =
       vl_controller_accept rest Q ⊗ I e .+ (K† × K .+ vl_controller_retry rest) ⊗ E)%M.
     rewrite IH, kron_plus_distr_r; lma.
   + rewrite vl_fresh_accept_frame by assumption.
     change ((K† × Q × K) ⊗ I e .+ vl_controller_step rest Q tails =
       (K† × Q × K .+ vl_controller_accept rest Q) ⊗ I e .+ vl_controller_retry rest ⊗ E)%M.
     rewrite IH, kron_plus_distr_r; symmetry; apply Mplus_assoc.
Qed.
Theorem vl_controller_first_hit_connection {d} instruments (Q A R : Square d) states :
 (forall s K next, (s < states)%nat -> In (K,next) (instruments s) -> WF_Matrix K) ->
 (forall s K next, (s < states)%nat -> In (K,Some next) (instruments s) -> (next < states)%nat) ->
 WF_Matrix Q ->
 (forall s, (s < states)%nat -> vl_controller_accept (instruments s) Q = A) ->
 (forall s, (s < states)%nat -> vl_controller_retry (instruments s) = R) ->
 forall n s, (s < states)%nat ->
 vl_controller_prefix instruments Q n s = vl_first_hit_effect A R n.
Proof.
 intros HW HC HQ HA HR n. induction n; intros s HS; [reflexivity|].
 cbn [vl_controller_prefix vl_first_hit_effect].
 assert (HE : WF_Matrix (vl_first_hit_effect A R n)).
 { rewrite <- (IHn s HS). eapply vl_controller_prefix_WF; eauto. }
 rewrite (vl_controller_step_constant (instruments s) Q
    (vl_controller_prefix instruments Q n) (vl_first_hit_effect A R n));
    [rewrite (HA s HS), (HR s HS); reflexivity|intros K next H; eapply HW; eauto|exact HQ|exact HE|].
 intros K state Hin. apply IHn; eapply HC; eauto.
Qed.
Corollary vl_controller_first_hit_mass {d} instruments (Q A R : Square d) states :
 (forall s K next, (s < states)%nat -> In (K,next) (instruments s) -> WF_Matrix K) ->
 (forall s K next, (s < states)%nat -> In (K,Some next) (instruments s) -> (next < states)%nat) ->
 WF_Matrix Q ->
 (forall s, (s < states)%nat -> vl_controller_accept (instruments s) Q = A) ->
 (forall s, (s < states)%nat -> vl_controller_retry (instruments s) = R) ->
 forall n s (rho : Square (d^n)), (s < states)%nat ->
 trace (vl_controller_prefix instruments Q n s × rho)%M =
 trace (vl_first_hit_effect A R n × rho)%M.
Proof.
 intros HW HC HQ HA HR n s rho HS.
 rewrite (vl_controller_first_hit_connection instruments Q A R states HW HC HQ HA HR n s HS).
 reflexivity.
Qed.
