(* Generic local quantum interpretation. No program or protocol is named here. *)
Record vl_gate_definition : Type := mk_vl_gate {
 vl_controlled : bool;
 vl_local : list val -> Square 2
}.
Definition vl_gates dim (position : qvar -> nat) (definitions : usym -> vl_gate_definition)
    (u : usym) (vs : list val) (qs : list qvar) : Square (2^dim) :=
 match qs with
 | [a] => if vl_controlled (definitions u) then I (2^dim)
          else pad_u dim (position a) (vl_local (definitions u) vs)
 | [a;b] => if vl_controlled (definitions u)
            then if Nat.eqb (position a) (position b) then I (2^dim)
                 else pad_ctrl dim (position a) (position b) (vl_local (definitions u) vs)
            else I (2^dim)
 | _ => I (2^dim)
 end.
Definition vl_measurements dim (position : qvar -> nat) (_ : msym) (qs : list qvar)
    : measurement dim :=
 match qs with
 | [a] => mk_measurement dim 2%nat
      (fun m => match m with
                | 0%nat => pad_u dim (position a) ∣0⟩⟨0∣
                | 1%nat => pad_u dim (position a) ∣1⟩⟨1∣
                | _ => Zero end)
 | _ => mk_measurement dim 1%nat (fun _ => I (2^dim))
 end.

Lemma vl_pad_adjoint dim p (A : Square 2) : (pad_u dim p A)† = pad_u dim p (A†).
Proof.
 unfold pad_u, pad. destruct (p+1 <=? dim)%nat.
 - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq. reflexivity.
 - apply zero_adjoint_eq.
Qed.
Lemma vl_pad_plus dim p (A B : Square 2) :
 pad_u dim p (A .+ B)%M = (pad_u dim p A .+ pad_u dim p B)%M.
Proof.
 unfold pad_u, pad. destruct (p+1 <=? dim)%nat.
 - restore_dims. rewrite kron_plus_distr_l, kron_plus_distr_r. reflexivity.
 - rewrite Mplus_0_l. reflexivity.
Qed.
Lemma vl_projector_zero : (∣0⟩⟨0∣)† × ∣0⟩⟨0∣ = ∣0⟩⟨0∣. Proof. lma'. Qed.
Lemma vl_projector_one : (∣1⟩⟨1∣)† × ∣1⟩⟨1∣ = ∣1⟩⟨1∣. Proof. lma'. Qed.
Lemma vl_projectors_complete : (∣0⟩⟨0∣ .+ ∣1⟩⟨1∣)%M = I 2. Proof. lma'. Qed.

Inductive vl_padded (dim : nat) : Square (2^dim) -> list nat -> Prop :=
| vl_pd_I : forall S, vl_padded dim (I (2^dim)) S
| vl_pd_zero : forall S, vl_padded dim Zero S
| vl_pd_u : forall p A S, WF_Matrix A -> In p S -> vl_padded dim (pad_u dim p A) S
| vl_pd_ctrl : forall a b A S, WF_Matrix A -> a <> b -> In a S -> In b S ->
    vl_padded dim (pad_ctrl dim a b A) S.
Lemma vl_padded_WF dim K S : vl_padded dim K S -> WF_Matrix K.
Proof. intro H; destruct H; auto with wf_db. Qed.
Lemma vl_padded_commute dim K S K' S' :
 vl_padded dim K S -> vl_padded dim K' S' -> disjoint S S' -> K × K' = K' × K.
Proof.
 intros HK HK' Hd. pose proof (vl_padded_WF _ _ _ HK) as HW.
 pose proof (vl_padded_WF _ _ _ HK') as HW'.
 destruct HK as [S|S|p A S HA Hp|a b A S HA Hab Ha Hb].
 - rewrite Mmult_1_l, Mmult_1_r by assumption; reflexivity.
 - rewrite Mmult_0_l, Mmult_0_r; reflexivity.
 - destruct HK' as [S'|S'|p' A' S' HA' Hp'|a' b' A' S' HA' Hab' Ha' Hb'].
   + rewrite Mmult_1_l, Mmult_1_r by assumption; reflexivity.
   + rewrite Mmult_0_l, Mmult_0_r; reflexivity.
   + apply pad_A_B_commutes; try assumption. intros <-; apply (Hd p Hp Hp').
   + apply pad_A_ctrl_commutes; try assumption; intros <-;
       [apply (Hd p Hp Ha')|apply (Hd p Hp Hb')].
 - destruct HK' as [S'|S'|p' A' S' HA' Hp'|a' b' A' S' HA' Hab' Ha' Hb'].
   + rewrite Mmult_1_l, Mmult_1_r by assumption; reflexivity.
   + rewrite Mmult_0_l, Mmult_0_r; reflexivity.
   + symmetry. apply pad_A_ctrl_commutes; try assumption; intros <-;
       [apply (Hd p' Ha Hp')|apply (Hd p' Hb Hp')].
   + apply pad_ctrl_ctrl_commutes; try assumption; intros <-;
       [apply (Hd a Ha Ha')|apply (Hd a Ha Hb')|apply (Hd b Hb Ha')|apply (Hd b Hb Hb')].
Qed.

Lemma vl_sigma_padded dim functions relations position definitions :
 (forall u vs, WF_Unitary (vl_local (definitions u) vs)) ->
 forall K S, sigma_op (mk_interp dim functions relations position
   (vl_gates dim position definitions) (vl_measurements dim position)) K S ->
 vl_padded dim K S.
Proof.
 intros HU K S H. destruct H as [u vs qs|M qs m|p outcome]; cbn [i_uu i_mm i_pos].
 - unfold vl_gates. destruct qs as [|a [|b [|c qs]]]; try apply vl_pd_I;
     destruct (vl_controlled (definitions u)); try apply vl_pd_I.
   + apply vl_pd_u; [exact (proj1 (HU u vs))|left; reflexivity].
   + destruct (Nat.eqb (position a) (position b)) eqn:E; [apply vl_pd_I|].
     apply vl_pd_ctrl; [exact (proj1 (HU u vs))|apply Nat.eqb_neq; exact E|left; reflexivity|right; left; reflexivity].
 - unfold vl_measurements. destruct qs as [|a [|b qs]];
     destruct m as [|[|m]]; cbn; try apply vl_pd_I; try apply vl_pd_zero;
     apply vl_pd_u; auto with wf_db; left; reflexivity.
 - destruct outcome; unfold init_kraus; apply vl_pd_u; auto with wf_db; left; reflexivity.
Qed.

Lemma vl_interpretation_wf dim functions relations position definitions :
 (forall q, (position q < dim)%nat) ->
 (forall u vs, WF_Unitary (vl_local (definitions u) vs)) ->
 wf_interp (mk_interp dim functions relations position
   (vl_gates dim position definitions) (vl_measurements dim position)).
Proof.
 intros HP HU. split; [|split; [|split]].
 - intros u vs qs. cbn [i_uu]. unfold vl_gates.
   destruct qs as [|a [|b [|c qs]]]; try apply id_unitary;
   destruct (vl_controlled (definitions u)); try apply id_unitary.
   + apply pad_u_unitary; auto.
   + destruct (Nat.eqb (position a) (position b)) eqn:E; [apply id_unitary|].
     apply pad_ctrl_unitary; auto; apply Nat.eqb_neq; exact E.
 - intros M qs. cbn [i_mm]. unfold vl_measurements.
   assert (HT : meas_complete (mk_measurement dim 1%nat (fun _ => I (2^dim))) /\
       forall m : nat, WF_Matrix (I (2^dim))).
   { split; [|auto with wf_db].
     change ((I (2^dim))† × I (2^dim) .+ Zero = I (2^dim))%M.
     rewrite id_adjoint_eq, Mmult_1_l, Mplus_0_r by auto with wf_db; reflexivity. }
   destruct qs as [|a [|b qs]]; try exact HT.
   split.
   + change ((pad_u dim (position a) ∣0⟩⟨0∣)† × pad_u dim (position a) ∣0⟩⟨0∣ .+
       ((pad_u dim (position a) ∣1⟩⟨1∣)† × pad_u dim (position a) ∣1⟩⟨1∣ .+ Zero) = I (2^dim))%M.
     rewrite Mplus_0_r, !vl_pad_adjoint, <- !pad_u_mmult by auto with wf_db.
     rewrite vl_projector_zero, vl_projector_one, <- vl_pad_plus, vl_projectors_complete.
     apply pad_id; apply HP.
   + intros [|[|m]]; cbn; auto with wf_db.
 - exact HP.
 - intros K S K' S' HK HK' HD. apply (vl_padded_commute dim K S K' S');
     eauto using vl_sigma_padded.
Qed.

Lemma vl_inv_unit_phase angle : Cinv (Cexp angle) = Cconj (Cexp angle).
Proof. rewrite <- Cexp_neg, Cexp_conj_neg; reflexivity. Qed.
