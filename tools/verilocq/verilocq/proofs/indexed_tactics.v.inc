(* ---- Protocol-independent proof procedures for the obligations ---- *)

Lemma vb_position_lt : forall u, (position u < dim)%nat.
Proof.
  intros [m | a i]; unfold position; [lia |].
  pose proof (Nat.mod_upper_bound a @B@ ltac:(lia)). pose proof (Nat.le_min_r i N). lia.
Qed.

(* ** The interpretation: QuantumLib gates at distinct valid positions. *)
Ltac vb_unitary_cases :=
  repeat first
    [ apply id_unitary
    | apply pad_u_unitary; [apply vb_position_lt | first [apply σx_unitary | apply σz_unitary]]
    | apply pad_ctrl_unitary; [apply Nat.eqb_neq; assumption | apply vb_position_lt | apply vb_position_lt | apply σx_unitary]
    | match goal with
      | |- context [if Nat.eqb ?p ?q then _ else _] => destruct (Nat.eqb p q) eqn:?
      | |- context [match ?x with _ => _ end] => destruct x
      end ].

Ltac vb_padded_cases :=
  repeat first
    [ apply pd_I
    | apply pd_u; [auto with wf_db | left; reflexivity]
    | apply pd_ctrl; [auto with wf_db | apply Nat.eqb_neq; assumption | left; reflexivity | right; left; reflexivity]
    | match goal with
      | |- context [if Nat.eqb ?p ?q then _ else _] => destruct (Nat.eqb p q) eqn:?
      | |- context [match ?x with _ => _ end] => destruct x
      end ].

Ltac vb_interp_tac :=
  apply (wf_interp_of dim Sig);
  [ intros U vs qs; cbn [i_uu Sig sigma]; unfold gates; vb_unitary_cases
  | exact vb_position_lt
  | reflexivity
  | intros U vs qs; cbn [i_uu i_pos Sig sigma]; unfold gates; vb_padded_cases ].

(* ** The processes own disjoint arrays, and position keeps the array as
      the residue modulo the block size. *)
Ltac vb_separated P :=
  intros k l Sk Sl u u' Hkl Hk Hl Hu Hu';
  assert (Hk2 : (k < length P)%nat) by (apply nth_error_Some; rewrite Hk; discriminate);
  assert (Hl2 : (l < length P)%nat) by (apply nth_error_Some; rewrite Hl; discriminate);
  cbn in Hk2, Hl2;
  destruct k as [| [| [| k]]]; destruct l as [| [| [| l]]]; try lia;
  unfold P in Hk, Hl; cbn in Hk, Hl; injection Hk as <-; injection Hl as <-;
  destruct Hu as [Hu | (a & k & -> & Hu)]; destruct Hu' as [Hu' | (a' & k' & -> & Hu')];
  vm_compute in Hu, Hu'; try contradiction;
  repeat match goal with
         | Hx : _ \/ _ |- _ => destruct Hx as [Hx | Hx]
         | Hx : qc_array _ = qc_array _ |- _ => injection Hx as <-
         | Hx : qc_var _ = qc_var _ |- _ => injection Hx as <-
         | Hx : qc_var _ = qc_array _ |- _ => discriminate Hx
         | Hx : qc_array _ = qc_var _ |- _ => discriminate Hx
         | Hx : False |- _ => destruct Hx
         end;
  cbn [i_pos Sig sigma position]; cbn [Nat.modulo Nat.divmod fst snd];
  pose proof (Nat.le_min_r k N); pose proof (Nat.le_min_r k' N); lia.

Ltac vb_program_tac := split; [prove_well_formed @CASE@ | vb_separated @CASE@].

(* ** Classical reasoning: split a store into the values of its variables.
      Integer arithmetic stays symbolic for lia. *)
Tactic Notation "vb_cbn" := cbn -[Z.mul Z.add Z.sub Nat.mul Init.Nat.mul Nat.pow Init.Nat.pow position vb_blk vb_fa dual pad_u pad_ctrl Mmult Mplus adjoint I Zero scale].
Tactic Notation "vb_cbn" "in" hyp(H) := cbn -[Z.mul Z.add Z.sub Nat.mul Init.Nat.mul Nat.pow Init.Nat.pow position vb_blk vb_fa dual pad_u pad_ctrl Mmult Mplus adjoint I Zero scale] in H.
Tactic Notation "vb_cbn" "in" "*" := cbn -[Z.mul Z.add Z.sub Nat.mul Init.Nat.mul Nat.pow Init.Nat.pow position vb_blk vb_fa dual pad_u pad_ctrl Mmult Mplus adjoint I Zero scale] in *.
Ltac vb_bool_facts :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H as [? ?]
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H as [H | H]
  | H : ((_ =? _)%Z || _)%bool = true |- _ => apply orb_true_iff in H as [H | H]
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _)%Z = false |- _ => apply Z.ltb_ge in H
  | H : (?z =? ?c)%Z = true |- _ => apply Z.eqb_eq in H; try subst z
  | H : (_ =? _)%Z = false |- _ => apply Z.eqb_neq in H
  | H : true = false |- _ => discriminate H
  | H : false = true |- _ => discriminate H
  end.

Ltac vb_use_store s :=
  repeat match goal with
  | E : s ?v = _ |- context [s ?v] => rewrite E
  | E : s ?v = _, H : context [s ?v] |- _ =>
      lazymatch type of H with s _ = _ => fail | _ => rewrite E in H end
  end.

Ltac vb_destruct s v :=
  let E := fresh "E" in
  destruct (s v) as [[] | ?z | ?r] eqn:E; vb_use_store s; vb_cbn in *; vb_bool_facts; try discriminate.

(* Split the store only as far as needed: first the variables the goal
   reads, then those of the hypotheses, trying to finish at every node. *)
Ltac vb_split s finish :=
  repeat (first [ solve [finish]
                | match goal with
                  | |- context [s ?v] => vb_destruct s v
                  | H : context [s ?v] |- _ =>
                      lazymatch type of H with s _ = _ => fail | _ => vb_destruct s v end
                  end ]).

Ltac vb_start s H := unfold holds in *; vb_cbn in H; vb_bool_facts; vb_cbn.

Ltac vb_nonneg_tac :=
  let s := fresh "s" in let H := fresh "H" in
  intros s H; vb_start s H; vb_split s ltac:(eexists; split; [reflexivity | lia]).

Ltac vb_bool_goal :=
  repeat match goal with
  | |- (_ && _)%bool = true => apply andb_true_iff; split
  | |- (_ <? _)%Z = true => apply Z.ltb_lt
  | |- (_ <=? _)%Z = true => apply Z.leb_le
  | |- (_ =? _)%Z = true => apply Z.eqb_eq
  | |- (_ <? _)%Z = false => apply Z.ltb_ge
  | |- (_ <=? _)%Z = false => apply Z.leb_gt
  | |- (_ =? _)%Z = false => apply Z.eqb_neq
  | |- negb _ = true => apply negb_true_iff
  end.

Ltac vb_cls_finish := first [reflexivity | solve [vb_bool_goal; first [reflexivity | lia]]].

Ltac vb_cls_tac :=
  let s := fresh "s" in let H := fresh "H" in
  intros s H; vb_start s H; vb_split s ltac:(vb_cls_finish).

Ltac vb_deadlock_tac :=
  match goal with s : store, H : _ |- _ => vb_start s H;
    vb_split s ltac:(first [ reflexivity
                           | exfalso; match goal with NP : ~ _ |- _ => apply NP; split; reflexivity end ])
  end.

(* ** Quantitative parts *)
Ltac vb_split_on s H :=
  repeat match type of H with context [s ?v] => vb_destruct s v end.

Ltac vb_positions H :=
  repeat match type of H with
  | context [position (qv_cell ?a ?i)] => rewrite (vb_position_cell a i) in H by lia
  end;
  repeat rewrite vb_at_eqb in H; vb_cbn in H.

Ltac vb_conditions H :=
  repeat match type of H with
  | context [if ?c then _ else _] =>
      lazymatch c with
      | context [vb_at _ _] => fail
      | context [position _] => fail
      | _ => let Ec := fresh "Ec" in destruct c eqn:Ec; vb_bool_facts; try (exfalso; lia); vb_cbn in H
      end
  end.

Ltac vb_clean :=
  repeat first
    [ rewrite vb_dual_zero
    | rewrite Mplus_0_l | rewrite Mplus_0_r
    | rewrite Mmult_1_l by auto 20 with wf_db
    | rewrite Mmult_1_r by auto 20 with wf_db ].

Ltac vb_side := first [solve [lia] | solve [auto 20 with wf_db] | solve [vb_comm_tac]].

Ltac vb_push :=
  repeat first
    [ rewrite vb_nf_plus
    | rewrite vb_nf_dual_cnot by vb_side
    | rewrite vb_nf_dual_u by vb_side ].

Ltac vb_nf_solve s :=
  first
    [ apply vl_lowner_refl
    | vb_family_empty; vb_clean; apply vl_lowner_refl
    | match goal with
      | |- ?F ?lo ?hi ⊑ _ =>
          let j := eval cbn in (Z.to_nat lo) in let T := constr:(F (lo + 1)%Z hi) in
          rewrite (vb_nf_tail j T) by vb_side;
          repeat rewrite (vb_nf_leaf j T);
          try rewrite (vb_nf_idT j T) by lia;
          vb_push; vb_family_unfold; apply vb_nf_le; vb_local_eq
      | |- I _ ⊑ ?Y =>
          match Y with
          | context [vb_at ?j _] =>
              rewrite (vb_nf_id j) by lia; vb_push; apply vb_nf_le; vb_local_eq
          end
      end
    | (* a combination of values that the precondition excludes *)
      solve [vb_split s ltac:(solve [exfalso; lia])] ].

Ltac vb_qnt_tac :=
  let s := fresh "s" in let X := fresh "X" in let Y := fresh "Y" in
  let H := fresh "H" in let HX := fresh "HX" in let HY := fresh "HY" in
  intros s X Y H HX HY; vb_start s H; vb_cbn in HX; vb_cbn in HY;
  vb_split_on s HX; vb_split_on s HY;
  vb_conditions HX; vb_conditions HY; vb_positions HY;
  try change (PosDef.Pos.to_nat 1) with 1%nat in HY; vb_cbn in HY;
  apply vb_some in HX; apply vb_some in HY; subst X Y; vb_clean; vb_nf_solve s.

Ltac vb_effect_tac :=
  let s := fresh "s" in let M := fresh "M" in let HM := fresh "HM" in
  intros s M HM; vb_cbn in HM; vb_split_on s HM; vb_conditions HM; vb_cbn in HM;
  apply vb_some in HM; subst M; vb_clean;
  first [apply vl_effect_zero | apply vb_I_effect | solve [auto with vb_effect]].
