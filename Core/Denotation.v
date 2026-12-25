(** * Denotation — ⟦L⟧(σ, ρ) for sequential quantum programs, and what →ℓ has to do with it
      (Appendix A.1), together with the independence of blocks that touch
      disjoint variables.

    Part 1: the function ⟦L⟧ on single cq-states and on ensembles, and the
    adequacy of Figure 2(a): a step of →ℓ refines ⟦·⟧, every →ℓ step exists
    and is unique, and every computation of a sequential quantum program stabilises after
    |L| rounds with terminated part ⟦L⟧(σ, ρ).

    Part 2: legitimacy and trace are preserved, ⟦L⟧ only changes change(L)
    and only depends on read(L), and two blocks whose footprints are
    disjoint (classically and in the register) commute. **)

From Stdlib Require Import Lists.List Arith.PeanoNat Lia Sorting.Permutation.
From Stdlib Require Import Reals.Reals Lra ZArith.BinInt Bool.Bool.
From Stdlib Require Import Logic.FunctionalExtensionality.
From QuantumLib Require Import Matrix Quantum.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts.
Import ListNotations.

Local Open Scope matrix_scope.

(* The quantum actions are opaque to [simpl], so that goals keep the shape
   the lemmas of TraceFacts.v are stated in. *)
Arguments apply_init {dim} p ρ : simpl never.
Arguments apply_unitary {dim} U ρ : simpl never.
Arguments apply_meas {dim} M m ρ : simpl never.

(** ****************************************************************** **)
(** * Part 1 — ⟦L⟧ and the adequacy of →ℓ                              **)
(** ****************************************************************** **)

(* ⟦L⟧(σ, ρ) and ⟦L⟧(E) are [denote1] and [denote] (Semantics.v). *)

(** What a residual still owes: ⟦↓⟧ is the identity. **)
Definition denote_res {dim} (Σ : interp dim) (R : residual) (st : cqstate dim) : ensemble dim :=
  match R with
  | r_done   => [st]
  | r_more L => denote1 Σ L st
  end.

(** The ensemble a result ⊎_r (S'_r, E_r) of a local step still produces. **)
Definition lconf_denote {dim} (Σ : interp dim) (G : local_config dim) : ensemble dim :=
  flat_map (fun c => flat_map (denote_res Σ (fst c)) (snd c)) G.

Lemma denote_res_seq : forall {dim} (Σ : interp dim) R S st,
    denote_res Σ (residual_seq R S) st = flat_map (denote1 Σ S) (denote_res Σ R st).
Proof.
  intros dim Σ [| L] S st; simpl.
  - rewrite app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** ** Adequacy: a step of →ℓ refines ⟦·⟧ **)
Lemma local_step_denote : forall {dim} (Σ : interp dim) L E G,
    Σ ⊳ ‹ L, E › →ₗ G -> Permutation (denote Σ L E) (lconf_denote Σ G).
Proof.
  intros dim Σ L E G H;
    induction H as [E | x e E | q E | U ts qs E | x M qs E | L S E G H IH | b L1 L0 E];
    unfold denote, lconf_denote in *; simpl.
  - (* Skip *)
    change (denote1 Σ l_skip) with (fun st : cqstate dim => [st]).
    change (denote_res Σ ↓) with (fun st : cqstate dim => [st]).
    rewrite !flat_map_singleton, app_nil_r. apply Permutation_refl.
  - (* Assign *)
    change (denote1 Σ (l_assign x e))
      with (fun st : cqstate dim => [((fst st) ⟪ x ↦ eval Σ (fst st) e ⟫, snd st)]).
    change (denote_res Σ ↓) with (fun st : cqstate dim => [st]).
    rewrite flat_map_singleton, app_nil_r, flat_map_single_map.
    erewrite map_ext; [apply Permutation_refl |]. intros [s ρ]. reflexivity.
  - (* Init *)
    change (denote1 Σ (l_init q))
      with (fun st : cqstate dim => [(fst st, apply_init (reg_pos Σ (fst st) q) (snd st))]).
    change (denote_res Σ ↓) with (fun st : cqstate dim => [st]).
    rewrite flat_map_singleton, app_nil_r, flat_map_single_map.
    erewrite map_ext; [apply Permutation_refl |]. intros [s ρ]. reflexivity.
  - (* Unitary *)
    change (denote1 Σ (l_ugate U ts qs))
      with (fun st : cqstate dim => [(fst st, apply_unitary (gate_op Σ (fst st) U ts qs) (snd st))]).
    change (denote_res Σ ↓) with (fun st : cqstate dim => [st]).
    rewrite flat_map_singleton, app_nil_r, flat_map_single_map.
    erewrite map_ext; [apply Permutation_refl |]. intros [s ρ]. reflexivity.
  - (* Meas *)
    change (denote1 Σ (l_meas x M qs))
      with (fun st : cqstate dim =>
              map (fun m => ((fst st) ⟪ x ↦ outcome_val m ⟫,
                             apply_meas (meas_of Σ (fst st) M qs) m (snd st)))
                  (m_outcomes (meas_of Σ (fst st) M qs))).
    change (denote_res Σ ↓) with (fun st : cqstate dim => [st]).
    rewrite flat_map_singleton, app_nil_r.
    erewrite flat_map_ext_in; [apply Permutation_refl |]. intros [s ρ] _. reflexivity.
  - (* Seq *)
    change (denote1 Σ (l_seq L S))
      with (fun st : cqstate dim => flat_map (denote1 Σ S) (denote1 Σ L st)).
    rewrite <- (flat_map_flat_map (denote1 Σ L) (denote1 Σ S) E).
    rewrite flat_map_map.
    erewrite flat_map_ext_in
      with (g := fun c => flat_map (denote1 Σ S) (flat_map (denote_res Σ (fst c)) (snd c))).
    2:{ intros c _. simpl. rewrite flat_map_flat_map.
        apply flat_map_ext_in. intros st _. apply denote_res_seq. }
    rewrite <- flat_map_flat_map.
    apply Permutation_flat_map. exact IH.
  - (* Cond *)
    change (denote1 Σ (l_if b L1 L0))
      with (fun st : cqstate dim => if evalb Σ (fst st) b then denote1 Σ L1 st else denote1 Σ L0 st).
    change (denote_res Σ (r_more L1)) with (denote1 Σ L1).
    change (denote_res Σ (r_more L0)) with (denote1 Σ L0).
    rewrite app_nil_r. unfold ensemble_filter.
    apply flat_map_if_filter.
Qed.

(** ** Every →ℓ step exists and is unique **)
Lemma local_step_total : forall {dim} (Σ : interp dim) L E, exists G, Σ ⊳ ‹ L, E › →ₗ G.
Proof.
  intros dim Σ L; induction L; intro E.
  - eexists; apply Semantics.Skip.
  - eexists; apply Semantics.Assign.
  - eexists; apply Semantics.Init.
  - eexists; apply Semantics.Unitary.
  - eexists; apply Semantics.Meas.
  - destruct (IHL1 E) as [G HG]. eexists; apply Semantics.Seq; exact HG.
  - eexists; apply Semantics.Cond.
Qed.

Lemma local_step_det : forall {dim} (Σ : interp dim) L E G G',
    Σ ⊳ ‹ L, E › →ₗ G -> Σ ⊳ ‹ L, E › →ₗ G' -> G = G'.
Proof.
  intros dim Σ L E G G' H; revert G'; induction H; intros G' H'; inversion H'; subst; try reflexivity.
  f_equal. apply IHlocal_step. assumption.
Qed.

(** ** Size of the pending code, which every step decreases **)
Fixpoint lsize (L : lblock) : nat :=
  match L with
  | l_seq L1 L2  => lsize L1 + lsize L2
  | l_if _ L1 L0 => S (lsize L1 + lsize L0)
  | _            => 1
  end.

Definition rsize (R : residual) : nat :=
  match R with r_done => 0 | r_more L => lsize L end.

Lemma lsize_pos : forall L, (1 <= lsize L)%nat.
Proof. intro L; induction L; simpl; lia. Qed.

Lemma rsize_seq : forall R S, rsize (residual_seq R S) = (rsize R + lsize S)%nat.
Proof. intros [| L] S; reflexivity. Qed.

Lemma local_step_rsize : forall {dim} (Σ : interp dim) L E G,
    Σ ⊳ ‹ L, E › →ₗ G -> forall c, In c G -> (rsize (fst c) < lsize L)%nat.
Proof.
  intros dim Σ L E G H; induction H; intros c Hc; simpl in *.
  - destruct Hc as [<- | []]; simpl; lia.
  - destruct Hc as [<- | []]; simpl; lia.
  - destruct Hc as [<- | []]; simpl; lia.
  - destruct Hc as [<- | []]; simpl; lia.
  - destruct Hc as [<- | []]; simpl; lia.
  - apply in_map_iff in Hc as (c' & <- & Hc'). simpl.
    rewrite rsize_seq. specialize (IHlocal_step c' Hc'). lia.
  - destruct Hc as [<- | [<- | []]]; simpl; lia.
Qed.

(** ** Computations of a sequential quantum program (Section 4.2 with →ℓ) **)

(** The ensemble an occurrence of a local computation still produces. **)
Definition lVC {dim} (Σ : interp dim) (o : loccurrence dim) : ensemble dim :=
  denote_res Σ (fst o) (snd o).

Lemma lVC_lungroup : forall {dim} (Σ : interp dim) (G : local_config dim),
    flat_map (lVC Σ) (lungroup G) = lconf_denote Σ G.
Proof.
  intros dim Σ G. unfold lungroup, lconf_denote.
  rewrite flat_map_flat_map. apply flat_map_ext_in. intros c _.
  rewrite flat_map_map. reflexivity.
Qed.

Lemma locc_step_denote : forall {dim} (Σ : interp dim) o H,
    locc_step Σ o H -> Permutation (flat_map (lVC Σ) H) (lVC Σ o).
Proof.
  intros dim Σ o H (L & Gl & HL & Hstep & ->).
  rewrite lVC_lungroup. unfold lVC. rewrite HL. simpl.
  apply Permutation_sym.
  pose proof (local_step_denote Σ L [snd o] Gl Hstep) as Hp.
  unfold denote in Hp. simpl in Hp. rewrite app_nil_r in Hp. exact Hp.
Qed.

Lemma locc_round_denote : forall {dim} (Σ : interp dim) G G',
    round_of (locc_step Σ) G G' -> Permutation (flat_map (lVC Σ) G') (flat_map (lVC Σ) G).
Proof.
  intros dim Σ G G' (Hs & HF & ->).
  induction HF as [| o H G Hs Hadv HF IH]; simpl.
  - apply Permutation_refl.
  - rewrite flat_map_app. apply Permutation_app; [| exact IH].
    inversion Hadv; subst.
    + apply locc_step_denote; assumption.
    + simpl. rewrite app_nil_r. apply Permutation_refl.
Qed.

(** Along a computation of L from (σ, ρ) the occurrences still produce,
    together, exactly ⟦L⟧(σ, ρ). **)
Lemma lcomputation_denote : forall {dim} (Σ : interp dim) L st π,
    lcomputation Σ L st π -> forall n, Permutation (flat_map (lVC Σ) (π n)) (denote1 Σ L st).
Proof.
  intros dim Σ L st π (H0 & Hstep) n. induction n as [| n IH].
  - rewrite H0. simpl. rewrite app_nil_r. apply Permutation_refl.
  - eapply Permutation_trans; [apply locc_round_denote; apply Hstep | exact IH].
Qed.

Lemma locc_not_enabled_done : forall {dim} (Σ : interp dim) o,
    ~ enabled_of (locc_step Σ) o -> fst o = r_done.
Proof.
  intros dim Σ [[| L] st] Hne; simpl in *; [reflexivity |].
  exfalso. apply Hne.
  destruct (local_step_total Σ L [st]) as [Gl HGl].
  exists (lungroup Gl), L, Gl. auto.
Qed.

Lemma locc_step_rsize : forall {dim} (Σ : interp dim) o H,
    locc_step Σ o H -> forall o', In o' H -> (rsize (fst o') < rsize (fst o))%nat.
Proof.
  intros dim Σ o H (L & Gl & HL & Hstep & ->) o' Ho'.
  rewrite HL. simpl.
  unfold lungroup in Ho'. apply in_flat_map in Ho' as (c & Hc & Ho').
  apply in_map_iff in Ho' as (st & <- & _). simpl.
  apply (local_step_rsize Σ L [snd o] Gl Hstep c Hc).
Qed.

(** After n rounds every occurrence is ↓ or has pending code of size at
    most |L| − n. **)
Lemma lcomputation_bound : forall {dim} (Σ : interp dim) L st π,
    lcomputation Σ L st π ->
    forall n, Forall (fun o => fst o = r_done \/ (rsize (fst o) + n <= lsize L)%nat) (π n).
Proof.
  intros dim Σ L st π (H0 & Hstep) n. induction n as [| n IH].
  - rewrite H0. constructor; [right; simpl; lia | constructor].
  - destruct (Hstep n) as (Hs & HF & ->).
    clear Hstep H0. revert IH. induction HF as [| o H G Hs Hadv HF IHF]; intro IH; simpl.
    + constructor.
    + inversion IH as [| ? ? Ho HG]; subst. apply Forall_app. split; [| apply IHF; assumption].
      inversion Hadv as [? ? Hstep | ? Hne]; subst.
      * apply Forall_forall. intros o' Ho'.
        pose proof (locc_step_rsize Σ o H Hstep o' Ho') as Hlt.
        destruct Ho as [Hd | Hb].
        { exfalso. destruct Hstep as (L' & Gl & HL & _). rewrite Hd in HL. discriminate. }
        right. lia.
      * constructor; [| constructor]. left. apply (locc_not_enabled_done Σ o). assumption.
Qed.

Lemma lcomputation_done : forall {dim} (Σ : interp dim) L st π,
    lcomputation Σ L st π -> Forall (fun o => fst o = r_done) (π (lsize L)).
Proof.
  intros dim Σ L st π Hc.
  pose proof (lcomputation_bound Σ L st π Hc (lsize L)) as HF.
  eapply Forall_impl; [| exact HF]. intros [R st'] [Hd | Hb]; simpl in *; [exact Hd |].
  destruct R as [| L']; [reflexivity |]. simpl in Hb. pose proof (lsize_pos L'). lia.
Qed.

(** term(G) for a list of occurrences all of which are ↓. **)
Lemma lterm_part_done : forall {dim} (G : list (loccurrence dim)),
    Forall (fun o => fst o = r_done) G -> lterm_part G = map snd G.
Proof.
  intros dim G H; induction H as [| o G Ho H IH]; [reflexivity |].
  unfold lterm_part in *. simpl. rewrite Ho. simpl. rewrite IH. reflexivity.
Qed.

Lemma lVC_done : forall {dim} (Σ : interp dim) (G : list (loccurrence dim)),
    Forall (fun o => fst o = r_done) G -> flat_map (lVC Σ) G = map snd G.
Proof.
  intros dim Σ G H; induction H as [| o G Ho H IH]; [reflexivity |].
  simpl. unfold lVC at 1. rewrite Ho. simpl. rewrite IH. reflexivity.
Qed.

(** The terminated part is a sub-multiset of what the occurrences produce. **)
Lemma lterm_part_sub : forall {dim} (Σ : interp dim) (G : list (loccurrence dim)),
    exists rest, Permutation (flat_map (lVC Σ) G) (lterm_part G ++ rest).
Proof.
  intros dim Σ G; induction G as [| [R st] G (rest & IH)].
  - exists []. apply Permutation_refl.
  - unfold lterm_part in *. simpl. destruct R; simpl.
    + exists rest. apply Permutation_cons; [reflexivity | exact IH].
    + exists (denote1 Σ l st ++ rest).
      eapply Permutation_trans; [apply Permutation_app_head; exact IH |].
      apply Permutation_app_swap_app.
Qed.

(** ****************************************************************** **)
(** * Part 2 — Legitimacy, footprints, independence                    **)
(** ****************************************************************** **)

Lemma Forall_flat_map_intro : forall {A B} (P : B -> Prop) (f : A -> list B) l,
    (forall x, In x l -> Forall P (f x)) -> Forall P (flat_map f l).
Proof.
  intros A B P f l H; induction l as [| a l IH]; simpl; [constructor |].
  apply Forall_app. split; [apply H; left; reflexivity |].
  apply IH. intros x Hx; apply H; right; exact Hx.
Qed.

(** ** Legitimacy and trace are preserved **)

Definition ens_ok {dim} (E : ensemble dim) : Prop := Forall (fun st => qstate_ok (snd st)) E.

Lemma wf_interp_pos : forall {dim} (Σ : interp dim), wf_interp Σ -> forall u, (i_pos Σ u < dim)%nat.
Proof. intros dim Σ (_ & _ & H & _). exact H. Qed.

Lemma wf_interp_meas : forall {dim} (Σ : interp dim), wf_interp Σ ->
    forall M qs, meas_complete (i_mm Σ M qs) /\ forall m, WF_Matrix (m_op (i_mm Σ M qs) m).
Proof. intros dim Σ (_ & H & _). exact H. Qed.

Lemma wf_interp_unitary : forall {dim} (Σ : interp dim), wf_interp Σ ->
    forall U vs qs, WF_Unitary (i_uu Σ U vs qs).
Proof. intros dim Σ (H & _). exact H. Qed.

Lemma denote1_ok : forall {dim} (Σ : interp dim) L st,
    wf_interp Σ -> qstate_ok (snd st) -> ens_ok (denote1 Σ L st).
Proof.
  intros dim Σ L; induction L; intros [s ρ] Hwf Hok; simpl in *; unfold ens_ok.
  - constructor; [exact Hok | constructor].
  - constructor; [exact Hok | constructor].
  - constructor; [| constructor]. simpl. apply qstate_ok_init; [apply wf_interp_pos; exact Hwf | exact Hok].
  - constructor; [| constructor]. simpl. apply qstate_ok_unitary; [apply wf_interp_unitary; exact Hwf | exact Hok].
  - apply Forall_map. apply Forall_forall. intros m' Hm'. simpl.
    destruct (wf_interp_meas Σ Hwf m (resolve_regs Σ s l)) as [Hc HWF].
    apply qstate_ok_meas; [exact Hc | apply HWF | exact Hm' | exact Hok].
  - apply Forall_flat_map_intro. intros st Hst.
    apply IHL2; [exact Hwf |].
    pose proof (IHL1 (s, ρ) Hwf Hok) as H1. unfold ens_ok in H1.
    rewrite Forall_forall in H1. apply H1. exact Hst.
  - destruct (evalb Σ s b); [apply IHL1 | apply IHL2]; assumption.
Qed.

Lemma denote1_trace : forall {dim} (Σ : interp dim) L st,
    wf_interp Σ -> qstate_ok (snd st) -> re_trace (denote1 Σ L st) = fst (trace (snd st)).
Proof.
  intros dim Σ L; induction L; intros [s ρ] Hwf Hok; simpl in *.
  - unfold re_trace. simpl. lra.
  - unfold re_trace. simpl. lra.
  - unfold re_trace. simpl. rewrite trace_init; [lra | apply wf_interp_pos; exact Hwf | apply Hok].
  - unfold re_trace. simpl. unfold apply_unitary.
    rewrite trace_super_unitary; [lra | apply wf_interp_unitary; exact Hwf | apply Hok].
  - unfold re_trace. rewrite map_map. simpl.
    destruct (wf_interp_meas Σ Hwf m (resolve_regs Σ s l)) as [Hc _].
    apply (trace_meas_sum (i_mm Σ m (resolve_regs Σ s l)) ρ Hc). apply Hok.
  - change (re_trace ?E) with (Rsum (fun st => fst (trace (snd st))) E).
    rewrite Rsum_flat_map.
    pose proof (denote1_ok Σ L1 (s, ρ) Hwf Hok) as H1. unfold ens_ok in H1.
    rewrite Forall_forall in H1.
    erewrite Rsum_ext_in.
    2:{ intros st Hst. change (Rsum (fun st => fst (trace (snd st))) (denote1 Σ L2 st))
          with (re_trace (denote1 Σ L2 st)).
        apply IHL2; [exact Hwf | apply H1; exact Hst]. }
    apply (IHL1 (s, ρ) Hwf Hok).
  - destruct (evalb Σ s b); [apply (IHL1 (s, ρ)) | apply (IHL2 (s, ρ))]; assumption.
Qed.

(** ** Evaluation depends only on the variables read **)

Fixpoint eval_expr_agree (fn : funsym -> list val -> val) (s s' : store) (e : expr) {struct e} :
    (forall x, In x (expr_vars e) -> s x = s' x) -> eval_expr fn s e = eval_expr fn s' e.
Proof.
  destruct e as [v | y | f es]; simpl; intro H.
  - reflexivity.
  - apply H; left; reflexivity.
  - f_equal. revert H. induction es as [| e0 es' IHes]; intro H; simpl; [reflexivity |].
    f_equal.
    + apply eval_expr_agree. intros x Hx. apply H. simpl. apply in_or_app; left; exact Hx.
    + apply IHes. intros x Hx. apply H. simpl. apply in_or_app; right; exact Hx.
Qed.

Lemma eval_agree : forall {dim} (Σ : interp dim) s s' e,
    (forall x, In x (expr_vars e) -> s x = s' x) -> eval Σ s e = eval Σ s' e.
Proof. intros; apply eval_expr_agree; assumption. Qed.

Lemma evalb_agree : forall {dim} (Σ : interp dim) s s' b,
    (forall x, In x (bexpr_vars b) -> s x = s' x) -> evalb Σ s b = evalb Σ s' b.
Proof.
  intros dim Σ s s' b; induction b; intro H; simpl in *; try reflexivity.
  - f_equal. apply map_ext_in. intros e He. apply eval_expr_agree.
    intros x Hx. apply H. apply in_flat_map. exists e. auto.
  - rewrite IHb; [reflexivity | exact H].
  - rewrite IHb1, IHb2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
  - rewrite IHb1, IHb2; [reflexivity | |]; intros x Hx; apply H; apply in_or_app; auto.
Qed.

Lemma resolve_reg_agree : forall {dim} (Σ : interp dim) s s' q,
    (forall x, In x (reg_vars q) -> s x = s' x) -> resolve_reg Σ s q = resolve_reg Σ s' q.
Proof.
  intros dim Σ s s' [u | a e] H; simpl in *; [reflexivity |].
  rewrite (eval_agree Σ s s' e H). reflexivity.
Qed.

Lemma resolve_regs_agree : forall {dim} (Σ : interp dim) s s' qs,
    (forall x, In x (regs_vars qs) -> s x = s' x) -> resolve_regs Σ s qs = resolve_regs Σ s' qs.
Proof.
  intros dim Σ s s' qs H. unfold resolve_regs. apply map_ext_in. intros q Hq.
  apply resolve_reg_agree. intros x Hx. apply H. unfold regs_vars. apply in_flat_map. exists q. auto.
Qed.

Lemma gate_op_agree : forall {dim} (Σ : interp dim) s s' U ts qs,
    (forall x, In x (flat_map expr_vars ts ++ regs_vars qs) -> s x = s' x) ->
    gate_op Σ s U ts qs = gate_op Σ s' U ts qs.
Proof.
  intros dim Σ s s' U ts qs H. unfold gate_op.
  rewrite (resolve_regs_agree Σ s s' qs) by (intros x Hx; apply H; apply in_or_app; auto).
  f_equal. apply map_ext_in. intros e He. apply eval_agree.
  intros x Hx. apply H. apply in_or_app. left. apply in_flat_map. exists e. auto.
Qed.

Lemma meas_of_agree : forall {dim} (Σ : interp dim) s s' M qs,
    (forall x, In x (regs_vars qs) -> s x = s' x) -> meas_of Σ s M qs = meas_of Σ s' M qs.
Proof.
  intros dim Σ s s' M qs H. unfold meas_of. rewrite (resolve_regs_agree Σ s s' qs H). reflexivity.
Qed.

Lemma reg_pos_agree : forall {dim} (Σ : interp dim) s s' q,
    (forall x, In x (reg_vars q) -> s x = s' x) -> reg_pos Σ s q = reg_pos Σ s' q.
Proof.
  intros dim Σ s s' q H. unfold reg_pos. rewrite (resolve_reg_agree Σ s s' q H). reflexivity.
Qed.

(** Agreement with an update outside the variables concerned. **)
Lemma update_agree : forall (s : store) y v (xs : list var),
    ~ In y xs -> forall x, In x xs -> s x = (s ⟪ y ↦ v ⟫) x.
Proof.
  intros s y v xs Hy x Hx. rewrite store_update_neq; [reflexivity |].
  intro E; subst. contradiction.
Qed.

Lemma store_update_comm : forall (s : store) x y v w,
    x <> y -> (s ⟪ y ↦ v ⟫) ⟪ x ↦ w ⟫ = (s ⟪ x ↦ w ⟫) ⟪ y ↦ v ⟫.
Proof.
  intros s x y v w Hxy. apply functional_extensionality. intro z.
  unfold store_update.
  destruct (Nat.eqb x z) eqn:Ex; destruct (Nat.eqb y z) eqn:Ey; try reflexivity.
  apply Nat.eqb_eq in Ex, Ey. subst. contradiction.
Qed.

(** ** ⟦L⟧ changes only change(L) **)
Lemma denote1_store_frame : forall {dim} (Σ : interp dim) L st st',
    In st' (denote1 Σ L st) ->
    forall z, ~ In z (lblock_change L) -> fst st' z = fst st z.
Proof.
  intros dim Σ L; induction L; intros [s ρ] st' Hin z Hz; simpl in *.
  - destruct Hin as [<- | []]. reflexivity.
  - destruct Hin as [<- | []]. simpl. apply store_update_neq. intro E; apply Hz; left; exact E.
  - destruct Hin as [<- | []]. reflexivity.
  - destruct Hin as [<- | []]. reflexivity.
  - apply in_map_iff in Hin as (m' & <- & _). simpl. apply store_update_neq. intro E; apply Hz; left; exact E.
  - apply in_flat_map in Hin as (st1 & H1 & H2).
    rewrite (IHL2 st1 st' H2 z) by (intro E; apply Hz; apply in_or_app; auto).
    apply (IHL1 (s, ρ) st1 H1 z). intro E; apply Hz; apply in_or_app; auto.
  - destruct (evalb Σ s b).
    + apply (IHL1 (s, ρ) st' Hin z). intro E; apply Hz; apply in_or_app; auto.
    + apply (IHL2 (s, ρ) st' Hin z). intro E; apply Hz; apply in_or_app; auto.
Qed.

(** ** Updating a variable outside cv(L) commutes with ⟦L⟧ **)

Definition upd_st {dim} (y : var) (v : val) (st : cqstate dim) : cqstate dim :=
  ((fst st) ⟪ y ↦ v ⟫, snd st).

Lemma lblock_cv_read : forall L x, In x (lblock_read L) -> In x (lblock_cv L).
Proof. intros L x H. unfold lblock_cv. apply in_or_app. right. exact H. Qed.

Lemma lblock_cv_change : forall L x, In x (lblock_change L) -> In x (lblock_cv L).
Proof. intros L x H. unfold lblock_cv. apply in_or_app. left. exact H. Qed.

Lemma lblock_cv_seq_l : forall L1 L2 x, In x (lblock_cv L1) -> In x (lblock_cv (l_seq L1 L2)).
Proof.
  intros L1 L2 x H. unfold lblock_cv in *. simpl. apply in_app_or in H as [H | H];
    apply in_or_app; [left | right]; apply in_or_app; auto.
Qed.

Lemma lblock_cv_seq_r : forall L1 L2 x, In x (lblock_cv L2) -> In x (lblock_cv (l_seq L1 L2)).
Proof.
  intros L1 L2 x H. unfold lblock_cv in *. simpl. apply in_app_or in H as [H | H];
    apply in_or_app; [left | right]; apply in_or_app; auto.
Qed.

Lemma lblock_cv_if_l : forall b L1 L0 x, In x (lblock_cv L1) -> In x (lblock_cv (l_if b L1 L0)).
Proof.
  intros b L1 L0 x H. unfold lblock_cv in *. simpl. apply in_app_or in H as [H | H];
    apply in_or_app; [left | right]; apply in_or_app; auto. right. apply in_or_app. auto.
Qed.

Lemma lblock_cv_if_r : forall b L1 L0 x, In x (lblock_cv L0) -> In x (lblock_cv (l_if b L1 L0)).
Proof.
  intros b L1 L0 x H. unfold lblock_cv in *. simpl. apply in_app_or in H as [H | H];
    apply in_or_app; [left | right]; apply in_or_app; auto. right. apply in_or_app. auto.
Qed.

Lemma denote1_upd : forall {dim} (Σ : interp dim) L y v s ρ,
    ~ In y (lblock_cv L) ->
    denote1 Σ L (s ⟪ y ↦ v ⟫, ρ) = map (upd_st y v) (denote1 Σ L (s, ρ)).
Proof.
  intros dim Σ L y v; induction L; intros s ρ Hy; simpl.
  - reflexivity.
  - unfold upd_st. simpl.
    rewrite <- (eval_agree Σ s (s ⟪ y ↦ v ⟫) e)
      by (apply update_agree; intro H; apply Hy; apply lblock_cv_read; exact H).
    rewrite store_update_comm; [reflexivity |].
    intro E; subst. apply Hy. apply lblock_cv_change. left. reflexivity.
  - unfold upd_st. simpl.
    rewrite <- (reg_pos_agree Σ s (s ⟪ y ↦ v ⟫) r)
      by (apply update_agree; intro H; apply Hy; apply lblock_cv_read; exact H).
    reflexivity.
  - unfold upd_st. simpl.
    rewrite <- (gate_op_agree Σ s (s ⟪ y ↦ v ⟫) u l l0)
      by (apply update_agree; intro H; apply Hy; apply lblock_cv_read; exact H).
    reflexivity.
  - rewrite <- (meas_of_agree Σ s (s ⟪ y ↦ v ⟫) m l)
      by (apply update_agree; intro H; apply Hy; apply lblock_cv_read; exact H).
    rewrite map_map. apply map_ext. intro m'. unfold upd_st. simpl.
    rewrite store_update_comm; [reflexivity |].
    intro E; subst. apply Hy. apply lblock_cv_change. left. reflexivity.
  - rewrite IHL1 by (intro H; apply Hy; apply lblock_cv_seq_l; exact H).
    rewrite flat_map_map, map_flat_map.
    apply flat_map_ext_in. intros [s1 ρ1] _. unfold upd_st at 1. simpl.
    apply IHL2. intro H; apply Hy; apply lblock_cv_seq_r; exact H.
  - rewrite <- (evalb_agree Σ s (s ⟪ y ↦ v ⟫) b)
      by (apply update_agree; intro H; apply Hy; apply lblock_cv_read; apply in_or_app; auto).
    destruct (evalb Σ s b).
    + apply IHL1. intro H; apply Hy; apply lblock_cv_if_l; exact H.
    + apply IHL2. intro H; apply Hy; apply lblock_cv_if_r; exact H.
Qed.

(** ** The operators a block applies, with their positions **)

Inductive lblock_op {dim} (Σ : interp dim) : lblock -> Square (2 ^ dim) -> list nat -> Prop :=
| lop_init : forall q s n,
    lblock_op Σ (l_init q) (init_kraus (reg_pos Σ s q) n) [reg_pos Σ s q]
| lop_gate : forall U ts qs s,
    lblock_op Σ (l_ugate U ts qs) (gate_op Σ s U ts qs) (map (i_pos Σ) (resolve_regs Σ s qs))
| lop_meas : forall x M qs s m,
    lblock_op Σ (l_meas x M qs) (m_op (meas_of Σ s M qs) m) (map (i_pos Σ) (resolve_regs Σ s qs))
| lop_seq_l : forall L1 L2 K S, lblock_op Σ L1 K S -> lblock_op Σ (l_seq L1 L2) K S
| lop_seq_r : forall L1 L2 K S, lblock_op Σ L2 K S -> lblock_op Σ (l_seq L1 L2) K S
| lop_if_l : forall b L1 L0 K S, lblock_op Σ L1 K S -> lblock_op Σ (l_if b L1 L0) K S
| lop_if_r : forall b L1 L0 K S, lblock_op Σ L0 K S -> lblock_op Σ (l_if b L1 L0) K S.

Lemma lblock_op_sigma : forall {dim} (Σ : interp dim) L K S,
    lblock_op Σ L K S -> sigma_op Σ K S.
Proof.
  intros dim Σ L K S H; induction H; try assumption.
  - apply op_init.
  - apply op_gate.
  - apply op_meas.
Qed.

Lemma claims_incl : forall u F F', incl F F' -> claims u F -> claims u F'.
Proof.
  intros u F F' Hincl [H | (a & i & -> & H)].
  - left. apply Hincl. exact H.
  - right. exists a, i. split; [reflexivity | apply Hincl; exact H].
Qed.

Lemma resolve_reg_claims : forall {dim} (Σ : interp dim) s q,
    claims (resolve_reg Σ s q) (reg_claims q).
Proof.
  intros dim Σ s [[n | a i] | a e]; simpl.
  - left. left. reflexivity.
  - left. left. reflexivity.
  - right. exists a, (val_index (eval Σ s e)). split; [reflexivity | left; reflexivity].
Qed.

Lemma resolve_regs_claims : forall {dim} (Σ : interp dim) s qs u,
    In u (resolve_regs Σ s qs) -> claims u (flat_map reg_claims qs).
Proof.
  intros dim Σ s qs u Hu. unfold resolve_regs in Hu.
  apply in_map_iff in Hu as (q & <- & Hq).
  eapply claims_incl; [| apply resolve_reg_claims].
  intros c Hc. apply in_flat_map. exists q. auto.
Qed.

Lemma lblock_op_claims : forall {dim} (Σ : interp dim) L K S,
    lblock_op Σ L K S -> forall p, In p S -> exists u, claims u (lblock_qv L) /\ i_pos Σ u = p.
Proof.
  intros dim Σ L K S H; induction H; intros p Hp; simpl in *.
  - destruct Hp as [<- | []]. exists (resolve_reg Σ s q). split; [apply resolve_reg_claims | reflexivity].
  - apply in_map_iff in Hp as (u & <- & Hu). exists u. split; [exact (resolve_regs_claims Σ s qs u Hu) | reflexivity].
  - apply in_map_iff in Hp as (u & <- & Hu). exists u. split; [exact (resolve_regs_claims Σ s qs u Hu) | reflexivity].
  - destruct (IHlblock_op p Hp) as (u & Hu & <-). exists u. split; [| reflexivity].
    eapply claims_incl; [| exact Hu]. intros c Hc. apply in_or_app. auto.
  - destruct (IHlblock_op p Hp) as (u & Hu & <-). exists u. split; [| reflexivity].
    eapply claims_incl; [| exact Hu]. intros c Hc. apply in_or_app. auto.
  - destruct (IHlblock_op p Hp) as (u & Hu & <-). exists u. split; [| reflexivity].
    eapply claims_incl; [| exact Hu]. intros c Hc. apply in_or_app. auto.
  - destruct (IHlblock_op p Hp) as (u & Hu & <-). exists u. split; [| reflexivity].
    eapply claims_incl; [| exact Hu]. intros c Hc. apply in_or_app. auto.
Qed.

(** Two blocks whose quantum variables sit at disjoint positions
    ([qpos_disjoint], WellFormed.v) have commuting operators. **)
Lemma qpos_ops_commute : forall {dim} (Σ : interp dim) L L' K S K' S',
    wf_interp Σ -> qpos_disjoint Σ L L' ->
    lblock_op Σ L K S -> lblock_op Σ L' K' S' -> K × K' = K' × K.
Proof.
  intros dim Σ L L' K S K' S' (_ & _ & _ & Hcomm) Hq H H'.
  apply (Hcomm K S K' S'); [exact (lblock_op_sigma Σ L K S H) | exact (lblock_op_sigma Σ L' K' S' H') |].
  intros p Hp Hp'.
  destruct (lblock_op_claims Σ L K S H p Hp) as (u & Hu & Hu1).
  destruct (lblock_op_claims Σ L' K' S' H' p Hp') as (u' & Hu' & Hu2).
  apply (Hq u u' Hu Hu'). rewrite Hu1, Hu2. reflexivity.
Qed.

(** ** Kraus maps, and their commutation with ⟦L⟧ **)

Definition kraus {dim} (Ks : list (Square (2 ^ dim))) (ρ : qstate dim) : qstate dim :=
  fold_right (fun K acc => super K ρ .+ acc) Zero Ks.

Lemma kraus_single : forall {dim} (K : Square (2 ^ dim)) (ρ : qstate dim), kraus [K] ρ = super K ρ.
Proof. intros. unfold kraus. simpl. apply Mplus_0_r. Qed.

Lemma apply_init_kraus : forall {dim} p (ρ : qstate dim),
    apply_init p ρ = kraus [init_kraus p 0; init_kraus p 1] ρ.
Proof. intros. unfold apply_init, kraus. simpl. rewrite Mplus_0_r. reflexivity. Qed.

Lemma super_zero : forall {n} (K : Square n), super K Zero = Zero.
Proof. intros. unfold super. rewrite Mmult_0_r, Mmult_0_l. reflexivity. Qed.

Lemma kraus_plus : forall {dim} Ks (ρ1 ρ2 : qstate dim),
    kraus Ks (ρ1 .+ ρ2) = kraus Ks ρ1 .+ kraus Ks ρ2.
Proof.
  intros dim Ks ρ1 ρ2; induction Ks as [| K Ks IH]; unfold kraus in *; simpl.
  - rewrite Mplus_0_l. reflexivity.
  - rewrite IH, super_plus.
    rewrite !Mplus_assoc. f_equal. rewrite <- !Mplus_assoc. f_equal. apply Mplus_comm.
Qed.

Lemma kraus_super_comm : forall {dim} Ks (K' : Square (2 ^ dim)) (ρ : qstate dim),
    (forall K, In K Ks -> K × K' = K' × K) ->
    kraus Ks (super K' ρ) = super K' (kraus Ks ρ).
Proof.
  intros dim Ks K' ρ H; induction Ks as [| K Ks IH]; unfold kraus in *; simpl.
  - rewrite super_zero. reflexivity.
  - rewrite super_plus, IH by (intros K0 HK0; apply H; right; exact HK0).
    rewrite super_comm; [reflexivity |]. apply H. left. reflexivity.
Qed.

Lemma kraus_kraus_comm : forall {dim} Ks Ks' (ρ : qstate dim),
    (forall K K', In K Ks -> In K' Ks' -> K × K' = K' × K) ->
    kraus Ks (kraus Ks' ρ) = kraus Ks' (kraus Ks ρ).
Proof.
  intros dim Ks Ks' ρ H; induction Ks' as [| K' Ks' IH].
  - unfold kraus at 2 4. simpl. unfold kraus. induction Ks as [| K Ks IHK]; simpl; [reflexivity |].
    rewrite super_zero, Mplus_0_l. apply IHK. intros K0 K'0 HK0 [].
  - change (kraus (K' :: Ks') ?ρ0) with (super K' ρ0 .+ kraus Ks' ρ0).
    rewrite kraus_plus, IH by (intros K K0 HK HK0; apply H; [exact HK | right; exact HK0]).
    rewrite kraus_super_comm; [reflexivity |]. intros K HK. apply H; [exact HK | left; reflexivity].
Qed.

Lemma denote1_qmap : forall {dim} (Σ : interp dim) L Ks s ρ,
    (forall K K' S', In K Ks -> lblock_op Σ L K' S' -> K × K' = K' × K) ->
    denote1 Σ L (s, kraus Ks ρ) = map (fun st => (fst st, kraus Ks (snd st))) (denote1 Σ L (s, ρ)).
Proof.
  intros dim Σ L Ks; induction L; intros s ρ H; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite !apply_init_kraus. rewrite kraus_kraus_comm; [reflexivity |].
    intros K K' HK HK'. symmetry. apply (H K' K [reg_pos Σ s r] HK').
    destruct HK as [<- | [<- | []]]; apply lop_init.
  - unfold apply_unitary. rewrite kraus_super_comm; [reflexivity |].
    intros K HK. eapply H; [exact HK | apply lop_gate].
  - rewrite map_map. apply map_ext. intro m'. simpl. unfold apply_meas.
    rewrite kraus_super_comm; [reflexivity |].
    intros K HK. eapply H; [exact HK | apply lop_meas].
  - rewrite IHL1 by (intros K K' S' HK HK'; apply (H K K' S' HK); apply lop_seq_l; exact HK').
    rewrite flat_map_map, map_flat_map.
    apply flat_map_ext_in. intros [s1 ρ1] _. simpl.
    apply IHL2. intros K K' S' HK HK'; apply (H K K' S' HK); apply lop_seq_r; exact HK'.
  - destruct (evalb Σ s b).
    + apply IHL1. intros K K' S' HK HK'; apply (H K K' S' HK); apply lop_if_l; exact HK'.
    + apply IHL2. intros K K' S' HK HK'; apply (H K K' S' HK); apply lop_if_r; exact HK'.
Qed.

(** ** Independent blocks commute **)

Definition indep {dim} (Σ : interp dim) (L L' : lblock) : Prop :=
  disjoint (lblock_change L) (lblock_cv L')
  /\ disjoint (lblock_change L') (lblock_cv L)
  /\ qpos_disjoint Σ L L'.

Lemma indep_sym : forall {dim} (Σ : interp dim) L L', indep Σ L L' -> indep Σ L' L.
Proof.
  intros dim Σ L L' (H1 & H2 & H3). split; [exact H2 | split; [exact H1 |]].
  intros u u' Hu Hu' E. apply (H3 u' u Hu' Hu). symmetry. exact E.
Qed.

(** Independence passes to sub-blocks of the first argument. **)
Lemma indep_mono : forall {dim} (Σ : interp dim) L1 L L',
    incl (lblock_change L1) (lblock_change L) ->
    incl (lblock_cv L1) (lblock_cv L) ->
    incl (lblock_qv L1) (lblock_qv L) ->
    indep Σ L L' -> indep Σ L1 L'.
Proof.
  intros dim Σ L1 L L' Hc Hcv Hq (H1 & H2 & H3). split; [| split].
  - intros x Hx. apply H1. apply Hc. exact Hx.
  - intros x Hx Hx'. apply (H2 x Hx). apply Hcv. exact Hx'.
  - intros u u' Hu Hu'. apply H3; [| exact Hu']. eapply claims_incl; [exact Hq | exact Hu].
Qed.

Lemma indep_seq_l : forall {dim} (Σ : interp dim) L1 L2 L', indep Σ (l_seq L1 L2) L' -> indep Σ L1 L'.
Proof.
  intros dim Σ L1 L2 L' H. eapply indep_mono; [| | | exact H].
  - intros x Hx. simpl. apply in_or_app. auto.
  - intros x Hx. apply lblock_cv_seq_l. exact Hx.
  - intros c Hc. simpl. apply in_or_app. auto.
Qed.

Lemma indep_seq_r : forall {dim} (Σ : interp dim) L1 L2 L', indep Σ (l_seq L1 L2) L' -> indep Σ L2 L'.
Proof.
  intros dim Σ L1 L2 L' H. eapply indep_mono; [| | | exact H].
  - intros x Hx. simpl. apply in_or_app. auto.
  - intros x Hx. apply lblock_cv_seq_r. exact Hx.
  - intros c Hc. simpl. apply in_or_app. auto.
Qed.

Lemma indep_if_l : forall {dim} (Σ : interp dim) b L1 L0 L', indep Σ (l_if b L1 L0) L' -> indep Σ L1 L'.
Proof.
  intros dim Σ b L1 L0 L' H. eapply indep_mono; [| | | exact H].
  - intros x Hx. simpl. apply in_or_app. auto.
  - intros x Hx. apply lblock_cv_if_l. exact Hx.
  - intros c Hc. simpl. apply in_or_app. auto.
Qed.

Lemma indep_if_r : forall {dim} (Σ : interp dim) b L1 L0 L', indep Σ (l_if b L1 L0) L' -> indep Σ L0 L'.
Proof.
  intros dim Σ b L1 L0 L' H. eapply indep_mono; [| | | exact H].
  - intros x Hx. simpl. apply in_or_app. auto.
  - intros x Hx. apply lblock_cv_if_r. exact Hx.
  - intros c Hc. simpl. apply in_or_app. auto.
Qed.

(** The stores ⟦L'⟧ produces agree with the input on everything L reads. **)
Lemma indep_read_agree : forall {dim} (Σ : interp dim) L L' st st' xs,
    indep Σ L L' -> incl xs (lblock_read L) -> In st' (denote1 Σ L' st) ->
    forall x, In x xs -> fst st x = fst st' x.
Proof.
  intros dim Σ L L' st st' xs (H1 & H2 & _) Hxs Hst' x Hx. symmetry.
  apply (denote1_store_frame Σ L' st st' Hst' x).
  intro Hc. apply (H2 x Hc). apply lblock_cv_read. apply Hxs. exact Hx.
Qed.

Lemma comm2 : forall {dim} (Σ : interp dim) L L' st,
    wf_interp Σ -> indep Σ L L' ->
    Permutation (flat_map (denote1 Σ L') (denote1 Σ L st))
                (flat_map (denote1 Σ L) (denote1 Σ L' st)).
Proof.
  intros dim Σ L; induction L; intros L' [s ρ] Hwf Hind; simpl.
  - (* skip *) rewrite app_nil_r, flat_map_singleton. apply Permutation_refl.
  - (* assign *)
    rewrite app_nil_r. rewrite denote1_upd.
    2:{ intro Hc. destruct Hind as (H1 & _). apply (H1 v); [left; reflexivity | exact Hc]. }
    rewrite flat_map_single_map.
    erewrite map_ext_in; [apply Permutation_refl |].
    intros st' Hst'. unfold upd_st. f_equal. f_equal.
    apply eval_agree. apply (indep_read_agree Σ (l_assign v e) L' (s, ρ) st' (expr_vars e) Hind).
    + intros x Hx. exact Hx.
    + exact Hst'.
  - (* init *)
    rewrite app_nil_r. rewrite apply_init_kraus.
    rewrite (denote1_qmap Σ L' [init_kraus (reg_pos Σ s r) 0; init_kraus (reg_pos Σ s r) 1] s ρ).
    2:{ intros K K' S' HK HK'. destruct Hind as (_ & _ & Hq).
        apply (qpos_ops_commute Σ (l_init r) L' K [reg_pos Σ s r] K' S' Hwf Hq); [| exact HK'].
        destruct HK as [<- | [<- | []]]; apply lop_init. }
    rewrite flat_map_single_map.
    erewrite map_ext_in; [apply Permutation_refl |].
    intros st' Hst'. cbv beta. rewrite apply_init_kraus. f_equal.
    rewrite (reg_pos_agree Σ (fst st') s r); [reflexivity |].
    intros x Hx. symmetry. apply (indep_read_agree Σ (l_init r) L' (s, ρ) st' (reg_vars r) Hind); auto.
    intros z Hz. exact Hz.
  - (* unitary *)
    rewrite app_nil_r. unfold apply_unitary. rewrite <- kraus_single.
    rewrite (denote1_qmap Σ L' [gate_op Σ s u l l0] s ρ).
    2:{ intros K K' S' HK HK'. destruct Hind as (_ & _ & Hq).
        apply (qpos_ops_commute Σ (l_ugate u l l0) L' K (map (i_pos Σ) (resolve_regs Σ s l0)) K' S' Hwf Hq); [| exact HK'].
        destruct HK as [<- | []]; apply lop_gate. }
    rewrite flat_map_single_map.
    erewrite map_ext_in; [apply Permutation_refl |].
    intros st' Hst'. cbv beta. rewrite kraus_single. f_equal.
    rewrite (gate_op_agree Σ (fst st') s u l l0); [reflexivity |].
    intros x Hx. symmetry.
    apply (indep_read_agree Σ (l_ugate u l l0) L' (s, ρ) st' (flat_map expr_vars l ++ regs_vars l0) Hind); auto.
    intros z Hz. exact Hz.
  - (* meas *)
    set (Mq := meas_of Σ s m l).
    assert (Hmq : forall st', In st' (denote1 Σ L' (s, ρ)) -> meas_of Σ (fst st') m l = Mq).
    { intros st' Hst'. unfold Mq. apply meas_of_agree.
      intros x Hx. symmetry. apply (indep_read_agree Σ (l_meas v m l) L' (s, ρ) st' (regs_vars l) Hind); auto.
      intros z Hz. exact Hz. }
    rewrite flat_map_map.
    erewrite flat_map_ext_in with (l := denote1 Σ L' (s, ρ))
      (g := fun st' => flat_map (fun m' => [((fst st') ⟪ v ↦ outcome_val m' ⟫, apply_meas Mq m' (snd st'))]) (m_outcomes Mq)).
    2:{ intros st' Hst'. rewrite (Hmq st' Hst'). rewrite flat_map_single_map. reflexivity. }
    erewrite flat_map_ext_in with (l := m_outcomes Mq)
      (g := fun m' => flat_map (fun st' => [((fst st') ⟪ v ↦ outcome_val m' ⟫, apply_meas Mq m' (snd st'))]) (denote1 Σ L' (s, ρ))).
    2:{ intros m' _. simpl. rewrite denote1_upd.
        2:{ intro Hc. destruct Hind as (H1 & _). apply (H1 v); [left; reflexivity | exact Hc]. }
        unfold apply_meas. rewrite <- kraus_single.
        rewrite (denote1_qmap Σ L' [m_op Mq m'] s ρ).
        2:{ intros K K' S' HK HK'. destruct Hind as (_ & _ & Hq).
            apply (qpos_ops_commute Σ (l_meas v m l) L' K (map (i_pos Σ) (resolve_regs Σ s l)) K' S' Hwf Hq); [| exact HK'].
            destruct HK as [<- | []]; apply lop_meas. }
        rewrite map_map, flat_map_single_map. apply map_ext. intros st'.
        cbv beta. unfold upd_st. cbn [fst snd]. rewrite kraus_single. reflexivity. }
    apply flat_map_swap.
  - (* seq *)
    rewrite flat_map_flat_map.
    eapply Permutation_trans.
    { apply Permutation_flat_map_ext_in. intros st1 _.
      apply (IHL2 L' st1 Hwf (indep_seq_r Σ L1 L2 L' Hind)). }
    rewrite <- flat_map_flat_map.
    eapply Permutation_trans.
    { apply Permutation_flat_map. apply (IHL1 L' (s, ρ) Hwf (indep_seq_l Σ L1 L2 L' Hind)). }
    rewrite flat_map_flat_map. apply Permutation_refl.
  - (* if *)
    assert (Hb : forall st', In st' (denote1 Σ L' (s, ρ)) -> evalb Σ (fst st') b = evalb Σ s b).
    { intros st' Hst'. apply evalb_agree. intros x Hx. symmetry.
      apply (indep_read_agree Σ (l_if b L1 L2) L' (s, ρ) st' (bexpr_vars b) Hind); auto.
      intros z Hz. simpl. apply in_or_app. auto. }
    erewrite flat_map_ext_in with (l := denote1 Σ L' (s, ρ))
      (g := fun st' => if evalb Σ s b then denote1 Σ L1 st' else denote1 Σ L2 st')
      by (intros st' Hst'; rewrite (Hb st' Hst'); reflexivity).
    destruct (evalb Σ s b).
    + apply (IHL1 L' (s, ρ) Hwf (indep_if_l Σ b L1 L2 L' Hind)).
    + apply (IHL2 L' (s, ρ) Hwf (indep_if_r Σ b L1 L2 L' Hind)).
Qed.

(** ** Running a list of blocks in order **)

Fixpoint run {dim} (Σ : interp dim) (Ls : list lblock) (st : cqstate dim) : ensemble dim :=
  match Ls with
  | []       => [st]
  | L :: Ls' => flat_map (run Σ Ls') (denote1 Σ L st)
  end.

Lemma run_app : forall {dim} (Σ : interp dim) Ls1 Ls2 st,
    run Σ (Ls1 ++ Ls2) st = flat_map (run Σ Ls2) (run Σ Ls1 st).
Proof.
  intros dim Σ Ls1; induction Ls1 as [| L Ls1 IH]; intros Ls2 st; simpl.
  - rewrite app_nil_r. reflexivity.
  - rewrite flat_map_flat_map. apply flat_map_ext_in. intros st1 _. apply IH.
Qed.

Lemma run_single : forall {dim} (Σ : interp dim) L st, run Σ [L] st = denote1 Σ L st.
Proof. intros. simpl. apply flat_map_singleton. Qed.

(** A block independent of everything before it can be run first. **)
Lemma run_move_front : forall {dim} (Σ : interp dim) Ls1 L Ls2 st,
    wf_interp Σ -> Forall (fun L' => indep Σ L L') Ls1 ->
    Permutation (run Σ (Ls1 ++ L :: Ls2) st) (flat_map (run Σ (Ls1 ++ Ls2)) (denote1 Σ L st)).
Proof.
  intros dim Σ Ls1; induction Ls1 as [| L1 Ls1 IH]; intros L Ls2 st Hwf HF; simpl.
  - apply Permutation_refl.
  - inversion HF; subst.
    eapply Permutation_trans.
    { apply Permutation_flat_map_ext_in. intros st1 _. apply (IH L Ls2 st1 Hwf H2). }
    rewrite <- flat_map_flat_map.
    eapply Permutation_trans.
    { apply Permutation_flat_map. apply Permutation_sym. apply (comm2 Σ L L1 st Hwf H1). }
    rewrite flat_map_flat_map. apply Permutation_refl.
Qed.

(** A block independent of a whole list commutes with running it. **)
Lemma run_comm_block : forall {dim} (Σ : interp dim) L Ls st,
    wf_interp Σ -> Forall (fun L' => indep Σ L L') Ls ->
    Permutation (flat_map (denote1 Σ L) (run Σ Ls st)) (flat_map (run Σ Ls) (denote1 Σ L st)).
Proof.
  intros dim Σ L Ls st Hwf HF.
  assert (H1 : flat_map (denote1 Σ L) (run Σ Ls st) = run Σ (Ls ++ [L]) st).
  { rewrite run_app. apply flat_map_ext_in. intros st' _. symmetry. apply run_single. }
  rewrite H1.
  eapply Permutation_trans; [apply (run_move_front Σ Ls L [] st Hwf HF) |].
  rewrite app_nil_r. apply Permutation_refl.
Qed.

Lemma run_seq_all : forall {dim} (Σ : interp dim) Ls st, run Σ Ls st = denote1 Σ (seq_all Ls) st.
Proof.
  intros dim Σ Ls; induction Ls as [| L Ls IH]; intro st; simpl.
  - reflexivity.
  - destruct Ls as [| L' Ls'].
    + simpl. apply flat_map_singleton.
    + simpl. apply flat_map_ext_in. intros st1 _. apply IH.
Qed.

Lemma run_store_frame : forall {dim} (Σ : interp dim) Ls st st',
    In st' (run Σ Ls st) ->
    forall z, (forall L, In L Ls -> ~ In z (lblock_change L)) -> fst st' z = fst st z.
Proof.
  intros dim Σ Ls; induction Ls as [| L Ls IH]; intros st st' Hin z Hz; simpl in *.
  - destruct Hin as [<- | []]. reflexivity.
  - apply in_flat_map in Hin as (st1 & H1 & H2).
    rewrite (IH st1 st' H2 z) by (intros L' HL'; apply Hz; right; exact HL').
    apply (denote1_store_frame Σ L st st1 H1 z). apply Hz. left. reflexivity.
Qed.

Lemma run_ok : forall {dim} (Σ : interp dim) Ls st,
    wf_interp Σ -> qstate_ok (snd st) -> ens_ok (run Σ Ls st).
Proof.
  intros dim Σ Ls; induction Ls as [| L Ls IH]; intros st Hwf Hok; simpl.
  - constructor; [exact Hok | constructor].
  - apply Forall_flat_map_intro. intros st1 H1. apply IH; [exact Hwf |].
    pose proof (denote1_ok Σ L st Hwf Hok) as H. unfold ens_ok in H. rewrite Forall_forall in H.
    apply H. exact H1.
Qed.

Lemma run_trace : forall {dim} (Σ : interp dim) Ls st,
    wf_interp Σ -> qstate_ok (snd st) -> re_trace (run Σ Ls st) = fst (trace (snd st)).
Proof.
  intros dim Σ Ls; induction Ls as [| L Ls IH]; intros st Hwf Hok; simpl.
  - unfold re_trace. simpl. lra.
  - change (re_trace ?E) with (Rsum (fun st => fst (trace (snd st))) E).
    rewrite Rsum_flat_map.
    pose proof (denote1_ok Σ L st Hwf Hok) as H. unfold ens_ok in H. rewrite Forall_forall in H.
    erewrite Rsum_ext_in.
    2:{ intros st1 Hst1. change (Rsum (fun st => fst (trace (snd st))) (run Σ Ls st1))
          with (re_trace (run Σ Ls st1)). apply IH; [exact Hwf | apply H; exact Hst1]. }
    apply denote1_trace; assumption.
Qed.
