(** * SchedulerIndependence — Lemma 5.3 (Appendix A.7).

    "Lemma 5.3 (Scheduler independence).  Let P have compatible branches.
    All computations from the same input cq-state (σ, ρ) have the same
    terminated part ⋃_n term(G_n).  The same holds for computations that
    start with classical state τ, quantum state η, and every process at
    the start of its do … od loop."

    The proof here does not reorder computations into the checkpoint
    normal form of Lemma A.8.  It compares every computation with one
    canonical object: for a checkpoint (τ, η) and a depth k, [T k] is the
    multiset of final checkpoints reached by at most k rendezvous when the
    first enabled pair fires at every checkpoint.  Lemma A.12 (Part 3)
    shows that enabled rendezvous commute, hence (Part 4, Lemma A.13) that
    [T] does not depend on which enabled pair fires first.  Part 5 follows
    a computation round by round: every occurrence carries the number of
    rendezvous on its lineage, and the multiset of its virtual completions
    at the remaining depth is invariant, so term(G_n) is below the
    canonical multiset at depth n, and the canonical multiset at depth k
    is below term(G_n) once n exceeds the longest lineage with k
    rendezvous.  Lemma 5.3 then states that the terminated parts of any
    two computations are mutually cofinal, and Post_Δ and NT do not depend
    on the computation.

    Two placements of Σ enter: the quantum variables of distinct processes
    sit at distinct positions ([separated], as in the soundness proof),
    and the footprint-disjoint bodies of two branches of one process do as
    well ([branch_positions]); the paper has both from "qVar is a set of
    quantum variables, each representing a qubit". **)

From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat ZArith.ZArith Reals.Reals
                           Lra Lia Bool.Bool.
From Stdlib Require Import Logic.Classical_Prop.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules ListFacts TraceFacts Denotation SoundnessFacts
                                Configurations Distributed WlpFacts ProgCompleteness Completeness.
Import ListNotations.

Local Open Scope R_scope.

(* The hypothesis [branch_positions] is defined in WellFormed.v, and the
   conclusion [same_terminated] (the same multiset ⋃_n term(G_n)) in
   Semantics.v; the statements of Lemma 5.3 are at the end of the file,
   after the proof. *)

(** ** Sub-multisets **)
Lemma submset_refl : forall {A} (E : list A), submset E E.
Proof. intros. exists []. rewrite app_nil_r. apply Permutation_refl. Qed.

Lemma submset_trans : forall {A} (E F G : list A), submset E F -> submset F G -> submset E G.
Proof.
  intros A E F G [r1 H1] [r2 H2]. exists (r1 ++ r2). rewrite app_assoc.
  eapply Permutation_trans; [exact H2 | apply Permutation_app_tail; exact H1].
Qed.

Lemma submset_perm_l : forall {A} (E E' F : list A), Permutation E E' -> submset E F -> submset E' F.
Proof.
  intros A E E' F Hp [r H]. exists r. eapply Permutation_trans; [exact H | apply Permutation_app_tail; exact Hp].
Qed.

Lemma submset_perm_r : forall {A} (E F F' : list A), Permutation F F' -> submset E F -> submset E F'.
Proof.
  intros A E F F' Hp [r H]. exists r. eapply Permutation_trans; [apply Permutation_sym; exact Hp | exact H].
Qed.

Lemma submset_app_mono : forall {A} (E E' F F' : list A),
    submset E F -> submset E' F' -> submset (E ++ E') (F ++ F').
Proof.
  intros A E E' F F' [r H] [r' H']. exists (r ++ r').
  eapply Permutation_trans; [apply Permutation_app; [exact H | exact H'] |].
  (* (E ++ r) ++ (E' ++ r')  ~  (E ++ E') ++ (r ++ r') *)
  rewrite <- !app_assoc. apply Permutation_app_head.
  (* r ++ E' ++ r'  ~  E' ++ r ++ r' *)
  apply Permutation_app_swap_app.
Qed.

Lemma submset_flat_map : forall {A B} (f g : A -> list B) (l : list A),
    (forall a, In a l -> submset (f a) (g a)) -> submset (flat_map f l) (flat_map g l).
Proof.
  intros A B f g l H; induction l as [| a l IH]; simpl; [apply submset_refl |].
  apply submset_app_mono; [apply H; left; reflexivity | apply IH; intros b Hb; apply H; right; exact Hb].
Qed.

Lemma submset_nil_l : forall {A} (F : list A), submset [] F.
Proof. intros. exists F. apply Permutation_refl. Qed.

Lemma submset_in : forall {A} (E F : list A) x, submset E F -> In x E -> In x F.
Proof. intros A E F x [r H] Hx. eapply Permutation_in; [apply Permutation_sym; exact H | apply in_or_app; auto]. Qed.

Section Sched.
  Context {dim : nat} (Σ : interp dim) (P : program).
  Hypothesis Hwf : wf_interp Σ.
  Hypothesis Hwfp : well_formed P.
  Hypothesis Hsep : separated Σ P.
  Hypothesis Hcomp : compatible_branches Σ P.
  Hypothesis Hpos : branch_positions Σ P.

  Lemma Hown : ownership P.
  Proof. apply Hwfp. Qed.

  Lemma Hp2p : point_to_point P.
  Proof. apply Hwfp. Qed.

  (** ************************************************************** **)
  (** * Part 1 — Rendezvous at a checkpoint, and the canonical multiset **)
  (** ************************************************************** **)

  (** A rendezvous d = (i, a, j, b) with Eff ≡ x := e, carried by its two
      branches. **)
  Record rdv : Type := mk_rdv {
    r_i : nat; r_j : nat; r_bra : branch; r_brb : branch; r_x : var; r_e : expr
  }.

  (** "A matching pair d is enabled at a main-loop configuration (τ, η) if
      τ ⊨ g_d." **)
  Definition rdv_enabled (τ : store) (d : rdv) : Prop :=
    r_i d <> r_j d
    /\ (exists Si, nth_error P (r_i d) = Some Si /\ In (r_bra d) (p_loop Si))
    /\ (exists Sj, nth_error P (r_j d) = Some Sj /\ In (r_brb d) (p_loop Sj))
    /\ eff (br_act (r_bra d)) (br_act (r_brb d)) = Some (l_assign (r_x d) (r_e d))
    /\ evalb Σ τ (br_cond (r_bra d)) = true /\ evalb Σ τ (br_cond (r_brb d)) = true.

  (** ⟦B_d⟧(τ, η) **)
  Definition rdv_block (d : rdv) (st : cqstate dim) : ensemble dim :=
    denote1 Σ (comm_block (r_bra d) (r_brb d) (r_x d) (r_e d)) st.

  (** The same rendezvous, listed from the other side. **)
  Definition rdv_swap (d : rdv) : rdv := mk_rdv (r_j d) (r_i d) (r_brb d) (r_bra d) (r_x d) (r_e d).
  Definition same_rdv (d1 d2 : rdv) : Prop := d2 = d1 \/ d2 = rdv_swap d1.

  (** The enabled pairs, enumerated. **)
  Definition rdv_cands (τ : store) : list rdv :=
    flat_map (fun i => match nth_error P i with
      | Some Si =>
          flat_map (fun j => if Nat.eqb i j then [] else
            match nth_error P j with
            | Some Sj =>
                flat_map (fun bra => flat_map (fun brb =>
                   match eff (br_act bra) (br_act brb) with
                   | Some (l_assign x e) =>
                       if andb (evalb Σ τ (br_cond bra)) (evalb Σ τ (br_cond brb))
                       then [mk_rdv i j bra brb x e] else []
                   | _ => []
                   end) (p_loop Sj)) (p_loop Si)
            | None => []
            end) (seq 0 (length P))
      | None => []
      end) (seq 0 (length P)).

  Lemma rdv_cands_sound : forall τ d, In d (rdv_cands τ) -> rdv_enabled τ d.
  Proof.
    intros τ d Hin. unfold rdv_cands in Hin.
    apply in_flat_map in Hin as (i & _ & Hin).
    destruct (nth_error P i) as [Si |] eqn:HSi; [| contradiction].
    apply in_flat_map in Hin as (j & _ & Hin).
    destruct (Nat.eqb i j) eqn:Hij; [contradiction |]. apply Nat.eqb_neq in Hij.
    destruct (nth_error P j) as [Sj |] eqn:HSj; [| contradiction].
    apply in_flat_map in Hin as (bra & Hbra & Hin). apply in_flat_map in Hin as (brb & Hbrb & Hin).
    destruct (eff (br_act bra) (br_act brb)) as [[| x e | | | | |] |] eqn:Heff; simpl in Hin; try contradiction.
    destruct (andb (evalb Σ τ (br_cond bra)) (evalb Σ τ (br_cond brb))) eqn:Hg; [| contradiction].
    apply andb_true_iff in Hg as [Hga Hgb]. destruct Hin as [<- | []].
    split; [exact Hij | split; [exists Si; auto | split; [exists Sj; auto | auto]]].
  Qed.

  Lemma rdv_cands_complete : forall τ d, rdv_enabled τ d -> In d (rdv_cands τ).
  Proof.
    intros τ [i j bra brb x e] (Hij & (Si & HSi & Hbra) & (Sj & HSj & Hbrb) & Heff & Hga & Hgb). simpl in *.
    unfold rdv_cands. apply in_flat_map. exists i. split.
    { apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HSi. discriminate. }
    rewrite HSi. apply in_flat_map. exists j. split.
    { apply in_seq. split; [lia |]. apply nth_error_Some. rewrite HSj. discriminate. }
    replace (Nat.eqb i j) with false by (symmetry; apply Nat.eqb_neq; exact Hij).
    rewrite HSj. apply in_flat_map. exists bra. split; [exact Hbra |].
    apply in_flat_map. exists brb. split; [exact Hbrb |].
    rewrite Heff, Hga, Hgb. simpl. left. reflexivity.
  Qed.

  (** Final checkpoints: τ ⊨ TERM. **)
  Definition finalb (τ : store) : bool := formula_holds Σ τ (term_formula P).

  Lemma enabled_not_final : forall τ d, rdv_enabled τ d -> finalb τ = false.
  Proof.
    intros τ d (_ & (Si & HSi & Hbra) & _ & _ & Hga & _).
    destruct (finalb τ) eqn:Hf; [| reflexivity]. exfalso.
    pose proof (term_formula_guards Σ P τ Hf (r_i d) Si HSi) as Hall.
    rewrite forallb_forall in Hall. specialize (Hall _ Hbra). rewrite Hga in Hall. discriminate.
  Qed.

  (** The canonical multiset at depth k: the first enabled pair fires. **)
  Fixpoint T (k : nat) (st : cqstate dim) : ensemble dim :=
    match k with
    | 0 => if finalb (fst st) then [st] else []
    | S k' => match rdv_cands (fst st) with
              | d :: _ => flat_map (T k') (rdv_block d st)
              | [] => if finalb (fst st) then [st] else []
              end
    end.

  Lemma T_final : forall k st, finalb (fst st) = true -> T k st = [st].
  Proof.
    intros k st Hf. destruct k as [| k]; simpl; [rewrite Hf; reflexivity |].
    destruct (rdv_cands (fst st)) as [| d l] eqn:Hc; [rewrite Hf; reflexivity |].
    exfalso. pose proof (rdv_cands_sound (fst st) d) as Hd. rewrite Hc in Hd.
    specialize (Hd (or_introl eq_refl)). rewrite (enabled_not_final _ _ Hd) in Hf. discriminate.
  Qed.

  Lemma T_stuck : forall k st, finalb (fst st) = false -> rdv_cands (fst st) = [] -> T k st = [].
  Proof.
    intros [| k] st Hf Hc; simpl; [rewrite Hf; reflexivity | rewrite Hc, Hf; reflexivity].
  Qed.

  (** ************************************************************** **)
  (** * Part 2 — Blocks owned by processes                            **)
  (** ************************************************************** **)

  (** A block of process k: the code of a branch body, or the
      communication effect x := v received by k. **)
  Definition owned (k : nat) (L : lblock) : Prop :=
    exists Sk, nth_error P k = Some Sk /\ res_sub (r_more L) Sk.

  Lemma owned_indep : forall k k' L L', k <> k' -> owned k L -> owned k' L' -> indep Σ L L'.
  Proof.
    intros k k' L L' Hne (Sk & HSk & Hs) (Sk' & HSk' & Hs').
    apply (blocks_indep Σ P k k' Sk Sk' L L' Hown Hsep Hne HSk HSk' Hs Hs').
  Qed.

  Lemma owned_body : forall k Sk br, nth_error P k = Some Sk -> In br (p_loop Sk) -> owned k (br_body br).
  Proof.
    intros k Sk br HSk Hbr. exists Sk. split; [exact HSk |].
    split; [| split]; simpl; auto using gproc_change_body, gproc_read_body, gproc_qv_body.
  Qed.

  Lemma owned_recv : forall k Sk br x (v : val),
      nth_error P k = Some Sk -> In br (p_loop Sk) -> In x (caction_change (br_act br)) ->
      owned k (l_assign x (e_val v)).
  Proof.
    intros k Sk br x v HSk Hbr Hx. exists Sk. split; [exact HSk |].
    split; [| split]; simpl.
    - intros z [<- | []]. apply (gproc_change_act Sk br Hbr). exact Hx.
    - intros z [].
    - intros z [].
  Qed.

  Lemma owned_change_frame : forall k k' Sk' L z,
      k <> k' -> owned k L -> nth_error P k' = Some Sk' -> In z (gproc_cv Sk') -> ~ In z (lblock_change L).
  Proof.
    intros k k' Sk' L z Hne (Sk & HSk & (Hc & _ & _)) HSk' Hz Hin.
    apply (Hown k k' Sk Sk' Hne HSk HSk') with (x := z); [apply Hc; exact Hin | exact Hz].
  Qed.

  (** Running blocks owned by processes other than k' leaves k's variables
      alone. **)
  Lemma run_owned_frame : forall (ls : list lblock) st st' k' Sk',
      (forall L, In L ls -> exists k, k <> k' /\ owned k L) ->
      In st' (run Σ ls st) -> nth_error P k' = Some Sk' ->
      forall z, In z (gproc_cv Sk') -> fst st' z = fst st z.
  Proof.
    intros ls st st' k' Sk' Hls Hin HSk' z Hz.
    apply (run_store_frame Σ ls st st' Hin). intros L HL.
    destruct (Hls L HL) as (k & Hne & Hk). apply (owned_change_frame k k' Sk' L z Hne Hk HSk' Hz).
  Qed.

  (** Tagged block lists, and the reorderings the proof uses. **)
  Definition tagged := list (nat * lblock).
  Definition owned_all (l : tagged) : Prop := Forall (fun p => owned (fst p) (snd p)) l.

  Definition keep (k : nat) (l : tagged) : tagged := filter (fun p => Nat.eqb (fst p) k) l.
  Definition drop (k : nat) (l : tagged) : tagged := filter (fun p => negb (Nat.eqb (fst p) k)) l.

  Lemma owned_all_app : forall l1 l2, owned_all l1 -> owned_all l2 -> owned_all (l1 ++ l2).
  Proof. intros. apply Forall_app. auto. Qed.

  Lemma owned_all_filter : forall f l, owned_all l -> owned_all (filter f l).
  Proof. intros f l H. unfold owned_all in *. apply Forall_forall. intros p Hp. apply filter_In in Hp as [Hp _]. rewrite Forall_forall in H. auto. Qed.

  (** Moving a block before blocks of other owners. **)
  Lemma run_move_front_tagged : forall (l : tagged) k L (rest : list lblock) st,
      owned_all l -> owned k L -> (forall p, In p l -> fst p <> k) ->
      Permutation (run Σ (map snd l ++ L :: rest) st) (run Σ (L :: map snd l ++ rest) st).
  Proof.
    intros l k L rest st Hl HL Hne.
    rewrite (run_move_front Σ (map snd l) L rest st Hwf); [apply Permutation_refl |].
    apply Forall_forall. intros L' HL'. apply in_map_iff in HL' as ([k' L''] & <- & Hin). simpl.
    unfold owned_all in Hl. rewrite Forall_forall in Hl. specialize (Hl _ Hin). simpl in Hl.
    apply (owned_indep k k' L L''); [intro E; apply (Hne _ Hin); symmetry; exact E | exact HL | exact Hl].
  Qed.

  (** Pulling the blocks of process k to the front, in their order. **)
  Lemma run_pull : forall (l : tagged) k st,
      owned_all l ->
      Permutation (run Σ (map snd l) st) (run Σ (map snd (keep k l) ++ map snd (drop k l)) st).
  Proof.
    intro l; induction l as [| [o L] l IH]; intros k st Hl; simpl; [apply Permutation_refl |].
    inversion Hl as [| ? ? HoL Hl']; subst. simpl in HoL.
    unfold keep, drop in *. simpl. destruct (Nat.eqb o k) eqn:Hok; simpl.
    - apply Permutation_flat_map_ext_in. intros st' _. apply IH. exact Hl'.
    - eapply Permutation_trans.
      { apply Permutation_flat_map_ext_in. intros st' _. apply (IH k st' Hl'). }
      change (flat_map (run Σ (map snd (filter (fun p => Nat.eqb (fst p) k) l) ++ map snd (filter (fun p => negb (Nat.eqb (fst p) k)) l))) (denote1 Σ L st))
        with (run Σ (L :: map snd (filter (fun p => Nat.eqb (fst p) k) l) ++ map snd (filter (fun p => negb (Nat.eqb (fst p) k)) l)) st).
      apply Permutation_sym.
      apply (run_move_front_tagged (filter (fun p => Nat.eqb (fst p) k) l) o L _ st).
      + apply owned_all_filter. exact Hl'.
      + exact HoL.
      + intros p Hp. apply filter_In in Hp as [_ Hp]. apply Nat.eqb_eq in Hp. apply Nat.eqb_neq in Hok. congruence.
  Qed.

  (** Swapping two groups of blocks of different owners. **)
  Lemma run_swap_groups : forall (A B : tagged) st,
      owned_all A -> owned_all B -> (forall p q, In p A -> In q B -> fst p <> fst q) ->
      Permutation (run Σ (map snd A ++ map snd B) st) (run Σ (map snd B ++ map snd A) st).
  Proof.
    intro A; induction A as [| [o L] A IH]; intros B st HA HB Hne; simpl.
    - rewrite !app_nil_r. apply Permutation_refl.
    - inversion HA as [| ? ? HoL HA']; subst. simpl in HoL.
      eapply Permutation_trans.
      { apply Permutation_flat_map_ext_in. intros st' _. apply (IH B st' HA' HB).
        intros p q Hp Hq. apply Hne; [right; exact Hp | exact Hq]. }
      change (flat_map (run Σ (map snd B ++ map snd A)) (denote1 Σ L st))
        with (run Σ (L :: map snd B ++ map snd A) st).
      apply Permutation_sym. apply (run_move_front_tagged B o L _ st HB HoL).
      intros p Hp. intro E. apply (Hne (o, L) p (or_introl eq_refl) Hp). simpl. symmetry. exact E.
  Qed.

  (** ** Point-to-point channels: no three parties **)
  Lemma branch_chan_in : forall S br, In br (p_loop S) -> In (act_chan (br_act br)) (gproc_chan S).
  Proof. intros S br H. unfold gproc_chan. apply in_map_iff. exists br. auto. Qed.

  Lemma no_three_parties : forall c i j k Si Sj Sk,
      i <> j -> j <> k -> i <> k ->
      nth_error P i = Some Si -> nth_error P j = Some Sj -> nth_error P k = Some Sk ->
      In c (gproc_chan Si) -> In c (gproc_chan Sj) -> In c (gproc_chan Sk) -> False.
  Proof.
    intros c i j k Si Sj Sk Hij Hjk Hik HSi HSj HSk Hci Hcj Hck.
    assert (Hin : In c (program_chan P)).
    { unfold program_chan. apply in_flat_map. exists Si. split; [apply (nth_error_In _ _ HSi) | exact Hci]. }
    pose proof (Hp2p c Hin) as Hlen.
    assert (Hincl : incl [i; j; k] (parties P c)).
    { intros p Hp. unfold parties. apply filter_In. split.
      - apply in_seq. split; [lia |]. apply nth_error_Some.
        destruct Hp as [<- | [<- | [<- | []]]]; [rewrite HSi | rewrite HSj | rewrite HSk]; discriminate.
      - destruct Hp as [<- | [<- | [<- | []]]]; [rewrite HSi | rewrite HSj | rewrite HSk];
          apply existsb_exists; exists c; split; [exact Hci | apply Nat.eqb_refl | exact Hcj | apply Nat.eqb_refl | exact Hck | apply Nat.eqb_refl]. }
    assert (Hnd : NoDup [i; j; k]).
    { repeat constructor; simpl; intuition lia. }
    pose proof (NoDup_incl_length Hnd Hincl) as H. simpl in H. lia.
  Qed.


  (** ************************************************************** **)
  (** * Part 3 — Lemma A.12: enabled rendezvous commute               **)
  (** ************************************************************** **)

  (** ** Syntactic helpers **)

  Lemma eff_recv : forall α β x e,
      eff α β = Some (l_assign x e) ->
      (exists c, α = c_send c e /\ β = c_recv c x) \/ (exists c, α = c_recv c x /\ β = c_send c e).
  Proof.
    intros [c e0 | c x0] [c' e1 | c' x1] x e H; simpl in H; try discriminate.
    - destruct (Nat.eqb c c') eqn:E; [| discriminate]. apply Nat.eqb_eq in E. subst c'.
      injection H as <- <-. left. exists c. auto.
    - destruct (Nat.eqb c' c) eqn:E; [| discriminate]. apply Nat.eqb_eq in E. subst c'.
      injection H as <- <-. right. exists c. auto.
  Qed.

  Lemma evalb_conjuncts : forall s b,
      evalb Σ s b = true <-> (forall c, In c (conjuncts b) -> evalb Σ s c = true).
  Proof.
    intros s b; induction b; simpl;
      try (split; [intros H c [<- | []]; exact H | intros H; exact (H _ (or_introl eq_refl))]).
    unfold evalb in *. simpl. rewrite andb_true_iff, IHb1, IHb2. split.
    - intros [H1 H2] c Hc. apply in_app_or in Hc as [Hc | Hc]; auto.
    - intros H. split; intros c Hc; apply H; apply in_or_app; auto.
  Qed.

  Lemma conjunct_false : forall s b c, In c (conjuncts b) -> evalb Σ s c = false -> evalb Σ s b = false.
  Proof.
    intros s b c Hc Hf. destruct (evalb Σ s b) eqn:Hb; [| reflexivity].
    rewrite evalb_conjuncts in Hb. rewrite (Hb c Hc) in Hf. discriminate.
  Qed.

  Lemma bexpr_vars_conjuncts : forall z b,
      In z (bexpr_vars b) <-> exists c, In c (conjuncts b) /\ In z (bexpr_vars c).
  Proof.
    intros z b; induction b; simpl;
      try (split; [intro H; eexists; split; [left; reflexivity | simpl; exact H]
                  | intros (c & [<- | []] & H); simpl in H; exact H]).
    rewrite in_app_iff, IHb1, IHb2. split.
    - intros [(c & Hc & Hz) | (c & Hc & Hz)]; exists c; split; try assumption; apply in_or_app; auto.
    - intros (c & Hc & Hz). apply in_app_or in Hc as [Hc | Hc]; [left | right]; exists c; auto.
  Qed.

  (** b_var f depends on f alone. **)
  Lemma evalb_b_var : forall s s' f, s f = s' f -> evalb Σ s (b_var f) = evalb Σ s' (b_var f).
  Proof. intros s s' f H. unfold evalb, b_var, b_eq. simpl. rewrite H. reflexivity. Qed.

  (** ** The blocks of a rendezvous, tagged by owner **)

  Definition recv_i (d : rdv) : bool :=
    match br_act (r_bra d) with c_recv _ _ => true | _ => false end.

  Definition rdv_tagged (d : rdv) (v : val) : tagged :=
    (if recv_i d then [(r_i d, l_assign (r_x d) (e_val v))] else [(r_j d, l_assign (r_x d) (e_val v))])
    ++ [(r_i d, br_body (r_bra d)); (r_j d, br_body (r_brb d))].

  Lemma rdv_tagged_blocks : forall d v,
      map snd (rdv_tagged d v) = [l_assign (r_x d) (e_val v); br_body (r_bra d); br_body (r_brb d)].
  Proof. intros d v. unfold rdv_tagged. destruct (recv_i d); reflexivity. Qed.

  Lemma rdv_block_run : forall d τ (η : qstate dim),
      rdv_block d (τ, η) = run Σ (map snd (rdv_tagged d (eval Σ τ (r_e d)))) (τ, η).
  Proof.
    intros d τ η. rewrite rdv_tagged_blocks. unfold rdv_block, comm_block. simpl.
    f_equal. apply flat_map_ext_in. intros st _. rewrite flat_map_singleton. reflexivity.
  Qed.

  Lemma rdv_tagged_owned : forall τ d v, rdv_enabled τ d -> owned_all (rdv_tagged d v).
  Proof.
    intros τ d v (Hij & (Si & HSi & Hbra) & (Sj & HSj & Hbrb) & Heff & _ & _).
    unfold rdv_tagged, owned_all. apply Forall_app. split.
    - destruct (eff_recv _ _ _ _ Heff) as [(c & Ha & Hb) | (c & Ha & Hb)].
      + unfold recv_i. rewrite Ha. constructor; [| constructor]. simpl.
        apply (owned_recv (r_j d) Sj (r_brb d) (r_x d) v HSj Hbrb). rewrite Hb. simpl. left. reflexivity.
      + unfold recv_i. rewrite Ha. constructor; [| constructor]. simpl.
        apply (owned_recv (r_i d) Si (r_bra d) (r_x d) v HSi Hbra). rewrite Ha. simpl. left. reflexivity.
    - constructor; [| constructor; [| constructor]]; simpl.
      + apply (owned_body _ Si _ HSi Hbra).
      + apply (owned_body _ Sj _ HSj Hbrb).
  Qed.

  Lemma rdv_tagged_owners : forall d v p, In p (rdv_tagged d v) -> fst p = r_i d \/ fst p = r_j d.
  Proof.
    intros d v p Hp. unfold rdv_tagged in Hp. apply in_app_or in Hp as [Hp | Hp].
    - destruct (recv_i d); destruct Hp as [<- | []]; simpl; auto.
    - destruct Hp as [<- | [<- | []]]; simpl; auto.
  Qed.

  (** The part of process k in a rendezvous: the received value, if k
      receives, then k's branch body. **)
  Definition kpart (recv : bool) (x : var) (v : val) (br : branch) : list lblock :=
    (if recv then [l_assign x (e_val v)] else []) ++ [br_body br].

  Lemma keep_rdv_tagged_i : forall d v,
      r_i d <> r_j d ->
      map snd (keep (r_i d) (rdv_tagged d v)) = kpart (recv_i d) (r_x d) v (r_bra d).
  Proof.
    intros d v Hij. unfold keep, rdv_tagged, kpart. destruct (recv_i d); simpl;
      rewrite Nat.eqb_refl; replace (Nat.eqb (r_j d) (r_i d)) with false
        by (symmetry; apply Nat.eqb_neq; auto); reflexivity.
  Qed.

  Lemma keep_rdv_tagged_j : forall d v,
      r_i d <> r_j d ->
      map snd (keep (r_j d) (rdv_tagged d v)) = kpart (negb (recv_i d)) (r_x d) v (r_brb d).
  Proof.
    intros d v Hij. unfold keep, rdv_tagged, kpart. destruct (recv_i d); simpl;
      rewrite Nat.eqb_refl; replace (Nat.eqb (r_i d) (r_j d)) with false
        by (symmetry; apply Nat.eqb_neq; auto); reflexivity.
  Qed.

  Lemma keep_rdv_tagged_other : forall d v p,
      p <> r_i d -> p <> r_j d -> keep p (rdv_tagged d v) = [].
  Proof.
    intros d v p Hi Hj. unfold keep, rdv_tagged. destruct (recv_i d); simpl;
      replace (Nat.eqb (r_i d) p) with false by (symmetry; apply Nat.eqb_neq; auto);
      replace (Nat.eqb (r_j d) p) with false by (symmetry; apply Nat.eqb_neq; auto); reflexivity.
  Qed.

  Lemma drop_rdv_tagged_i : forall d v,
      r_i d <> r_j d -> drop (r_i d) (rdv_tagged d v) = keep (r_j d) (rdv_tagged d v).
  Proof.
    intros d v Hij. unfold keep, drop, rdv_tagged. destruct (recv_i d); simpl;
      rewrite !Nat.eqb_refl; replace (Nat.eqb (r_j d) (r_i d)) with false
        by (symmetry; apply Nat.eqb_neq; auto);
      replace (Nat.eqb (r_i d) (r_j d)) with false by (symmetry; apply Nat.eqb_neq; auto);
      simpl; reflexivity.
  Qed.

  (** Swapping two groups of pairwise independent blocks. **)
  Lemma run_swap_indep : forall (A B : list lblock) st,
      (forall L L', In L A -> In L' B -> indep Σ L L') ->
      Permutation (run Σ (A ++ B) st) (run Σ (B ++ A) st).
  Proof.
    intro A; induction A as [| L A IH]; intros B st Hind; simpl.
    - rewrite app_nil_r. apply Permutation_refl.
    - eapply Permutation_trans.
      { apply Permutation_flat_map_ext_in. intros st' _. apply (IH B st').
        intros L1 L2 H1 H2. apply Hind; [right; exact H1 | exact H2]. }
      change (flat_map (run Σ (B ++ A)) (denote1 Σ L st)) with (run Σ (L :: B ++ A) st).
      apply Permutation_sym. apply (run_move_front Σ B L A st Hwf).
      apply Forall_forall. intros L' HL'. apply Hind; [left; reflexivity | exact HL'].
  Qed.

  (** The semantics of a joined part. **)
  Definition upd (recv : bool) (x : var) (v : val) (s : store) : store :=
    if recv then s ⟪ x ↦ v ⟫ else s.

  Lemma kpart_run : forall recv x v br f bj Lj s (η : qstate dim),
      br_body br = l_seq (l_assign f e_true) (l_if bj Lj l_skip) ->
      run Σ (kpart recv x v br) (s, η)
      = denote1 Σ (l_if bj Lj l_skip) ((upd recv x v s) ⟪ f ↦ v_bool true ⟫, η).
  Proof.
    intros recv x v br f bj Lj s η Hb. unfold kpart, upd. rewrite Hb.
    destruct recv; simpl; rewrite !flat_map_singleton, !app_nil_r; reflexivity.
  Qed.


  (** ** The part of a process in a rendezvous **)

  Definition pbranch (d : rdv) (p : nat) : branch := if Nat.eqb p (r_i d) then r_bra d else r_brb d.
  Definition precv (d : rdv) (p : nat) : bool := if Nat.eqb p (r_i d) then recv_i d else negb (recv_i d).
  Definition kp (d : rdv) (v : val) (p : nat) : list lblock := kpart (precv d p) (r_x d) v (pbranch d p).

  Lemma kp_keep_i : forall d v, r_i d <> r_j d -> map snd (keep (r_i d) (rdv_tagged d v)) = kp d v (r_i d).
  Proof.
    intros d v Hij. rewrite keep_rdv_tagged_i by exact Hij. unfold kp, pbranch, precv.
    rewrite Nat.eqb_refl. reflexivity.
  Qed.

  Lemma kp_keep_j : forall d v, r_i d <> r_j d -> map snd (keep (r_j d) (rdv_tagged d v)) = kp d v (r_j d).
  Proof.
    intros d v Hij. rewrite keep_rdv_tagged_j by exact Hij. unfold kp, pbranch, precv.
    replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto). reflexivity.
  Qed.

  (** The action of p's branch, by whether p receives. **)
  Lemma pbranch_act : forall τ d p,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) ->
      (precv d p = true /\ exists c, br_act (pbranch d p) = c_recv c (r_x d))
      \/ (precv d p = false /\ exists c, br_act (pbranch d p) = c_send c (r_e d)).
  Proof.
    intros τ d p (Hij & _ & _ & Heff & _) Hp. unfold precv, pbranch, recv_i.
    destruct (eff_recv _ _ _ _ Heff) as [(c & Ha & Hb) | (c & Ha & Hb)]; rewrite Ha.
    - destruct Hp as [-> | ->]; [rewrite Nat.eqb_refl | replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto)]; simpl.
      + right. split; [reflexivity | exists c; rewrite Ha; reflexivity].
      + left. split; [reflexivity | exists c; rewrite Hb; reflexivity].
    - destruct Hp as [-> | ->]; [rewrite Nat.eqb_refl | replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto)]; simpl.
      + left. split; [reflexivity | exists c; rewrite Ha; reflexivity].
      + right. split; [reflexivity | exists c; rewrite Hb; reflexivity].
  Qed.

  Lemma pbranch_in : forall τ d p,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) ->
      exists Sp, nth_error P p = Some Sp /\ In (pbranch d p) (p_loop Sp).
  Proof.
    intros τ d p (Hij & (Si & HSi & Hbra) & (Sj & HSj & Hbrb) & _) Hp. unfold pbranch.
    destruct Hp as [-> | ->].
    - rewrite Nat.eqb_refl. exists Si. auto.
    - replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto). exists Sj. auto.
  Qed.

  Lemma pbranch_guard : forall τ d p,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) -> evalb Σ τ (br_cond (pbranch d p)) = true.
  Proof.
    intros τ d p (Hij & _ & _ & _ & Hga & Hgb) Hp. unfold pbranch. destruct Hp as [-> | ->].
    - rewrite Nat.eqb_refl. exact Hga.
    - replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto). exact Hgb.
  Qed.

  (** The other process of d, seen from p. **)
  Definition pother (d : rdv) (p : nat) : nat := if Nat.eqb p (r_i d) then r_j d else r_i d.

  Lemma pother_spec : forall d p,
      r_i d <> r_j d -> (p = r_i d \/ p = r_j d) ->
      (pother d p = r_i d \/ pother d p = r_j d) /\ pother d p <> p.
  Proof.
    intros d p Hij Hp. unfold pother. destruct Hp as [-> | ->].
    - rewrite Nat.eqb_refl. split; [right; reflexivity | auto].
    - replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto).
      split; [left; reflexivity | exact Hij].
  Qed.

  Lemma rdv_chan : forall τ d p,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) ->
      act_chan (br_act (pbranch d p)) = act_chan (br_act (r_bra d)).
  Proof.
    intros τ d p (Hij & _ & _ & Heff & _) Hp. unfold pbranch. destruct Hp as [-> | ->].
    - rewrite Nat.eqb_refl. reflexivity.
    - replace (Nat.eqb (r_j d) (r_i d)) with false by (symmetry; apply Nat.eqb_neq; auto).
      symmetry. apply (eff_chan _ _ _ Heff).
  Qed.

  Lemma same_rdv_sym : forall d1 d2, same_rdv d1 d2 -> same_rdv d2 d1.
  Proof.
    intros [i1 j1 a1 b1 x1 e1] [i2 j2 a2 b2 x2 e2] [H | H]; unfold rdv_swap in *; simpl in *;
      injection H as <- <- <- <- <- <-; [left | right]; reflexivity.
  Qed.

  (** Two rendezvous with the same two branches are the same rendezvous. **)
  Lemma same_rdv_of_branches : forall τ d1 d2 p,
      rdv_enabled τ d1 -> rdv_enabled τ d2 ->
      (p = r_i d1 \/ p = r_j d1) -> (p = r_i d2 \/ p = r_j d2) ->
      pother d1 p = pother d2 p ->
      pbranch d1 p = pbranch d2 p -> pbranch d1 (pother d1 p) = pbranch d2 (pother d2 p) ->
      same_rdv d1 d2.
  Proof.
    intros τ [i1 j1 a1 b1 x1 e1] [i2 j2 a2 b2 x2 e2] p (Hij1 & _ & _ & Heff1 & _) (Hij2 & _ & _ & Heff2 & _)
      Hp1 Hp2 Ho Hb Hbo. unfold pother, pbranch, same_rdv, rdv_swap in *. simpl in *.
    destruct Hp1 as [-> | ->]; destruct Hp2 as [E2 | E2]; subst;
      repeat (match goal with
              | H : context [Nat.eqb ?a ?b] |- _ =>
                  let E := fresh "E" in
                  destruct (Nat.eqb a b) eqn:E; [apply Nat.eqb_eq in E | apply Nat.eqb_neq in E];
                  simpl in *; subst; try congruence
              end);
      first [ rewrite Heff1 in Heff2 | rewrite eff_sym in Heff2; rewrite Heff1 in Heff2 ];
      injection Heff2; intros; subst; first [left; reflexivity | right; reflexivity].
  Qed.

  (** Two rendezvous enabled at τ that share a process p, and are not the
      same rendezvous, use two distinct branches of p: "If a1 = a2, then by
      point-to-point channels the partner of k in both pairs is the same
      process, with two distinct branches on the channel ch(k, a1).
      Independent and joined branches have distinct channels, so these two
      branches are exclusive by Definition 5.2, contradicting that both
      pairs are enabled at τ." **)
  Lemma shared_distinct : forall τ d1 d2 p,
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      (p = r_i d1 \/ p = r_j d1) -> (p = r_i d2 \/ p = r_j d2) ->
      exists Sp a1 a2, nth_error P p = Some Sp /\ a1 <> a2
        /\ nth_error (p_loop Sp) a1 = Some (pbranch d1 p)
        /\ nth_error (p_loop Sp) a2 = Some (pbranch d2 p).
  Proof.
    intros τ d1 d2 p H1 H2 Hns Hp1 Hp2.
    destruct (pbranch_in τ d1 p H1 Hp1) as (Sp & HSp & Hin1).
    destruct (pbranch_in τ d2 p H2 Hp2) as (Sp' & HSp' & Hin2). rewrite HSp in HSp'. injection HSp' as <-.
    destruct (In_nth_error _ _ Hin1) as [a1 Ha1]. destruct (In_nth_error _ _ Hin2) as [a2 Ha2].
    exists Sp, a1, a2. split; [exact HSp | split; [| split; assumption]].
    intro Heq. subst a2. rewrite Ha1 in Ha2. injection Ha2 as Hb. exfalso.
    pose proof (proj1 H1) as Hij1. pose proof (proj1 H2) as Hij2.
    set (c := act_chan (br_act (pbranch d1 p))).
    assert (Hc1 : forall q, (q = r_i d1 \/ q = r_j d1) -> act_chan (br_act (pbranch d1 q)) = c)
      by (intros q Hq; unfold c; rewrite (rdv_chan τ d1 q H1 Hq), (rdv_chan τ d1 p H1 Hp1); reflexivity).
    assert (Hc2 : forall q, (q = r_i d2 \/ q = r_j d2) -> act_chan (br_act (pbranch d2 q)) = c)
      by (intros q Hq; unfold c; rewrite (rdv_chan τ d2 q H2 Hq), Hb, (rdv_chan τ d2 p H2 Hp2); reflexivity).
    destruct (pother_spec d1 p Hij1 Hp1) as [Ho1 Hno1]. destruct (pother_spec d2 p Hij2 Hp2) as [Ho2 Hno2].
    destruct (pbranch_in τ d1 _ H1 Ho1) as (S1 & HS1 & Hin1').
    destruct (pbranch_in τ d2 _ H2 Ho2) as (S2 & HS2 & Hin2').
    destruct (Nat.eq_dec (pother d1 p) (pother d2 p)) as [Ho | Ho].
    - (* the same partner o: its two branches lie on the same channel *)
      rewrite <- Ho in *. rewrite HS1 in HS2. injection HS2 as <-.
      destruct (In_nth_error _ _ Hin1') as [b1 Hb1]. destruct (In_nth_error _ _ Hin2') as [b2 Hb2].
      destruct (Nat.eq_dec b1 b2) as [<- | Hbb].
      + rewrite Hb1 in Hb2. injection Hb2 as Hbo. apply Hns.
        apply (same_rdv_of_branches τ d1 d2 p H1 H2 Hp1 Hp2 Ho Hb). rewrite <- Ho. exact Hbo.
      + destruct (Hcomp _ _ _ _ _ _ HS1 Hbb Hb1 Hb2) as [Hex | [Hind | Hjo]].
        * apply (Hex τ). split; unfold holds; simpl;
            [apply (pbranch_guard τ d1 _ H1 Ho1) | apply (pbranch_guard τ d2 _ H2 Ho2)].
        * apply (proj1 Hind). unfold branch_chan. rewrite (Hc1 _ Ho1), (Hc2 _ Ho2). reflexivity.
        * apply (proj1 Hjo). unfold branch_chan. rewrite (Hc1 _ Ho1), (Hc2 _ Ho2). reflexivity.
    - (* two partners: three parties on one channel *)
      apply (no_three_parties c p (pother d1 p) (pother d2 p) Sp S1 S2); try assumption; try congruence.
      + unfold c. apply branch_chan_in. exact Hin1.
      + rewrite <- (Hc1 _ Ho1). apply branch_chan_in. exact Hin1'.
      + rewrite <- (Hc2 _ Ho2). apply branch_chan_in. exact Hin2'.
  Qed.


  (** ** Facts about the part of a process **)

  Definition agree_cv (p : nat) (s τ : store) : Prop :=
    exists Sp, nth_error P p = Some Sp /\ forall z, In z (gproc_cv Sp) -> s z = τ z.

  (** The variables of p that the rendezvous d reads: p's guard, and the
      expression p sends. **)
  Definition dvars (d : rdv) (p : nat) : list var :=
    bexpr_vars (br_cond (pbranch d p)) ++ caction_read (br_act (pbranch d p)).

  Lemma kp_in : forall d v p L,
      In L (kp d v p) -> (precv d p = true /\ L = l_assign (r_x d) (e_val v)) \/ L = br_body (pbranch d p).
  Proof.
    intros d v p L H. unfold kp, kpart in H. destruct (precv d p); simpl in H.
    - destruct H as [<- | [<- | []]]; auto.
    - destruct H as [<- | []]; auto.
  Qed.

  Lemma precv_change : forall τ d p,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) -> precv d p = true ->
      caction_change (br_act (pbranch d p)) = [r_x d].
  Proof.
    intros τ d p Hd Hp Hr. destruct (pbranch_act τ d p Hd Hp) as [(_ & c & Ha) | (Hr' & _)]; [| congruence].
    rewrite Ha. reflexivity.
  Qed.

  Lemma kp_owned : forall τ d v p L,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) -> In L (kp d v p) -> owned p L.
  Proof.
    intros τ d v p L Hd Hp HL. destruct (pbranch_in τ d p Hd Hp) as (Sp & HSp & Hin).
    destruct (kp_in d v p L HL) as [[Hr ->] | ->].
    - apply (owned_recv p Sp (pbranch d p) _ v HSp Hin). rewrite (precv_change τ d p Hd Hp Hr). left. reflexivity.
    - apply (owned_body p Sp _ HSp Hin).
  Qed.

  Lemma branch_change_cv : forall br, incl (branch_change br) (branch_cv_ab br).
  Proof.
    intros br z Hz. unfold branch_change, branch_cv_ab, caction_cv, lblock_cv in *.
    apply in_app_or in Hz as [Hz | Hz]; apply in_or_app; [left; apply in_or_app; auto | right; apply in_or_app; auto].
  Qed.

  Lemma kp_change : forall τ d v p L z,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) -> In L (kp d v p) -> In z (lblock_change L) ->
      In z (branch_change (pbranch d p)).
  Proof.
    intros τ d v p L z Hd Hp HL Hz. unfold branch_change. apply in_or_app.
    destruct (kp_in d v p L HL) as [[Hr ->] | ->].
    - simpl in Hz. destruct Hz as [<- | []]. left. rewrite (precv_change τ d p Hd Hp Hr). left. reflexivity.
    - right. exact Hz.
  Qed.

  Lemma kp_cv : forall τ d v p L z,
      rdv_enabled τ d -> (p = r_i d \/ p = r_j d) -> In L (kp d v p) -> In z (lblock_cv L) ->
      In z (branch_cv_ab (pbranch d p)).
  Proof.
    intros τ d v p L z Hd Hp HL Hz. unfold branch_cv_ab. apply in_or_app.
    destruct (kp_in d v p L HL) as [[Hr ->] | ->].
    - unfold lblock_cv in Hz. simpl in Hz. destruct Hz as [<- | []].
      left. unfold caction_cv. apply in_or_app. left. rewrite (precv_change τ d p Hd Hp Hr). left. reflexivity.
    - right. exact Hz.
  Qed.

  Lemma kp_qv : forall d v p L, In L (kp d v p) -> lblock_qv L = [] \/ L = br_body (pbranch d p).
  Proof. intros d v p L HL. destruct (kp_in d v p L HL) as [[_ ->] | ->]; [left; reflexivity | right; reflexivity]. Qed.

  Lemma claims_nil : forall u, ~ claims u [].
  Proof. intros u [H | (a & i & _ & H)]; exact H. Qed.

  (** Variables of a conjunct that is not a designated one lie outside X. **)
  Lemma only_as_conjuncts_vars : forall X cs b z,
      only_as_conjuncts X cs b -> In z (bexpr_vars b) ->
      (exists c, In c cs /\ In z (bexpr_vars c)) \/ ~ In z X.
  Proof.
    intros X cs b z Honly Hz. apply bexpr_vars_conjuncts in Hz as (c & Hc & Hzc).
    destruct (Honly c Hc) as [Hin | Hdis]; [left; exists c; auto | right; intro HX; apply (Hdis z Hzc HX)].
  Qed.

  (** ** The joined case: the computation of both orders **)

  Lemma upd_comm_stores : forall r1 r2 x1 x2 (v1 v2 : val) f f' (s : store),
      f <> f' ->
      (r1 = true -> x1 <> f /\ x1 <> f') -> (r2 = true -> x2 <> f /\ x2 <> f') ->
      (r1 = true -> r2 = true -> x1 <> x2) ->
      (upd r2 x2 v2 ((upd r1 x1 v1 s) ⟪ f ↦ v_bool true ⟫)) ⟪ f' ↦ v_bool true ⟫
      = (upd r1 x1 v1 ((upd r2 x2 v2 s) ⟪ f' ↦ v_bool true ⟫)) ⟪ f ↦ v_bool true ⟫.
  Proof.
    intros r1 r2 x1 x2 v1 v2 f f' s Hff H1 H2 H12. unfold upd.
    destruct r1; destruct r2;
      try (destruct (H1 eq_refl) as [H1f H1f']); try (destruct (H2 eq_refl) as [H2f H2f']);
      try (specialize (H12 eq_refl eq_refl));
      apply functional_extensionality; intro z; unfold store_update;
      repeat (match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb a b) eqn:? end);
      repeat (match goal with H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H end);
      subst; try reflexivity; try congruence;
      repeat (match goal with H : Nat.eqb _ _ = false |- _ => apply Nat.eqb_neq in H end); congruence.
  Qed.

  (** A joined part whose test fails changes only the flag and the received
      variable. **)
  Lemma joined_part_run : forall recv x v br f bj Lj s (η : qstate dim),
      br_body br = l_seq (l_assign f e_true) (l_if bj Lj l_skip) ->
      evalb Σ ((upd recv x v s) ⟪ f ↦ v_bool true ⟫) bj = false ->
      run Σ (kpart recv x v br) (s, η) = [((upd recv x v s) ⟪ f ↦ v_bool true ⟫, η)].
  Proof.
    intros recv x v br f bj Lj s η Hb Hbj. rewrite (kpart_run recv x v br f bj Lj s η Hb).
    simpl. rewrite Hbj. reflexivity.
  Qed.

  (** The flag of a joined branch is false where its guard holds. **)
  Lemma flag_false : forall τ br f s,
      In (b_not (b_var f)) (conjuncts (br_cond br)) -> evalb Σ τ (br_cond br) = true ->
      s f = τ f -> evalb Σ s (b_var f) = false.
  Proof.
    intros τ br f s Hc Hg Hs. rewrite evalb_conjuncts in Hg. specialize (Hg _ Hc).
    rewrite (evalb_b_var s τ f Hs). unfold evalb in *. simpl in Hg. apply negb_true_iff in Hg. exact Hg.
  Qed.

  (** The shared process p and its two branches, with the data the proofs
      need: p's branches in d1 and d2 are distinct, hence independent or
      joined, and both guards hold at τ. **)
  Lemma shared_compat : forall τ d1 d2 p,
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      (p = r_i d1 \/ p = r_j d1) -> (p = r_i d2 \/ p = r_j d2) ->
      exists Sp a1 a2, nth_error P p = Some Sp
        /\ nth_error (p_loop Sp) a1 = Some (pbranch d1 p) /\ nth_error (p_loop Sp) a2 = Some (pbranch d2 p)
        /\ (independent_branches (pbranch d1 p) (pbranch d2 p) \/ joined_branches (pbranch d1 p) (pbranch d2 p)).
  Proof.
    intros τ d1 d2 p H1 H2 Hns Hp1 Hp2.
    destruct (shared_distinct τ d1 d2 p H1 H2 Hns Hp1 Hp2) as (Sp & a1 & a2 & HSp & Ha & Ha1 & Ha2).
    exists Sp, a1, a2. split; [exact HSp | split; [exact Ha1 | split; [exact Ha2 |]]].
    destruct (Hcomp _ _ _ _ _ _ HSp Ha Ha1 Ha2) as [Hex | H]; [| exact H]. exfalso.
    apply (Hex τ). split; unfold holds; simpl; [apply (pbranch_guard τ d1 p H1 Hp1) | apply (pbranch_guard τ d2 p H2 Hp2)].
  Qed.

  (** The variables of p that are changed by p's part of d. **)
  Lemma kp_frame : forall τ d dd p v (s : store) (η : qstate dim) st',
      rdv_enabled τ d -> rdv_enabled τ dd -> ~ same_rdv d dd ->
      (p = r_i d \/ p = r_j d) -> (p = r_i dd \/ p = r_j dd) ->
      agree_cv p s τ -> In st' (run Σ (kp d v p) (s, η)) ->
      forall z, In z (dvars dd p) -> fst st' z = s z.
  Proof.
    intros τ d dd p v s η st' Hd Hdd Hns Hp Hpd (Sp & HSp & Hagree) Hin z Hz.
    destruct (shared_compat τ d dd p Hd Hdd Hns Hp Hpd) as (Sp' & a1 & a2 & HSp' & Ha1 & Ha2 & [Hind | Hjo]).
    - (* independent: syntactic frame *)
      change (fst st' z = fst (s, η) z). apply (run_store_frame Σ _ _ _ Hin). intros L HL Hzc.
      pose proof (kp_change τ d v p L z Hd Hp HL Hzc) as Hzch.
      destruct Hind as (_ & Hcv & _ & Hgd & _). unfold dvars in Hz. apply in_app_or in Hz as [Hz | Hz].
      + apply (Hgd z Hzch Hz).
      + apply (Hcv z (branch_change_cv _ _ Hzch)). unfold branch_cv_ab, caction_cv.
        apply in_or_app. left. apply in_or_app. right. exact Hz.
    - (* joined: semantic frame *)
      destruct Hjo as (_ & Hrv & f & f' & bj & Lj & Hff & Hf & Hf' & Hb1 & Hb2 & Hbjf & Hbjf' & Hc1 & Hc2 & Honly).
      cbv zeta in Honly. destruct Honly as (Hobj & Hob1 & Hob2 & Hsent1 & Hsent2).
      destruct (pbranch_in τ d p Hd Hp) as (Sp1 & HSp1 & Hin1). rewrite HSp in HSp1. injection HSp1 as <-.
      destruct (pbranch_in τ dd p Hdd Hpd) as (Sp2 & HSp2 & Hin2). rewrite HSp in HSp2. injection HSp2 as <-.
      assert (Hf'cv : In f' (gproc_cv Sp)).
      { apply gproc_cv_change. apply (gproc_change_body Sp _ Hin2). rewrite Hb2. simpl. left. reflexivity. }
      assert (Hf'false : evalb Σ ((upd (precv d p) (r_x d) v s) ⟪ f ↦ v_bool true ⟫) (b_var f') = false).
      { rewrite (evalb_b_var _ s f').
        - apply (flag_false τ (pbranch dd p) f' s Hc2 (pbranch_guard τ dd p Hdd Hpd) (Hagree f' Hf'cv)).
        - rewrite store_update_neq by exact Hff. unfold upd. destruct (precv d p) eqn:Hr; [| reflexivity].
          rewrite store_update_neq; [reflexivity |]. intro E. apply Hf'. apply in_or_app. left.
          unfold branch_rv. rewrite (precv_change τ d p Hd Hp Hr). left. exact E. }
      unfold kp in Hin. rewrite (joined_part_run _ _ _ _ f bj Lj s η Hb1) in Hin.
      2:{ apply (conjunct_false _ _ _ Hbjf' Hf'false). }
      destruct Hin as [<- | []]. simpl.
      assert (HzX : z <> f /\ (precv d p = true -> z <> r_x d)).
      { unfold dvars in Hz. apply in_app_or in Hz as [Hz | Hz].
        - destruct (only_as_conjuncts_vars _ _ _ _ Hob2 Hz) as [(c & [<- | []] & Hzc) | HnX].
          + simpl in Hzc. destruct Hzc as [<- | []].
            split; [auto | intros Hr E]. apply Hf'. apply in_or_app. left. unfold branch_rv.
            rewrite (precv_change τ d p Hd Hp Hr). left. symmetry. exact E.
          + split; [intro E; apply HnX; subst z; left; reflexivity |].
            intros Hr E. apply HnX. subst z. right. right. apply in_or_app. left. unfold branch_rv.
            rewrite (precv_change τ d p Hd Hp Hr). left. reflexivity.
        - split; [intro E; apply (Hsent2 z Hz); subst z; left; reflexivity |].
          intros Hr E. apply (Hsent2 z Hz). subst z. right. right. apply in_or_app. left. unfold branch_rv.
          rewrite (precv_change τ d p Hd Hp Hr). left. reflexivity. }
      destruct HzX as [Hzf Hzx]. rewrite store_update_neq by (intro E; apply Hzf; symmetry; exact E).
      unfold upd. destruct (precv d p) eqn:Hr; [| reflexivity].
      rewrite store_update_neq; [reflexivity | intro E; apply (Hzx eq_refl); symmetry; exact E].
  Qed.

  (** The two parts of a shared process commute. **)
  Lemma kp_commute : forall τ d1 d2 p v1 v2 (s : store) (η : qstate dim),
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      (p = r_i d1 \/ p = r_j d1) -> (p = r_i d2 \/ p = r_j d2) ->
      agree_cv p s τ ->
      Permutation (run Σ (kp d1 v1 p ++ kp d2 v2 p) (s, η)) (run Σ (kp d2 v2 p ++ kp d1 v1 p) (s, η)).
  Proof.
    intros τ d1 d2 p v1 v2 s η H1 H2 Hns Hp1 Hp2 (Sp & HSp & Hagree).
    destruct (shared_compat τ d1 d2 p H1 H2 Hns Hp1 Hp2) as (Sp' & a1 & a2 & HSp' & Ha1 & Ha2 & [Hind | Hjo]).
    - (* independent: every block of one part is independent of every block of the other *)
      rewrite HSp in HSp'. injection HSp' as <-.
      apply run_swap_indep. intros L L' HL HL'.
      destruct Hind as (_ & Hcv & Hqv & _ & _).
      split; [| split].
      + intros z Hz Hz'. apply (Hcv z (branch_change_cv _ _ (kp_change τ d1 v1 p L z H1 Hp1 HL Hz))
                                   (kp_cv τ d2 v2 p L' z H2 Hp2 HL' Hz')).
      + intros z Hz Hz'. apply (Hcv z (kp_cv τ d1 v1 p L z H1 Hp1 HL Hz')
                                   (branch_change_cv _ _ (kp_change τ d2 v2 p L' z H2 Hp2 HL' Hz))).
      + destruct (kp_qv d1 v1 p L HL) as [HqL | ->]; [intros u u' Hu; rewrite HqL in Hu; destruct (claims_nil u Hu) |].
        destruct (kp_qv d2 v2 p L' HL') as [HqL' | ->]; [intros u u' _ Hu'; rewrite HqL' in Hu'; destruct (claims_nil u' Hu') |].
        apply (Hpos p Sp a1 a2 _ _ HSp Ha1 Ha2 Hqv).
    - (* joined: both orders reach the same state before the shared test *)
      destruct Hjo as (_ & Hrv & f & f' & bj & Lj & Hff & Hf & Hf' & Hb1 & Hb2 & Hbjf & Hbjf' & Hc1 & Hc2 & _).
      destruct (pbranch_in τ d1 p H1 Hp1) as (Sp1 & HSp1 & Hin1). rewrite HSp in HSp1. injection HSp1 as <-.
      destruct (pbranch_in τ d2 p H2 Hp2) as (Sp2 & HSp2 & Hin2). rewrite HSp in HSp2. injection HSp2 as <-.
      assert (Hfcv : In f (gproc_cv Sp))
        by (apply gproc_cv_change; apply (gproc_change_body Sp _ Hin1); rewrite Hb1; simpl; left; reflexivity).
      assert (Hf'cv : In f' (gproc_cv Sp))
        by (apply gproc_cv_change; apply (gproc_change_body Sp _ Hin2); rewrite Hb2; simpl; left; reflexivity).
      assert (Hx1 : precv d1 p = true -> r_x d1 <> f /\ r_x d1 <> f').
      { intro Hr. pose proof (precv_change τ d1 p H1 Hp1 Hr) as Hc. unfold branch_rv in Hf, Hf'.
        split; intro E; [apply Hf | apply Hf']; apply in_or_app; left; rewrite Hc; left; auto. }
      assert (Hx2 : precv d2 p = true -> r_x d2 <> f /\ r_x d2 <> f').
      { intro Hr. pose proof (precv_change τ d2 p H2 Hp2 Hr) as Hc. unfold branch_rv in Hf, Hf'.
        split; intro E; [apply Hf | apply Hf']; apply in_or_app; right; rewrite Hc; left; auto. }
      assert (Hx12 : precv d1 p = true -> precv d2 p = true -> r_x d1 <> r_x d2).
      { intros Hr1 Hr2 E. apply (Hrv (r_x d1)); unfold branch_rv;
          [rewrite (precv_change τ d1 p H1 Hp1 Hr1) | rewrite E, (precv_change τ d2 p H2 Hp2 Hr2)]; left; reflexivity. }
      (* first part of d1: its test fails *)
      assert (Hbj1 : evalb Σ ((upd (precv d1 p) (r_x d1) v1 s) ⟪ f ↦ v_bool true ⟫) bj = false).
      { apply (conjunct_false _ _ _ Hbjf'). rewrite (evalb_b_var _ s f').
        - apply (flag_false τ (pbranch d2 p) f' s Hc2 (pbranch_guard τ d2 p H2 Hp2) (Hagree f' Hf'cv)).
        - rewrite store_update_neq by exact Hff. unfold upd. destruct (precv d1 p) eqn:Hr; [| reflexivity].
          rewrite store_update_neq; [reflexivity | apply (Hx1 eq_refl)]. }
      assert (Hbj2 : evalb Σ ((upd (precv d2 p) (r_x d2) v2 s) ⟪ f' ↦ v_bool true ⟫) bj = false).
      { apply (conjunct_false _ _ _ Hbjf). rewrite (evalb_b_var _ s f).
        - apply (flag_false τ (pbranch d1 p) f s Hc1 (pbranch_guard τ d1 p H1 Hp1) (Hagree f Hfcv)).
        - rewrite store_update_neq by (intro E; apply Hff; symmetry; exact E).
          unfold upd. destruct (precv d2 p) eqn:Hr; [| reflexivity].
          rewrite store_update_neq; [reflexivity | apply (Hx2 eq_refl)]. }
      unfold kp. rewrite !run_app.
      rewrite (joined_part_run _ _ _ _ f bj Lj s η Hb1 Hbj1), (joined_part_run _ _ _ _ f' bj Lj s η Hb2 Hbj2).
      simpl. rewrite !app_nil_r.
      rewrite (kpart_run _ _ _ _ f' bj Lj _ η Hb2), (kpart_run _ _ _ _ f bj Lj _ η Hb1).
      rewrite (upd_comm_stores (precv d1 p) (precv d2 p) (r_x d1) (r_x d2) v1 v2 f f' s Hff Hx1 Hx2 Hx12).
      apply Permutation_refl.
  Qed.


  (** ** Lemma A.12 **)

  Lemma keep_app : forall k l1 l2, keep k (l1 ++ l2) = keep k l1 ++ keep k l2.
  Proof. intros. unfold keep. apply filter_app. Qed.

  Lemma drop_app : forall k l1 l2, drop k (l1 ++ l2) = drop k l1 ++ drop k l2.
  Proof. intros. unfold drop. apply filter_app. Qed.

  Lemma keep_keep : forall k l, keep k (keep k l) = keep k l.
  Proof.
    intros k l. unfold keep. induction l as [| p l IH]; simpl; [reflexivity |].
    destruct (Nat.eqb (fst p) k) eqn:E; simpl; [rewrite E, IH | rewrite IH]; reflexivity.
  Qed.

  Lemma drop_keep : forall k l, drop k (keep k l) = [].
  Proof.
    intros k l. unfold keep, drop. induction l as [| p l IH]; simpl; [reflexivity |].
    destruct (Nat.eqb (fst p) k) eqn:E; simpl; [rewrite E; simpl; exact IH | exact IH].
  Qed.

  Lemma keep_drop_other : forall a b l, a <> b -> keep a (drop b l) = keep a l.
  Proof.
    intros a b l Hab. unfold keep, drop. induction l as [| p l IH]; simpl; [reflexivity |].
    destruct (Nat.eqb (fst p) b) eqn:Eb; simpl.
    - apply Nat.eqb_eq in Eb. replace (Nat.eqb (fst p) a) with false by (symmetry; apply Nat.eqb_neq; congruence).
      exact IH.
    - rewrite IH. reflexivity.
  Qed.

  Lemma owned_keep : forall k l L, owned_all l -> In L (map snd (keep k l)) -> owned k L.
  Proof.
    intros k l L Hl HL. apply in_map_iff in HL as ([k' L'] & <- & Hin). unfold keep in Hin.
    apply filter_In in Hin as [Hin Hk]. simpl in *. apply Nat.eqb_eq in Hk. subst k'.
    unfold owned_all in Hl. rewrite Forall_forall in Hl. apply (Hl _ Hin).
  Qed.

  Lemma owned_tagged_in : forall l p, owned_all l -> In p l -> owned (fst p) (snd p).
  Proof. intros l p Hl Hp. unfold owned_all in Hl. rewrite Forall_forall in Hl. apply (Hl _ Hp). Qed.

  (** Two pulls: the blocks of i first, then those of j, then the rest. **)
  Lemma run_pull2 : forall (l : tagged) i j st,
      owned_all l ->
      Permutation (run Σ (map snd l) st)
        (flat_map (fun st1 => flat_map (run Σ (map snd (drop j (drop i l))))
                                       (run Σ (map snd (keep j (drop i l))) st1))
                  (run Σ (map snd (keep i l)) st)).
  Proof.
    intros l i j st Hl.
    eapply Permutation_trans; [apply (run_pull l i st Hl) |].
    rewrite run_app. apply Permutation_flat_map_ext_in. intros st1 _.
    eapply Permutation_trans; [apply (run_pull (drop i l) j st1 (owned_all_filter _ _ Hl)) |].
    rewrite run_app. apply Permutation_refl.
  Qed.

  (** The variables of d2 that lie in process q are among q's variables. **)
  Lemma dvars_cv : forall τ d q Sq,
      rdv_enabled τ d -> (q = r_i d \/ q = r_j d) -> nth_error P q = Some Sq ->
      incl (dvars d q) (gproc_cv Sq).
  Proof.
    intros τ d q Sq Hd Hq HSq z Hz. destruct (pbranch_in τ d q Hd Hq) as (Sq' & HSq' & Hin).
    rewrite HSq in HSq'. injection HSq' as <-. apply gproc_cv_read.
    unfold dvars in Hz. apply in_app_or in Hz as [Hz | Hz].
    - apply (gproc_read_guard Sq _ Hin). exact Hz.
    - apply (gproc_read_act Sq _ Hin). exact Hz.
  Qed.

  (** After B_{d1}, the variables of d2 are as at τ. **)
  Lemma block_frame : forall τ (η : qstate dim) d1 d2 st',
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      In st' (rdv_block d1 (τ, η)) ->
      forall q, (q = r_i d2 \/ q = r_j d2) -> forall z, In z (dvars d2 q) -> fst st' z = τ z.
  Proof.
    intros τ η d1 d2 st' H1 H2 Hns Hin q Hq z Hz.
    pose proof (proj1 H1) as Hij1.
    set (v1 := eval Σ τ (r_e d1)).
    rewrite rdv_block_run in Hin. fold v1 in Hin.
    pose proof (rdv_tagged_owned τ d1 v1 H1) as Hown1.
    eapply Permutation_in in Hin; [| apply (run_pull (rdv_tagged d1 v1) (r_i d1) (τ, η) Hown1)].
    rewrite run_app, drop_rdv_tagged_i, kp_keep_i, kp_keep_j in Hin by exact Hij1.
    apply in_flat_map in Hin as (st1 & Hst1 & Hst').
    destruct (pbranch_in τ d2 q H2 Hq) as (Sq & HSq & _).
    assert (Hzcv : In z (gproc_cv Sq)) by (apply (dvars_cv τ d2 q Sq H2 Hq HSq); exact Hz).
    (* step 1: the blocks of i1 *)
    assert (Hs1 : fst st1 z = τ z).
    { destruct (Nat.eq_dec q (r_i d1)) as [-> | Hne].
      - apply (kp_frame τ d1 d2 (r_i d1) v1 τ η st1 H1 H2 Hns (or_introl eq_refl) Hq); [| exact Hst1 | exact Hz].
        exists Sq. split; [exact HSq | intros; reflexivity].
      - change (fst st1 z = fst (τ, η) z).
        apply (run_owned_frame (kp d1 v1 (r_i d1)) (τ, η) st1 q Sq); [| exact Hst1 | exact HSq | exact Hzcv].
        intros L HL. exists (r_i d1). split; [auto | apply (kp_owned τ d1 v1 _ L H1 (or_introl eq_refl) HL)]. }
    (* step 2: the blocks of j1 *)
    assert (Hs2 : fst st' z = fst st1 z).
    { destruct (Nat.eq_dec q (r_j d1)) as [-> | Hne].
      - apply (kp_frame τ d1 d2 (r_j d1) v1 (fst st1) (snd st1) st' H1 H2 Hns (or_intror eq_refl) Hq);
          [| rewrite <- surjective_pairing; exact Hst' | exact Hz].
        exists Sq. split; [exact HSq |]. intros z' Hz'.
        change (fst st1 z' = fst (τ, η) z').
        apply (run_owned_frame (kp d1 v1 (r_i d1)) (τ, η) st1 (r_j d1) Sq); [| exact Hst1 | exact HSq | exact Hz'].
        intros L HL. exists (r_i d1). split; [exact Hij1 | apply (kp_owned τ d1 v1 _ L H1 (or_introl eq_refl) HL)].
      - apply (run_owned_frame (kp d1 v1 (r_j d1)) st1 st' q Sq); [| exact Hst' | exact HSq | exact Hzcv].
        intros L HL. exists (r_j d1). split; [auto | apply (kp_owned τ d1 v1 _ L H1 (or_intror eq_refl) HL)]. }
    rewrite Hs2, Hs1. reflexivity.
  Qed.

  Lemma rdv_enabled_after : forall τ (η : qstate dim) d1 d2 st',
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      In st' (rdv_block d1 (τ, η)) -> rdv_enabled (fst st') d2.
  Proof.
    intros τ η d1 d2 st' H1 H2 Hns Hin.
    pose proof (block_frame τ η d1 d2 st' H1 H2 Hns Hin) as Hfr.
    destruct H2 as (Hij & Hi & Hj & Heff & Hga & Hgb). split; [exact Hij | split; [exact Hi | split; [exact Hj | split; [exact Heff | split]]]].
    - rewrite (evalb_agree Σ (fst st') τ); [exact Hga |]. intros z Hz. apply (Hfr (r_i d2) (or_introl eq_refl)).
      unfold dvars, pbranch. rewrite Nat.eqb_refl. apply in_or_app. left. exact Hz.
    - rewrite (evalb_agree Σ (fst st') τ); [exact Hgb |]. intros z Hz. apply (Hfr (r_j d2) (or_intror eq_refl)).
      unfold dvars, pbranch. replace (Nat.eqb (r_j d2) (r_i d2)) with false by (symmetry; apply Nat.eqb_neq; auto).
      apply in_or_app. left. exact Hz.
  Qed.

  Lemma rdv_value_after : forall τ (η : qstate dim) d1 d2 st',
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      In st' (rdv_block d1 (τ, η)) -> eval Σ (fst st') (r_e d2) = eval Σ τ (r_e d2).
  Proof.
    intros τ η d1 d2 st' H1 H2 Hns Hin.
    pose proof (block_frame τ η d1 d2 st' H1 H2 Hns Hin) as Hfr.
    pose proof (proj1 H2) as Hij. destruct H2 as (_ & _ & _ & Heff & _).
    apply eval_agree. intros z Hz.
    destruct (eff_recv _ _ _ _ Heff) as [(c & Ha & Hb) | (c & Ha & Hb)].
    - apply (Hfr (r_i d2) (or_introl eq_refl)). unfold dvars, pbranch. rewrite Nat.eqb_refl.
      apply in_or_app. right. rewrite Ha. exact Hz.
    - apply (Hfr (r_j d2) (or_intror eq_refl)). unfold dvars, pbranch.
      replace (Nat.eqb (r_j d2) (r_i d2)) with false by (symmetry; apply Nat.eqb_neq; auto).
      apply in_or_app. right. rewrite Hb. exact Hz.
  Qed.

  (** The same rendezvous listed from the other side runs the same. **)
  Lemma rdv_block_swap : forall τ (η : qstate dim) d,
      rdv_enabled τ d -> Permutation (rdv_block (rdv_swap d) (τ, η)) (rdv_block d (τ, η)).
  Proof.
    intros τ η d Hd. pose proof Hd as (Hij & (Si & HSi & Hbra) & (Sj & HSj & Hbrb) & Heff & _).
    unfold rdv_block, rdv_swap, comm_block. simpl. rewrite !app_nil_r.
    apply comm2; [exact Hwf |].
    apply (owned_indep (r_j d) (r_i d)); [auto | apply (owned_body _ Sj _ HSj Hbrb) | apply (owned_body _ Si _ HSi Hbra)].
  Qed.

  (** Lemma A.12: "⟦B_{d2}⟧(⟦B_{d1}⟧(τ, η)) = ⟦B_{d1}⟧(⟦B_{d2}⟧(τ, η))". **)
  Lemma rdv_commute : forall τ (η : qstate dim) d1 d2,
      rdv_enabled τ d1 -> rdv_enabled τ d2 -> ~ same_rdv d1 d2 ->
      Permutation (flat_map (rdv_block d2) (rdv_block d1 (τ, η)))
                  (flat_map (rdv_block d1) (rdv_block d2 (τ, η))).
  Proof.
    intros τ η d1 d2 H1 H2 Hns.
    pose proof (proj1 H1) as Hij1. pose proof (proj1 H2) as Hij2.
    assert (Hji1 : r_j d1 <> r_i d1) by (intro E; apply Hij1; symmetry; exact E).
    assert (Hns' : ~ same_rdv d2 d1) by (intro H; apply Hns; apply same_rdv_sym; exact H).
    set (v1 := eval Σ τ (r_e d1)). set (v2 := eval Σ τ (r_e d2)).
    pose proof (rdv_tagged_owned τ d1 v1 H1) as HT1. pose proof (rdv_tagged_owned τ d2 v2 H2) as HT2.
    (* both sides as runs of the concatenated blocks *)
    assert (HL : flat_map (rdv_block d2) (rdv_block d1 (τ, η))
                 = run Σ (map snd (rdv_tagged d1 v1 ++ rdv_tagged d2 v2)) (τ, η)).
    { rewrite map_app, run_app, rdv_block_run. fold v1. apply flat_map_ext_in. intros [s' η'] Hin.
      rewrite rdv_block_run. simpl.
      pose proof (rdv_value_after τ η d1 d2 (s', η') H1 H2 Hns) as Hv. simpl in Hv.
      rewrite Hv; [reflexivity |]. rewrite rdv_block_run. fold v1. exact Hin. }
    assert (HL' : flat_map (rdv_block d1) (rdv_block d2 (τ, η))
                  = run Σ (map snd (rdv_tagged d2 v2 ++ rdv_tagged d1 v1)) (τ, η)).
    { rewrite map_app, run_app, rdv_block_run. fold v2. apply flat_map_ext_in. intros [s' η'] Hin.
      rewrite rdv_block_run. simpl.
      pose proof (rdv_value_after τ η d2 d1 (s', η') H2 H1 Hns') as Hv. simpl in Hv.
      rewrite Hv; [reflexivity |]. rewrite rdv_block_run. fold v2. exact Hin. }
    rewrite HL, HL'.
    (* pull the blocks of i1, then those of j1 *)
    eapply Permutation_trans;
      [apply (run_pull2 (rdv_tagged d1 v1 ++ rdv_tagged d2 v2) (r_i d1) (r_j d1) (τ, η) (owned_all_app _ _ HT1 HT2)) |].
    eapply Permutation_trans;
      [| apply Permutation_sym;
         apply (run_pull2 (rdv_tagged d2 v2 ++ rdv_tagged d1 v1) (r_i d1) (r_j d1) (τ, η) (owned_all_app _ _ HT2 HT1))].
    rewrite (drop_app (r_i d1) (rdv_tagged d1 v1) (rdv_tagged d2 v2)),
            (drop_app (r_i d1) (rdv_tagged d2 v2) (rdv_tagged d1 v1)),
            (keep_app (r_i d1) (rdv_tagged d1 v1) (rdv_tagged d2 v2)),
            (keep_app (r_i d1) (rdv_tagged d2 v2) (rdv_tagged d1 v1)).
    rewrite !(drop_rdv_tagged_i d1 v1 Hij1).
    rewrite (keep_app (r_j d1) (keep (r_j d1) (rdv_tagged d1 v1)) (drop (r_i d1) (rdv_tagged d2 v2))),
            (keep_app (r_j d1) (drop (r_i d1) (rdv_tagged d2 v2)) (keep (r_j d1) (rdv_tagged d1 v1))),
            (drop_app (r_j d1) (keep (r_j d1) (rdv_tagged d1 v1)) (drop (r_i d1) (rdv_tagged d2 v2))),
            (drop_app (r_j d1) (drop (r_i d1) (rdv_tagged d2 v2)) (keep (r_j d1) (rdv_tagged d1 v1))).
    rewrite !(keep_keep (r_j d1)), !(drop_keep (r_j d1)).
    rewrite !app_nil_r, !app_nil_l.
    rewrite !map_app.
    rewrite !(kp_keep_i d1 v1 Hij1), !(kp_keep_j d1 v1 Hij1).
    (* the blocks of i1 in d2, and of j1 in d2 *)
    assert (Hi1 : forall st, agree_cv (r_i d1) (fst st) τ ->
              Permutation (run Σ (kp d1 v1 (r_i d1) ++ map snd (keep (r_i d1) (rdv_tagged d2 v2))) st)
                          (run Σ (map snd (keep (r_i d1) (rdv_tagged d2 v2)) ++ kp d1 v1 (r_i d1)) st)).
    { intros [s η'] Hag.
      destruct (Nat.eq_dec (r_i d1) (r_i d2)) as [E | E1].
      - assert (Hk : map snd (keep (r_i d1) (rdv_tagged d2 v2)) = kp d2 v2 (r_i d1))
          by (rewrite E; apply kp_keep_i; exact Hij2).
        rewrite Hk. apply (kp_commute τ d1 d2 (r_i d1) v1 v2 s η' H1 H2 Hns (or_introl eq_refl) (or_introl E) Hag).
      - destruct (Nat.eq_dec (r_i d1) (r_j d2)) as [E | E2].
        + assert (Hk : map snd (keep (r_i d1) (rdv_tagged d2 v2)) = kp d2 v2 (r_i d1))
            by (rewrite E; apply kp_keep_j; exact Hij2).
          rewrite Hk. apply (kp_commute τ d1 d2 (r_i d1) v1 v2 s η' H1 H2 Hns (or_introl eq_refl) (or_intror E) Hag).
        + rewrite keep_rdv_tagged_other by assumption. simpl. rewrite app_nil_r. apply Permutation_refl. }
    assert (Hj1 : forall st, agree_cv (r_j d1) (fst st) τ ->
              Permutation (run Σ (kp d1 v1 (r_j d1) ++ map snd (keep (r_j d1) (drop (r_i d1) (rdv_tagged d2 v2)))) st)
                          (run Σ (map snd (keep (r_j d1) (drop (r_i d1) (rdv_tagged d2 v2))) ++ kp d1 v1 (r_j d1)) st)).
    { intros [s η'] Hag. rewrite keep_drop_other by exact Hji1.
      destruct (Nat.eq_dec (r_j d1) (r_i d2)) as [E | E1].
      - assert (Hk : map snd (keep (r_j d1) (rdv_tagged d2 v2)) = kp d2 v2 (r_j d1))
          by (rewrite E; apply kp_keep_i; exact Hij2).
        rewrite Hk. apply (kp_commute τ d1 d2 (r_j d1) v1 v2 s η' H1 H2 Hns (or_intror eq_refl) (or_introl E) Hag).
      - destruct (Nat.eq_dec (r_j d1) (r_j d2)) as [E | E2].
        + assert (Hk : map snd (keep (r_j d1) (rdv_tagged d2 v2)) = kp d2 v2 (r_j d1))
            by (rewrite E; apply kp_keep_j; exact Hij2).
          rewrite Hk. apply (kp_commute τ d1 d2 (r_j d1) v1 v2 s η' H1 H2 Hns (or_intror eq_refl) (or_intror E) Hag).
        + rewrite keep_rdv_tagged_other by assumption. simpl. rewrite app_nil_r. apply Permutation_refl. }
    eapply Permutation_trans.
    { apply Permutation_flat_map. apply Hi1.
      destruct (pbranch_in τ d1 (r_i d1) H1 (or_introl eq_refl)) as (Si & HSi & _).
      exists Si. split; [exact HSi | intros; reflexivity]. }
    apply Permutation_flat_map_ext_in. intros st1 Hst1.
    apply Permutation_flat_map. apply Hj1.
    destruct (pbranch_in τ d1 (r_j d1) H1 (or_intror eq_refl)) as (Sj & HSj & _).
    exists Sj. split; [exact HSj |]. intros z Hz.
    change (fst st1 z = fst (τ, η) z).
    apply (run_owned_frame (map snd (keep (r_i d1) (rdv_tagged d2 v2)) ++ kp d1 v1 (r_i d1)) (τ, η) st1 (r_j d1) Sj);
      [| exact Hst1 | exact HSj | exact Hz].
    intros L HLin. exists (r_i d1). split; [exact Hij1 |]. apply in_app_or in HLin as [HLin | HLin].
    - apply (owned_keep (r_i d1) _ L HT2 HLin).
    - apply (kp_owned τ d1 v1 _ L H1 (or_introl eq_refl) HLin).
  Qed.


  (** ************************************************************** **)
  (** * Part 4 — Lemma A.13: the canonical multiset is scheduler-free **)
  (** ************************************************************** **)

  Lemma rdv_enabled_after_any : forall τ (η : qstate dim) d d' st',
      rdv_enabled τ d -> rdv_enabled τ d' -> ~ same_rdv d d' ->
      In st' (rdv_block d (τ, η)) -> rdv_enabled (fst st') d'.
  Proof. intros. apply (rdv_enabled_after τ η d d' st'); assumption. Qed.

  (** "term≤k_S(o) = term≤k_S'(o) for every k ≥ 0 and all rendezvous
      schedulers S, S' from o": at every checkpoint, firing any enabled pair
      first yields the canonical multiset. **)
  Lemma T_choice : forall k τ (η : qstate dim) d,
      rdv_enabled τ d ->
      Permutation (T (S k) (τ, η)) (flat_map (T k) (rdv_block d (τ, η))).
  Proof.
    intro k; induction k as [| k IH]; intros τ η d Hd.
    - (* depth 1: nothing is final one rendezvous below an enabled pair *)
      simpl. destruct (rdv_cands τ) as [| d0 l] eqn:Hc.
      { exfalso. pose proof (rdv_cands_complete τ d Hd) as Hin. rewrite Hc in Hin. exact Hin. }
      pose proof (rdv_cands_sound τ d0) as Hd0. rewrite Hc in Hd0. specialize (Hd0 (or_introl eq_refl)).
      destruct (classic (same_rdv d0 d)) as [Hs | Hns].
      + (* the same rendezvous *)
        apply Permutation_flat_map. destruct Hs as [-> | ->];
          [apply Permutation_refl | apply Permutation_sym; apply rdv_block_swap; exact Hd0].
      + transitivity (@nil (cqstate dim)).
        * rewrite (flat_map_ext_in _ (fun _ => [])); [rewrite flat_map_nil_ext; apply Permutation_refl |].
          intros st Hst. simpl. rewrite (enabled_not_final _ d (rdv_enabled_after τ η d0 d st Hd0 Hd Hns Hst)). reflexivity.
        * symmetry. rewrite (flat_map_ext_in _ (fun _ => [])); [rewrite flat_map_nil_ext; apply Permutation_refl |].
          intros st Hst. simpl.
          assert (Hns' : ~ same_rdv d d0) by (intro H; apply Hns; apply same_rdv_sym; exact H).
          rewrite (enabled_not_final _ d0 (rdv_enabled_after τ η d d0 st Hd Hd0 Hns' Hst)). reflexivity.
    - simpl. destruct (rdv_cands τ) as [| d0 l] eqn:Hc.
      { exfalso. pose proof (rdv_cands_complete τ d Hd) as Hin. rewrite Hc in Hin. exact Hin. }
      pose proof (rdv_cands_sound τ d0) as Hd0. rewrite Hc in Hd0. specialize (Hd0 (or_introl eq_refl)).
      destruct (classic (same_rdv d0 d)) as [Hs | Hns].
      + apply Permutation_flat_map. destruct Hs as [-> | ->];
          [apply Permutation_refl | apply Permutation_sym; apply rdv_block_swap; exact Hd0].
      + assert (Hns' : ~ same_rdv d d0) by (intro H; apply Hns; apply same_rdv_sym; exact H).
        (* T (S k) at each child of d0 is d-first; T (S k) at each child of d is d0-first *)
        transitivity (flat_map (fun g => flat_map (T k) (rdv_block d g)) (rdv_block d0 (τ, η))).
        { apply Permutation_flat_map_ext_in. intros [s' η'] Hst.
          apply (IH s' η' d). apply (rdv_enabled_after τ η d0 d (s', η') Hd0 Hd Hns Hst). }
        transitivity (flat_map (fun g => flat_map (T k) (rdv_block d0 g)) (rdv_block d (τ, η))).
        { rewrite <- !flat_map_flat_map. apply Permutation_flat_map. apply (rdv_commute τ η d0 d Hd0 Hd Hns). }
        apply Permutation_flat_map_ext_in. intros [s' η'] Hst. symmetry.
        apply (IH s' η' d0). apply (rdv_enabled_after τ η d d0 (s', η') Hd Hd0 Hns' Hst).
  Qed.

  (** T grows with the depth. **)
  Lemma T_mono : forall k st, submset (T k st) (T (S k) st).
  Proof.
    intro k; induction k as [| k IH]; intros [τ η].
    - simpl. destruct (rdv_cands τ) as [| d0 l] eqn:Hc; [apply submset_refl |].
      pose proof (rdv_cands_sound τ d0) as Hd0. rewrite Hc in Hd0. specialize (Hd0 (or_introl eq_refl)).
      rewrite (enabled_not_final τ d0 Hd0). apply submset_nil_l.
    - change (T (S k) (τ, η)) with
        (match rdv_cands τ with d :: _ => flat_map (T k) (rdv_block d (τ, η)) | [] => if finalb τ then [(τ, η)] else [] end).
      change (T (S (S k)) (τ, η)) with
        (match rdv_cands τ with d :: _ => flat_map (T (S k)) (rdv_block d (τ, η)) | [] => if finalb τ then [(τ, η)] else [] end).
      destruct (rdv_cands τ) as [| d0 l]; [apply submset_refl |].
      apply submset_flat_map. intros st _. apply IH.
  Qed.

  Lemma T_mono_le : forall k k' st, (k <= k')%nat -> submset (T k st) (T k' st).
  Proof.
    intros k k' st Hle; induction Hle; [apply submset_refl | eapply submset_trans; [exact IHHle | apply T_mono]].
  Qed.


  (** ************************************************************** **)
  (** * Part 5 — Computations against the canonical multiset          **)
  (** ************************************************************** **)

  (** The canonical multiset at depth k below an occurrence: its virtual
      completions, each followed by k rendezvous. **)
  Definition Phi (k : nat) (o : occurrence dim) : ensemble dim := flat_map (T k) (VC Σ o).

  (** An occurrence whose lineage has made j rendezvous contributes, at
      depth k, the k − j levels below its completions. **)
  Definition contrib (k : nat) (oj : occurrence dim * nat) : ensemble dim :=
    if (snd oj <=? k)%nat then Phi (k - snd oj) (fst oj) else [].

  (** ** The largest branch body **)
  Definition bmax : nat :=
    fold_right Nat.max 0%nat
      (map (fun S => fold_right Nat.max 0%nat (map (fun br => lsize (br_body br)) (p_loop S))) P).

  Lemma body_le_bmax : forall i Si br,
      nth_error P i = Some Si -> In br (p_loop Si) -> (lsize (br_body br) <= bmax)%nat.
  Proof.
    intros i Si br HSi Hbr. unfold bmax.
    apply Nat.le_trans with (fold_right Nat.max 0%nat (map (fun br => lsize (br_body br)) (p_loop Si))).
    - apply fold_max_bound. apply (in_map (fun br => lsize (br_body br))). exact Hbr.
    - apply fold_max_bound.
      apply (in_map (fun S => fold_right Nat.max 0%nat (map (fun br => lsize (br_body br)) (p_loop S)))).
      apply (nth_error_In _ _ HSi).
  Qed.

  (** ** Bookkeeping on residuals **)
  Lemma nloops_set_loop : forall D i R K R' K',
      nth_error D i = Some (pr_loop R K) -> nloops (set_nth D i (pr_loop R' K')) = nloops D.
  Proof.
    intros D i R K R' K' H. destruct (nth_error_split_at D i _ H) as (D1 & D2 & -> & <-).
    rewrite set_nth_app, !nloops_app. unfold nloops. simpl. lia.
  Qed.

  Lemma terminated_VC : forall (o : occurrence dim),
      dres_terminated_b (fst o) = true -> VC Σ o = [snd o].
  Proof. intros o Ht. unfold VC. rewrite (pend_terminated _ Ht). reflexivity. Qed.

  Lemma terminated_final : forall (o : occurrence dim),
      occ_inv Σ P o -> dres_terminated_b (fst o) = true -> finalb (fst (snd o)) = true.
  Proof.
    intros [D [s ρ]] (Hlen & Hinv & _) Ht. simpl in *. unfold finalb. apply term_formula_holds.
    intros i Si HSi.
    assert (Hi : (i < length D)%nat) by (rewrite Hlen; apply nth_error_Some; rewrite HSi; discriminate).
    destruct (nth_error D i) as [T |] eqn:HT; [| apply nth_error_Some in Hi; contradiction].
    unfold dres_terminated_b in Ht. rewrite forallb_forall in Ht. specialize (Ht _ (nth_error_In _ _ HT)).
    destruct T as [| R K]; [| discriminate].
    destruct (Hinv i _ HT) as (Si' & HSi' & Hg). rewrite HSi in HSi'. injection HSi' as <-. exact Hg.
  Qed.

  (** A blocked occurrence: not enabled, not terminated.  It has no
      pending code, its state is not final, and no pair is enabled. **)
  Lemma blocked_no_pending : forall (o : occurrence dim),
      ~ enabled Σ o -> forall i L K, nth_error (fst o) i <> Some (pr_loop (r_more L) K).
  Proof.
    intros o Hne i L K H. apply Hne.
    eexists. apply (Interleave Σ (fst o) i L K (snd o)); [exact H | apply local_step_fun_step].
  Qed.

  Lemma blocked_no_cands : forall (o : occurrence dim),
      occ_inv Σ P o -> ~ enabled Σ o -> rdv_cands (fst (snd o)) = [].
  Proof.
    intros [D [s ρ]] (Hlen & Hinv & _) Hne. simpl in *.
    destruct (rdv_cands s) as [| d l] eqn:Hc; [reflexivity | exfalso].
    pose proof (rdv_cands_sound s d) as Hd. rewrite Hc in Hd. specialize (Hd (or_introl eq_refl)).
    destruct Hd as (Hij & (Si & HSi & Hbra) & (Sj & HSj & Hbrb) & Heff & Hga & Hgb).
    (* the components i and j of D *)
    assert (Hcomp_i : exists Ti, nth_error D (r_i d) = Some Ti).
    { destruct (nth_error D (r_i d)) as [Ti |] eqn:E; [eexists; reflexivity | exfalso].
      apply nth_error_None in E. rewrite Hlen in E.
      assert (Hlt : (r_i d < length P)%nat) by (apply nth_error_Some; rewrite HSi; discriminate). lia. }
    assert (Hcomp_j : exists Tj, nth_error D (r_j d) = Some Tj).
    { destruct (nth_error D (r_j d)) as [Tj |] eqn:E; [eexists; reflexivity | exfalso].
      apply nth_error_None in E. rewrite Hlen in E.
      assert (Hlt : (r_j d < length P)%nat) by (apply nth_error_Some; rewrite HSj; discriminate). lia. }
    destruct Hcomp_i as [Ti HTi]. destruct Hcomp_j as [Tj HTj].
    destruct (Hinv _ _ HTi) as (Si' & HSi' & Hpi). rewrite HSi in HSi'. injection HSi' as <-.
    destruct (Hinv _ _ HTj) as (Sj' & HSj' & Hpj). rewrite HSj in HSj'. injection HSj' as <-.
    destruct Ti as [| Ri Ki].
    { rewrite Forall_forall in Hpi. specialize (Hpi _ Hbra). rewrite Hga in Hpi. discriminate. }
    destruct Tj as [| Rj Kj].
    { rewrite Forall_forall in Hpj. specialize (Hpj _ Hbrb). rewrite Hgb in Hpj. discriminate. }
    destruct Hpi as [HKi _]. destruct Hpj as [HKj _]. subst Ki Kj.
    destruct Ri as [| Li]; [| apply (blocked_no_pending (D, (s, ρ)) Hne (r_i d) Li _ HTi)].
    destruct Rj as [| Lj]; [| apply (blocked_no_pending (D, (s, ρ)) Hne (r_j d) Lj _ HTj)].
    destruct (In_nth_error _ _ Hbra) as [a Ha]. destruct (In_nth_error _ _ Hbrb) as [b Hb].
    apply Hne. eexists.
    apply (Communicate Σ D (r_i d) (r_j d) (p_loop Si) (p_loop Sj) a b (r_bra d) (r_brb d) (r_x d) (r_e d) s ρ);
      assumption.
  Qed.

  Lemma blocked_not_final : forall (o : occurrence dim),
      occ_inv Σ P o -> ~ enabled Σ o -> dres_terminated_b (fst o) = false -> finalb (fst (snd o)) = false.
  Proof.
    intros [D [s ρ]] (Hlen & Hinv & _) Hne Hnt. simpl in *.
    destruct (finalb s) eqn:Hf; [exfalso | reflexivity].
    unfold dres_terminated_b in Hnt. destruct (forallb_false_in _ _ Hnt) as (T & HT & HTf).
    destruct (In_nth_error _ _ HT) as [i Hi].
    destruct T as [| R K]; [discriminate |].
    destruct (Hinv _ _ Hi) as (Si & HSi & [-> _]).
    destruct R as [| L]; [| apply (blocked_no_pending (D, (s, ρ)) Hne i L _ Hi)].
    apply Hne. eexists. apply (Loop_Exit Σ D i (p_loop Si) s ρ); [exact Hi |].
    pose proof (term_formula_guards Σ P s Hf i Si HSi) as Hall. rewrite forallb_forall in Hall.
    apply Forall_forall. intros br Hbr. apply negb_true_iff. apply Hall. exact Hbr.
  Qed.

  Lemma blocked_Phi : forall (o : occurrence dim) k,
      occ_inv Σ P o -> ~ enabled Σ o -> dres_terminated_b (fst o) = false -> Phi k o = [].
  Proof.
    intros o k Hinv Hne Hnt. unfold Phi.
    assert (HVC : VC Σ o = [snd o]).
    { unfold VC. replace (pend (fst o)) with (@nil lblock); [reflexivity |].
      destruct (pend (fst o)) as [| L l] eqn:Hp; [reflexivity | exfalso].
      assert (Hin : In L (pend (fst o))) by (rewrite Hp; left; reflexivity).
      destruct (pend_in _ _ Hin) as (i & K & Hi). apply (blocked_no_pending o Hne i L K Hi). }
    rewrite HVC. simpl. rewrite app_nil_r.
    apply T_stuck; [apply blocked_not_final; assumption | apply blocked_no_cands; assumption].
  Qed.

  Lemma terminated_Phi : forall (o : occurrence dim) k,
      occ_inv Σ P o -> dres_terminated_b (fst o) = true -> Phi k o = [snd o].
  Proof.
    intros o k Hinv Ht. unfold Phi. rewrite (terminated_VC o Ht). simpl. rewrite app_nil_r.
    apply T_final. apply (terminated_final o Hinv Ht).
  Qed.

  (** ** The transfer of Phi across a component step **)

  (** The rendezvous of a Communicate step, enabled at every completion. **)
  Lemma comm_enabled_VC : forall D s (ρ : qstate dim) i j Ki Kj a b bra brb x e st1,
      occ_inv Σ P (D, (s, ρ)) -> i <> j ->
      nth_error D i = Some (pr_loop ↓ Ki) -> nth_error D j = Some (pr_loop ↓ Kj) ->
      nth_error Ki a = Some bra -> nth_error Kj b = Some brb ->
      eff (br_act bra) (br_act brb) = Some (l_assign x e) ->
      sat Σ s (br_cond bra) -> sat Σ s (br_cond brb) ->
      In st1 (VC Σ (D, (s, ρ))) -> rdv_enabled (fst st1) (mk_rdv i j bra brb x e).
  Proof.
    intros D s ρ i j Ki Kj a b bra brb x e st1 (Hlen & Hinv & _) Hij HDi HDj Ha Hb Heff Hsa Hsb Hst1.
    simpl in Hinv.
    destruct (Hinv _ _ HDi) as (Si & HSi & [-> _]). destruct (Hinv _ _ HDj) as (Sj & HSj & [-> _]).
    split; [exact Hij | split; [exists Si; split; [exact HSi | apply (nth_error_In _ _ Ha)] |
            split; [exists Sj; split; [exact HSj | apply (nth_error_In _ _ Hb)] | split; [exact Heff | split]]]].
    - simpl. rewrite (pend_guard_stable Σ P (s, ρ) D i Si _ bra st1 Hown Hinv HDi HSi (nth_error_In _ _ Ha) Hst1).
      exact Hsa.
    - simpl. rewrite (pend_guard_stable Σ P (s, ρ) D j Sj _ brb st1 Hown Hinv HDj HSj (nth_error_In _ _ Hb) Hst1).
      exact Hsb.
  Qed.

  (** Every component step moves Phi to the successors, a Communicate step
      lowering the depth by one. **)
  Lemma Phi_step : forall (o : occurrence dim) H,
      occ_inv Σ P o -> Σ ⊳ ‹ fst o, snd o › ⇝ H ->
      exists c, (c <= 1)%nat
        /\ (forall k, Permutation (Phi (k + c) o) (flat_map (Phi k) H))
        /\ (c = 1%nat -> Phi 0 o = [])
        /\ (forall o', In o' H -> (pend_size (fst o') + nloops (fst o') + 1 <= pend_size (fst o) + nloops (fst o) + c * (2 * bmax + 1))%nat).
  Proof.
    intros [D st] H Hinv Hs. simpl in Hs. pose proof Hinv as (Hlen & Hcomps & Hok). simpl in Hlen, Hcomps, Hok.
    inversion Hs as [D0 i L K st0 Gl HD Hl
                    | D0 i j Ki Kj a b bra brb x e s ρ Hij HDi HDj Ha Hb Heff Hsa Hsb
                    | D0 i Ki s ρ HDi Hfalse]; subst.
    - (* Interleave *)
      exists 0%nat. split; [lia | split; [| split; [discriminate |]]].
      + intro k. rewrite Nat.add_0_r. unfold Phi.
        eapply Permutation_trans; [apply Permutation_flat_map;
          apply (VC_interleave Σ P D i L K st Gl Hwf Hown Hsep Hcomps HD Hl) |].
        rewrite flat_map_flat_map. apply Permutation_refl.
      + intros o' Ho'. apply in_ungroup in Ho' as (R & E0 & HRE & _ & Hfst). rewrite Hfst. simpl.
        pose proof (local_step_rsize Σ L [st] Gl Hl (R, E0) HRE) as Hr. simpl in Hr.
        pose proof (pend_size_set D i _ (pr_loop R K) HD) as Hp. simpl in Hp.
        rewrite (nloops_set_loop D i _ K R K HD). lia.
    - (* Communicate *)
      exists 1%nat. split; [lia |].
      set (d := mk_rdv i j bra brb x e).
      assert (Hen : forall st1, In st1 (VC Σ (D, (s, ρ))) -> rdv_enabled (fst st1) d)
        by (intros st1 Hst1; apply (comm_enabled_VC D s ρ i j Ki Kj a b bra brb x e st1 Hinv Hij HDi HDj Ha Hb Heff Hsa Hsb Hst1)).
      split; [| split].
      + intro k. unfold Phi. simpl. rewrite app_nil_r.
        eapply Permutation_trans; [| apply Permutation_sym; apply Permutation_flat_map;
          apply (VC_communicate Σ P D i j Ki Kj bra brb x e s ρ Hwf Hown Hsep Hinv Hij HDi HDj
                   (nth_error_In _ _ Ha) (nth_error_In _ _ Hb) Heff)].
        rewrite flat_map_flat_map. apply Permutation_flat_map_ext_in. intros [s1 η1] Hst1.
        rewrite Nat.add_1_r. apply (T_choice k s1 η1 d). apply (Hen (s1, η1) Hst1).
      + intros _. unfold Phi. rewrite (flat_map_ext_in _ (fun _ => [])); [apply flat_map_nil_ext |].
        intros st1 Hst1. simpl. rewrite (enabled_not_final _ d (Hen st1 Hst1)). reflexivity.
      + intros o' [<- | []]. simpl.
        destruct (Hcomps _ _ HDi) as (Si & HSi & [-> _]). destruct (Hcomps _ _ HDj) as (Sj & HSj & [-> _]).
        pose proof (body_le_bmax i Si bra HSi (nth_error_In _ _ Ha)) as Hba.
        pose proof (body_le_bmax j Sj brb HSj (nth_error_In _ _ Hb)) as Hbb.
        set (D1 := set_nth D i (pr_loop (r_more (br_body bra)) (p_loop Si))).
        assert (HD1j : nth_error D1 j = Some (pr_loop ↓ (p_loop Sj)))
          by (unfold D1; rewrite nth_error_set_nth_neq by auto; exact HDj).
        pose proof (pend_size_set D i _ (pr_loop (r_more (br_body bra)) (p_loop Si)) HDi) as Hp1. simpl in Hp1.
        pose proof (pend_size_set D1 j _ (pr_loop (r_more (br_body brb)) (p_loop Sj)) HD1j) as Hp2. simpl in Hp2.
        rewrite (nloops_set_loop D1 j _ _ _ _ HD1j). unfold D1 in *. rewrite (nloops_set_loop D i _ _ _ _ HDi).
        lia.
    - (* Loop-Exit *)
      exists 0%nat. split; [lia | split; [| split; [discriminate |]]].
      + intro k. rewrite Nat.add_0_r. unfold Phi, VC. simpl. rewrite app_nil_r.
        rewrite (pend_set_done D i Ki HDi). apply Permutation_refl.
      + intros o' [<- | []]. simpl.
        pose proof (pend_size_set D i _ pr_done HDi) as Hp. simpl in Hp.
        pose proof (nloops_set_done D i ↓ Ki HDi). lia.
  Qed.

  Lemma contrib_step : forall (o : occurrence dim) H j c,
      (c <= 1)%nat ->
      (forall k, Permutation (Phi (k + c) o) (flat_map (Phi k) H)) ->
      (c = 1%nat -> Phi 0 o = []) ->
      forall k, Permutation (contrib k (o, j)) (flat_map (fun o' => contrib k (o', (j + c)%nat)) H).
  Proof.
    intros o H j c Hc HP H0 k. unfold contrib. simpl.
    destruct (j + c <=? k)%nat eqn:E1; [apply Nat.leb_le in E1 | apply Nat.leb_nle in E1].
    - replace (j <=? k)%nat with true by (symmetry; apply Nat.leb_le; lia).
      replace (k - j)%nat with (k - (j + c) + c)%nat by lia. rewrite HP. apply Permutation_refl.
    - rewrite flat_map_nil_ext.
      destruct (j <=? k)%nat eqn:E2; [apply Nat.leb_le in E2 | apply Permutation_refl].
      assert (Hcj : c = 1%nat /\ j = k) by lia. destruct Hcj as [-> ->]. rewrite Nat.sub_diag. rewrite (H0 eq_refl).
      apply Permutation_refl.
  Qed.


  (** ************************************************************** **)
  (** * Part 6 — Lineages, and Lemma 5.3                              **)
  (** ************************************************************** **)

  (** The measure that every Interleave and Loop-Exit step lowers and a
      rendezvous raises by less than [B]. **)
  Definition mu (o : occurrence dim) : nat := (pend_size (fst o) + nloops (fst o))%nat.
  Definition B : nat := (2 * bmax + 1)%nat.

  (** Annotated configurations: every occurrence with the number of
      rendezvous its lineage has made since the root. **)
  Definition aconfig := list (occurrence dim * nat).

  (** The invariant of an annotated occurrence after n rounds from o0: it
      satisfies the configuration invariant, and if it is still enabled it
      has stepped at every round, which the measure bounds in terms of its
      rendezvous count. **)
  Definition ann_inv (o0 : occurrence dim) (n : nat) (oj : occurrence dim * nat) : Prop :=
    occ_inv Σ P (fst oj) /\ (enabled Σ (fst oj) -> (n + mu (fst oj) <= mu o0 + snd oj * B)%nat).

  Lemma ann_round : forall (o0 : occurrence dim) n (A : aconfig) Hs,
      Forall2 (advance_of (occ_step Σ)) (map fst A) Hs ->
      Forall (ann_inv o0 n) A ->
      exists A' : aconfig, map fst A' = concat Hs /\ Forall (ann_inv o0 (S n)) A'
        /\ (forall k, Permutation (flat_map (contrib k) A) (flat_map (contrib k) A')).
  Proof.
    intros o0 n A; induction A as [| [[D st] j] A IH]; intros Hs HF Hinv; simpl in HF.
    - inversion HF; subst. exists []. split; [reflexivity | split; [constructor | intro k; apply Permutation_refl]].
    - inversion HF as [| o' H G' Hs' Hadv HF' Ho HHs]; subst. clear HF.
      inversion Hinv as [| ? ? [Hoinv Hbnd] Hinv']; subst. clear Hinv.
      destruct (IH Hs' HF' Hinv') as (A' & HA' & Hinv2 & HP2).
      inversion Hadv as [o'' H' Hstep | o'' Hne]; subst.
      + (* a step *)
        unfold occ_step in Hstep. simpl in Hstep.
        destruct (Phi_step (D, st) H Hoinv Hstep) as (c & Hc & HPhi & H0 & Hmu).
        pose proof (comp_step_inv Σ P D st H Hwf Hwfp Hoinv Hstep) as Hcfg. unfold cfg_inv in Hcfg.
        rewrite Forall_forall in Hcfg.
        exists (map (fun o' => (o', (j + c)%nat)) H ++ A'). split; [| split].
        * simpl. rewrite map_app, map_map, HA'. simpl. rewrite map_id. reflexivity.
        * apply Forall_app. split; [| exact Hinv2].
          apply Forall_forall. intros [o' j'] Hin. apply in_map_iff in Hin as (o'' & Heq & Hin).
          injection Heq as <- <-. split; [apply Hcfg; exact Hin |].
          intros _. simpl. specialize (Hbnd (ex_intro _ H Hstep)). specialize (Hmu _ Hin).
          unfold mu, B in *. simpl in *. rewrite Nat.mul_add_distr_r. lia.
        * intro k. simpl. rewrite flat_map_app, flat_map_map.
          apply Permutation_app; [apply (contrib_step (D, st) H j c Hc HPhi H0 k) | apply HP2].
      + (* stays *)
        exists (((D, st), j) :: A'). simpl. split; [rewrite HA'; reflexivity | split].
        * constructor; [split; [exact Hoinv | intro Hen; exfalso; apply Hne; exact Hen] | exact Hinv2].
        * intro k. simpl. apply Permutation_app_head. apply HP2.
  Qed.

  (** Along a computation from o0, the annotated occurrences after n rounds
      satisfy the invariant and their contributions make up the canonical
      multiset of o0 at every depth. **)
  Lemma ann_comp : forall (o0 : occurrence dim) π,
      occ_inv Σ P o0 -> computation_of (occ_step Σ) [o0] π ->
      forall n, exists A : aconfig, map fst A = π n /\ Forall (ann_inv o0 n) A
        /\ (forall k, Permutation (Phi k o0) (flat_map (contrib k) A)).
  Proof.
    intros o0 π Hinv [H0 Hr] n. induction n as [| n (A & HA & HF & HP)].
    - exists [(o0, 0%nat)]. split; [rewrite H0; reflexivity | split].
      + constructor; [| constructor]. split; [exact Hinv | intros _; simpl; lia].
      + intro k. unfold contrib. simpl. rewrite Nat.sub_0_r, app_nil_r. apply Permutation_refl.
    - destruct (Hr n) as (Hs & HF2 & Hn). rewrite <- HA in HF2.
      destruct (ann_round o0 n A Hs HF2 HF) as (A' & HA' & HF' & HP').
      exists A'. split; [rewrite Hn; exact HA' | split; [exact HF' |]].
      intro k. eapply Permutation_trans; [apply HP | apply HP'].
  Qed.

  Lemma term_part_cons : forall (o : occurrence dim) G,
      term_part (o :: G) = if dres_terminated_b (fst o) then snd o :: term_part G else term_part G.
  Proof. intros o G. unfold term_part. simpl. destruct (dres_terminated_b (fst o)); reflexivity. Qed.

  Lemma submset_cons_r : forall {A} (E F : list A) x, submset E F -> submset E (x :: F).
  Proof.
    intros A E F x [r H]. exists (x :: r).
    eapply Permutation_trans; [apply Permutation_cons; [reflexivity | exact H] | apply Permutation_middle].
  Qed.

  (** The terminated part is below the contributions at any depth that
      dominates every rendezvous count. **)
  Lemma term_sub_contrib : forall (o0 : occurrence dim) n (A : aconfig) k,
      Forall (ann_inv o0 n) A -> Forall (fun oj => (snd oj <= k)%nat) A ->
      submset (term_part (map fst A)) (flat_map (contrib k) A).
  Proof.
    intros o0 n A k HF Hk; induction A as [| [o j] A IH]; simpl; [apply submset_refl |].
    inversion HF as [| ? ? [Hinv _] HF']; subst. inversion Hk as [| ? ? Hj Hk']; subst. simpl in Hj.
    specialize (IH HF' Hk'). rewrite term_part_cons.
    destruct (dres_terminated_b (fst o)) eqn:Ht.
    - unfold contrib at 1. simpl. replace (j <=? k)%nat with true by (symmetry; apply Nat.leb_le; exact Hj).
      rewrite (terminated_Phi o _ Hinv Ht).
      exact (submset_app_mono [snd o] _ [snd o] _ (submset_refl _) IH).
    - eapply submset_trans; [exact IH |]. exists (contrib k (o, j)). apply Permutation_app_comm.
  Qed.

  (** After enough rounds, the contributions at a fixed depth are all
      terminated states: an occurrence still enabled has made more
      rendezvous than the depth, and a blocked one contributes nothing. **)
  Lemma contrib_sub_term : forall (o0 : occurrence dim) m (A : aconfig) k,
      Forall (ann_inv o0 m) A -> (mu o0 + k * B < m)%nat ->
      submset (flat_map (contrib k) A) (term_part (map fst A)).
  Proof.
    intros o0 m A k HF Hm; induction A as [| [o j] A IH]; simpl; [apply submset_refl |].
    inversion HF as [| ? ? [Hinv Hbnd] HF']; subst. specialize (IH HF'). rewrite term_part_cons.
    destruct (classic (enabled Σ o)) as [Hen | Hne].
    - specialize (Hbnd Hen). simpl in Hbnd.
      assert (Hjk : (k < j)%nat).
      { destruct (le_lt_dec j k) as [Hle | Hlt]; [exfalso | exact Hlt].
        assert (j * B <= k * B)%nat by (apply Nat.mul_le_mono_r; exact Hle). lia. }
      unfold contrib at 1. simpl. replace (j <=? k)%nat with false by (symmetry; apply Nat.leb_nle; lia).
      simpl. destruct (dres_terminated_b (fst o)); [apply submset_cons_r; exact IH | exact IH].
    - destruct (dres_terminated_b (fst o)) eqn:Ht.
      + unfold contrib at 1. simpl. destruct (j <=? k)%nat.
        * rewrite (terminated_Phi o _ Hinv Ht).
          exact (submset_app_mono [snd o] _ [snd o] _ (submset_refl _) IH).
        * simpl. apply submset_cons_r. exact IH.
      + unfold contrib at 1. simpl. destruct (j <=? k)%nat; [rewrite (blocked_Phi o _ Hinv Hne Ht) |]; simpl; exact IH.
  Qed.

  Lemma max_j : forall (A : aconfig), exists k, Forall (fun oj => (snd oj <= k)%nat) A.
  Proof.
    induction A as [| [o j] A (k & Hk)]; [exists 0%nat; constructor |].
    exists (Nat.max j k). constructor; [simpl; lia |].
    eapply Forall_impl; [| exact Hk]. intros oj Hoj. simpl in *. lia.
  Qed.

  Lemma sched_one_direction : forall (o0 : occurrence dim) π π',
      occ_inv Σ P o0 ->
      computation_of (occ_step Σ) [o0] π -> computation_of (occ_step Σ) [o0] π' ->
      forall n, exists m, submset (term_part (π n)) (term_part (π' m)).
  Proof.
    intros o0 π π' Hinv Hπ Hπ' n.
    destruct (ann_comp o0 π Hinv Hπ n) as (A & HA & HF & HP).
    destruct (max_j A) as (k & Hk).
    set (m := S (mu o0 + k * B)).
    destruct (ann_comp o0 π' Hinv Hπ' m) as (A' & HA' & HF' & HP').
    exists m. rewrite <- HA, <- HA'.
    eapply submset_trans; [apply (term_sub_contrib o0 n A k HF Hk) |].
    eapply submset_perm_l; [eapply Permutation_trans; [apply Permutation_sym; apply HP' | apply HP] |].
    apply (contrib_sub_term o0 m A' k HF'). unfold m. lia.
  Qed.

  (** ** Lemma 5.3 **)

  (** Any two computations from the same occurrence — in particular from
      (P, {|(σ, ρ)|}), or from a main-loop state — have the same terminated
      parts in the limit: each terminated part of one is a sub-multiset of
      a later terminated part of the other. **)
  Theorem scheduler_independence : forall (o0 : occurrence dim) π π',
      occ_inv Σ P o0 ->
      computation_of (occ_step Σ) [o0] π -> computation_of (occ_step Σ) [o0] π' ->
      same_terminated π π'.
  Proof.
    intros o0 π π' Hinv Hπ Hπ'. split.
    - apply (sched_one_direction o0 π π' Hinv Hπ Hπ').
    - apply (sched_one_direction o0 π' π Hinv Hπ' Hπ).
  Qed.

  (** ** Post_Δ(π) and NT(π) do not depend on the scheduler **)

  Lemma comp_cfg_inv : forall (o0 : occurrence dim) π,
      occ_inv Σ P o0 -> computation_of (occ_step Σ) [o0] π -> forall n, cfg_inv Σ P (π n).
  Proof.
    intros o0 π Hinv [H0 Hr] n. induction n as [| n IH].
    - rewrite H0. constructor; [exact Hinv | constructor].
    - apply (round_inv Σ P (π n) (π (S n)) Hwf Hwfp IH (Hr n)).
  Qed.

  Lemma seq_limit_cofinal : forall (u u' : nat -> R) l l',
      (forall n, exists m, u n <= u' m) -> (forall m, exists n, u' m <= u n) ->
      seq_limit u l -> seq_limit u' l' -> l = l'.
  Proof.
    intros u u' l l' H1 H2 [Hub Hlb] [Hub' Hlb']. apply Rle_antisym.
    - apply Hlb. intros r [n ->]. destruct (H1 n) as (m & Hm).
      eapply Rle_trans; [exact Hm | apply Hub'; exists m; reflexivity].
    - apply Hlb'. intros r [m ->]. destruct (H2 m) as (n & Hn).
      eapply Rle_trans; [exact Hn | apply Hub; exists n; reflexivity].
  Qed.

  Lemma ens_ok_submset : forall (E F : ensemble dim), ens_ok F -> submset E F -> ens_ok E.
  Proof.
    intros E F Hok [r Hp]. unfold ens_ok in *.
    assert (HEr : Forall (fun st : cqstate dim => qstate_ok (snd st)) (E ++ r))
      by (exact (Permutation_Forall Hp Hok)).
    apply Forall_app in HEr as [HE _]. exact HE.
  Qed.

  Lemma post_ens_submset : forall Δ (E F : ensemble dim),
      nonneg_assertion Σ Δ -> ens_ok F -> submset E F -> post_ens Σ Δ E <= post_ens Σ Δ F.
  Proof.
    intros Δ E F Hnn Hok [r Hp].
    rewrite (post_ens_perm Σ Δ F (E ++ r) Hp), !post_ens_Rsum, Rsum_app.
    assert (0 <= Rsum (expectation Σ Δ) r).
    { rewrite <- post_ens_Rsum. apply post_ens_nonneg; [exact Hnn |].
      apply (ens_ok_submset r F Hok). exists E. eapply Permutation_trans; [exact Hp | apply Permutation_app_comm]. }
    lra.
  Qed.

  Lemma re_trace_nonneg : forall (E : ensemble dim), ens_ok E -> 0 <= re_trace E.
  Proof.
    intros E Hok. unfold ens_ok in Hok. induction Hok as [| st E Hst HE IH]; unfold re_trace in *; simpl; [lra |].
    pose proof (trace_nonneg_ok (snd st) Hst). lra.
  Qed.

  Lemma re_trace_submset : forall (E F : ensemble dim),
      ens_ok F -> submset E F -> re_trace E <= re_trace F.
  Proof.
    intros E F Hok [r Hp].
    rewrite (re_trace_perm F (E ++ r) Hp), re_trace_app.
    assert (0 <= re_trace r).
    { apply re_trace_nonneg. apply (ens_ok_submset r F Hok). exists E.
      eapply Permutation_trans; [exact Hp | apply Permutation_app_comm]. }
    lra.
  Qed.

  Corollary sched_post_limit : forall Δ (o0 : occurrence dim) π π' l l',
      nonneg_assertion Σ Δ -> occ_inv Σ P o0 ->
      computation_of (occ_step Σ) [o0] π -> computation_of (occ_step Σ) [o0] π' ->
      post_limit Σ Δ (fun n => term_part (π n)) l -> post_limit Σ Δ (fun n => term_part (π' n)) l' ->
      l = l'.
  Proof.
    intros Δ o0 π π' l l' Hnn Hinv Hπ Hπ' Hl Hl'.
    destruct (scheduler_independence o0 π π' Hinv Hπ Hπ') as [H1 H2].
    apply (seq_limit_cofinal (fun n => post_ens Σ Δ (term_part (π n))) (fun n => post_ens Σ Δ (term_part (π' n))) l l');
      [| | exact Hl | exact Hl'].
    - intro n. destruct (H1 n) as (m & Hm). exists m. apply post_ens_submset; [exact Hnn | | exact Hm].
      apply term_part_ok. apply (cfg_inv_ok Σ P). apply (comp_cfg_inv o0 π' Hinv Hπ').
    - intro m. destruct (H2 m) as (n & Hn). exists n. apply post_ens_submset; [exact Hnn | | exact Hn].
      apply term_part_ok. apply (cfg_inv_ok Σ P). apply (comp_cfg_inv o0 π Hinv Hπ).
  Qed.

  Corollary sched_nt : forall (o0 : occurrence dim) π π' v v',
      occ_inv Σ P o0 ->
      computation_of (occ_step Σ) [o0] π -> computation_of (occ_step Σ) [o0] π' ->
      nt (snd (snd o0)) (fun n => term_part (π n)) v -> nt (snd (snd o0)) (fun n => term_part (π' n)) v' ->
      v = v'.
  Proof.
    intros o0 π π' v v' Hinv Hπ Hπ' (t & Ht & ->) (t' & Ht' & ->).
    destruct (scheduler_independence o0 π π' Hinv Hπ Hπ') as [H1 H2].
    f_equal. apply (seq_limit_cofinal (fun n => re_trace (term_part (π n))) (fun n => re_trace (term_part (π' n))) t t');
      [| | exact Ht | exact Ht'].
    - intro n. destruct (H1 n) as (m & Hm). exists m. apply re_trace_submset; [| exact Hm].
      apply term_part_ok. apply (cfg_inv_ok Σ P). apply (comp_cfg_inv o0 π' Hinv Hπ').
    - intro m. destruct (H2 m) as (n & Hn). exists n. apply re_trace_submset; [| exact Hn].
      apply term_part_ok. apply (cfg_inv_ok Σ P). apply (comp_cfg_inv o0 π Hinv Hπ).
  Qed.


  (** Lemma 5.3 as the paper states it: for computations of P from (σ, ρ). **)
  Corollary sched_prog : forall s (ρ : qstate dim) π π',
      qstate_ok ρ -> computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' -> same_terminated π π'.
  Proof.
    intros s ρ π π' Hok Hπ Hπ'.
    apply (scheduler_independence (prog_res P, (s, ρ)) π π' (initial_inv Σ P s ρ Hok) Hπ Hπ').
  Qed.


  (** … and from a configuration in which every process is at its main loop. **)
  Corollary sched_mainloop : forall τ (η : qstate dim) π π',
      qstate_ok η -> mainloop_computation Σ P (τ, η) π -> mainloop_computation Σ P (τ, η) π' ->
      same_terminated π π'.
  Proof.
    intros τ η π π' Hok Hπ Hπ'.
    apply (scheduler_independence (mainloop_res P, (τ, η)) π π' (mainloop_inv Σ P τ η Hok) Hπ Hπ').
  Qed.

  (** "Condition (ii) is where Lemma 5.3 enters": the right-hand side
      Post_Δ(π) + NT(π) of clause (ii) of expressiveness is the same for
      every computation from a main-loop configuration. **)
  Corollary sched_expressive_ii : forall Δ τ (η : qstate dim) π π' l v l' v',
      nonneg_assertion Σ Δ -> qstate_ok η ->
      mainloop_computation Σ P (τ, η) π -> mainloop_computation Σ P (τ, η) π' ->
      post_limit Σ Δ (fun n => term_part (π n)) l -> nt η (fun n => term_part (π n)) v ->
      post_limit Σ Δ (fun n => term_part (π' n)) l' -> nt η (fun n => term_part (π' n)) v' ->
      l + v = l' + v'.
  Proof.
    intros Δ τ η π π' l v l' v' Hnn Hok Hπ Hπ' Hl Hv Hl' Hv'.
    pose proof (mainloop_inv Σ P τ η Hok) as Hinv.
    rewrite (sched_post_limit Δ _ π π' l l' Hnn Hinv Hπ Hπ' Hl Hl').
    rewrite (sched_nt _ π π' v v' Hinv Hπ Hπ' Hv Hv'). reflexivity.
  Qed.

End Sched.

(** ****************************************************************** **)
(** * Part 6 — Lemma 5.3, as the paper states it                        **)
(** ****************************************************************** **)

(** "Let P have compatible branches.  All computations from the same input
    cq-state (σ, ρ) have the same terminated part ⋃_n term(G_n)."  Besides
    compatible branches the statement assumes of Σ
    and P what Theorem 5.1 does ([wf_interp], [well_formed], [separated])
    and the placement hypothesis [branch_positions]. **)
Theorem scheduler_independence_prog :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall s (ρ : qstate dim) π π',
      qstate_ok ρ -> computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      same_terminated π π'.
Proof. intros dim Σ P Hwf Hwfp Hsep Hcomp Hpos. exact (sched_prog Σ P Hwf Hwfp Hsep Hcomp Hpos). Qed.

(** "The same holds for computations that start with classical state τ,
    quantum state η, and every process at the start of its do … od loop." **)
Theorem scheduler_independence_mainloop :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall τ (η : qstate dim) π π',
      qstate_ok η -> mainloop_computation Σ P (τ, η) π -> mainloop_computation Σ P (τ, η) π' ->
      same_terminated π π'.
Proof. intros dim Σ P Hwf Hwfp Hsep Hcomp Hpos. exact (sched_mainloop Σ P Hwf Hwfp Hsep Hcomp Hpos). Qed.

(** "For such a program Post_Δ(π) and NT(π) do not depend on π": from an
    input cq-state … **)
Corollary post_limit_sched_indep :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall (Δ : assertion dim) s (ρ : qstate dim) π π' l l',
      nonneg_assertion Σ Δ -> qstate_ok ρ ->
      computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      post_limit Σ Δ (fun n => term_part (π n)) l -> post_limit Σ Δ (fun n => term_part (π' n)) l' ->
      l = l'.
Proof.
  intros dim Σ P Hwf Hwfp Hsep Hcomp Hpos Δ s ρ π π' l l' Hnn Hok Hπ Hπ' Hl Hl'.
  exact (sched_post_limit Σ P Hwf Hwfp Hsep Hcomp Hpos Δ (prog_res P, (s, ρ)) π π' l l'
           Hnn (initial_inv Σ P s ρ Hok) Hπ Hπ' Hl Hl').
Qed.

Corollary nt_sched_indep :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall s (ρ : qstate dim) π π' v v',
      qstate_ok ρ ->
      computation Σ P (s, ρ) π -> computation Σ P (s, ρ) π' ->
      nt ρ (fun n => term_part (π n)) v -> nt ρ (fun n => term_part (π' n)) v' ->
      v = v'.
Proof.
  intros dim Σ P Hwf Hwfp Hsep Hcomp Hpos s ρ π π' v v' Hok Hπ Hπ' Hv Hv'.
  exact (sched_nt Σ P Hwf Hwfp Hsep Hcomp Hpos (prog_res P, (s, ρ)) π π' v v'
           (initial_inv Σ P s ρ Hok) Hπ Hπ' Hv Hv').
Qed.

(** … and from a main-loop configuration, which is what condition (ii) of
    expressiveness (Completeness.v) needs: Post_Δ(π) + NT(π) is the same
    for every computation π from (τ, η). **)
Corollary expressive_ii_well_posed :
  forall dim (Σ : interp dim) (P : program),
    wf_interp Σ -> well_formed P -> separated Σ P ->
    compatible_branches Σ P -> branch_positions Σ P ->
    forall (Δ : assertion dim) τ (η : qstate dim) π π' l v l' v',
      nonneg_assertion Σ Δ -> qstate_ok η ->
      mainloop_computation Σ P (τ, η) π -> mainloop_computation Σ P (τ, η) π' ->
      post_limit Σ Δ (fun n => term_part (π n)) l -> nt η (fun n => term_part (π n)) v ->
      post_limit Σ Δ (fun n => term_part (π' n)) l' -> nt η (fun n => term_part (π' n)) v' ->
      l + v = l' + v'.
Proof. intros dim Σ P Hwf Hwfp Hsep Hcomp Hpos. exact (sched_expressive_ii Σ P Hwf Hwfp Hsep Hcomp Hpos). Qed.
