(** * Common — what every case study shares.

    The case studies fix a structure Σ on a small register, derive a triple
    in the proof system of Figure 4 and close with Theorem 5.1.  This file
    holds the parts that do not depend on the protocol:

      Part 1  values: the standard reading of =, <, > ([std_rl]), Boolean
              flags read as bits, the function pending(…) that counts unset
              flags (the bound functions of Distributed-tot), and the
              computational-basis measurement on one qubit ([std_mm]);
      Part 2  locality: every operator a case study hands out is a padding
              of a one- or two-qubit gate at the positions the primitive
              names, so operators on disjoint positions commute, which is
              what [wf_interp] asks ([wf_interp_of]);
      Part 3  matrices: orthogonal projectors are effects, outer products
              of unit vectors are projectors, and the small identities
              about ∣0⟩⟨0∣, ∣1⟩⟨1∣ and conjugation that the Pauli
              corrections need;
      Part 4  derivations: the identity predicate is an effect, a
              conditional gate preserves (φ, I) ([fix_id]), and tactics for
              the side conditions on concrete programs (well-formedness,
              separation, the enumeration of matching pairs). **)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Bool.Bool Lia Reals.Reals.
From QuantumLib Require Import Matrix Quantum Pad.
From Locqhl.Core Require Import Syntax QuantumActions SemanticDomain Semantics WellFormed
                                Assertions Rules TraceFacts Denotation SoundnessFacts
                                WlpFacts Soundness.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope matrix_scope.

(* The paddings and the dual action stay folded under [simpl] and [cbn];
   the matrix lemmas unfold them where needed. *)
Arguments pad_u : simpl never.
Arguments pad_ctrl : simpl never.
Arguments dual : simpl never.

(** ****************************************************************** **)
(** * Part 1 — Values, relations, measurements                          **)
(** ****************************************************************** **)

(** Values compared by =: Booleans with Booleans, integers with integers,
    reals with reals (classically). **)
Definition val_eqb (v w : val) : bool :=
  match v, w with
  | v_bool a, v_bool b => Bool.eqb a b
  | v_int a,  v_int b  => BinInt.Z.eqb a b
  | v_real a, v_real b => if Req_EM_T a b then true else false
  | _, _               => false
  end.

(** The canonical relation symbols of Syntax.v, read standardly, on
    integers and on reals. **)
Definition std_rl (R : relsym) (args : list val) : bool :=
  match R, args with
  | 0, [a; b]               => val_eqb a b
  | 1, [v_int a; v_int b]   => BinInt.Z.ltb a b
  | 1, [v_real a; v_real b] => if Rlt_dec a b then true else false
  | 2, [v_int a; v_int b]   => BinInt.Z.ltb b a
  | 2, [v_real a; v_real b] => if Rlt_dec b a then true else false
  | _, _                    => false
  end.

Lemma std_rl_standard : forall dim (Σ : interp dim), i_rl Σ = std_rl -> standard_rels Σ.
Proof. intros dim Σ H. unfold standard_rels. rewrite H. repeat split; intros; reflexivity. Qed.

(** A Boolean flag read as a bit: set when it holds the value true. **)
Definition flag (v : val) : bool := val_eqb v (v_bool true).

(** An integer outcome read as a bit: 1 exactly when it is 1. **)
Definition bit (v : val) : nat := if val_eqb v (v_int 1) then 1 else 0.

(** The correction still pending behind a flag r for an outcome m: none
    once r is set, the bit of m before.  [pend] reads a Boolean flag,
    [pendi] an integer completion bit p (set when p = 1). **)
Definition pend (r m : val) : nat := if flag r then 0 else bit m.
Definition pendi (p m : val) : nat := if val_eqb p (v_int 1) then 0 else bit m.

Definition dflt : val := v_bool false.

(** pending(f_1, …, f_k): the number of flags not yet set, the bound
    function of every Distributed-tot derivation below. **)
Definition pending : funsym := 0.

Fixpoint unset_count (vs : list val) : Z :=
  match vs with
  | []      => 0
  | v :: vs => if flag v then unset_count vs else BinInt.Z.succ (unset_count vs)
  end.

Definition std_fn (f : funsym) (args : list val) : val :=
  match f with
  | 0 => v_int (unset_count args)
  | _ => v_int 0
  end.

(** The qubit variables u_0, …, u_{n−1} at positions 0, …, n−1; every other
    quantum variable at 0 (only the named ones occur). **)
Definition name_pos (n : nat) (u : qvar) : nat :=
  match u with
  | qv_name k => if k <? n then k else 0
  | qv_cell _ _ => 0
  end.

Lemma name_pos_lt : forall n u, 0 < n -> name_pos n u < n.
Proof.
  intros n [k | a i] Hn; simpl; [| lia].
  destruct (k <? n) eqn:E; [apply Nat.ltb_lt in E; lia | lia].
Qed.

(** The computational-basis measurement on the qubit at position p, with
    outcomes 0 and 1; on any other register list the trivial measurement. **)
Definition meas1 (dim p : nat) : measurement dim :=
  {| m_count := 2;
     m_op := fun m => match m with
                      | 0 => pad_u dim p ∣0⟩⟨0∣
                      | 1 => pad_u dim p ∣1⟩⟨1∣
                      | _ => Zero
                      end |}.

Definition meas_triv (dim : nat) : measurement dim :=
  {| m_count := 1; m_op := fun m => match m with 0 => I (2 ^ dim) | _ => Zero end |}.

Definition std_mm (dim : nat) (pos : qvar -> nat) (M : msym) (qs : list qvar) : measurement dim :=
  match qs with [a] => meas1 dim (pos a) | _ => meas_triv dim end.

Lemma pad_u_adjoint : forall dim p (A : Square 2), (pad_u dim p A) † = pad_u dim p (A †).
Proof.
  intros dim p A. unfold pad_u, pad. destruct (p + 1 <=? dim).
  - restore_dims. rewrite !kron_adjoint, !id_adjoint_eq. reflexivity.
  - apply zero_adjoint_eq.
Qed.

Lemma pad_u_plus : forall dim p (A B : Square 2),
    pad_u dim p (A .+ B) = pad_u dim p A .+ pad_u dim p B.
Proof.
  intros dim p A B. unfold pad_u, pad. destruct (p + 1 <=? dim).
  - restore_dims. rewrite kron_plus_distr_l, kron_plus_distr_r. reflexivity.
  - rewrite Mplus_0_l. reflexivity.
Qed.

Lemma braket0_proj : ∣0⟩⟨0∣ † × ∣0⟩⟨0∣ = ∣0⟩⟨0∣.  Proof. lma'. Qed.
Lemma braket1_proj : ∣1⟩⟨1∣ † × ∣1⟩⟨1∣ = ∣1⟩⟨1∣.  Proof. lma'. Qed.
Lemma braket_sum : ∣0⟩⟨0∣ .+ ∣1⟩⟨1∣ = I 2.         Proof. lma'. Qed.
Lemma braket0_herm : ∣0⟩⟨0∣ † = ∣0⟩⟨0∣.         Proof. lma'. Qed.
Lemma braket1_herm : ∣1⟩⟨1∣ † = ∣1⟩⟨1∣.         Proof. lma'. Qed.
Lemma braket0_idem : ∣0⟩⟨0∣ × ∣0⟩⟨0∣ = ∣0⟩⟨0∣.  Proof. lma'. Qed.
Lemma braket1_idem : ∣1⟩⟨1∣ × ∣1⟩⟨1∣ = ∣1⟩⟨1∣.  Proof. lma'. Qed.

(** The outcome projectors ∣0⟩⟨0∣, ∣1⟩⟨1∣, indexed by the outcome. **)
Definition Pi (b : nat) : Square 2 := if Nat.eqb b 0 then ∣0⟩⟨0∣ else ∣1⟩⟨1∣.

Lemma WF_Pi : forall b, WF_Matrix (Pi b).
Proof. intro b; unfold Pi; destruct (Nat.eqb b 0); auto with wf_db. Qed.
#[export] Hint Resolve WF_Pi : wf_db.

Lemma Pi_herm : forall b, (Pi b) † = Pi b.
Proof. intro b; unfold Pi; destruct (Nat.eqb b 0); [apply braket0_herm | apply braket1_herm]. Qed.

Lemma Pi_idem : forall b, Pi b × Pi b = Pi b.
Proof. intro b; unfold Pi; destruct (Nat.eqb b 0); [apply braket0_idem | apply braket1_idem]. Qed.

Lemma meas1_complete : forall dim p, p < dim -> meas_complete (meas1 dim p).
Proof.
  intros dim p Hp.
  change (meas_complete (meas1 dim p))
    with ((pad_u dim p ∣0⟩⟨0∣) † × pad_u dim p ∣0⟩⟨0∣
          .+ ((pad_u dim p ∣1⟩⟨1∣) † × pad_u dim p ∣1⟩⟨1∣ .+ Zero) = I (2 ^ dim)).
  rewrite Mplus_0_r.
  rewrite !pad_u_adjoint, <- !pad_u_mmult by auto with wf_db.
  rewrite braket0_proj, braket1_proj, <- pad_u_plus, braket_sum.
  apply pad_id. exact Hp.
Qed.

Lemma meas_triv_complete : forall dim, meas_complete (meas_triv dim).
Proof.
  intro dim. change (meas_complete (meas_triv dim)) with ((I (2 ^ dim)) † × I (2 ^ dim) .+ Zero = I (2 ^ dim)).
  rewrite id_adjoint_eq, Mmult_1_l, Mplus_0_r by auto with wf_db. reflexivity.
Qed.

Lemma std_mm_ok : forall dim (pos : qvar -> nat),
    (forall u, pos u < dim) ->
    forall M qs, meas_complete (std_mm dim pos M qs) /\ forall m, WF_Matrix (m_op (std_mm dim pos M qs) m).
Proof.
  intros dim pos Hpos M qs. unfold std_mm.
  assert (Htriv : meas_complete (meas_triv dim) /\ forall m, WF_Matrix (m_op (meas_triv dim) m))
    by (split; [apply meas_triv_complete | intros [| m]; cbn [m_op meas_triv]; auto with wf_db]).
  destruct qs as [| a [| b qs]]; [exact Htriv | | exact Htriv].
  split; [apply meas1_complete; apply Hpos | intros [| [| m]]; cbn [m_op meas1]; try apply WF_pad_u; auto with wf_db].
Qed.

(** ****************************************************************** **)
(** * Part 2 — Locality                                                 **)
(** ****************************************************************** **)

(** An operator that is a padding of a one- or two-qubit gate at positions
    in S, or I, or 0. **)
Inductive padded (dim : nat) : Square (2 ^ dim) -> list nat -> Prop :=
| pd_I    : forall S, padded dim (I (2 ^ dim)) S
| pd_zero : forall S, padded dim Zero S
| pd_u    : forall p A S, WF_Matrix A -> In p S -> padded dim (pad_u dim p A) S
| pd_ctrl : forall a b A S, WF_Matrix A -> a <> b -> In a S -> In b S -> padded dim (pad_ctrl dim a b A) S.

Lemma padded_WF : forall dim K S, padded dim K S -> WF_Matrix K.
Proof. intros dim K S Hp; destruct Hp; auto with wf_db. Qed.

(** Paddings at disjoint positions commute (Pad.v). **)
Lemma padded_commute : forall dim K S K' S',
    padded dim K S -> padded dim K' S' -> disjoint S S' -> K × K' = K' × K.
Proof.
  intros dim K S K' S' HK HK' Hd.
  assert (WFK := padded_WF _ _ _ HK). assert (WFK' := padded_WF _ _ _ HK').
  destruct HK as [S | S | p A S HA Hp | a b A S HA Hab Ha Hb].
  - rewrite Mmult_1_l, Mmult_1_r by assumption. reflexivity.
  - rewrite Mmult_0_l, Mmult_0_r. reflexivity.
  - destruct HK' as [S' | S' | p' A' S' HA' Hp' | a' b' A' S' HA' Hab' Ha' Hb'].
    + rewrite Mmult_1_l, Mmult_1_r by assumption. reflexivity.
    + rewrite Mmult_0_l, Mmult_0_r. reflexivity.
    + apply pad_A_B_commutes; [| assumption | assumption]. intros <-. apply (Hd p Hp Hp').
    + apply pad_A_ctrl_commutes; try assumption; intros <-; [apply (Hd p Hp Ha') | apply (Hd p Hp Hb')].
  - destruct HK' as [S' | S' | p' A' S' HA' Hp' | a' b' A' S' HA' Hab' Ha' Hb'].
    + rewrite Mmult_1_l, Mmult_1_r by assumption. reflexivity.
    + rewrite Mmult_0_l, Mmult_0_r. reflexivity.
    + symmetry. apply pad_A_ctrl_commutes; try assumption; intros <-; [apply (Hd p' Ha Hp') | apply (Hd p' Hb Hp')].
    + apply pad_ctrl_ctrl_commutes; try assumption; intros <-;
        [apply (Hd a Ha Ha') | apply (Hd a Ha Hb') | apply (Hd b Hb Ha') | apply (Hd b Hb Hb')].
Qed.

Lemma std_mm_padded : forall dim (pos : qvar -> nat) M qs m,
    padded dim (m_op (std_mm dim pos M qs) m) (map pos qs).
Proof.
  intros dim pos M qs m. unfold std_mm.
  destruct qs as [| a [| b qs]]; cbn [m_op meas1 meas_triv map]; destruct m as [| [| m]];
    try apply pd_I; try apply pd_zero; apply pd_u; auto with wf_db; left; reflexivity.
Qed.

Lemma init_padded : forall dim p n, padded dim (@init_kraus dim p n) [p].
Proof. intros dim p [| n]; unfold init_kraus; apply pd_u; auto with wf_db; left; reflexivity. Qed.

(** What a case study has to show of its structure: its gates are unitary
    and padded at the positions of their registers, its positions lie in
    the register, and its measurements are the standard ones. **)
Lemma wf_interp_of : forall dim (Σ : interp dim),
    (forall U vs qs, WF_Unitary (i_uu Σ U vs qs)) ->
    (forall u, i_pos Σ u < dim) ->
    i_mm Σ = std_mm dim (i_pos Σ) ->
    (forall U vs qs, padded dim (i_uu Σ U vs qs) (map (i_pos Σ) qs)) ->
    wf_interp Σ.
Proof.
  intros dim Σ Hun Hpos Hmm Hpd. split; [| split; [| split]].
  - exact Hun.
  - intros M qs. rewrite Hmm. apply std_mm_ok. exact Hpos.
  - exact Hpos.
  - intros K S K' S' HK HK' Hd. apply (padded_commute dim K S K' S'); [| | exact Hd];
      [destruct HK as [U vs qs | M qs m | p n] | destruct HK' as [U vs qs | M qs m | p n]];
      try apply Hpd; try (rewrite Hmm; apply std_mm_padded); apply init_padded.
Qed.

(** ****************************************************************** **)
(** * Part 3 — Projectors, effects, conjugation                         **)
(** ****************************************************************** **)

(** Hermitian idempotents — orthogonal projectors — are effects: positive
    because M = M M†, below I because I − M is again such. **)
Lemma herm_idem_psd : forall n (M : Square n),
    M † = M -> M × M = M -> positive_semidefinite M.
Proof.
  intros n M Hh Hi.
  assert (E : M = M × M †) by (rewrite Hh, Hi; reflexivity).
  rewrite E at 1. apply positive_semidefinite_AAadjoint.
Qed.

Lemma herm_idem_effect : forall dim (M : Square (2 ^ dim)),
    WF_Matrix M -> M † = M -> M × M = M -> is_effect (dim := dim) M.
Proof.
  intros dim M HW Hh Hi. split; [apply herm_idem_psd; assumption |].
  unfold lowner. apply herm_idem_psd.
  - rewrite Mplus_adjoint, Mscale_adj, id_adjoint_eq, Hh.
    assert (Hc : Cconj (- C1) = - C1) by lca. rewrite Hc. reflexivity.
  - rewrite Mmult_plus_distr_l, !Mmult_plus_distr_r.
    Msimpl. rewrite Mscale_mult_dist_l, Mscale_mult_dist_r, Hi, Mscale_assoc. lma.
Qed.

(** The outer product of a unit vector is a projector. **)
Lemma outer_herm : forall n (psi : Vector n), (psi × psi †) † = psi × psi †.
Proof. intros n psi. rewrite Mmult_adjoint, adjoint_involutive. reflexivity. Qed.

Lemma outer_idem : forall n (psi : Vector n),
    WF_Matrix psi -> psi † × psi = I 1 -> (psi × psi †) × (psi × psi †) = psi × psi †.
Proof.
  intros n psi WF Hn. rewrite Mmult_assoc, <- (Mmult_assoc (psi †)), Hn.
  rewrite Mmult_1_l; auto with wf_db.
Qed.

(** Merging conjugations, and a global phase −1 cancelling in a sandwich. **)
Lemma conj_merge : forall n (A B M : Square n),
    A † × (B † × M × B) × A = (B × A) † × M × (B × A).
Proof. intros n A B M. rewrite Mmult_adjoint. rewrite !Mmult_assoc. reflexivity. Qed.

Lemma sandwich_neg : forall n (A M : Square n),
    ((- C1) .* A) † × M × ((- C1) .* A) = A † × M × A.
Proof.
  intros n A M. rewrite Mscale_adj.
  rewrite !Mscale_mult_dist_l, Mscale_mult_dist_r, !Mscale_assoc.
  replace ((- C1) ^* * - C1)%C with C1 by lca.
  apply Mscale_1_l.
Qed.

(** ****************************************************************** **)
(** * Part 4 — Facts about values, and about derivations                **)
(** ****************************************************************** **)

Lemma val_eqb_int_inj : forall v a b, val_eqb v (v_int a) = true -> val_eqb v (v_int b) = true -> a = b.
Proof.
  intros [x | z | r] a b Ha Hb; cbn in Ha, Hb; try discriminate.
  apply BinInt.Z.eqb_eq in Ha, Hb. congruence.
Qed.

(** Equal values have the same bit. **)
Lemma val_eqb_bit : forall a b, val_eqb a b = true -> val_eqb b (v_int 1) = val_eqb a (v_int 1).
Proof.
  intros [x | z | r] [x' | z' | r'] Hab; cbn in Hab |- *; try discriminate; try reflexivity.
  apply BinInt.Z.eqb_eq in Hab. subst. reflexivity.
Qed.

Lemma val_eqb_self : forall v a, val_eqb v (v_int a) = true -> val_eqb v v = true.
Proof. intros [x | z | r] a Hv; cbn in Hv |- *; try discriminate. apply BinInt.Z.eqb_refl. Qed.

Lemma implb_both : forall a b, implb a b = true -> implb b a = true -> a = b.
Proof. intros [] []; cbn; intros; congruence. Qed.

Lemma pend_set : forall r m, val_eqb r (v_bool true) = true -> pend r m = 0.
Proof. intros r m Hr. unfold pend, flag. rewrite Hr. reflexivity. Qed.

Lemma pend_unset : forall r m, val_eqb r (v_bool true) = false -> pend r m = bit m.
Proof. intros r m Hr. unfold pend, flag. rewrite Hr. reflexivity. Qed.

Lemma pend_true : forall m, pend (v_bool true) m = 0.
Proof. intro m. apply pend_set. reflexivity. Qed.

Lemma pendi_set : forall p m, val_eqb p (v_int 1) = true -> pendi p m = 0.
Proof. intros p m Hp. unfold pendi. rewrite Hp. reflexivity. Qed.

Lemma pendi_unset : forall p m, val_eqb p (v_int 1) = false -> pendi p m = bit m.
Proof. intros p m Hp. unfold pendi. rewrite Hp. reflexivity. Qed.

Lemma pendi_one : forall m, pendi (v_int 1) m = 0.
Proof. intro m. apply pendi_set. reflexivity. Qed.

(** An integer equal to 0 is not equal to 1. **)
Lemma val_eqb_0_not_1 : forall v, val_eqb v (v_int 0) = true -> val_eqb v (v_int 1) = false.
Proof.
  intros [x | z | r] H; cbn in H |- *; try discriminate.
  apply BinInt.Z.eqb_eq in H. subst. reflexivity.
Qed.

(** An integer equal to a is not equal to b ≠ a; a bit that is not 1 is 0. **)
Lemma val_eqb_int_ne : forall v a b, a <> b -> val_eqb v (v_int a) = true -> val_eqb v (v_int b) = false.
Proof.
  intros v a b Hab Ha. destruct (val_eqb v (v_int b)) eqn:Hb; [| reflexivity].
  exfalso. apply Hab. exact (val_eqb_int_inj _ _ _ Ha Hb).
Qed.

Lemma bit_not1_0 : forall v,
    (val_eqb v (v_int 0) = true \/ val_eqb v (v_int 1) = true) ->
    val_eqb v (v_int 1) = false -> val_eqb v (v_int 0) = true.
Proof. intros v [Hv | Hv] H1; [exact Hv | congruence]. Qed.

Lemma one_ne_zero : (1 <> 0)%Z.
Proof. discriminate. Qed.

Lemma bit_1 : forall m, val_eqb m (v_int 1) = true -> bit m = 1.
Proof. intros m Hm. unfold bit. rewrite Hm. reflexivity. Qed.

Lemma bit_0 : forall m, val_eqb m (v_int 1) = false -> bit m = 0.
Proof. intros m Hm. unfold bit. rewrite Hm. reflexivity. Qed.

(** The identity predicate is an effect. **)
Lemma id_effect : forall dim (Σ : interp dim), is_qpred Σ q_id.
Proof. intros dim Σ s M HM. cbn in HM. injection HM as <-. split; [apply psd_I | apply lowner_refl]. Qed.

Lemma lowner_padI : forall dim (U : Square (2 ^ dim)), WF_Unitary U -> I (2 ^ dim) ⊑ dual U (I (2 ^ dim)).
Proof.
  intros dim U [HW HU]. unfold dual. rewrite Mmult_1_r by (apply WF_adjoint; exact HW).
  rewrite HU. apply lowner_refl.
Qed.

(** A conditional gate leaves (φ, I) unchanged: the gate is unitary. **)
Lemma fix_id : forall dim (Σ : interp dim), wf_interp Σ ->
    forall (φ : formula) b U qs,
      Σ ⊢ {{ @mk_assertion dim φ q_id }} <{ if b then U @ qs else skip fi }> {{ @mk_assertion dim φ q_id }}.
Proof.
  intros dim Σ Hwf φ b U qs. apply If.
  - apply (Conseq Σ _ (pre_unitary (mk_assertion φ q_id) U [] qs) (mk_assertion φ q_id) (mk_assertion φ q_id)).
    + exact (id_effect dim Σ).
    + split; [| split].
      * intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
      * intros s _. split; intros _; eexists; cbn [qpred_denote]; reflexivity.
      * intros s M N _ HM HN. cbn [qpred_denote] in HM, HN. injection HM as <-. injection HN as <-.
        apply lowner_padI. apply (wf_interp_unitary Σ Hwf).
    + apply Unitary. exact (id_effect dim Σ).
    + apply entails_refl.
  - apply (Conseq Σ _ (mk_assertion φ q_id) (mk_assertion φ q_id) (mk_assertion φ q_id));
      [exact (id_effect dim Σ) | | apply Skip; exact (id_effect dim Σ) | apply entails_refl].
    split; [| split].
    + intros s Hs. unfold holds in *. cbn in Hs |- *. apply andb_true_iff in Hs as [Hs _]. exact Hs.
    + intros s _. split; intros _; eexists; cbn; reflexivity.
    + intros s M N _ HM HN. cbn in HM, HN. injection HM as <-. injection HN as <-. apply lowner_refl.
Qed.

(** ** Tactics for the side conditions on a concrete program **)

(** Well-formedness (Definition 3.1) of a program with at most three
    processes and no quantum arrays. **)
Ltac prove_well_formed P :=
  split; [discriminate | split];
  [ intros k l Sk Sl Hkl Hk Hl;
    assert (Hk2 : k < length P) by (apply nth_error_Some; rewrite Hk; discriminate);
    assert (Hl2 : l < length P) by (apply nth_error_Some; rewrite Hl; discriminate);
    cbn in Hk2, Hl2;
    destruct k as [| [| [| k]]]; destruct l as [| [| [| l]]]; try lia;
    unfold P in Hk, Hl; cbn in Hk, Hl; injection Hk as <-; injection Hl as <-;
    (split;
     [ intros x Hx Hy; vm_compute in Hx, Hy; intuition congruence
     | intros u Hu Hu'; destruct Hu as [Hu | (a & k & -> & Hu)]; destruct Hu' as [Hu' | (a' & k' & Heq & Hu')];
       vm_compute in Hu, Hu'; intuition congruence ])
  | intros c Hc; vm_compute in Hc; repeat (destruct Hc as [<- | Hc]); try contradiction; vm_compute; lia ].

(** Σ places the variables of distinct processes at distinct positions. **)
Ltac prove_separated P :=
  intros k l Sk Sl u u' Hkl Hk Hl Hu Hu';
  assert (Hk2 : k < length P) by (apply nth_error_Some; rewrite Hk; discriminate);
  assert (Hl2 : l < length P) by (apply nth_error_Some; rewrite Hl; discriminate);
  cbn in Hk2, Hl2;
  destruct k as [| [| [| k]]]; destruct l as [| [| [| l]]]; try lia;
  unfold P in Hk, Hl; cbn in Hk, Hl; injection Hk as <-; injection Hl as <-;
  destruct Hu as [Hu | (a & k & -> & Hu)]; destruct Hu' as [Hu' | (a' & k' & -> & Hu')];
  vm_compute in Hu, Hu'; try contradiction;
  repeat match goal with
         | Hx : _ \/ _ |- _ => destruct Hx as [Hx | Hx]
         | Hx : qc_var _ = qc_var _ |- _ => injection Hx as <-
         | Hx : False |- _ => destruct Hx
         end; discriminate.

(** Closes a disjunction of conjunctions of trivial equations. **)
Ltac pick := first [ solve [repeat split; reflexivity] | solve [left; repeat split; reflexivity] | right; pick ].

(** The matching pairs of a program with at most three processes of at
    most three branches each: the goal is the disjunction, over the pairs
    of branches whose actions match, of the equations identifying the
    pair, in the order of the processes and branches. **)
Ltac enum_pairs P :=
  intros k l bra brb x e Hm;
  inversion Hm as [k' l' Sk Sl a b bra' brb' x' e' Hkl Hk Hl Ha Hb Heff]; subst;
  assert (Hk2 : k < length P) by (apply nth_error_Some; rewrite Hk; discriminate);
  assert (Hl2 : l < length P) by (apply nth_error_Some; rewrite Hl; discriminate);
  cbn in Hk2, Hl2;
  destruct k as [| [| [| k]]]; destruct l as [| [| [| l]]]; try lia;
  unfold P in Hk, Hl; cbn in Hk, Hl; injection Hk as <-; injection Hl as <-;
  match type of Ha with
  | nth_error (p_loop ?S1) _ = _ =>
      match type of Hb with
      | nth_error (p_loop ?S2) _ = _ =>
          assert (Ha2 : a < length (p_loop S1)) by (apply nth_error_Some; rewrite Ha; discriminate);
          assert (Hb2 : b < length (p_loop S2)) by (apply nth_error_Some; rewrite Hb; discriminate);
          cbn in Ha2, Hb2;
          destruct a as [| [| [| a]]]; destruct b as [| [| [| b]]]; try lia;
          unfold S1 in Ha; unfold S2 in Hb; cbn in Ha, Hb; injection Ha as <-; injection Hb as <-;
          cbn in Heff; try discriminate; injection Heff as <- <-; pick
      end
  end.
