(** * SemanticDomain — the objects of the semantics (Sections 3, 3.1, 3.2, 4.2).

    Part 1 defines, in the paper's order, every semantic object that
    Figure 2 and Sections 3.2 and 4.2 refer to, so that it can be checked
    against the paper line by line:

      σ ∈ States                   classical state (p. 4)            [store]
      σ[x ↦ v]                     state update (p. 5)               [store_update]
      ⟦e⟧σ, ⟦b⟧σ                   evaluation (p. 4)                 [eval_expr], [eval_bool]
      a[⟦e⟧σ]                      the cell a register denotes (p. 5) [val_index]
      (σ, ρ) ∈ States × qStates    cq-state (p. 5)                   [cqstate]
      E = {|(σ_r, ρ_r) | r ∈ J|}   cq-ensemble (3.1)                 [ensemble]
      E↾b                          filtering (3.1)                   [ensemble_filter]
      ⊎_r (S'_r, E_r)              result of a local step (Fig. 2a)  [local_config]
      (D, (σ, ρ))                  occurrence (3.2)                  [occurrence]
      G = ⊎_r (D_r, E_r)           mixed configuration (3.2)         [config], [grouped]
      G terminal                   every residual is ↓ (3.2)         [terminal]
      (P, E_0)                     initial configuration (p. 8)      [initial]
      term(G)                      terminated part (4.2)             [term_part]
      tr(E), tr(G)                 total trace (3.1, 4.2)            [ens_trace], [config_trace]

    Nothing here mentions a step relation.  Part 2 holds the supporting
    material: lemmas about update, the decidability lemma for termination,
    helpers for local configurations (Appendix A.1), and positional list
    update. **)

From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import ZArith.BinInt.
From Stdlib Require Import Bool.Bool.
From QuantumLib Require Import Matrix.
From Locqhl.Core Require Import Syntax QuantumActions.
Import ListNotations.

(** ****************************************************************** **)
(** * Part 1 — The semantic objects, in the paper's order                **)
(** ****************************************************************** **)

(** ** Classical states (p. 4) **)

(** σ ∈ States assigns a value to each variable in Var. **)
Definition store : Type := var -> val.

(** σ[x ↦ v], the effect of x := e with v = ⟦e⟧σ (p. 5).  Written with ⟪ ⟫
    rather than [ ] so that a list literal after a term is never mistaken
    for an update. **)
Definition store_update (s : store) (x : var) (v : val) : store :=
  fun y => if Nat.eqb x y then v else s y.

Notation "s ⟪ x ↦ v ⟫" := (store_update s x v)
  (at level 1, x at level 99, v at level 99, format "s ⟪ x  ↦  v ⟫").

(** ** Evaluation (p. 4)
    The fixed classical structure interprets function symbols by [fn] and
    relation symbols by [rl]; Semantics.v bundles them into Σ. **)

(** ⟦e⟧σ **)
Definition eval_expr (fn : funsym -> list val -> val) (s : store) : expr -> val :=
  fix ev (e : expr) : val :=
    match e with
    | e_val v      => v
    | e_var x      => s x
    | e_app f args =>
        fn f ((fix ev_args (es : list expr) : list val :=
                 match es with
                 | []        => []
                 | e' :: es' => ev e' :: ev_args es'
                 end) args)
    end.

(** ⟦b⟧σ;  σ ⊨ b  is  ⟦b⟧σ = true. **)
Definition eval_bool (fn : funsym -> list val -> val)
                     (rl : relsym -> list val -> bool) (s : store) : bexpr -> bool :=
  fix ev (b : bexpr) : bool :=
    match b with
    | b_true       => true
    | b_false      => false
    | b_rel R args => rl R (map (eval_expr fn s) args)
    | b_not b1     => negb (ev b1)
    | b_and b1 b2  => andb (ev b1) (ev b2)
    | b_or  b1 b2  => orb  (ev b1) (ev b2)
    end.

(** In state σ the register a[e] denotes the cell a[⟦e⟧σ] (p. 5), where e
    is "a classical integer expression".  Values are untyped here, so a
    non-integer or negative value is read as index 0; typing, which the
    paper assumes, rules this out. **)
Definition val_index (v : val) : nat :=
  match v with
  | v_int z => Z.to_nat z
  | _       => 0
  end.

(** ** cq-states and cq-ensembles (p. 5, Section 3.1) **)

(** A cq-state is a pair (σ, ρ) ∈ States × qStates. **)
Definition cqstate (dim : nat) : Type := store * qstate dim.

(** A cq-ensemble E = {|(σ_r, ρ_r) | r ∈ J|} is a finite multiset of
    cq-states, counted with multiplicity: a list, read up to permutation.
    The requirement ∑_r tr(ρ_r) ≤ 1 is a property, not part of the type. **)
Definition ensemble (dim : nat) : Type := list (cqstate dim).

(** E↾b ≜ {|(σ_r, ρ_r) | r ∈ J, σ_r ⊨ b|}, for a decided condition. **)
Definition ensemble_filter {dim} (p : store -> bool) (E : ensemble dim) : ensemble dim :=
  filter (fun st => p (fst st)) E.

(** ** Results of local steps (Fig. 2a)
    Figure 2(a) maps a command/ensemble pair to a finite multiset of
    residual/ensemble pairs ⊎_r (S'_r, E_r). **)
Definition local_config (dim : nat) : Type := list (residual * ensemble dim).

(** Display notation, polymorphic in the first component:
      {|| R , E ||}   a single pair           {| (R, E) |}
      G1 ⊎ G2         multiset union          (list append) **)
Notation "'{||' R ',' E '||}'" := (cons (R, E) nil)
  (at level 0, R at level 99, E at level 99).
Notation "G1 '⊎' G2" := (app G1 G2)
  (at level 65, right associativity).

(** ** Mixed configurations (Section 3.2) **)

(** An occurrence is a pair (D, (σ, ρ)) of a distributed residual and a
    cq-state.  The paper asks for positive mass and omits zero-mass
    occurrences; here they are tolerated, since they contribute nothing to
    any trace or expectation, and [terminal] disregards them.  Every notion
    on configurations therefore agrees with the paper's reading "up to
    zero-mass elements" (Appendix A). **)
Definition occurrence (dim : nat) : Type := dresidual * cqstate dim.

(** A mixed configuration G is a finite multiset of occurrences. **)
Definition config (dim : nat) : Type := list (occurrence dim).

(** The grouped presentation G = ⊎_r (D_r, E_r) of the same object, with the
    occurrences sharing a residual collected under it, and the passage from
    it to occurrences. **)
Definition grouped (dim : nat) : Type := list (dresidual * ensemble dim).

Definition ungroup {dim} (Gs : grouped dim) : config dim :=
  flat_map (fun c => map (fun st => (fst c, st)) (snd c)) Gs.

(** G is terminal when all residuals are ↓, up to zero mass. **)
Definition occ_zero_mass {dim} (o : occurrence dim) : Prop := zero_mass (snd (snd o)).

Definition terminal {dim} (G : config dim) : Prop :=
  Forall (fun o => dres_terminated (fst o) \/ occ_zero_mass o) G.

(** The configuration a program starts from, (P, E_0) with E_0 = {|(σ, ρ)|}
    (p. 8). **)
Definition initial {dim} (P : program) (st : cqstate dim) : config dim :=
  [(prog_res P, st)].

(** ** Terminated part and traces (Sections 3.1 and 4.2) **)

(** Whether a distributed residual is ↓ (every component ↓), decided. **)
Definition proc_res_done_b (T : proc_res) : bool :=
  match T with pr_done => true | pr_loop _ _ => false end.

Definition dres_terminated_b (D : dresidual) : bool := forallb proc_res_done_b D.

(** term(G) ≜ ⊎_{r ∈ J, D_r = ↓} E_r **)
Definition term_part {dim} (G : config dim) : ensemble dim :=
  map snd (filter (fun o => dres_terminated_b (fst o)) G).

(** tr(E) = ∑_r tr(ρ_r), the total trace of an ensemble. **)
Definition ens_trace {dim} (E : ensemble dim) : C :=
  fold_right (fun st acc => Cplus (trace (snd st)) acc) C0 E.

(** tr(G) = ∑_r tr(ρ_r), the total trace of a configuration. **)
Definition config_trace {dim} (G : config dim) : C := ens_trace (map snd G).

(** ****************************************************************** **)
(** * Part 2 — Supporting material                                      **)
(** ****************************************************************** **)

(** ** Disjoint lists
    Footprints (WellFormed.v) and position lists (Semantics.v) are lists;
    two of them are disjoint when they share no element. **)
Definition disjoint {A : Type} (xs ys : list A) : Prop :=
  forall x, In x xs -> ~ In x ys.

(** ** State update **)

Lemma store_update_eq : forall s x v, (s ⟪ x ↦ v ⟫) x = v.
Proof. intros; unfold store_update; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma store_update_neq : forall s x y v, x <> y -> (s ⟪ x ↦ v ⟫) y = s y.
Proof.
  intros s x y v H; unfold store_update.
  destruct (Nat.eqb x y) eqn:E; [apply Nat.eqb_eq in E; contradiction | reflexivity].
Qed.

(** ** Termination of a residual **)

Lemma dres_terminated_b_iff : forall D, dres_terminated_b D = true <-> dres_terminated D.
Proof.
  intro D; unfold dres_terminated_b, dres_terminated.
  rewrite forallb_forall, Forall_forall.
  split; intros H T HT; specialize (H T HT); destruct T; simpl in *; congruence.
Qed.

(** ** Local configurations on their own (Appendix A.1)
    A sequential quantum program run by itself ends in a local configuration whose
    residuals are all ↓; its terminal ensemble pools their ensembles. **)

Definition local_terminal {dim} (G : local_config dim) : Prop :=
  Forall (fun c => fst c = r_done) G.

Definition local_collapse {dim} (G : local_config dim) : ensemble dim :=
  flat_map snd G.

(** Occurrences of a sequential quantum program run on its own: a residual with a
    cq-state, the counterpart of [occurrence] when "⇝ is replaced by →ℓ"
    (Section 4.2), with the terminated part term(G) of such a list. **)
Definition loccurrence (dim : nat) : Type := residual * cqstate dim.

Definition lungroup {dim} (G : local_config dim) : list (loccurrence dim) :=
  flat_map (fun c => map (fun st => (fst c, st)) (snd c)) G.

Definition residual_done_b (R : residual) : bool :=
  match R with r_done => true | r_more _ => false end.

Definition lterm_part {dim} (G : list (loccurrence dim)) : ensemble dim :=
  map snd (filter (fun o => residual_done_b (fst o)) G).

(** ** Positional update of a list
    The distributed rules replace process i of S_1 ∥ ⋯ ∥ S_N in place. **)

Fixpoint set_nth {A : Type} (l : list A) (i : nat) (a : A) : list A :=
  match l, i with
  | [], _          => []
  | _ :: l', 0     => a :: l'
  | b :: l', S i'  => b :: set_nth l' i' a
  end.

Lemma set_nth_length : forall {A} (l : list A) i a, length (set_nth l i a) = length l.
Proof.
  intros A l; induction l as [| b l IH]; intros [| i] a; simpl; auto.
Qed.

Lemma nth_error_set_nth_eq : forall {A} (l : list A) i a,
    (i < length l)%nat -> nth_error (set_nth l i a) i = Some a.
Proof.
  intros A l; induction l as [| b l IH]; intros [| i] a H; simpl in *;
    try (exfalso; apply (Nat.nlt_0_r _ H)); auto.
  apply IH; apply Nat.succ_lt_mono; exact H.
Qed.

Lemma nth_error_set_nth_neq : forall {A} (l : list A) i j a,
    i <> j -> nth_error (set_nth l i a) j = nth_error l j.
Proof.
  intros A l; induction l as [| b l IH]; intros [| i] [| j] a H; simpl;
    try reflexivity; try congruence.
  apply IH; intro E; apply H; f_equal; exact E.
Qed.
