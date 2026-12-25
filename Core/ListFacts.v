(** * ListFacts — lists as multisets, and real-valued sums over them.

    Ensembles and configurations are lists read up to permutation, and
    expectations are sums over them.  This module collects the algebra of
    [flat_map], [filter] and [concat] up to [Permutation], and of
    [Rsum f l = ∑_{x ∈ l} f x], that the semantics and the soundness
    proof use throughout.  Nothing here is specific to LocQHL. **)

From Stdlib Require Import Lists.List Sorting.Permutation Reals.Reals Lra Lia.
Import ListNotations.

Local Open Scope R_scope.

(** ** [flat_map] and [map] **)

Lemma flat_map_singleton : forall {A} (l : list A), flat_map (fun x => [x]) l = l.
Proof. intros A l; induction l as [| a l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma flat_map_single_map : forall {A B} (f : A -> B) (l : list A),
    flat_map (fun x => [f x]) l = map f l.
Proof. intros A B f l; induction l as [| a l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma flat_map_flat_map : forall {A B C} (f : A -> list B) (g : B -> list C) (l : list A),
    flat_map g (flat_map f l) = flat_map (fun x => flat_map g (f x)) l.
Proof.
  intros A B C f g l; induction l as [| a l IH]; simpl; [reflexivity |].
  rewrite flat_map_app, IH. reflexivity.
Qed.

Lemma flat_map_map : forall {A B C} (f : A -> B) (g : B -> list C) (l : list A),
    flat_map g (map f l) = flat_map (fun x => g (f x)) l.
Proof. intros A B C f g l; induction l as [| a l IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma map_flat_map : forall {A B C} (f : A -> list B) (g : B -> C) (l : list A),
    map g (flat_map f l) = flat_map (fun x => map g (f x)) l.
Proof.
  intros A B C f g l; induction l as [| a l IH]; simpl; [reflexivity |].
  rewrite map_app, IH. reflexivity.
Qed.

Lemma flat_map_ext_in : forall {A B} (f g : A -> list B) (l : list A),
    (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  intros A B f g l H; induction l as [| a l IH]; simpl; [reflexivity |].
  rewrite H by (left; reflexivity). rewrite IH; [reflexivity |].
  intros x Hx; apply H; right; exact Hx.
Qed.

Lemma flat_map_nil_ext : forall {A B} (l : list A),
    flat_map (fun _ : A => @nil B) l = [].
Proof. intros A B l; induction l; simpl; auto. Qed.

(** ** Permutations **)

Lemma Permutation_flat_map : forall {A B} (f : A -> list B) (l l' : list A),
    Permutation l l' -> Permutation (flat_map f l) (flat_map f l').
Proof.
  intros A B f l l' H; induction H; simpl.
  - apply Permutation_refl.
  - apply Permutation_app_head; exact IHPermutation.
  - apply Permutation_app_swap_app.
  - eapply Permutation_trans; eassumption.
Qed.

Lemma Permutation_flat_map_ext_in : forall {A B} (f g : A -> list B) (l : list A),
    (forall x, In x l -> Permutation (f x) (g x)) ->
    Permutation (flat_map f l) (flat_map g l).
Proof.
  intros A B f g l H; induction l as [| a l IH]; simpl; [apply Permutation_refl |].
  apply Permutation_app; [apply H; left; reflexivity |].
  apply IH; intros x Hx; apply H; right; exact Hx.
Qed.

(** ∑_x (f x ++ g x)  ≅  (∑_x f x) ++ (∑_x g x) **)
Lemma flat_map_app_split : forall {A B} (f g : A -> list B) (l : list A),
    Permutation (flat_map (fun x => f x ++ g x) l) (flat_map f l ++ flat_map g l).
Proof.
  intros A B f g l; induction l as [| a l IH]; simpl; [apply Permutation_refl |].
  rewrite <- !app_assoc.
  apply Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head; exact IH |].
  apply Permutation_app_swap_app.
Qed.

(** Exchanging two [flat_map]s. **)
Lemma flat_map_swap : forall {A B C} (h : A -> B -> list C) (la : list A) (lb : list B),
    Permutation (flat_map (fun a => flat_map (fun b => h a b) lb) la)
                (flat_map (fun b => flat_map (fun a => h a b) la) lb).
Proof.
  intros A B C h la; induction la as [| a la IH]; intro lb; simpl.
  - rewrite flat_map_nil_ext. apply Permutation_refl.
  - eapply Permutation_trans; [apply Permutation_app_head; apply IH |].
    apply Permutation_sym. apply flat_map_app_split.
Qed.

(** Branching on a decided condition versus filtering. **)
Lemma flat_map_if_filter : forall {A B} (p : A -> bool) (f g : A -> list B) (l : list A),
    Permutation (flat_map (fun x => if p x then f x else g x) l)
                (flat_map f (filter p l) ++ flat_map g (filter (fun x => negb (p x)) l)).
Proof.
  intros A B p f g l; induction l as [| a l IH]; simpl; [apply Permutation_refl |].
  destruct (p a); simpl.
  - rewrite <- app_assoc. apply Permutation_app_head. exact IH.
  - eapply Permutation_trans; [apply Permutation_app_head; exact IH |].
    apply Permutation_app_swap_app.
Qed.

Lemma concat_cons_perm : forall {A} (l : list A) ls,
    concat (l :: ls) = l ++ concat ls.
Proof. reflexivity. Qed.

(** ** Real sums over lists **)

Definition Rsum {A : Type} (f : A -> R) (l : list A) : R := fold_right Rplus 0 (map f l).

Lemma Rsum_nil : forall {A} (f : A -> R), Rsum f [] = 0.
Proof. reflexivity. Qed.

Lemma Rsum_cons : forall {A} (f : A -> R) a l, Rsum f (a :: l) = f a + Rsum f l.
Proof. reflexivity. Qed.

Lemma Rsum_single : forall {A} (f : A -> R) a, Rsum f [a] = f a.
Proof. intros; unfold Rsum; simpl; lra. Qed.

Lemma Rsum_app : forall {A} (f : A -> R) l1 l2, Rsum f (l1 ++ l2) = Rsum f l1 + Rsum f l2.
Proof.
  intros A f l1 l2; induction l1 as [| a l1 IH]; simpl.
  - rewrite Rsum_nil; lra.
  - rewrite !Rsum_cons, IH; lra.
Qed.

Lemma Rsum_map : forall {A B} (f : B -> R) (g : A -> B) l, Rsum f (map g l) = Rsum (fun x => f (g x)) l.
Proof. intros A B f g l; unfold Rsum; rewrite map_map; reflexivity. Qed.

Lemma Rsum_flat_map : forall {A B} (f : B -> R) (g : A -> list B) l,
    Rsum f (flat_map g l) = Rsum (fun x => Rsum f (g x)) l.
Proof.
  intros A B f g l; induction l as [| a l IH]; simpl.
  - reflexivity.
  - rewrite Rsum_app, Rsum_cons, IH. reflexivity.
Qed.

Lemma Rsum_concat : forall {A} (f : A -> R) (ls : list (list A)),
    Rsum f (concat ls) = Rsum (Rsum f) ls.
Proof.
  intros A f ls; induction ls as [| l ls IH]; simpl.
  - reflexivity.
  - rewrite Rsum_app, Rsum_cons, IH. reflexivity.
Qed.

Lemma Rsum_ext_in : forall {A} (f g : A -> R) l,
    (forall x, In x l -> f x = g x) -> Rsum f l = Rsum g l.
Proof.
  intros A f g l H; induction l as [| a l IH]; [reflexivity |].
  rewrite !Rsum_cons, H by (left; reflexivity). rewrite IH; [reflexivity |].
  intros x Hx; apply H; right; exact Hx.
Qed.

Lemma Rsum_le_in : forall {A} (f g : A -> R) l,
    (forall x, In x l -> f x <= g x) -> Rsum f l <= Rsum g l.
Proof.
  intros A f g l H; induction l as [| a l IH]; [rewrite !Rsum_nil; lra |].
  rewrite !Rsum_cons. apply Rplus_le_compat; [apply H; left; reflexivity |].
  apply IH; intros x Hx; apply H; right; exact Hx.
Qed.

Lemma Rsum_nonneg : forall {A} (f : A -> R) l,
    (forall x, In x l -> 0 <= f x) -> 0 <= Rsum f l.
Proof.
  intros A f l H; induction l as [| a l IH]; [rewrite Rsum_nil; lra |].
  rewrite Rsum_cons. apply Rplus_le_le_0_compat; [apply H; left; reflexivity |].
  apply IH; intros x Hx; apply H; right; exact Hx.
Qed.

Lemma Rsum_perm : forall {A} (f : A -> R) l l',
    Permutation l l' -> Rsum f l = Rsum f l'.
Proof.
  intros A f l l' H; induction H.
  - reflexivity.
  - rewrite !Rsum_cons, IHPermutation. reflexivity.
  - rewrite !Rsum_cons. lra.
  - rewrite IHPermutation1, IHPermutation2. reflexivity.
Qed.

Lemma Rsum_const0 : forall {A} (l : list A), Rsum (fun _ => 0) l = 0.
Proof. intros A l; induction l; [reflexivity | rewrite Rsum_cons, IHl; lra]. Qed.

Lemma Rsum_plus : forall {A} (f g : A -> R) l,
    Rsum (fun x => f x + g x) l = Rsum f l + Rsum g l.
Proof.
  intros A f g l; induction l as [| a l IH]; [rewrite !Rsum_nil; lra |].
  rewrite !Rsum_cons, IH. lra.
Qed.

(** The sum over a filtered list, split by the test. **)
Lemma Rsum_filter_split : forall {A} (f : A -> R) (p : A -> bool) l,
    Rsum f l = Rsum f (filter p l) + Rsum f (filter (fun x => negb (p x)) l).
Proof.
  intros A f p l; induction l as [| a l IH]; simpl; [rewrite !Rsum_nil; lra |].
  destruct (p a); simpl; rewrite !Rsum_cons, IH; lra.
Qed.

Lemma Rsum_filter_le : forall {A} (f : A -> R) (p : A -> bool) l,
    (forall x, In x l -> 0 <= f x) -> Rsum f (filter p l) <= Rsum f l.
Proof.
  intros A f p l H. rewrite (Rsum_filter_split f p l).
  assert (0 <= Rsum f (filter (fun x => negb (p x)) l)).
  { apply Rsum_nonneg. intros x Hx. apply H. apply filter_In in Hx. apply Hx. }
  lra.
Qed.

(** A sub-multiset has a smaller sum of nonnegative terms. **)
Lemma Rsum_sub_le : forall {A} (f : A -> R) (l rest l' : list A),
    Permutation l' (l ++ rest) -> (forall x, In x l' -> 0 <= f x) ->
    Rsum f l <= Rsum f l'.
Proof.
  intros A f l rest l' Hp Hnn.
  rewrite (Rsum_perm f l' (l ++ rest) Hp), Rsum_app.
  assert (0 <= Rsum f rest).
  { apply Rsum_nonneg. intros x Hx. apply Hnn.
    apply Permutation_in with (l := l ++ rest); [apply Permutation_sym; exact Hp |].
    apply in_or_app; right; exact Hx. }
  lra.
Qed.

(** ** Decomposing a list at a position **)

Lemma nth_error_split_at : forall {A} (l : list A) i a,
    nth_error l i = Some a ->
    exists l1 l2, l = l1 ++ a :: l2 /\ length l1 = i.
Proof.
  intros A l; induction l as [| b l IH]; intros [| i] a H; simpl in H; try discriminate.
  - injection H as ->. exists [], l. split; reflexivity.
  - destruct (IH i a H) as (l1 & l2 & -> & Hlen).
    exists (b :: l1), l2. split; [reflexivity | simpl; lia].
Qed.
