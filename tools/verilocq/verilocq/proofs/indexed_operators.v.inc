(* Protocol-independent finite-register interpretation of indexed operators.
   Positions are supplied by the client. No injective placement of infinitely
   many fresh cells in a finite register is asserted by these definitions. *)
Fixpoint vl_distinct_positions (ps : list nat) : bool :=
  match ps with
  | [] => true
  | p :: rest => negb (existsb (Nat.eqb p) rest) && vl_distinct_positions rest
  end.

Definition vl_valid_positions (dim : nat) (ps : list nat) : bool :=
  forallb (fun p => Nat.ltb p dim) ps && vl_distinct_positions ps.

Definition vl_bit (dim row p : nat) : nat :=
  ((row / 2 ^ (dim - S p)) mod 2)%nat.

Definition vl_selected (dim row : nat) (ps : list nat) : nat :=
  fold_left (fun value p => (2 * value + vl_bit dim row p)%nat) ps 0%nat.

Definition vl_lift (dim : nat) (ps : list nat)
  (A : Square (2 ^ length ps)) : Square (2 ^ dim) :=
  fun row col =>
    if (Nat.ltb row (2 ^ dim) && Nat.ltb col (2 ^ dim) &&
        forallb (fun p => Nat.ltb p dim) ps &&
        forallb (fun p => existsb (Nat.eqb p) ps ||
          Nat.eqb (vl_bit dim row p) (vl_bit dim col p)) (seq 0 dim))%bool
    then A (vl_selected dim row ps) (vl_selected dim col ps)
    else C0.

Definition vl_ix_sum {dim} (lo hi : Z) (f : Z -> Square (2 ^ dim)) : Square (2 ^ dim) :=
  fold_right (fun i acc => (f (lo + Z.of_nat i)%Z .+ acc)%M)
    Zero (seq 0 (Z.to_nat (hi - lo))).

Definition vl_ix_product {dim} (lo hi : Z) (f : Z -> Square (2 ^ dim)) : Square (2 ^ dim) :=
  fold_right (fun i acc => (f (lo + Z.of_nat i)%Z × acc)%M)
    (I (2 ^ dim)) (seq 0 (Z.to_nat (hi - lo))).
