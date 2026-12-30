(** * An example of a symbolic state

    The statement is [atomic(x := y; if x >= 1 { y := 1 + x })]. In a symbolic state, LAGC
    gives 2 traces with path conditions. The first linking of the denotation gives 2 paths
    with the same conditions and with the same writes.

    ** Main definitions

    - [paths d t]: the paths of the trace [t] with at most [d] nodes. A path has its
      conditions, and the value and the state at its end. A condition is a shadow with a
      constructor. A path that ends at a yield has no value.

    ** Main results

    - [lagc_traces]: the 2 traces of LAGC.
    - [linked_paths]: the 2 paths of the denotation after the first linking.
    - [second_linking]: an instance of [local_link]. It has a result for each value of the
      symbolic variables. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Semantics StandsFor Adequacy.
From Lagc Require Import Source Translate Run Compare Step Symbolic Link Examples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The paths of a trace. A path ends at a leaf or at a yield. *)
Fixpoint paths (d : nat) (pc : list (shdw * cstr)) (t : Domain.trace (vl * st)) :
  list (list (shdw * cstr) * option vl * st) :=
  match d with
  | 0 => []
  | S d =>
    match t with
    | Bot => [] | Ret (v, m) => [(pc, Some v, m)]
    | Guard (vl_sh (Ans (Others m))) _ => [(pc, None, m)]
    | Guard _ t => paths d pc t
    | Match s bs => flat_map (fun b => paths d (pc ++ [(s, fst (fst b))]) (snd b)) bs
    end
  end.

(** The statement, and the state in which [x] and [y] have the symbolic values [a] and
    [b]. *)
Definition copy_add : stmt :=
  Atomic (Semi (Asgn "x" Y) (If (BLe One X) (Asgn "y" (AAdd One X)))).
Definition xy_ : list var := ["x"; "y"].
Definition ab : list aexp := [AVar "a"; AVar "b"].
Definition sh (y : var) : shdw := Read (Ans Init) (pv y).
Definition ab_ : list vl := [vl_sh (sh "a"); vl_sh (sh "b")].

(** The traces of LAGC. The first trace is for a positive [b], and it has 2 writes. *)
Example lagc_traces : let σ := bind xy_ ab in let σ1 := sput σ "x" (AVar "b") in
  slocal σ copy_add [BLe One (AVar "b")]
    [SSt σ; SSt σ1; SSt (sput σ1 "y" (AAdd One (AVar "b")))] None ∧
  slocal σ copy_add [BNot (BLe One (AVar "b"))] [SSt σ; SSt σ1] None.
Proof.
  split.
  - exact (s_atomic_more _ _ _ _ _ _ _ (s_semi _ _ _ _ _ _ (s_asgn _ "x" Y))
      (s_atomic_more _ _ _ _ _ _ _ (s_if_t _ (BLe One X) (Asgn "y" (AAdd One X)))
        (s_atomic _ _ _ _ (s_asgn _ "y" (AAdd One X))))).
  - exact (s_atomic_more _ _ _ _ _ _ _ (s_semi _ _ _ _ _ _ (s_asgn _ "x" Y))
      (s_atomic _ _ _ _ (s_if_f _ (BLe One X) (Asgn "y" (AAdd One X))))).
Qed.

(** The paths of the denotation after the first linking. The unknown [b] is 0, or it is a
    successor. The cell 0 is [x], and the cell 1 is [y]. *)
Example linked_paths : let ω := fun _ => true in let m := store ω ab_ in
  paths 60 [] (linkb 10 (frame xy_) (states ω ab_ [ab_]) (den (tr true copy_add))) =
  [([(sh "b", "Z")], Some vunit, st_put m (vl_ad 0) (vl_sh (sh "b")));
   ([(sh "b", "S")], Some vunit, st_put (st_put m (vl_ad 0) (vl_sh (sh "b")))
     (vl_ad 1) (vl_cstr "S" (vcons (vl_sh (sh "b")) vnil)))].
Proof. vm_compute. reflexivity. Qed.

(** The second linking, for all values [ρ] of [a] and [b]. *)
Example second_linking ρ vM ω : clv vM → ∃ pc τ k x n0,
  srun copy_add [bind xy_ ab] pc τ k ∧ true_in ρ pc ∧ shows xy_ ρ τ k x ∧
  ∀ n, n0 ≤ n → ∃ p, outcome (link2 n (lift_env (values ["a"; "b"] ρ vM)) (st_mt ω)
    (frame xy_) (states ω ab_ [ab_]) (tr true copy_add)) = Some p ∧ seen p = Some x.
Proof.
  intros C. assert (okS [] xy_ copy_add) as K by ok_stmt.
  assert (nopar copy_add) as N by (simpl; auto).
  assert (Forall2 (rep ["a"; "b"]) ab ab_) as R
    by (constructor; [|constructor; [|constructor]]; apply rep_var; simpl; auto).
  destruct (srun_total [] xy_ ρ [bind xy_ ab] ltac:(discriminate) copy_add K N)
    as (σs1 & σs2 & pc & τ & k & E & H & T & _).
  assert (σs1 = [bind xy_ ab]) as ->.
  { destruct H; injection E as <- E; [reflexivity|]. destruct H0; discriminate. }
  destruct (local_link [] xy_ ["a"; "b"] copy_add K N ab [ab] ab_ [ab_]
    ltac:(repeat constructor) R (Forall2_cons _ _ R (Forall2_nil _)) pc τ k H ρ vM ω T C)
    as (x & n0 & S & F).
  exists pc, τ, k, x, n0. auto.
Qed.
