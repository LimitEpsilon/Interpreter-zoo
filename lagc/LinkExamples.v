(** * Examples of a symbolic state

    The first statement is [atomic(x := y; if x >= 1 { y := 1 + x })]. In a symbolic
    state, LAGC gives 2 traces with path conditions. The first linking of the denotation
    gives 2 paths with the same conditions and with the same values. The second statement
    is [co {x := 1} {y := x}]. Its 2 branches are 2 threads.

    ** Main definitions

    - [paths d t]: the paths of the run [t] with at most [d] nodes. A path has its
      conditions, the number of moves that remain, the number of threads that are not
      done, and the cells at its end. A condition is a shadow with a constructor.

    ** Main results

    - [lagc_traces], [linked_paths]: the first statement, in LAGC and after the first
      linking.
    - [second_linking]: an instance of [local_link] for the first statement. It has a
      result for each value of the symbolic variables.
    - [lagc_orders], [linked_orders]: the 2 orders of the second statement, in LAGC and
      after the first linking.
    - [second_orders]: an instance of [local_link] for the second statement. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Semantics StandsFor Adequacy Exec Group.
From Lagc Require Import Source Translate Run Compare Symbolic LocalRun Link Examples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The paths of a run. *)
Fixpoint paths (d : nat) (pc : list (shdw * cstr)) (t : Domain.trace residual) :
  list (list (shdw * cstr) * nat * nat * option (list vl)) :=
  match d with
  | 0 => []
  | S d =>
    match t with
    | Bot => []
    | Ret (π, c) => [(pc, List.length π, active c, option_map vcells (replay (fst c)))]
    | Guard _ t => paths d pc t
    | Match s bs => flat_map (fun b => paths d (pc ++ [(s, fst (fst b))]) (snd b)) bs
    end
  end.
(** The run of the group of [s] with the turns [π], after the first linking. *)
Definition first (n : nat) (s : stmt) (ω : nat → bool) (vs0 : list vl)
  (π : list (nat * list vl)) : Domain.trace residual :=
  Exec.run n (mv_go 0 :: moves π) (group ["x"; "y"] s ω vs0).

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
  slocal σ 0 copy_add [BLe One (AVar "b")]
    [SSt σ; SSt σ1; SSt (sput σ1 "y" (AAdd One (AVar "b")))] None ∧
  slocal σ 0 copy_add [BNot (BLe One (AVar "b"))] [SSt σ; SSt σ1] None.
Proof.
  split.
  - exact (s_atomic_more _ _ _ _ _ _ _ _ (s_semi _ _ _ _ _ _ _ (s_asgn _ "x" Y))
      (s_atomic_more _ _ _ _ _ _ _ _ (s_if_t _ (BLe One X) (Asgn "y" (AAdd One X)))
        (s_atomic _ _ _ _ _ (s_asgn _ "y" (AAdd One X))))).
  - exact (s_atomic_more _ _ _ _ _ _ _ _ (s_semi _ _ _ _ _ _ _ (s_asgn _ "x" Y))
      (s_atomic _ _ _ _ _ (s_if_f _ (BLe One X) (Asgn "y" (AAdd One X))))).
Qed.

(** The paths of the denotation after the first linking. The unknown [b] is 0, or it is a
    successor. No move and no thread remains. The cell 0 is [x], and the cell 1 is [y]. *)
Definition all_true (_ : nat) : bool := true.
Example linked_paths : let b := vl_sh (sh "b") in
  paths 60 [] (first 10 copy_add all_true ab_ [(0, ab_)]) =
  [([(sh "b", "Z")], 0, 0, Some [b; b]);
   ([(sh "b", "S")], 0, 0, Some [b; vl_cstr "S" (vcons b vnil)])].
Proof. vm_compute. reflexivity. Qed.

(** The second linking, for all values [ρ] of [a] and [b]. *)
Definition abcd : list var := ["a"; "b"; "c"; "d"].
Lemma ab_rep : Forall2 (rep abcd) ab ab_.
Proof. constructor; [|constructor; [|constructor]]; apply rep_var; simpl; auto. Qed.
Lemma xy_nd : NoDup xy_.
Proof. repeat constructor; simpl; intuition discriminate. Qed.
Example second_linking ρ vM ω : clv vM → ∃ π pc τ k c x n0,
  srun copy_add [bind xy_ ab] pc τ k ∧ true_in ρ pc ∧ shows xy_ ρ τ k c x ∧
  ∀ n, n0 ≤ n → link_run n (lift_env (values abcd ρ vM)) (st_mt ω)
    (first n copy_add ω ab_ (combine π [ab_])) = Ret ([], c).
Proof.
  intros C. assert (okS [] xy_ copy_add) as K by ok_stmt.
  destruct (srun_total ρ [bind xy_ ab] ltac:(discriminate) copy_add
    (Rules.okS_okA _ _ _ K)) as (σs1 & σs2 & pc & τ & k & E & H & T & _).
  assert (σs1 = [bind xy_ ab]) as ->.
  { destruct H; injection E as <- E; [reflexivity|]. destruct H0; discriminate. }
  destruct (local_link [] xy_ abcd copy_add K xy_nd ab [ab] ab_ [ab_]
    ltac:(repeat constructor) ab_rep (Forall2_cons _ _ ab_rep (Forall2_nil _)) pc τ k H)
    as (π & _ & P).
  destruct (P ρ vM ω T C) as (c & x & n0 & S & F). exists π, pc, τ, k, c, x, n0. auto.
Qed.

(** ** A parallel composition *)

(** The state changes to [cd_] between the 2 steps. *)
Definition two : stmt := Co (Asgn "x" One) (Asgn "y" X).
Definition cd : list aexp := [AVar "c"; AVar "d"].
Definition cd_ : list vl := [vl_sh (sh "c"); vl_sh (sh "d")].
Lemma cd_rep : Forall2 (rep abcd) cd cd_.
Proof. constructor; [|constructor; [|constructor]]; apply rep_var; simpl; auto. Qed.
(** The active part 0 is the first branch, and the active part 1 is the second branch. *)
Definition writes (σ1 σ2 σ3 σ4 : sstate) : list sitem := [SSt σ1; SSt σ2; SSt σ3; SSt σ4].
Example lagc_orders : let σ := bind xy_ ab in let σ' := bind xy_ cd in
  srun two [σ; σ'] [] (writes σ (sput σ "x" One) σ' (sput σ' "y" (AVar "c"))) None ∧
  srun two [σ; σ'] [] (writes σ (sput σ "y" (AVar "a")) σ' (sput σ' "x" One)) None.
Proof.
  split.
  - exact (sr_more _ _ _ _ _ _ _ _ _ _ (s_co_l _ _ _ _ _ _ _ (s_asgn _ "x" One))
      (sr_one _ _ _ _ _ _ (s_asgn _ "y" X))).
  - exact (sr_more _ _ _ _ _ _ _ _ _ _ (s_co_r _ _ _ _ _ _ _ (s_asgn _ "y" X))
      (sr_one _ _ _ _ _ _ (s_asgn _ "x" One))).
Qed.
(** Each order is a schedule. The thread 0 runs the first branch, and the thread 1 runs
    the second branch. The cell 2 is the join cell. Its value [false] shows that a branch
    is done. No move remains, so the first linking does all turns. *)
Example linked_orders : let c := vl_sh (sh "c") in let d := vl_sh (sh "d") in
  let run π := paths 60 [] (first 12 two all_true ab_ (combine π [ab_; cd_])) in
  let f := vl_cstr "false" vnil in
  run [0; 1] = [([], 0, 0, Some [c; c; f])] ∧
  run [1; 0] = [([], 0, 0, Some [vnum 1; d; f])].
Proof. vm_compute. split; reflexivity. Qed.
(** The second linking of the first order. For all values [ρ], the 2 variables get the
    value of [c], and no thread remains. *)
Example second_orders : ∃ π, List.length π = 2 ∧ ∀ ρ vM ω, clv vM → ∃ c x n0,
  active c = 0 ∧ replay (fst c) = Some x ∧
  nth_error (vcells x) 0 = Some (vnum (look ρ "c")) ∧
  nth_error (vcells x) 1 = Some (vnum (look ρ "c")) ∧
  ∀ n, n0 ≤ n → link_run n (lift_env (values abcd ρ vM)) (st_mt ω)
    (first n two ω ab_ (combine π [ab_; cd_])) = Ret ([], c).
Proof.
  assert (okS [] xy_ two) as K by ok_stmt.
  destruct (local_link [] xy_ abcd two K xy_nd ab [ab; cd] ab_ [ab_; cd_]
    ltac:(repeat constructor) ab_rep
    (Forall2_cons _ _ ab_rep (Forall2_cons _ _ cd_rep (Forall2_nil _)))
    _ _ _ (proj1 lagc_orders)) as (π & L & P).
  exists π. split; [exact L|]. intros ρ vM ω C.
  destruct (P ρ vM ω (Forall_nil _) C) as (c & x & n0 & [S0 S1 S2 _] & F).
  exists c, x, n0. split; [exact S1|]. split; [exact S0|].
  split; [exact (S2 "x" 0 eq_refl)|]. split; [exact (S2 "y" 1 eq_refl)|exact F].
Qed.
