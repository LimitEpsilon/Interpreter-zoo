(** * An example of the simplification of a table

    A library has the identity function [id], and it calls this function 1 time. The
    client calls [id] with an argument of its own.

    ** Main results

    - [small_ok]: the simplified table of the library has 7 of the 40 facts.
    - [small_gain]: the linking of the simplified table is more precise. The call in the
      client does not get the argument of the call in the library. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics.
From Analysis Require Import Framework Label Table Closure Shift Points Program Import
  Number Threads Solve Simplify Examples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The example uses the depth 0, so each call string is empty. *)
Local Instance depth0 : depth := 0.

(** The library. The label 2 is the function [id], and the label 5 is its call. *)
Definition lib : ltm := number (Bind "id" (Fn "x" (Var "x"))
  (Bind "p" (App (Var "id") (con0 "C1")) Mt)).
(** The labels of the library. *)
Example lib_is : lib = LBind 1 "id" (LFn 2 (LVar 3 (par 2)))
  (LBind 4 "p" (LApp 5 (LVar 6 "id") (LCstr 7 "C1" lnil)) (LMt 8)).
Proof. reflexivity. Qed.
(** The client. *)
Definition use : ltm := number (App (Var "id") (con0 "C2")).
(** The table of the library in the empty environment, and the reachable places. *)
Definition lib_tab : list fact :=
  Eval vm_compute in eval_run lib empty_tab (p_env 1) [].
Definition lib_kept : list place := Eval vm_compute in reach_run 40 (p_out 1) lib_tab [].
(** The simplified table. *)
Definition lib_small : list fact := Eval vm_compute in cut lib_kept lib_tab.
(** The simplified table has the exports, the function and the value of [p]. *)
Example small_ok :
  solved (n_eval lib empty_tab (p_env 1) []) lib_tab = true ∧
  is_kept (p_out 1) lib_tab lib_kept = true ∧
  List.length lib_tab = 40 ∧
  lib_small = [f_at (p_env 2) a_mt; f_at (p_env 2) (a_bd "id" (p_out 2));
    f_at (p_out 1) (a_bd "id" (p_out 2)); f_at (p_out 2) (a_clos 2 (LVar 3 (par 2)));
    f_at (p_out 1) (a_bd "p" (p_out 5)); f_at (p_out 1) a_mt;
    f_at (p_out 5) (a_con "C1" [])].
Proof. vm_compute. auto. Qed.
(** The table of the client. The library has 8 labels, so the shift is 8. *)
Definition use_tab : list fact :=
  Eval vm_compute in map (rf (shift 8)) (den_run use).
(** The linked tables, with the full table and with the simplified table. *)
Definition with_full : list fact :=
  Eval vm_compute in link_run lib_tab (p_out 1) lib_tab use_tab.
Definition with_small : list fact :=
  Eval vm_compute in link_run lib_small (p_out 1) lib_small use_tab.
(** The label 9 is the call in the client. *)
Example small_gain :
  solved (n_link lib_tab (p_out 1) lib_tab use_tab) with_full = true ∧
  solved (n_link lib_small (p_out 1) lib_small use_tab) with_small = true ∧
  atoms with_full (p_out 9) = [a_con "C1" []; a_con "C2" []] ∧
  atoms with_small (p_out 9) = [a_con "C2" []].
Proof. vm_compute. auto. Qed.
