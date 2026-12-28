(** * Examples of the analysis of threads

    The programs have a lock [l] and a shared cell [x]. The first thread makes the 2
    cells and starts the other threads. The functions of the lock are a library. The
    summary of a worker does not have this library, and the program links the 2 parts.

    ** Main definitions

    - [acq], [rel]: take the lock, and give it back. [acq_bad] is a wrong function.
    - [locked i e]: do the term [e] with the lock.
    - [prog acq l]: the program with 1 thread for each term in [l].
    - [states]: the analysis with fixed numbers.

    ** Main results

    - [locked_own]: in each schedule, a thread reads the value that it wrote.
    - [locked_states], [session_states]: the analysis finds that a thread with the lock
      owns the cell. No annotation gives this fact.
    - [unlocked], [session_wrong]: the check fails without the lock and with the wrong
      function. [unlocked_run] and [session_run] are schedules with a wrong result.

    ** Notes

    - The function [acq] does not wait for the lock. A function that waits calls itself,
      and the check fails for it. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor
  Examples Resume Exec Schedule.
From Analysis Require Import Signature Framework Top Bound Valuation Cases TypeState Stops
  Interfere.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Locks *)

(** Take the lock [l] for the thread [i], if the lock is free. *)
Definition acq : tm := Fn "i" (Case (Get (Var "l")) (brcons "free" []
  (Seq (Put (Var "l") (Var "i")) (C0 "yes"))
  (brcons "1" [] (C0 "no") (brcons "2" [] (C0 "no") (brcons "3" [] (C0 "no") brnil))))).
(** A wrong function, which does not examine the lock. *)
Definition acq_bad : tm := Fn "i" (Seq (Put (Var "l") (Var "i")) (C0 "yes")).
(** Give the lock back. *)
Definition rel : tm := Fn "_" (Put (Var "l") (C0 "free")).
(** Do the term [e] with the lock. *)
Definition locked (i : cstr) (e : tm) : tm :=
  Case (App (Var "acq") (C0 i)) (brcons "yes" []
    (Let "r" e (Seq (App (Var "rel") (C0 "u")) (Var "r")))
    (brcons "no" [] (C0 "busy") brnil)).

(** ** Programs *)

(** Start 1 thread for each term of the list. *)
Fixpoint forks_of (l : list tm) : tm :=
  match l with [] => C0 "u" | e :: l => Seq (Fork (Fn "_" e)) (forks_of l) end.
(** The first thread makes the lock [l] and the cell [x], and it starts the threads. *)
Definition prog (acq : tm) (l : list tm) : tm :=
  Let "l" (Ref (C0 "free")) (Let "x" (Ref (C0 "0"))
    (Let "acq" acq (Let "rel" rel (forks_of l)))).
(** The analysis with the numbers that are sufficient for each example. *)
Definition states : (nat → kind → bool) → tm → option (list store) :=
  analyze (Some 10) 10 30 20 4 2.
(** The constructors of the states. *)
Definition see (Q : option (list store)) : option (list (list cstr)) :=
  option_map (map (map (fun k => match k with KC c _ => c | KT => "?" end))) Q.
(** Each result is correct. *)
Definition any_kind (_ : nat) (_ : kind) : bool := true.
(** The kind [k] is 1 of the constructors in [l]. *)
Definition one_of (l : list cstr) (k : kind) : bool :=
  match k with KC c _ => existsb (String.eqb c) l | KT => false end.

(** Write to [x], yield, and read [x]. *)
Definition put_get (i : cstr) : tm :=
  Seq (Put (Var "x") (C0 i)) (Seq Yield (Get (Var "x"))).
(** The result of thread [j] is ["busy"] or its own value. *)
Definition own (j : nat) (k : kind) : bool :=
  one_of ["busy"; nth j ["0"; "1"; "2"; "3"] "?"] k.
(** 2 threads. *)
Definition two (f : cstr → tm) : list tm := [f "1"; f "2"].

(** *** A lock and a cell *)

(** The summary of the open term. It has 1 case for each answer of the unknown function
    [acq], and it has 8 demands. The analysis makes it without a lock, and [thread_sum]
    links it with the functions of the program. *)
Example locked_open :
  let T := den_in (stops (Some 10) 10) (locked "1" (put_get "1")) in
  let c := Ans (Call (Read (Ans Init) "acq") (vl_cstr "1" vnil) M0) in
  map fst (fst T) = [[Con c "yes" 0]; [Con c "no" 0]] ∧ List.length (snd T) = 8.
Proof. now vm_compute. Qed.

(** The program with the lock. *)
Definition locked_ok : tm := prog acq (two (fun i => locked i (put_get i))).
(** The abstract states of all schedules. The cell has the value of the thread that has
    the lock. *)
Example locked_states : see (states own locked_ok) =
  Some [["free"; "0"]; ["1"; "1"]; ["2"; "2"]; ["free"; "1"]; ["free"; "2"]].
Proof. now vm_compute. Qed.
(** In each schedule, a thread with a result has its own value or ["busy"]. *)
Theorem locked_own ω n π μ p j v : rexec n π (rinit locked_ok ω) = Some (μ, p) →
  nth (S j) p rstart = rdone v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth (S j) ["0"; "1"; "2"; "3"] "?"].
Proof.
  intros E H. assert (∃ Q, states own locked_ok = Some Q) as [Q Hs]
    by (eexists; vm_compute; reflexivity).
  assert (steady 30 2 locked_ok ω) as St by (vm_compute; auto).
  destruct (analyze_ok _ _ _ _ _ _ own locked_ok Q ω n π μ p St Hs E) as [_ R].
  destruct (R j v H) as ([|c m] & O & K); [discriminate|]. destruct K as (vs & -> & _).
  exists c, vs. split; auto. apply existsb_exists in O as (c' & I & O).
  now apply String.eqb_eq in O as ->.
Qed.
(** 3 threads. *)
Example locked_3 : see (states own
  (prog acq (map (fun i => locked i (put_get i)) ["1"; "2"; "3"]))) =
  Some [["free"; "0"]; ["1"; "1"]; ["2"; "2"]; ["3"; "3"]; ["free"; "1"]; ["free"; "2"];
    ["free"; "3"]].
Proof. now vm_compute. Qed.

(** The check fails without the lock, and with the wrong function. *)
Example unlocked : states own (prog acq (two put_get)) = None ∧
  states own (prog acq_bad (two (fun i => locked i (put_get i)))) = None.
Proof. now vm_compute. Qed.
(** The first program has a schedule with a wrong result. *)
Example unlocked_run :
  match rexec 30 [0; 1; 2; 1] (rinit (prog acq (two put_get)) (fun _ => false)) with
  | Some (_, p) => nth 1 p rstart = rdone (r_cstr "2" rvnil) | None => False end.
Proof. now vm_compute. Qed.
(** *** A lock and a type-state *)

(** Put an object in its first type-state in [x], open it, yield, and close it. *)
Definition session : tm :=
  Seq (Put (Var "x") (C0 "init")) (Seq (opens "x") (Seq Yield (closes "x"))).
(** The result is ["busy"] or ["closed"]. *)
Definition is_closed (_ : nat) : kind → bool := one_of ["busy"; "closed"].
(** The object is open only when a thread has the lock. *)
Example session_states :
  see (states is_closed (prog acq (two (fun i => locked i session)))) =
  Some [["free"; "0"]; ["1"; "opened"]; ["2"; "opened"]; ["free"; "closed"]].
Proof. now vm_compute. Qed.
(** The check fails without the lock, and with the wrong function. *)
Example session_wrong : states is_closed (prog acq (two (fun _ => session))) = None ∧
  states is_closed (prog acq_bad (two (fun i => locked i session))) = None.
Proof. now vm_compute. Qed.
(** The program without the lock has a schedule with the result ["error"]. *)
Example session_run :
  match rexec 60 [0; 1; 2; 1; 2]
    (rinit (prog acq (two (fun _ => session))) (fun _ => false)) with
  | Some (_, p) => nth 2 p rstart = rdone (r_cstr "error" rvnil) | None => False end.
Proof. now vm_compute. Qed.

(** ** A limit *)

(** The check fails for a thread that starts a thread. *)
Example fork_in : states any_kind (prog acq [Fork (Fn "_" (C0 "u"))]) = None.
Proof. now vm_compute. Qed.
