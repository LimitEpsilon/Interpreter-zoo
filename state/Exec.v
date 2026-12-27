(** * Threads

    This file defines the run of a program with threads. The denotation of a
    thread does not include the other threads. A run links the states that the
    other threads give into this denotation.

    ** Main definitions

    - [script s m]: the state [m] of a thread that starts, with the states [s]
      for its yields.
    - [step]: 1 turn, that is the run of 1 thread up to its next yield.
    - [exec]: run the threads of a schedule, in the order of the schedule.

    ** Notes

    - A turn runs the thread from its start, with 1 more state in its script. The
      semantics is deterministic, so the thread gets to the same yield, and it
      continues there.
    - A thread stops at a guard for the computation [Others m]. The state [m] is
      the state that the thread gives to the other threads. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Semantics Reference Resume.
Import ListNotations.

(** The start state of a thread and the states after its yields, as 1 state. The
    list [s] has the start state and the states after the first yields. The
    state [m] is the last state. *)
Fixpoint script (s : list st) (m : st) : st :=
  match s with [] => m | m1 :: s => st_next m1 (script s m) end.

(** The functions of the threads that the history [m] starts. *)
Fixpoint thr (m : st) : list vl :=
  match m with
  | st_mt _ | st_ans _ => []
  | st_ref m _ | st_put m _ _ | st_flip m | st_next m _ => thr m
  | st_fork m v => thr m ++ [v]
  end.

(** A thread that did not start, a thread that stopped at a yield, or a thread
    that is done. A thread that stopped has its function and the states of its
    earlier turns. *)
Inductive thread := start | live (f : vl) (s : list st) | done (v : vl).

(** Run thread number [i] up to its next yield. *)
Definition step (n i : nat) (c : st * list thread) : option (st * list thread) :=
  let (m, p) := c in
  let? (f, s) := match nth i p start with
    | start => option_map (fun f => (f, [])) (nth_error (thr m) i)
    | live f s => Some (f, s) | done _ => None
    end in
  let? (o, m') := outcome (ap (linkb n) f vunit (script s m)) in
  Some (m', put_th start p i
    match o with Some v => done v | None => live f (s ++ [m]) end).

(** Run the threads of the schedule [π]. *)
Fixpoint exec (n : nat) (π : list nat) (c : st * list thread) :
  option (st * list thread) :=
  match π with [] => Some c | i :: π => let? c := step n i c in exec n π c end.

(** The start of the program [e]. The store is empty, and thread 0 runs [e]. *)
Definition init (e : tm) (ω : nat → bool) : st * list thread :=
  (st_fork (st_mt ω) (vl_clos "_"%string (den e) nv_mt), []).
