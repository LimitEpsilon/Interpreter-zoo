(** * Examples of the analysis of threads

    The programs have a lock [l] and a shared cell [x]. The first thread makes the cells
    and starts the other threads. The functions of the lock are a library. In the first
    examples, the program contains this library. In the later examples, the analysis has
    only the interface of the library.

    ** Main definitions

    - [acq], [rel]: take the lock, and give it back. [acq_bad] is a wrong function.
    - [locked i e]: do the term [e] with the lock.
    - [prog acq l]: the program with 1 thread for each term in [l].
    - [client l]: the same program without the library of the lock.
    - [lock_g]: the interface of the lock.
    - [cell_g]: the interface of a library that uses the lock.
    - [states]: the analysis with fixed numbers.

    ** Main results

    - [locked_own]: in each schedule, a thread reads the value that it wrote.
    - [locked_states], [session_states]: the analysis finds that a thread with the lock
      owns the cell. No annotation gives this fact.
    - [client_own]: the same result for each library with the interface [lock_g]. The
      analysis runs 1 time, before the client is linked.
    - [lock_libs]: 3 libraries have the interface. The check fails for 2 wrong libraries.
    - [user_own]: the same result for a client of 2 libraries.
    - [unlocked], [session_wrong]: the check fails without the lock and with the wrong
      function. [unlocked_run] and [session_run] are schedules with a wrong result.

    ** Notes

    - Each check is true for each choice sequence [ω], and the proof computes with a
      variable [ω].
    - The functions of these libraries yield at most 1 time. The file [SpinLock.v] has a
      function that waits for the lock. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor
  Examples Resume Exec Schedule.
From Analysis Require Import Signature Framework Top Bound Valuation Cases TypeState Stops
  Contract Simulate Interface Interfere.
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
Definition states (I : iface) (okv : nat → kind → bool) (e : tm) (ω : nat → bool) :
  option (list store) := analyze (Some 10) 10 20 4 I e okv ω.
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
    [acq], and it has 8 demands. *)
Example locked_open :
  let T := den_in (stops (Some 10) 10) (locked "1" (put_get "1")) in
  let c := Ans (Call (Read (Ans Init) "acq") (vl_cstr "1" vnil) M0) in
  map fst (fst T) = [[Con c "yes" 0]; [Con c "no" 0]] ∧ List.length (snd T) = 8.
Proof. now vm_compute. Qed.

(** The program with the lock. *)
Definition locked_ok : tm := prog acq (two (fun i => locked i (put_get i))).
(** The abstract states of all schedules. The cell has the value of the thread that has
    the lock. *)
Definition locked_Q : list (list cstr) :=
  [["free"; "0"]; ["1"; "1"]; ["2"; "2"]; ["free"; "1"]; ["free"; "2"]].
Example locked_states ω : see (states no_lib own locked_ok ω) = Some locked_Q.
Proof. now vm_compute. Qed.
(** A result with the property [own]. *)
Lemma post_own j v : post own j v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth j ["0"; "1"; "2"; "3"] "?"].
Proof.
  intros ([|c m] & O & K); [discriminate|]. destruct K as (vs & -> & _).
  exists c, vs. split; auto. apply existsb_exists in O as (c' & I & O).
  now apply String.eqb_eq in O as ->.
Qed.
(** The analysis of a client tells the results of each program with these libraries. *)
Lemma own_ok L e Q ω n π μ p j v : stack no_lib L →
  (∀ ω, states (last_of no_lib L) own e ω = Some Q) →
  rexec n π (rinit (linked L e) ω) = Some (μ, p) → nth (S j) p rstart = rdone v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth (S j) ["0"; "1"; "2"; "3"] "?"].
Proof.
  intros HL HQ E H. apply post_own. destruct π as [|i π].
  - injection E as <- <-. destruct j; discriminate.
  - eapply analyze_ok; [exact HL|exact HQ|exact E|discriminate|exact H].
Qed.
(** In each schedule, a thread with a result has its own value or ["busy"]. *)
Theorem locked_own ω n π μ p j v : rexec n π (rinit locked_ok ω) = Some (μ, p) →
  nth (S j) p rstart = rdone v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth (S j) ["0"; "1"; "2"; "3"] "?"].
Proof.
  assert (∃ Q, ∀ ω, states no_lib own locked_ok ω = Some Q) as [Q HQ]
    by (eexists; intros ?; vm_compute; reflexivity).
  exact (own_ok [] locked_ok Q ω n π μ p j v I HQ).
Qed.
(** 3 threads. *)
Example locked_3 ω : see (states no_lib own
  (prog acq (map (fun i => locked i (put_get i)) ["1"; "2"; "3"])) ω) =
  Some [["free"; "0"]; ["1"; "1"]; ["2"; "2"]; ["3"; "3"]; ["free"; "1"]; ["free"; "2"];
    ["free"; "3"]].
Proof. now vm_compute. Qed.

(** The check fails without the lock, and with the wrong function. *)
Example unlocked ω : states no_lib own (prog acq (two put_get)) ω = None ∧
  states no_lib own (prog acq_bad (two (fun i => locked i (put_get i)))) ω = None.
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
Example session_states ω :
  see (states no_lib is_closed (prog acq (two (fun i => locked i session))) ω) =
  Some [["free"; "0"]; ["1"; "opened"]; ["2"; "opened"]; ["free"; "closed"]].
Proof. now vm_compute. Qed.
(** The check fails without the lock, and with the wrong function. *)
Example session_wrong ω :
  states no_lib is_closed (prog acq (two (fun _ => session))) ω = None ∧
  states no_lib is_closed (prog acq_bad (two (fun i => locked i session))) ω = None.
Proof. now vm_compute. Qed.
(** The program without the lock has a schedule with the result ["error"]. *)
Example session_run :
  match rexec 60 [0; 1; 2; 1; 2]
    (rinit (prog acq (two (fun _ => session))) (fun _ => false)) with
  | Some (_, p) => nth 2 p rstart = rdone (r_cstr "error" rvnil) | None => False end.
Proof. now vm_compute. Qed.

(** ** Clients of an unknown lock *)

(** The library with the lock [l] and the function [acq]. *)
Definition lock_lib (acq : tm) : tm :=
  Bind "l" (Ref (C0 "free")) (Bind "acq" acq (Bind "rel" rel Mt)).
(** The contract of [acq] for the argument [i]. The answer ["yes"] is possible only when
    the lock is free, and then the lock has the value [i]. The function can also answer
    ["no"], and it can yield and continue at its start. *)
Definition k0 (c : cstr) : kind := KC c 0.
Definition acq_g (i : cstr) : list seg :=
  Seg 0 [k0 "free"] [St 0 (k0 i)] (FDone (k0 "yes")) ::
  flat_map (fun j => [Seg 0 [k0 j] [] (FDone (k0 "no")); Seg 0 [k0 j] [] (FStop 0)])
    ["free"; "1"; "2"; "3"].
Definition rel_g : list seg := [Seg 0 [KT] [St 0 (k0 "free")] (FDone KT)].
(** The interface of the lock. *)
Definition lock_g : iface := Iface [k0 "free"]
  [("acq", map (fun i => (k0 i, acq_g i)) ["1"; "2"; "3"]); ("rel", [(KT, rel_g)])].

(** The program without the library. *)
Definition client (l : list tm) : tm := Let "x" (Ref (C0 "0")) (forks_of l).
Definition locked_open_client : tm := client (two (fun i => locked i (put_get i))).
(** The analysis finds the same states without the code of the lock. *)
Example client_states ω : see (states lock_g own locked_open_client ω) = Some locked_Q.
Proof. now vm_compute. Qed.
Example client_session ω :
  see (states lock_g is_closed (client (two (fun i => locked i session))) ω) =
  Some [["free"; "0"]; ["1"; "opened"]; ["2"; "opened"]; ["free"; "closed"]].
Proof. now vm_compute. Qed.
(** Each library with the interface gives a program with correct results in each
    schedule. *)
Theorem client_own l ω n π μ p j v : gives_lib no_lib l lock_g →
  rexec n π (rinit (Link l locked_open_client) ω) = Some (μ, p) →
  nth (S j) p rstart = rdone v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth (S j) ["0"; "1"; "2"; "3"] "?"].
Proof.
  intros HL. assert (∃ Q, ∀ ω, states lock_g own locked_open_client ω = Some Q) as [Q HQ]
    by (eexists; intros ?; vm_compute; reflexivity).
  exact (own_ok [(l, lock_g)] locked_open_client Q ω n π μ p j v (conj HL I) HQ).
Qed.

(** *** Libraries for the client *)

(** Take the lock if it is free, and do the term [e] otherwise. *)
Definition try_ (e : tm) : tm := Case (Get (Var "l")) (brcons "free" []
  (Seq (Put (Var "l") (Var "i")) (C0 "yes"))
  (brcons "1" [] e (brcons "2" [] e (brcons "3" [] e brnil)))).
(** Yield between 2 attempts, and yield before the attempt. *)
Definition acq_y : tm := Fn "i" (try_ (Seq Yield (try_ (C0 "no")))).
Definition acq_y0 : tm := Fn "i" (Seq Yield (try_ (C0 "no"))).
(** A wrong function, which yields between the test and the write. *)
Definition acq_race : tm := Fn "i" (Case (Get (Var "l")) (brcons "free" []
  (Seq Yield (Seq (Put (Var "l") (Var "i")) (C0 "yes")))
  (brcons "1" [] (C0 "no") (brcons "2" [] (C0 "no") (brcons "3" [] (C0 "no") brnil))))).
(** The check of a library with the numbers that are sufficient for each example. *)
Definition check (I : iface) (l : tm) (I2 : iface) (ω : nat → bool) : bool :=
  lib_chk (Some 10) 10 20 I l I2 ω.
Example lock_checks ω :
  map (fun acq => check no_lib (lock_lib acq) lock_g ω)
    [acq; acq_y; acq_y0; acq_bad; acq_race] = [true; true; true; false; false].
Proof. now vm_compute. Qed.
Theorem lock_libs acq0 : In acq0 [acq; acq_y; acq_y0] →
  gives_lib no_lib (lock_lib acq0) lock_g.
Proof.
  intros H. apply (lib_ok (Some 10) 10 20). intros ω.
  destruct H as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
Qed.
(** The client with the wrong function [acq_race] has a schedule with a wrong result. *)
Example race_run :
  match rexec 60 [0; 1; 2; 1; 2; 1] (rinit (Link (lock_lib acq_race)
    locked_open_client) (fun _ => false)) with
  | Some (_, p) => nth 1 p rstart = rdone (r_cstr "2" rvnil) | None => False end.
Proof. now vm_compute. Qed.

(** *** A library that uses the lock *)

(** The library has the cell [x], and its function [set] uses the cell with the lock. The
    interface has no function for the lock. *)
Definition cell_lib : tm := Bind "x" (Ref (C0 "0")) (Bind "set"
  (Fn "i" (Case (App (Var "acq") (Var "i")) (brcons "yes" []
    (Seq (Put (Var "x") (Var "i")) (Seq Yield (Let "r" (Get (Var "x"))
      (Seq (App (Var "rel") (C0 "u")) (Var "r")))))
    (brcons "no" [] (C0 "busy") brnil)))) Mt).
Definition set_g (i : cstr) : list seg :=
  Seg 0 [k0 "free"] [St 0 (k0 i); St 1 (k0 i)] (FStop 1) ::
  Seg 1 [k0 i; k0 i] [St 0 (k0 "free")] (FDone (k0 i)) ::
  flat_map (fun j => [Seg 0 [k0 j] [] (FDone (k0 "busy")); Seg 0 [k0 j] [] (FStop 0)])
    ["free"; "1"; "2"; "3"].
Definition cell_g : iface := Iface [k0 "free"; k0 "0"]
  [("set", map (fun i => (k0 i, set_g i)) ["1"; "2"; "3"])].
Example cell_checks ω : check lock_g cell_lib cell_g ω = true.
Proof. now vm_compute. Qed.
(** The client starts 2 threads that call the function. *)
Definition user : tm := forks_of (two (fun i => App (Var "set") (C0 i))).
Example user_states ω : see (states cell_g own user ω) = Some locked_Q.
Proof. now vm_compute. Qed.
(** The client and the library [cell_lib] have separate checks, and each library with
    the interface [lock_g] completes the program. *)
Theorem user_own l ω n π μ p j v : gives_lib no_lib l lock_g →
  rexec n π (rinit (Link l (Link cell_lib user)) ω) = Some (μ, p) →
  nth (S j) p rstart = rdone v →
  ∃ c vs, v = r_cstr c vs ∧ In c ["busy"; nth (S j) ["0"; "1"; "2"; "3"] "?"].
Proof.
  intros HL. assert (∃ Q, ∀ ω, states cell_g own user ω = Some Q) as [Q HQ]
    by (eexists; intros ?; vm_compute; reflexivity).
  apply (own_ok [(l, lock_g); (cell_lib, cell_g)] user Q ω n π μ p j v); auto.
  split; [exact HL|split; [|exact I]]. exact (lib_ok (Some 10) 10 20 _ _ _ cell_checks).
Qed.

(** ** A limit *)

(** The check fails for a thread that starts a thread. *)
Example fork_in ω : states no_lib any_kind (prog acq [Fork (Fn "_" (C0 "u"))]) ω = None.
Proof. now vm_compute. Qed.
