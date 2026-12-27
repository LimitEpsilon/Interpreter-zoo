(** * Examples for the closure analysis

    The solver computes the tables of small programs. The examples show the import of a
    stored table, the names that a parameter hides, a gain in precision, and threads.

    ** Main results

    - [linked_ok], [whole_ok]: the import of a stored table with a shift of its labels.
    - [mixed_ok]: the loss of precision without the shift.
    - [gain]: a separate analysis can be more precise than the analysis of the whole
      term.
    - [hides_ok]: a parameter hides an unknown variable with the same name.
    - [start_ok], [start_run]: 2 modules with a thread and separate tables, and a run of
      the interpreter.

    ** Notes

    - The solver gives the smallest tables, so an example without an atom is a fact
      about the smallest table. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference StandsFor Resume.
From Analysis Require Import Framework Label Table Closure Shift Points Program Import
  Number Threads Solve.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The relabelled facts of a list. *)
Definition rf (s : nat → nat) (f : fact) : fact :=
  match f with
  | f_at p a => f_at (rp s p) (ra s a) | f_base c => f_base (rc s c)
  | f_go e => f_go (rl s e) | f_pad p => f_pad (rp s p)
  end.
(** A constructor without fields. *)
Definition con0 (c : cstr) : tm := Cstr c tnil.

(** ** The import of a stored table *)

(** The client is a pair. The first part reads [x] from a module that it has. The
    second part calls the unknown function [h]. *)
Definition client : ltm := number (Cstr "pair" (tcons
  (Link (Bind "x" (con0 "C1") Mt) (Var "x"))
  (tcons (App (Var "h") (con0 "C2")) tnil))).
(** The labels of the client. The label 2 is the first part, and the label 7 is the
    second part. *)
Example client_is : client = LCstr 1 "pair" (lcons
  (LLink 2 (LBind 3 "x" (LCstr 4 "C1" lnil) (LMt 5)) (LVar 6 "x"))
  (lcons (LApp 7 (LVar 8 "h") (LCstr 9 "C2" lnil)) lnil)).
Proof. reflexivity. Qed.
(** The library binds [h] to the identity. Its labels also start at 1. *)
Definition library : ltm := number (Bind "h" (Fn "x" (Var "x")) Mt).
Example library_is : library = LBind 1 "h" (LFn 2 (LVar 3 (par 2))) (LMt 4).
Proof. reflexivity. Qed.
(** The table of the client does not use the library. The function [h] is unknown, so
    its call is an abstract shadow. *)
Definition client_tab : list fact := Eval vm_compute in den_run client.
Example client_ok : solved (n_den client) client_tab = true ∧
  atoms client_tab (p_out 2) = [a_con "C1" []] ∧
  atoms client_tab (p_out 7) = [a_sh (s_ans (c_call (p_out 8) (p_out 9))) []].
Proof. vm_compute. auto. Qed.
(** The table of the library does not use the client. The library starts in the empty
    environment. *)
Definition empty_tab : list fact := [f_at (p_env 1) a_mt].
Definition library_tab : list fact :=
  Eval vm_compute in eval_run library empty_tab (p_env 1) [].
Example library_ok :
  solved (n_eval library empty_tab (p_env 1) []) library_tab = true ∧
  atoms library_tab (p_out 2) = [a_clos 2 (LVar 3 (par 2))].
Proof. vm_compute. auto. Qed.
(** The import of the library. The client has 9 labels, so the shift is 9. The linking
    then gives the result of the call, and the first part keeps its 1 constructor. *)
Definition moved_tab : list fact := Eval vm_compute in map (rf (shift 9)) library_tab.
Definition linked_tab : list fact :=
  Eval vm_compute in link_run moved_tab (p_out 10) moved_tab client_tab.
Example linked_ok :
  solved (n_link moved_tab (p_out 10) moved_tab client_tab) linked_tab = true ∧
  atoms linked_tab (p_out 2) = [a_con "C1" []] ∧
  atoms linked_tab (p_out 7) = [a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The analysis of the client with the known library gives the same facts for the 2
    parts. *)
Definition whole_tab : list fact :=
  Eval vm_compute in eval_run client moved_tab (p_out 10) moved_tab.
Example whole_ok :
  solved (n_eval client moved_tab (p_out 10) moved_tab) whole_tab = true ∧
  atoms whole_tab (p_out 2) = [a_con "C1" []] ∧
  atoms whole_tab (p_out 7) = [a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** Without the shift, the 2 modules share the labels 1 to 4. The linked table then
    mixes their places. Its result has all facts of the correct result, but it is less
    precise. *)
Definition mixed_tab : list fact :=
  Eval vm_compute in link_run library_tab (p_out 1) library_tab client_tab.
Example mixed_ok :
  solved (n_link library_tab (p_out 1) library_tab client_tab) mixed_tab = true ∧
  In (a_con "C1" []) (atoms mixed_tab (p_out 2)) ∧
  In (a_clos 2 (LVar 3 (par 2))) (atoms mixed_tab (p_out 2)).
Proof. vm_compute. auto 6. Qed.
(** The functions of the 2 modules have distinct labels after the shift. *)
Example distinct_ok : NoDup (map fst (flat_map fns [client; rl (shift 9) library])) ∧
  owned (assoc (flat_map fns [client; rl (shift 9) library])) linked_tab = true.
Proof. vm_compute. split; [repeat constructor; simpl; tauto|reflexivity]. Qed.

(** ** Hidden names *)

(** A parameter hides an unknown variable with the same name. So this open term has only
    1 value. *)
Definition hides : ltm := number (App (Fn "x" (Var "x")) (con0 "C1")).
Example hides_ok : solved (n_den hides) (den_run hides) = true ∧
  atoms (den_run hides) (p_out 1) = [a_con "C1" []].
Proof. vm_compute. auto. Qed.

(** ** A gain in precision *)

(** The function [f] is the identity. The client calls it with [C1], and it gives it to
    the unknown function [h]. The function [h] calls it with [C2]. *)
Definition twice : ltm := number (App
  (Fn "f" (Cstr "pair" (tcons (App (Var "f") (con0 "C1"))
    (tcons (App (Var "h") (Var "f")) tnil)))) (Fn "x" (Var "x"))).
(** The library gives this function [h]. *)
Definition calls : ltm := number (Bind "h" (Fn "g" (App (Var "g") (con0 "C2"))) Mt).
(** The labels of the client. The label 4 is the call with [C1]. *)
Example twice_is : twice = LApp 1
  (LFn 2 (LCstr 3 "pair" (lcons (LApp 4 (LVar 5 (par 2)) (LCstr 6 "C1" lnil))
    (lcons (LApp 7 (LVar 8 "h") (LVar 9 (par 2))) lnil))))
  (LFn 10 (LVar 11 (par 10))).
Proof. reflexivity. Qed.
(** The separate tables of the client and of the library. The client has 11 labels. *)
Definition twice_tab : list fact := Eval vm_compute in den_run twice.
Definition calls_tab : list fact := Eval vm_compute in
  map (rf (shift 11)) (eval_run calls empty_tab (p_env 1) []).
(** The linked table, and the table of the analysis with the known function [h]. *)
Definition gain_link : list fact :=
  Eval vm_compute in link_run calls_tab (p_out 12) calls_tab twice_tab.
Definition gain_eval : list fact :=
  Eval vm_compute in eval_run twice calls_tab (p_out 12) calls_tab.
(** The separate analysis gives only [C1] for the call with [C1]. The analysis with the
    known function [h] gives [C1] and [C2], because the 2 calls share the places of the
    body of the identity. *)
Example gain_ok :
  solved (n_link calls_tab (p_out 12) calls_tab twice_tab) gain_link = true ∧
  solved (n_eval twice calls_tab (p_out 12) calls_tab) gain_eval = true ∧
  atoms gain_link (p_out 4) = [a_con "C1" []] ∧
  atoms gain_eval (p_out 4) = [a_con "C1" []; a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The 2 tables are the smallest tables. So this gain is a fact about the analysis, and
    not about the solver. *)
Theorem gain (σ := (tab_of calls_tab, p_out 12)) :
  ¬ at_ (fst (cfa_link σ (tab_of calls_tab) (tab_of twice_tab, p_out 1))) (p_out 4)
    (a_con "C2" []) ∧
  at_ (fst (cfa_eval twice σ (tab_of calls_tab))) (p_out 4) (a_con "C2" []).
Proof.
  assert (link_run calls_tab (p_out 12) calls_tab twice_tab = gain_link) as E1
    by (vm_compute; reflexivity).
  assert (eval_run twice calls_tab (p_out 12) calls_tab = gain_eval) as E2
    by (vm_compute; reflexivity).
  pose proof (link_run_least calls_tab (p_out 12) calls_tab twice_tab) as L1.
  pose proof (eval_run_least twice calls_tab (p_out 12) calls_tab) as L2.
  cbv zeta in L1, L2. rewrite E1 in L1. rewrite E2 in L2.
  destruct gain_ok as (S1 & S2 & A1 & A2). split.
  - intros H. destruct (L1 S1 (p_out 1)) as [(I & _) _].
    pose proof (proj2 (in_atoms gain_link (p_out 4) (a_con "C2" [])) (I _ _ H)) as K.
    rewrite A1 in K. destruct K as [K|[]]. discriminate.
  - destruct (L2 S2) as [_ (I & _)]. apply I.
    apply (proj1 (in_atoms gain_eval (p_out 4) (a_con "C2" []))).
    rewrite A2. right. left. reflexivity.
Qed.

(** ** Threads *)

(** Run [e1], and then run [e2]. *)
Definition seq (e1 e2 : tm) : tm := App (Fn "_" e2) e1.
(** The library exports a function that starts a thread. The thread writes [C2] to a
    cell. The client makes a cell with [C1], starts the thread, yields and reads. *)
Definition starts_ : tm := Bind "start"
  (Fn "r" (Fork (Fn "_" (Put (Var "r") (con0 "C2"))))) Mt.
Definition reads_ : tm := App (Fn "r" (seq (App (Var "start") (Var "r"))
  (seq Yield (Get (Var "r"))))) (Ref (con0 "C1")).
(** The labelled modules and their stored tables, with a shift of their labels. *)
Definition m1 : ltm := rl (shift 1) (number starts_).
Definition m2 : ltm := rl (shift 9) (number reads_).
Definition m1_tab : list fact := Eval vm_compute in
  map (rf (shift 1)) (den_run (number starts_)).
Definition m2_tab : list fact := Eval vm_compute in
  map (rf (shift 9)) (den_run (number reads_)).
(** The shift gives the labels of the program. *)
Example start_is : number (Link starts_ reads_) = LLink 1 m1 m2.
Proof. reflexivity. Qed.
(** The table for the 2 modules. The cells can have [C1] and [C2]. *)
Example start_ok (l := link2_run 1 m1 m1_tab m2 m2_tab) :
  solved (n_linked 1 m1 m1_tab m2 m2_tab) l = true ∧
  atoms l p_cell = [a_con "C1" []; a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The interpreter reads [C2] after a turn of the started thread. *)
Example start_run : option_map (fun c => cells (fst c))
  (rexec 30 [0; 1; 0] (rinit (Link starts_ reads_) (fun _ => true))) =
  Some [r_cstr "C2" rvnil].
Proof. vm_compute. reflexivity. Qed.

(** ** Denotations and program points *)

(** 2 different terms can have the same trace at each fuel. So a denotation does not
    give its program point. *)
Example same_trace x n : denote n (Link Mt (Var x)) = Bot.
Proof. cbn. destruct n; [apply linkb_0|]. rewrite linkb_S. reflexivity. Qed.
