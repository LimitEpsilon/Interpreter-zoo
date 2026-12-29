(** * Examples for the comparison

    This file runs programs in the source semantics and their translations
      in the semantics
    of [state/]. For a program with an end, it computes the results of all runs on each
    side. It also has a program that runs forever.

    ** Main definitions

    - [source_ends k P c]: the values of the global variables at the end of each run
        of the
      source program with at most [k] steps.
    - [thread_ends N k P c]: the same for the translation, in the interpreter with [N]
      units of fuel and at most [k] turns.
    - [den_ends n k P c]: the same for the translation, in the denotation
        with [n] units of
      fuel.

    ** Main results

    - [parallel_ends], [atomic_ends], [call_ends],
        [signal_ends]: the 2 sides have the same
      results.
    - [copy_ends]: the denotation also has these results.
    - [call_ok]: a program with a method has the conditions of the theorems.
    - [count_forever]: an infinite run. In 1 schedule of the denotation, the variable gets
      each number [k].

    ** Notes

    - The denotation of an addition with unknown numbers has a case for each number up to
      the fuel. For this reason the computation in the denotation uses a program without
      arithmetic. The theorems of [Compare.v] apply to each program. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics StandsFor Resume Exec Schedule Chain.
From Lagc Require Import Source Translate Start Compare.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** All results of a program *)

(** Put the results of 2 lists together without duplicates. *)
Definition join_in (l l' : list (list nat)) : list (list nat) :=
  fold_right (fun a l => if existsb (fun b => if list_eq_dec Nat.eq_dec a b then true
    else false) l then l else a :: l) l' l.
(** The configuration has no step left. *)
Definition overb (c : config) : bool :=
  match snd c with
  | [] => forallb (fun p => Nat.eqb (number p (calls (fst c))) (number p (acts (fst c))))
      (calls (fst c))
  | _ => false
  end.
(** The results of the source program. *)
Fixpoint source_ends (k : nat) (P : prog) (c : config) : list (list nat) :=
  if overb c then [map (look (cur (fst c))) (vars P)] else
  match k with
  | 0 => []
  | S k => fold_right join_in [] (map
      (fun l => match gstep (methods P) l c with
        | Some c' => source_ends k P c' | None => [] end)
      (map Run (seq 0 (width (snd c))) ++
        map (fun p => Start (fst p) (snd p) (name P k)) (calls (fst c))))
  end.
(** The number of a value. *)
Fixpoint number_of (v : vl) : nat :=
  match v with vl_cstr "S" (vcons v vnil) => S (number_of v) | _ => 0 end.
(** The values of the global variables when each thread is done. *)
Definition result (P : prog) (x : view * list (option vl)) : option (list nat) :=
  if Nat.eqb (List.length (vforks (fst x))) (List.length (snd x)) &&
    forallb (fun o => match o with Some _ => true | None => false end) (snd x)
  then Some (map number_of (firstn (List.length (vars P)) (vcells (fst x)))) else None.
(** The results of the runs of [next] with at most [k] turns. *)
Fixpoint ends {C} (next : nat → C → option C)
  (show : C → option (view * list (option vl)))
  (k : nat) (P : prog) (c : C) : list (list nat) :=
  match show c with
  | None => []
  | Some x =>
    match result P x, k with
    | Some r, _ => [r] | None, 0 => []
    | None, S k => fold_right join_in [] (map
        (fun i => match next i c with Some c' => ends next show k P c' | None => [] end)
        (seq 0 (List.length (vforks (fst x)))))
    end
  end.
(** The results of the translation, in the interpreter and in the denotation. *)
Definition thread_ends (N k : nat) (P : prog) : list (list nat) :=
  ends (rstep N) (fun c => Some (rsee c)) k P (rinit (trp P) (fun _ => true)).
Definition den_ends (n k : nat) (P : prog) : list (list nat) :=
  ends (step n) see k P (init (trp P) (fun _ => true)).

(** ** Programs with an end *)

(** Programs with the variables [x] and [y] and without methods. *)
Definition xy (s : stmt) : prog := {| vars := ["x"; "y"]; methods := []; main := s |}.
Notation X := (AVar "x").
Notation Y := (AVar "y").
Notation One := (ANum 1).
(** [co x := 1; y := x + 1 || x := 2 oc]. It has 3 runs with different results. *)
Definition parallel : prog :=
  xy (Co (Semi (Asgn "x" One) (Asgn "y" (AAdd X One))) (Asgn "x" (ANum 2))).
Example parallel_ends :
  source_ends 3 parallel (lstart parallel) = [[2; 2]; [2; 3]; [1; 2]] ∧
  thread_ends 30 4 parallel = [[2; 2]; [2; 3]; [1; 2]].
Proof. vm_compute. auto. Qed.

(** The same program with an atomic left branch. The result with [y = 3] is not possible.
    *)
Definition atomic : prog :=
  xy (Co (Atomic (Semi (Asgn "x" One) (Asgn "y" (AAdd X One)))) (Asgn "x" (ANum 2))).
Example atomic_ends :
  source_ends 2 atomic (lstart atomic) = [[2; 2]; [1; 2]] ∧
  thread_ends 30 3 atomic = [[2; 2]; [1; 2]].
Proof. vm_compute. auto. Qed.

(** [m(x) { y := x; x := x + 1 }] and [call(m, 1); z := y]. The method has a parameter
    with a name that is not a global variable. *)
Definition call_m : prog := {| vars := ["y"; "z"];
  methods := [("m", ("x", Semi (Asgn "y" X) (Asgn "x" (AAdd X One))))];
  main := Semi (Call "m" One) (Asgn "z" Y) |}.
Example call_ends :
  source_ends 5 call_m (lstart call_m) = [[1; 0]; [1; 1]] ∧
  thread_ends 30 6 call_m = [[1; 0]; [1; 1]].
Proof. vm_compute. auto. Qed.

(** [co x := 1; y := 1 || await y >= 1 { y := x + 1 } oc]. The guard waits for the write
    of [y]. So the read of [x] gives 1. *)
Definition signal : prog :=
  xy (Co (Semi (Asgn "x" One) (Asgn "y" One))
    (Await (BLe One Y) (Asgn "y" (AAdd X One)))).
Example signal_ends :
  source_ends 6 signal (lstart signal) = [[1; 2]] ∧
  thread_ends 30 7 signal = [[1; 2]].
Proof. vm_compute. auto. Qed.

(** [co x := 1; y := x || x := 2 oc], with the denotation of the translation. *)
Definition copies : prog :=
  xy (Co (Semi (Asgn "x" One) (Asgn "y" X)) (Asgn "x" (ANum 2))).
Example copy_ends :
  source_ends 3 copies (lstart copies) = [[2; 1]; [2; 2]; [1; 1]] ∧
  den_ends 14 4 copies = [[2; 1]; [2; 2]; [1; 1]].
Proof. vm_compute. auto. Qed.

(** ** The conditions *)

(** Prove the conditions on a statement. *)
Ltac ok_stmt := simpl; repeat split; auto; try discriminate; intros ? H; simpl in *;
  tauto.
(** The program with a method has the conditions. *)
Lemma call_ok : okP call_m.
Proof.
  split; [|ok_stmt|].
  - repeat constructor; simpl; intuition discriminate.
  - intros m x s E. cbn [methods call_m meth] in *. destruct (String.eqb m "m");
      [injection E as <- <-; ok_stmt|discriminate].
Qed.

(** ** An infinite run *)

(** [while 0 <= x { x := x + 1 }]. *)
Definition count : prog := {| vars := ["x"]; methods := [];
  main := While (BLe (ANum 0) X) (Asgn "x" (AAdd X One)) |}.
(** The program has the conditions. *)
Lemma count_ok : okP count.
Proof.
  split; [|ok_stmt|discriminate]. repeat constructor. simpl. tauto.
Qed.
(** After [2 * k] steps the variable has the value [k]. *)
Lemma count_run k : ∃ sh, lrun count (fun _ => Run 0) (2 * k) = Some (sh, [main count]) ∧
  cur sh "x" = Some k.
Proof.
  induction k as [|k (sh & E & V)]; [eexists; split; reflexivity|].
  replace (2 * S k) with (S (S (2 * k))) by lia. cbn [lrun]. rewrite E.
  eexists. split; [reflexivity|]. unfold cur, chop. rewrite !last_app. fold (cur sh).
  cbn. unfold look. rewrite V. f_equal. lia.
Qed.
(** The denotation of the translation has a run without an end. *)
Example count_forever ω : ∃ θ, ∀ k, ∃ d x,
  chain_of exec (init (trp count) ω) θ (S (2 * k)) d ∧ see d = Some x ∧
  nth_error (vcells (fst x)) 0 = Some (vnum k).
Proof.
  destruct (lagc_den count count_ok ω (fun _ => Run 0)) as [θ H]. exists θ. intros k.
  destruct (count_run k) as (sh & E & V). destruct (H _ _ E) as (d & x & D & Sx & A).
  exists d, x. split; [exact D|]. split; [exact Sx|].
  destruct (as_st _ _ _ A) as (θ1 & G & _ & C). specialize (C "x"). cbn [fst] in C.
  rewrite V, (G "x" 0 eq_refl) in C. exact C.
Qed.
