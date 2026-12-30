(** * Examples

    This file runs the denotation and the interpreter on the same terms. It
    also shows the denotation of open terms that use the unknown store, and the
    runs of programs with threads.

    ** Main definitions

    - [run]: the result of a closed term in the semantics, with the store of
      the final state.
    - [run_ev]: the result of a closed term in the interpreter.
    - [link_result]: run a term, and link its result into the denotation of a
      second term.
    - [runs]: the cells and the values of the threads after a schedule.
    - [linked]: the same after the linking of a function into the run of a group. *)
From Stdlib Require Import Utf8 String List.
From State Require Import Syntax Domain Semantics Reference StandsFor Adequacy.
From State Require Import Resume Exec Schedule Group Preempt.
Import ListNotations.
Local Open Scope string_scope.

(** The value of a constructor without fields. *)
Definition V0 (c : cstr) : vl := vl_cstr c vnil.

(** The oracle that starts with the answers [bs]. *)
Definition oracle (bs : list bool) (n : nat) : bool := nth n bs false.

(** The result of a closed term in the semantics, with the store of the final
    state. *)
Definition run (n : nat) (ω : nat → bool) (e : tm) : option (vl * list vl) :=
  match linkb n nv_mt (st_mt ω) (den e) with
  | Ret (v, m) => option_map (fun s => (v, vcells s)) (replay m) | _ => None
  end.

(** The result of a closed term in the interpreter, after the lift. *)
Definition run_ev (n : nat) (ω : nat → bool) (e : tm) : option (vl * list vl) :=
  match ev n e rnil (mk [] 0 ω [] None) with
  | Some (Done r μ) => Some (lift r, map lift (cells μ)) | _ => None
  end.

(** ** An unknown call and the store

    The program is [let x = ref 1 in (g x; !x)]. The function [g] is unknown.
    It can write to [x], so the result is a read of the state after the call. *)

(** The program with the unknown call. *)
Definition unknown_call : tm :=
  Let "x" (Ref (C0 "1")) (Seq (App (Var "g") (Var "x")) (Get (Var "x"))).

(** The value of [g]. *)
Definition g_ : shdw := Read (Ans Init) "g".

(** The address of [x], that is the address of the first allocation. *)
Definition x_ : vl := vl_sh (New Init 0).

(** The call of [g]. The store of the call has the value 1 in the cell [x]. *)
Definition c_ : comp := Call g_ x_ (st_ref M0 (V0 "1")).

(** The denotation has 3 guards. They say that [g] has a value, that the call
    has a result, and that the cell [x] exists after the call. *)
Example unknown_call_trace :
  denote 6 unknown_call =
  Guard (vl_sh g_) (Guard (vl_sh (Ans c_)) (Guard (vl_sh (Deref (st_ans c_) x_))
    (Ret (vl_sh (Deref (st_ans c_) x_), st_ans c_)))).
Proof. vm_compute. reflexivity. Qed.

(** A module with a function [g] that writes 2 to its argument. *)
Definition Writer : tm := Bind "g" (Fn "y" (Put (Var "y") (C0 "2"))) Mt.

(** The result is 2, because [g] writes to the cell. *)
Example unknown_call_linked :
  run 12 (oracle []) (Link Writer unknown_call) = Some (V0 "2", [V0 "2"]) ∧
  run_ev 12 (oracle []) (Link Writer unknown_call) = Some (V0 "2", [V0 "2"]).
Proof. vm_compute. auto. Qed.

(** ** The swap of 2 unknown cells

    The program is [let t = !x in (x := !y; y := t)]. The addresses [x] and
    [y] are unknown, and they can be equal. *)

(** The swap. *)
Definition swap : tm :=
  Let "t" (Get (Var "x")) (Seq (Put (Var "x") (Get (Var "y"))) (Put (Var "y") (Var "t"))).

(** The leaf of a trace that has only guards before its leaf. *)
Fixpoint last_leaf {A} (t : trace A) : option A :=
  match t with Ret a => Some a | Guard _ t => last_leaf t | _ => None end.

(** The denotation is 1 trace with 1 leaf. The state has the 2 writes in their
    order, and it makes no assumption about aliases. *)
Example swap_leaf :
  let X := vl_sh (Read (Ans Init) "x") in let Y := vl_sh (Read (Ans Init) "y") in
  last_leaf (denote 6 swap) =
  Some (vl_sh (Deref M0 X),
    st_put (st_put M0 X (vl_sh (Deref M0 Y))) Y (vl_sh (Deref M0 X))).
Proof. vm_compute. reflexivity. Qed.

(** A module with 2 cells. *)
Definition Cells : tm := Bind "x" (Ref (C0 "1")) (Bind "y" (Ref (C0 "2")) Mt).

(** A module with 2 names for 1 cell. *)
Definition Alias : tm := Bind "x" (Ref (C0 "1")) (Bind "y" (Var "x") Mt).

(** The swap exchanges the values of 2 cells. *)
Example swap_cells :
  run 12 (oracle []) (Link Cells swap) = Some (V0 "1", [V0 "2"; V0 "1"]) ∧
  run_ev 12 (oracle []) (Link Cells swap) = Some (V0 "1", [V0 "2"; V0 "1"]).
Proof. vm_compute. auto. Qed.

(** The swap keeps the value of 1 cell with 2 names. *)
Example swap_alias :
  run 12 (oracle []) (Link Alias swap) = Some (V0 "1", [V0 "1"]) ∧
  run_ev 12 (oracle []) (Link Alias swap) = Some (V0 "1", [V0 "1"]).
Proof. vm_compute. auto. Qed.

(** ** Linking into memory

    The module and the swap run apart. Then linking puts the environment and
    the state of the module in the place of the unknowns of the swap. *)

(** Run the module [e1], and link its environment and its state into the
    denotation of [e2]. *)
Definition link_result (n : nat) (ω : nat → bool) (e1 e2 : tm) :
  option (vl * list vl) :=
  match linkb n nv_mt (st_mt ω) (den e1) with
  | Ret (vl_exp σ, m) =>
    match link_tr (linkb n) (linkv n) σ m (denote n e2) with
    | Ret (v, m') => option_map (fun s => (v, vcells s)) (replay m')
    | _ => None
    end
  | _ => None
  end.

(** The result is the result of the link term, for 2 cells and for 1 cell with 2
    names. *)
Example swap_after_module :
  link_result 12 (oracle []) Cells swap = run 12 (oracle []) (Link Cells swap) ∧
  link_result 12 (oracle []) Alias swap = run 12 (oracle []) (Link Alias swap).
Proof. vm_compute. auto. Qed.

(** ** A choice behind an unknown call

    The program is [(λx. P x x) (f O)]. The shadow of the call occurs 2 times
    in the result. *)

(** The program with 2 copies of the unknown call. *)
Definition two_copies : tm :=
  App (Fn "x" (Cstr "P" (tcons (Var "x") (tcons (Var "x") tnil))))
    (App (Var "f") (C0 "O")).

(** A module with a function that makes a choice. *)
Definition Chooser : tm := Bind "f" (Fn "_" Flip) Mt.

(** The 2 copies get the same answer, for each first answer of the oracle. *)
Example copies_agree b :
  run 12 (oracle [b; negb b]) (Link Chooser two_copies) =
  Some (vl_cstr "P" (vcons (vbool b) (vcons (vbool b) vnil)), []).
Proof. destruct b; vm_compute; reflexivity. Qed.

(** ** An anchor in the store

    The right side of the binding of [x] writes a function that reads [x] to
    the cell [c]. A later call of this function reads the value of [x]. *)

(** [let c = ref 0 in (x = (c := λu. x; 5); y = (!c) 0; ε)]. *)
Definition escape : tm :=
  Let "c" (Ref (C0 "0"))
    (Bind "x" (Seq (Put (Var "c") (Fn "u" (Var "x"))) (C0 "5"))
      (Bind "y" (App (Get (Var "c")) (C0 "0")) Mt)).

(** The value of [y] is 5. *)
Example escape_result :
  option_map fst (run 12 (oracle []) (Link escape (Var "y"))) = Some (V0 "5") ∧
  option_map fst (run_ev 12 (oracle []) (Link escape (Var "y"))) = Some (V0 "5").
Proof. vm_compute. auto. Qed.

(** ** Threads

    A write in 2 steps is not the same as 1 write when another thread can run
    between the steps. The denotation of a thread shows its yields. *)

(** The values of the cells after a run, and the values of the threads that are
    done. *)
Definition runs (n : nat) (π : list nat) (e : tm) : option (list vl * list (option vl)) :=
  let? c := exec n π (init e (oracle [])) in
  option_map (fun p => (vcells (fst p), snd p)) (see c).

(** [x := 1; yield; x := 2] and [y := !x]. *)
Definition two_writes : tm := Fn "_" (Seq (Put (Var "x") (C0 "1"))
  (Seq Yield (Put (Var "x") (C0 "2")))).
Definition copy : tm := Fn "_" (Put (Var "y") (Get (Var "x"))).

(** Start the 2 threads with the cells [x] and [y]. *)
Definition race (e1 e2 : tm) : tm :=
  Let "x" (Ref (C0 "0")) (Let "y" (Ref (C0 "0")) (Seq (Fork e1) (Fork e2))).

(** The cell [y] gets 1 when the copy runs between the 2 writes. *)
Example race_between :
  runs 12 [0; 1; 2; 1] (race two_writes copy) =
  Some ([V0 "2"; V0 "1"], [Some (V0 "unit"); Some (V0 "2"); Some (V0 "1")]).
Proof. vm_compute. reflexivity. Qed.

(** It gets 0 or 2 when the copy runs before or after the 2 writes. *)
Example race_outside :
  option_map fst (runs 12 [0; 2; 1; 1] (race two_writes copy)) =
    Some [V0 "2"; V0 "0"] ∧
  option_map fst (runs 12 [0; 1; 1; 2] (race two_writes copy)) =
    Some [V0 "2"; V0 "2"].
Proof. vm_compute. auto. Qed.

(** The body of the first thread. The second write is in the state after the
    yield, and this state includes the first write. *)
Definition body : tm := Seq (Put (Var "x") (C0 "1")) (Seq Yield (Put (Var "x") (C0 "2"))).
Example yield_leaf :
  let X := vl_sh (Read (Ans Init) "x") in
  let c := Others (st_put M0 X (V0 "1")) in
  last_leaf (denote 8 body) = Some (V0 "2", st_put (st_ans c) X (V0 "2")).
Proof. vm_compute. reflexivity. Qed.

(** An unknown function can start a thread, and it can yield. The denotation of
    the caller has no yield. Linking adds the yield of the function. *)
Definition Yielder : tm :=
  Bind "g" (Fn "y" (Seq (Fork (Fn "_" (Put (Var "y") (C0 "3")))) Yield)) Mt.
Example unknown_yield :
  runs 14 [0; 1; 0] (Link Yielder unknown_call) =
    Some ([V0 "3"], [Some (V0 "3"); Some (V0 "3")]) ∧
  runs 14 [0; 0] (Link Yielder unknown_call) = Some ([V0 "1"], [Some (V0 "1")]).
Proof. vm_compute. auto. Qed.

(** Parallel composition. The first thread starts [e1], runs [e2], and waits
    for the result of [e1] in the cell [r]. *)
Definition Wait : tm :=
  Bind "wait" (Fn "r" (Case (Get (Var "r"))
    (brcons "none" [] (Seq Yield (App (Var "wait") (Var "r")))
      (brcons "some" ["v"] (Var "v") brnil)))) Mt.
Definition Par (e1 e2 : tm) : tm :=
  Let "r" (Ref (C0 "none"))
    (Seq (Fork (Fn "_" (Put (Var "r") (Cstr "some" (tcons e1 tnil)))))
      (Let "b" e2 (Let "a" (App (Link Wait (Var "wait")) (Var "r"))
        (Cstr "P" (tcons (Var "a") (tcons (Var "b") tnil)))))).
Example par_result :
  option_map snd (runs 10 [0; 0; 1; 0] (Par (C0 "1") (C0 "2"))) =
  Some [Some (vl_cstr "P" (vcons (V0 "1") (vcons (V0 "2") vnil))); Some
    (vl_cstr "some" (vcons (V0 "1") vnil))].
Proof. vm_compute. reflexivity. Qed.

(** A thread that yields inside the right side of a recursive binding shows the
    dead anchor to the other threads. The second thread fails when it reads the
    variable [y], in the semantics and in the interpreter. *)
Definition too_early : tm :=
  Bind "y" (Seq (Fork (Fn "_" (Var "y"))) (Seq Yield (C0 "1"))) Mt.
Example dead_anchor :
  exec 12 [0; 1] (init too_early (oracle [])) = None ∧
  rexec 12 [0; 1] (rinit too_early (oracle [])) = None.
Proof. vm_compute. auto. Qed.

(** ** A group with an unknown function

    The first thread is [g x; x := 2], and the second thread is [y := !x]. The function
    [g] is unknown. *)
Definition pair_ : config :=
  let σ := nv_bd "x" (wvl_v (vl_ad 0)) (nv_bd "y" (wvl_v (vl_ad 1)) (nv_sh (Ans Init))) in
  let f e := live (vl_clos "_" (den e) σ) [] in
  (st_ref (st_ref (st_mt (oracle [])) (V0 "0")) (V0 "0"),
    [f (Seq (App (Var "g") (Var "x")) (Put (Var "x") (C0 "2")));
     f (Put (Var "y") (Get (Var "x")))]).
Definition linked (π : list nat) (g : tm) : option (list vl * list (option vl)) :=
  match link_run 12 (nv_bd "g" (wvl_v (vl_clos "r" (den g) nv_mt)) nv_mt)
    (st_mt (oracle [])) (Exec.run 12 (map mv_go π) pair_) with
  | Ret ([], c) => option_map (fun p => (vcells (fst p), snd p)) (see c) | _ => None
  end.

(** The leaves of a trace. Each leaf has the constructor names of its path. *)
Fixpoint leaves {A} (t : trace A) : list (list cstr * A) :=
  match t with
  | Bot => [] | Ret a => [([], a)] | Guard _ t => leaves t
  | Match _ bs =>
    flat_map (fun b => map (fun l => (fst (fst b) :: fst l, snd l)) (leaves (snd b))) bs
  end%list.

(** The run does all moves before the linking. It has 1 case for each outcome of the
    unknown call. The number is the number of moves that remain. *)
Definition cases_of (π : list nat) : list (list cstr * nat) :=
  map (fun l => (fst l, List.length (fst (snd l))))
    (leaves (Exec.run 12 (map mv_go π) pair_)).
Example group_open :
  cases_of [0; 1] = [(["done"], 0); (["stop"], 0)] ∧
  cases_of [0; 1; 0] = [(["stop"; "done"], 0); (["stop"; "stop"], 0)].
Proof. vm_compute. auto. Qed.

(** The function [g] can start a thread. The group does not know this thread, so a move of
    thread 2 remains until the linking. *)
Example group_waits : cases_of [0; 2] = [(["done"], 1); (["stop"], 1)].
Proof. vm_compute. auto. Qed.

(** The linking selects the case. When [g] yields, the second thread runs in the middle
    of the call. *)
Example group_linked :
  linked [0; 1] (Put (Var "r") (C0 "1")) =
    Some ([V0 "2"; V0 "2"], [Some (V0 "2"); Some (V0 "2")]) ∧
  linked [0; 1] (Seq (Put (Var "r") (C0 "1")) Yield) =
    Some ([V0 "1"; V0 "1"], [None; Some (V0 "1")]) ∧
  linked [0; 1; 0] (Seq (Put (Var "r") (C0 "1")) Yield) =
    Some ([V0 "2"; V0 "1"], [Some (V0 "2"); Some (V0 "1")]).
Proof. vm_compute. auto. Qed.

(** ** A recursive binding with an unknown function

    The binding is [x = f (fun _ => x)]. The function [f] is unknown, so the
    value of [x] is the result of a call. When [f] gets a definition, linking
    completes the binding. *)
Definition knot : tm := Bind "x" (App (Var "f") (Fn "_" (Var "x"))) Mt.

(** The definition [f = fun g => e] for the unknown function. *)
Definition with_f (e : tm) : tm := Link (Bind "f" (Fn "g" e) Mt) knot.

(** The function returns a constant. No name of an unknown is in the result. *)
Example knot_const :
  denote 8 (with_f (C0 "5")) = Ret (vl_exp (nv_bd "x" (wvl_mu (V0 "5")) nv_mt), M0).
Proof. vm_compute. reflexivity. Qed.

(** The function starts a thread that reads [x], and it does not yield. The
    binding is complete before the thread runs, so the thread gets the value. *)
Example knot_fork :
  runs 12 [0; 1] (Link (with_f (Seq (Fork (Var "g")) (C0 "1"))) (Var "x")) =
  Some ([], [Some (V0 "1"); Some (V0 "1")]).
Proof. vm_compute. reflexivity. Qed.

(** The function starts the same thread, and then it yields. The first thread
    has a result. The second thread fails, also after the binding is complete. *)
Definition knot_spawn : tm :=
  Link (with_f (Seq (Fork (Var "g")) (Seq Yield (C0 "1")))) (Var "x").
Example knot_yield :
  runs 12 [0; 0] knot_spawn = Some ([], [Some (V0 "1")]) ∧
  exec 12 [0; 1] (init knot_spawn (oracle [])) = None ∧
  exec 12 [0; 0; 1] (init knot_spawn (oracle [])) = None ∧
  rexec 12 [0; 0; 1] (rinit knot_spawn (oracle [])) = None.
Proof. vm_compute. auto. Qed.

(** A program with 1 thread. The right side of [y] writes a function that reads
    [y] to a cell. The program calls this function after the binding. It fails
    only when the right side yields after the write. *)
Definition stored (e : tm) : tm :=
  Let "c" (Ref (C0 "0")) (Link
    (Bind "y" (Seq (Put (Var "c") (Fn "_" (Var "y"))) e)
      (Bind "z" (App (Get (Var "c")) (C0 "unit")) Mt)) (Var "z")).
Example stored_anchor :
  option_map snd (runs 12 [0] (stored (C0 "1"))) = Some [Some (V0 "1")] ∧
  exec 12 [0; 0] (init (stored (Seq Yield (C0 "1"))) (oracle [])) = None ∧
  rexec 12 [0; 0] (rinit (stored (Seq Yield (C0 "1"))) (oracle [])) = None.
Proof. vm_compute. auto. Qed.

(** ** Preemption *)

(** 2 threads run [t] with the counter [x]. *)
Definition counter (t : tm) : tm :=
  Let "x" (Ref (C0 "0")) (Seq (Fork (Fn "_" t)) (Fork (Fn "_" t))).

(** The successor of a number, as a term and as a value. *)
Definition suc (e : tm) : tm := Cstr "S" (tcons e tnil).
Definition Suc (v : vl) : vl := vl_cstr "S" (vcons v vnil).

(** [x := S !x]. Without the translation, the counter is 2. With the translation, the 2
    threads can read the same value, and then the counter is 1. *)
Definition incr : tm := Put (Var "x") (suc (Get (Var "x"))).
Example preempt_race :
  option_map fst (runs 9 [0; 1; 2] (counter incr)) = Some [Suc (Suc (V0 "0"))] ∧
  option_map fst (runs 9 [0; 1; 1; 1; 2; 2; 2] (preempt (counter incr))) =
    Some [Suc (Suc (V0 "0"))] ∧
  option_map fst (runs 9 [0; 1; 2; 1; 2; 1; 2] (preempt (counter incr))) =
    Some [Suc (V0 "0")].
Proof. vm_compute. auto. Qed.

(** The function [update] has no translation. The threads that call it have a translation.
    The counter is 2. *)
Definition incr_atomic : tm :=
  App (App (Var "update") (Var "x")) (Fn "n" (suc (Var "n"))).
Example preempt_atomic :
  option_map fst (runs 9 [0; 1; 2; 1; 2]
    (Let "update" (Link Atomic (Var "update")) (preempt (counter incr_atomic)))) =
  Some [Suc (Suc (V0 "0"))].
Proof. vm_compute. reflexivity. Qed.

(** The second thread of [too_early] reads [y] before the binding is complete. After the
    translation it waits, and then it gets the value. *)
Example preempt_wait :
  option_map (fun r => nth 1 (snd r) None)
    (runs 7 [0; 1; 1; 0; 1] (preempt too_early)) = Some (Some (V0 "1")).
Proof. vm_compute. reflexivity. Qed.

(** The program of [stored_anchor] has a result after the translation. This example uses
    the interpreter, because the semantics unrolls the loop that waits. *)
Example preempt_stored :
  option_map (fun c => snd (rsee c)) (rexec 13 [0; 0; 0; 0; 0]
    (rinit (preempt (stored (Seq Yield (C0 "1")))) (oracle []))) = Some [Some (V0 "1")].
Proof. vm_compute. reflexivity. Qed.

(** In [mixed], a call in the right side of [x] starts a thread that captures the variable
    [y] and reads the variable [x]. The variable [x] is in a cell in the translation. So
    the right side of [y] is not quiet, although each variable is quiet in [mixed]. *)
Definition mixed : tm :=
  Let "c" (Ref (C0 "0")) (Link (Bind "x" (Seq (Put (Var "c") (Fn "_"
    (Link (Bind "y"
        (Cstr "P" (tcons (Fork (Fn "_" (Var "y"))) (tcons (Var "x") tnil))) Mt)
      (Var "y")))) (C0 "1"))
    (Bind "z" (App (Get (Var "c")) (C0 "unit")) Mt)) (Var "z")).
Example preempt_mixed :
  let P := vl_cstr "P" (vcons (V0 "unit") (vcons (V0 "1") vnil)) in
  option_map (fun c => snd (rsee c)) (rexec 20 [0; 0; 0; 0; 1; 1]
    (rinit (preempt mixed) (oracle []))) = Some [Some P; Some P].
Proof. vm_compute. reflexivity. Qed.

(** The variable [c] of the term does not clash with the name of a cell. *)
Example preempt_name :
  option_map snd (runs 9 [0; 0]
    (preempt (Link (Bind "c" (Get (Ref (C0 "1"))) Mt) (Var "c")))) = Some [Some (V0 "1")].
Proof. vm_compute. reflexivity. Qed.

(** A recursive function [f] reads itself through a binding or through a cell. The module
    calls the unknown function [g], and then it calls [f]. *)
Definition loop (self : tm) : tm :=
  Fn "n" (Case (Var "n") (brcons "0" [] (C0 "done")
    (brcons "S" ["m"] (App self (Var "m")) brnil))).
Definition then_call (f : tm) : tm :=
  Bind "r" (Seq (App (Var "g") (C0 "unit")) (App f (suc (C0 "0")))) Mt.
Definition rec_binding : tm := Bind "f" (loop (Var "f")) (then_call (Var "f")).
Definition rec_cell : tm :=
  Let "c" (Ref (C0 "none")) (Seq (Put (Var "c") (loop (Get (Var "c"))))
    (then_call (Get (Var "c")))).

(** The last field of a module is the constructor value [c] without fields, or it is a
    shadow. *)
Fixpoint last_field (σ : nv) : option (cstr + unit) :=
  match σ with
  | nv_bd _ (wvl_mu (vl_cstr c vnil)) nv_mt => Some (inl c)
  | nv_bd _ (wvl_mu (vl_sh _)) nv_mt => Some (inr tt)
  | nv_bd _ _ σ => last_field σ | _ => None
  end.
Definition result_r (e : tm) : option (cstr + unit) :=
  match last_leaf (denote 9 e) with Some (vl_exp σ, _) => last_field σ | _ => None end.

(** The unknown function cannot change a binding. So the denotation has the result of the
    call of [f]. But it can change a cell, and then this result is a shadow. *)
Example binding_known :
  result_r rec_binding = Some (inl "done") ∧ result_r rec_cell = Some (inr tt).
Proof. vm_compute. auto. Qed.
