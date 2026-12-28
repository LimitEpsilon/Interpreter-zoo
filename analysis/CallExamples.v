(** * Examples with call strings

    This file has a solver for the linking with summaries, and examples with 2 calls of 1
    function. The table keeps the 2 arguments separate.

    ** Main definitions

    - [n_sum], [n_slink]: the facts that a stored summary needs, and the facts that the
      linking with summaries needs.
    - [stored_ok]: the test for the stored summaries of the bodies in a table.

    ** Main results

    - [slink_solved]: a list that passes the 2 tests has all facts of [sum_link].
    - [add_split]: with the depth 1, 1 table keeps the 2 arguments separate. With the
      depth 0, the table mixes them ([add_mixed] in [Summary.v]).
    - [sums_split]: the linking uses 1 stored summary for the 2 calls. It keeps the 2
      arguments separate, and it does not enter the body.
    - [order]: the call string of a call in a copied body.

    ** Notes

    - The list of [slink_solved] can have more facts than the smallest table. So an atom
      that is not in the list is not in the smallest table. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Interp.
From Analysis Require Import Signature Framework Label Table Closure Shift Program Import
  Number Threads Solve Summary Calls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** A solver for the linking with summaries *)
Section solver.
  Context `{dp : depth}.
  (** The facts of the summary of [e], and the summary that the solver computes. *)
  Definition n_sum (e : ltm) (l : list fact) : list fact :=
    f_go e :: f_at (p_env (lab e)) (a_sh (s_ans c_init) []) :: f_base c_init ::
      flat_map (fun f => match f with f_go E => n_step l E | _ => [] end) l.
  Definition sum_run (e : ltm) : list fact := solve 40 (n_sum e) [].
  (** A list that passes the test is a summary. *)
  Lemma sum_solved e l : solved (n_sum e) l = true → is_sum e (tab_of l).
  Proof.
    intros H. apply solved_ok in H. apply cons_l in H as [H1 H].
    apply cons_l in H as [H2 H]. apply cons_l in H as [H3 H].
    split; [exact H1|split; [exact H2|split; [exact H3|]]]. intros E G. apply step_ok.
    exact (flat_l _ _ _ H (f_go E) G).
  Qed.
  (** The stored summary of each body. *)
  Context (store : ltm → list fact).
  (** The facts that the copies need, and the facts that the linking needs. *)
  Definition n_sums (l : list fact) : list fact := flat_map (fun f => match f with
    | f_go e => n_resolves l (p_env (lab e))
        (map (rf (copy (cs (lab e)))) (store (inn [] e)))
    | _ => [] end) l.
  Definition n_slink (t0 : list fact) (r0 : place) (m t l : list fact) : list fact :=
    n_incl t0 ++ n_incl m ++ n_resolves l r0 t ++ n_sums l ++
      f_at p_unit (a_con "unit" []) :: n_enters l [] p_thr p_unit.
  (** The stored summary of each body in the list passes its test. *)
  Definition stored_ok (l : list fact) : bool := forallb (fun f => match f with
    | f_go e => solved (n_sum (inn [] e)) (store (inn [] e)) | _ => true end) l.
  (** A list that passes the 2 tests has all facts of the abstract linking. *)
  Theorem slink_solved t0 r0 m t p l : solved (n_slink t0 r0 m t) l = true →
    stored_ok l = true →
    incl (fst (sum_link (tab_of t0, r0) (tab_of m) (tab_of t, p))) (tab_of l).
  Proof.
    intros H K. apply solved_ok in H. apply app_l in H as [H1 H].
    apply app_l in H as [H2 H].
    apply app_l in H as [H3 H]. apply app_l in H as [H4 H]. apply cons_l in H as [H5 H].
    apply lfp_incl. split; [exact (incl_ok _ _ H1)|split; [exact (incl_ok _ _ H2)|]].
    split; [exact (resolves_ok _ _ _ H3)|split; [|split; [exact H5|]]].
    - intros e G. pose proof (flat_l _ _ _ H4 (f_go e) G) as X. simpl in X.
      apply resolves_ok in X. eapply resolves_incl; [|exact X]. unfold copied.
      eapply incl_trans; [|apply rf_ok]. apply t_incl, lfp_incl, sum_solved.
      unfold stored_ok in K. rewrite forallb_forall in K. exact (K (f_go e) G).
    - exact (enters_ok _ _ _ _ H).
  Qed.
End solver.

(** ** 1 table with 2 calls *)

(** The examples use the depth 1. A call string has at most the last call. *)
Local Instance depth1 : depth := 1.
(** The term [add_whole] of [Summary.v] has the calls 4 and 7 of [λx. S x]. The variable
    [x] has the number 12. The table has this variable in the 2 contexts. *)
Definition split_facts : list fact := Eval vm_compute in prog_run add_whole.
Example add_split :
  solved (n_whole add_whole) split_facts = true ∧
  atoms split_facts (p_out (Lb 12 [4])) = [a_con "5" []] ∧
  atoms split_facts (p_out (Lb 12 [7])) = [a_con "6" []] ∧
  atoms split_facts (p_out 12) = [].
Proof. vm_compute. auto. Qed.

(** ** 1 stored summary with 2 calls *)

(** The client calls the unknown function [add] 2 times. The calls have the numbers 2 and
    5. *)
Definition user : ltm := number (Cstr "pair" (tcons (App (Var "add") (C0 "5"))
  (tcons (App (Var "add") (C0 "6")) tnil))).
Example user_is : user = LCstr 1 "pair" (lcons
  (LApp 2 (LVar 3 "add") (LCstr 4 "5" lnil))
  (lcons (LApp 5 (LVar 6 "add") (LCstr 7 "6" lnil)) lnil)).
Proof. reflexivity. Qed.
(** The library binds [add] to [λx. S x]. The client has 7 numbers, so the shift is 7. *)
Definition body : ltm := LCstr 10 "S" (lcons (LVar 11 (par 9)) lnil).
Definition adder : ltm := rl (shift 7) (number
  (Bind "add" (Fn "x" (Cstr "S" (tcons (Var "x") tnil))) Mt)).
Example adder_is : adder = LBind 8 "add" (LFn 9 body) (LMt 12).
Proof. reflexivity. Qed.
(** The summary of the client, the summary of the body and the table of the library. *)
Definition user_sum : list fact := Eval vm_compute in sum_run user.
Definition body_sum : list fact := Eval vm_compute in sum_run body.
Definition adder_tab : list fact :=
  Eval vm_compute in eval_run adder [f_at (p_env 8) a_mt] (p_env 8) [].
(** The linking of the library into the summary of the client. *)
Definition both : list fact := Eval vm_compute in
  solve 40 (n_slink (fun _ => body_sum) adder_tab (p_out 8) adder_tab user_sum) [].
(** The body has 1 copy for each call. In the summary, the variable [x] is unknown. In a
    copy, it has the argument of the call. *)
Example sums_split :
  solved (n_slink (fun _ => body_sum) adder_tab (p_out 8) adder_tab user_sum) both
    = true ∧
  stored_ok (fun _ => body_sum) both = true ∧
  atoms body_sum (p_out 11) = [a_sh (s_read (p_env 11) (par 9)) []] ∧
  atoms both (p_out (Lb 11 [2])) = [a_con "5" []] ∧
  atoms both (p_out (Lb 11 [5])) = [a_con "6" []] ∧
  atoms both (p_out 2) = [a_con "S" [p_out (Lb 11 [2])]] ∧
  atoms both (p_out 5) = [a_con "S" [p_out (Lb 11 [5])]].
Proof. vm_compute. repeat split. Qed.

(** ** The order of the calls *)

(** A body has the call 8, and the call 3 enters this body. In the summary, the call 8
    enters a function in the context [[8]]. The copy for the call 3 gives [[8; 3]]. The
    analysis that enters the body gives the same context. *)
Example order (d : depth := 2) :
  ons (copy (call 3)) (call 8) = [8; 3] ∧ call (Lb 8 (call 3)) = [8; 3].
Proof. split; reflexivity. Qed.
