(** * Function summaries

    A summary of a function is the abstract denotation of its body. The body is an open
    term, and its parameter is a free variable. A call links the argument and the
    environment of the function into the summary. This file proves that this is sound for
    each analysis with a sound linking.

    ** Main definitions

    - [summary e s]: the abstract trace [s] is a summary of the body [e].

    ** Main results

    - [call_link]: in the shadow semantics, a call is a linking.
    - [call_exact]: a summary in the shadow semantics loses nothing. The call has exactly
      the outcomes of the interpreter.
    - [call_sound]: the abstract linking into a summary is sound for the call.
    - [call_shows]: it describes the outcome of the interpreter for the call.
    - [add_calls], [add_mixed]: 1 summary with 2 calls keeps the 2 arguments separate. The
      closure analysis of the whole term mixes them.

    ** Notes

    - The analysis of the body does not know a call. So 1 summary is sufficient for all
      calls, also for the calls of a different module.
    - The linking of a summary has its own result for each call. So the analysis has a
      context for each call, without a change of the summary. [Calls.v] has the 2 results
      in 1 table. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Label Table Number Solve.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** A call is a linking *)

(** A continuation that only gives the leaf does nothing. *)
Lemma bind_ret_r {G S A} (t : tree G S A) : bind t (fun a => Ret a) = t.
Proof.
  revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto.
  - f_equal. apply IH.
  - f_equal. induction bs as [|[p t] bs IHb]; simpl; auto. rewrite IH. f_equal. apply IHb.
Qed.
(** The call of a closure links the argument and the environment into the denotation of
    the body. *)
Theorem call_link n x b σ a m :
  app n (vl_clos x b σ) a m = linkb n (nv_bd x (wvl_v a) σ) m b.
Proof.
  unfold app. simpl. transitivity (bind (linkb n (nv_bd x (wvl_v a) σ) m b)
    (fun p => Ret p)); [|apply bind_ret_r]. apply bind_ext. intros []. reflexivity.
Qed.
(** The denotation of the body has all information about the calls. The call has the
    outcomes that the interpreter has for the body, and no other outcome. *)
Theorem call_exact x e ρ a μ y : rwf anyl 0 a → rwf_env anyl 0 ρ → rwf_st anyl μ →
  (∃ k o, ev k e (rcons x (rw_v a) ρ) μ = Some o ∧ view_out o = y) ↔
  (∃ n p, outcome (app n (lift (r_clos x e ρ)) (lift a) (lift_st μ)) = Some p ∧
    seen p = Some y).
Proof.
  intros Ha Hρ Hμ. rewrite (adequacy (rcons x (rw_v a) ρ) μ e y) by (simpl; auto).
  split; intros (n & p & E); exists n, p; simpl lift in *; rewrite call_link in *;
    exact E.
Qed.

(** ** The summaries of an analysis *)

Section summary.
  (** The types, the relations and the linking of an analysis, as in [Framework.v]. *)
  Context {E' M' T' : Type} (ge : nv → E' → Prop) (gm : st → M' → Prop).
  Context (gt : trace (vl * st) → T' → Prop) (link' : E' → M' → T' → T').
  Context (Hb : ∀ s, gt Bot s) (Hl : link_sound ge gm gt link').
  (** A summary of the body [e] is sound for its denotation at each fuel. *)
  Definition summary (e : tm) (s : T') : Prop := ∀ n, gt (denote n e) s.
  (** The abstract linking into a summary is sound for the call. *)
  Theorem call_sound e s x σ a m σ' m' n : summary e s →
    ge (nv_bd x (wvl_v a) σ) σ' → gm m m' →
    gt (app n (vl_clos x (den e) σ) a m) (link' σ' m' s).
  Proof.
    intros H G1 G2. rewrite call_link. destruct n as [|n].
    - rewrite linkb_0. apply Hb.
    - rewrite linkb_S. apply Hl; auto. exact (H n).
  Qed.
  (** The inputs [ρ] and [μ] are the environment of the body and the state at the call.
      The abstract linking describes the outcome of the body. *)
  Theorem call_shows W e s x σ a m ρ μ σ' m' k o : wfw W → summary e s →
    means W (nv_bd x (wvl_v a) σ) m ρ μ → ge (nv_bd x (wvl_v a) σ) σ' → gm m m' →
    ev k e ρ μ = Some o → shows gt W o (link' σ' m' s).
  Proof.
    intros HW H (J & H1 & H2) G1 G2 E.
    destruct (adequacy_fwd W J _ m ρ μ k e o HW H1 H2 E) as (J' & n & F).
    exists (app n (vl_clos x (den e) σ) a m). split; [apply call_sound; auto|].
    exists J'. rewrite call_link. auto.
  Qed.
End summary.

(** ** An example with 2 calls *)

(** The example uses the depth 0, so each call string is empty. *)
Local Instance depth0 : depth := 0.

(** The body of [λx. S x]. The function has the label 1. *)
Definition add_body : ltm := LCstr 2 "S" (lcons (LVar 3 (par 1)) lnil).
(** The summary of the body does not know an argument. *)
Definition add_sum : list fact := Eval vm_compute in den_run add_body.
(** The environment of a call with the argument [c], and the linking into the summary. *)
Definition arg (c : cstr) : list fact :=
  [f_at (p_env 4) (a_bd (par 1) (p_out 5)); f_at (p_out 5) (a_con c [])].
Definition call_run (c : cstr) : list fact :=
  link_run (arg c) (p_env 4) (arg c) add_sum.
(** The 2 calls use the same summary. Each call has only its own argument. *)
Example add_calls :
  solved (n_den add_body) add_sum = true ∧
  solved (n_link (arg "5") (p_env 4) (arg "5") add_sum) (call_run "5") = true ∧
  solved (n_link (arg "6") (p_env 4) (arg "6") add_sum) (call_run "6") = true ∧
  atoms add_sum (p_out 3) = [a_sh (s_read (p_env 3) (par 1)) []] ∧
  atoms (call_run "5") (p_out 3) = [a_con "5" []] ∧
  atoms (call_run "6") (p_out 3) = [a_con "6" []].
Proof. vm_compute. repeat split. Qed.
(** A term with the 2 calls. The variable [x] of the function has the label 12. *)
Definition add_whole : ltm := number (Let "add" (Fn "x" (Cstr "S" (tcons (Var "x") tnil)))
  (Cstr "pair" (tcons (App (Var "add") (C0 "5"))
    (tcons (App (Var "add") (C0 "6")) tnil)))).
(** The closure analysis has 1 place for the variable. So this place has the 2
    arguments. *)
Definition whole_facts : list fact := Eval vm_compute in prog_run add_whole.
Example add_mixed :
  solved (n_whole add_whole) whole_facts = true ∧
  atoms whole_facts (p_out 12) = [a_con "5" []; a_con "6" []].
Proof. vm_compute. auto. Qed.
