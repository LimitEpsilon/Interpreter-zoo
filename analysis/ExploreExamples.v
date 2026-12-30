(** * Examples of a run before linking

    The group has 2 threads and an unknown function [g]. The first thread writes ["1"] to
    the cell [x], calls [g], and then tests [x]. The second thread writes ["2"] to [x].
    The environment and the store of the group are also unknown.

    ** Main definitions

    - [group]: the 2 threads.
    - [is_kept]: the first thread is done, and its result is ["kept"].
    - [N_call], [N_yield]: the preconditions for 2 schedules.

    ** Main results

    - [group_cases]: the cases for the schedule [[0; 1]].
    - [group_needs]: the preconditions for 2 schedules.
    - [kept_ok]: a sufficient property of the library, in terms of the interpreter.
    - [libraries]: the preconditions after linking with 4 definitions of [g].
    - [needs_moves]: a library that calls an unknown function [h]. The precondition is
      then about [h]. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf StandsFor.
From State Require Exec.
From State Require Import Schedule Group Examples.
From Analysis Require Import Framework Valuation Cases TypeState Precond Explore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The group *)

(** The 2 threads, before their first turn. *)
Definition test : tm := Seq (Put (Var "x") (C0 "1")) (Seq (App (Var "g") Mt)
  (Case (Get (Var "x")) (brcons "1" [] (C0 "kept") (brcons "2" [] (C0 "lost") brnil)))).
Definition other : tm := Put (Var "x") (C0 "2").
Definition thr (e : tm) : Exec.thread := Exec.live (vl_clos "_" (den e) E0) [].
Definition group : Exec.config := (M0, [thr test; thr other]).
(** The run of the schedule [π], and the property of its last configuration. *)
Notation run_ π := (Exec.run 8 (map Exec.mv_go π) group).
Definition is_kept (c : Exec.config) : bool :=
  match snd c with
  | Exec.done (vl_cstr c vnil) :: _ => String.eqb c "kept" | _ => false
  end.

(** ** The preconditions *)

(** The call of the function [f] in the state [m]. *)
Definition call_of (f : var) (m : st) : comp := Call (Read (Ans Init) f) (vl_exp nv_mt) m.
(** The turn of the call [c] has the outcome [t], and the cell [x] has the content [t]
    after [c]. *)
Definition turn_is (c : comp) (t : cstr) : cnd := Con (Ans (Turn c)) t 0.
Definition x_is (c : comp) (t : cstr) : cnd := Con (Deref (st_ans c) X) t 0.
(** The state at the first call of [g]. *)
Definition m_1 : st := st_put M0 X (V0 "1").
(** The state at the call of [g] in the second turn of the first thread. The first turn
    stops inside [g], and the second thread then writes to [x]. *)
Definition m_2 : st :=
  st_put (st_next M0 (st_put (st_ans (Turn (call_of "g" m_1))) X (V0 "2"))) X (V0 "1").
(** The function [g] ends without a yield, and it keeps the content of [x]. *)
Definition N_call : list cnd :=
  [turn_is (call_of "g" m_1) "done"; x_is (call_of "g" m_1) "1"].
(** The function [g] yields 1 time, and it then writes ["1"] to [x]. *)
Definition N_yield : list cnd :=
  [turn_is (call_of "g" m_1) "stop"; turn_is (call_of "g" m_2) "done";
    x_is (call_of "g" m_2) "1"].

(** The run does all moves before the linking. It has 1 case for each outcome of [g]. *)
Example group_cases : map fst (paths (run_ [0; 1])) =
  [N_call; [turn_is (call_of "g" m_1) "done"; x_is (call_of "g" m_1) "2"];
    [turn_is (call_of "g" m_1) "stop"]].
Proof. now vm_compute. Qed.
(** The preconditions of the result ["kept"]. *)
Example group_needs : needs is_kept (run_ [0; 1]) = [N_call] ∧
  needs is_kept (run_ [0; 1; 0]) = [N_yield].
Proof. now vm_compute. Qed.

(** ** A sufficient property of the library *)

Section library.
  (** The library gives the cell [k] for [x] and a function for [g]. The threads of the
      interpreter have the same terms and this environment. *)
  Context (ρ : renv) (μ : rst) (k : nat) (y : var) (e : tm) (ρg : renv).
  Context (H1 : rwf_env anyl 0 ρ) (H2 : rwf_st anyl μ).
  Context (Hx : rread "x" ρ = Some (r_ad k)) (Hk : k < List.length (cells μ)).
  Context (Hg : rread "g" ρ = Some (r_clos y e ρg)).
  Notation mthr e := (mlive (r_clos "_" e ρ) []).
  Notation ONE := (r_cstr "1" rvnil).
  (** When [g] starts with ["1"] in [x], it ends without a yield and with ["1"] in
      [x]. Then the first thread gives ["kept"] in the schedule [[0; 1]]. *)
  Theorem kept_ok J r μ1 M d' :
    ev J e (rcons y (rw_v (r_exp rnil)) ρg) (rupd μ k ONE) = Some (Done r μ1) →
    nth_error (cells μ1) k = Some ONE →
    mrun M [rmv_go 0; rmv_go 1] (μ, [mthr test; mthr other]) = Some d' →
    nth 0 (snd d') mstart = mdone (r_cstr "kept" rvnil).
  Proof.
    intros E1 E2 E. set (W := Some (ρ, μ)).
    assert (wfw W) as HW by (split; auto).
    assert (W ≠ None) as Nw by discriminate.
    assert (∀ z r0, rread z ρ = Some r0 → Rs J W (Read (Ans Init) z) r0) as Hr.
    { intros z r0 Z. eapply Rs_read; [|exact Z]. eapply Rs_ans, Rc_init. reflexivity. }
    assert (Rm J W m_1 (rupd μ k ONE)) as Hm.
    { apply Rm_put; [eapply Rm_ans, Rc_init; reflexivity|constructor; apply Hr, Hx|
        exact Hk|repeat constructor]. }
    assert (Rv J W (vl_exp nv_mt) (r_exp rnil)) as Ha by repeat constructor.
    destruct (run_needs J W (map Exec.mv_go [0; 1]) [rmv_go 0; rmv_go 1] group
      (μ, [mthr test; mthr other]) 8 M d' is_kept N_call HW) as (J' & c' & O & [_ G]).
    - split; [repeat constructor|]. split; [eapply Rm_ans, Rc_init; reflexivity|].
      assert (∀ e0, Rh J W (thr e0) (mthr e0)) as T.
      { intros e0. split; [|constructor]. constructor. constructor.
        eapply Rs_ans, Rc_init. reflexivity. }
      cbn [snd group]. auto.
    - rewrite (proj1 group_needs). left. reflexivity.
    - exists J. constructor; [|constructor; [|constructor]].
      + exact (turn_done J W _ _ _ y e ρg _ _ (Hr _ _ Hg) Ha Hm r μ1 E1).
      + exact (cell_after J W Nw _ _ _ y e ρg _ _ (Hr _ _ Hg) Ha Hm r μ1 X k "1" rvnil E1
          ltac:(constructor; apply Hr, Hx) E2).
    - exact E.
    - unfold is_kept in O. destruct (snd c') as [|[|f s|v] p]; try discriminate.
      destruct v as [| | |c [|]|]; try discriminate. apply String.eqb_eq in O as ->.
      inversion G as [|? t ? q Ht _ E3 E4]; subst.
      destruct t as [| |r1]; try contradiction.
      inversion Ht as [| | |? ? rs Hl|]; subst. inversion Hl; subst. reflexivity.
  Qed.
End library.

(** ** After linking *)

(** A library with the cell [x] and the function [fun _ => e]. The run of the group does
    not change. *)
Definition lib (e : tm) : nv :=
  let σ := nv_bd "x" (wvl_v (vl_ad 0)) nv_mt in
  nv_bd "g" (wvl_v (vl_clos "_" (den e) σ)) σ.
Definition store : st := st_ref (st_mt (fun _ => false)) (V0 "0").
(** The preconditions for the 2 schedules after linking. *)
Definition linked (e : tm) : list (list cnd) * list (list cnd) :=
  let f π := needs is_kept (link_run 8 (lib e) store (run_ π)) in (f [0; 1], f [0; 1; 0]).
(** The list [[[]]] says that the group needs nothing. The empty list says that no case is
    good. *)
Example libraries :
  linked Mt = ([[]], []) ∧ linked (Put (Var "x") (C0 "2")) = ([], []) ∧
  linked Yield = ([], []) ∧ linked (Seq Yield (Put (Var "x") (C0 "1"))) = ([], [[]]).
Proof. now vm_compute. Qed.

(** The function [g] is known here, and it calls the unknown function [h]. The
    precondition is about [h], in the state at its call. *)
Definition calls_h : nv :=
  nv_bd "x" (wvl_v X) (nv_bd "g" (wvl_v (vl_clos "_"
    (den (Seq (Put (Var "x") (C0 "3")) (App (Var "h") Mt))) E0)) nv_mt).
Example needs_moves :
  let c := call_of "h" (st_put m_1 X (V0 "3")) in
  needs is_kept (link_run 8 calls_h M0 (run_ [0; 1])) = [[turn_is c "done"; x_is c "1"]].
Proof. now vm_compute. Qed.
