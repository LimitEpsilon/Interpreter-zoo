(** * Examples of the type-state analysis

    This file uses the instance [cases] as a type-state analysis. A type-state is a
    constructor, and a cell holds the type-state of an object. A method of an object is
    a write of the next type-state. A summary of an open term has 1 case for each
    type-state and each alias that decides the result.

    ** Main definitions

    - [opens x], [closes x]: 2 methods. A method in a wrong type-state gives ["error"].
    - [sum N e]: the summary of the open term [e], with the fuel [N].
    - [show], [only]: the conditions and the type-states of a summary, and its cases
      with 1 type-state.
    - [linked2 e1 e2]: the abstract result of the program that links 2 separate
      summaries.

    ** Main results

    - [open_close_ok]: a condition on the inputs of [open x; close y] that prevents the
      error. The proof uses only the summary.
    - [open_close_linked]: linking with a module keeps 1 case.
    - [open_close_open]: linking with a module that has an unknown part.
    - [swap_under]: the summary of a swap under the assumption that 2 names are not
      aliases, and [swap_checked]: linking checks this assumption.
    - [yield_case]: after a yield, the conditions are about the state that the other
      threads give. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor
  Examples.
From Analysis Require Import Signature Framework Top Bound Valuation Cases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The language of type-states *)

(** The method that changes the type-state [t] of the object [x] to [f t]. *)
Definition meth (f : cstr → cstr) (x : var) : tm :=
  Put (Var x) (Case (Get (Var x)) (brcons "init" [] (C0 (f "init"))
    (brcons "opened" [] (C0 (f "opened")) (brcons "closed" [] (C0 (f "closed"))
      (brcons "error" [] (C0 "error") brnil))))).
(** The 2 methods of an object. *)
Definition opens (x : var) : tm :=
  meth (fun t => if String.eqb t "init" then "opened" else "error") x.
Definition closes (x : var) : tm :=
  meth (fun t => if String.eqb t "opened" then "closed" else "error") x.

(** The addresses of 2 unknown objects. *)
Notation X := (vl_sh (Read (Ans Init) "x")).
Notation Y := (vl_sh (Read (Ans Init) "y")).
(** The cell [a] has the type-state [t] at the start. *)
Notation "'at0' a 'is' t" := (Con (Deref (st_ans Init) a) t 0)
  (at level 60, a at level 9).

(** The conditions and the type-state of each case. *)
Definition show (C : cs (vl * st)) : list (list cnd * cstr) :=
  map (fun p => (fst p, match fst (snd p) with vl_cstr c _ => c | _ => "?" end)) C.
(** The cases that end in the type-state [c]. *)
Definition only (c : cstr) : list (list cnd * cstr) → list (list cnd * cstr) :=
  filter (fun p => String.eqb (snd p) c).
(** The summary of an open term. *)
Definition sum (N : nat) (e : tm) : cs (vl * st) := den_in (cases (Some 3) N) e.
(** The result of a program that links 2 separate summaries. *)
Definition linked2 (e1 e2 : tm) : list (list cnd * cstr) :=
  show (apart_c (Some 3) 10 (oracle []) e1 e2).

(** ** The summary of an open term *)

Example open_close_1 : show (sum 6 (Seq (opens "x") (closes "x"))) =
  [([at0 X is "init"], "closed"); ([at0 X is "opened"], "error");
   ([at0 X is "closed"], "error"); ([at0 X is "error"], "error")].
Proof. now vm_compute. Qed.

(** With 2 names, the summary also has a condition on the alias. *)
Definition open_close : tm := Seq (opens "x") (closes "y").
Example open_close_2 : only "closed" (show (sum 6 open_close)) =
  [([at0 X is "init"; Cmp Y X true], "closed");
   ([at0 X is "init"; Cmp Y X false; at0 Y is "opened"], "closed");
   ([at0 X is "opened"; Cmp Y X false; at0 Y is "opened"], "closed");
   ([at0 X is "closed"; Cmp Y X false; at0 Y is "opened"], "closed");
   ([at0 X is "error"; Cmp Y X false; at0 Y is "opened"], "closed")].
Proof. now vm_compute. Qed.

(** The summary of a function has 1 analysis of its body, and 2 calls use it. *)
Definition use : tm := Fn "f" (Seq (opens "f") (closes "f")).
Definition use_2 : tm :=
  Let "use" use (Seq (App (Var "use") (Var "x")) (App (Var "use") (Var "y"))).
Example use_2_ok : only "closed" (show (sum 8 use_2)) =
  map (fun t => ([at0 X is t; Cmp Y X false; at0 Y is "init"], "closed"))
    ["init"; "opened"; "closed"; "error"].
Proof. now vm_compute. Qed.

(** A part of a condition without the top value has only itself below it. *)
Ltac exact_part := simpl vw_s in *; simpl vw_v in *; repeat match goal with
  | H : none _ |- _ => destruct H
  | H : co_vl _ _ _ _ |- _ => inversion H; clear H; subst
  | H : co_shdw _ _ _ _ |- _ => inversion H; clear H; subst
  | H : co_st _ _ _ _ |- _ => inversion H; clear H; subst
  | H : co_comp _ _ _ _ |- _ => inversion H; clear H; subst
  end.

(** Let [x] be in its first type-state. If [y] is the same object or an open object,
    then the result is ["closed"]. *)
Theorem open_close_ok ρ μ i j c j0 r μ' : rwf_env anyl 0 ρ → rwf_st anyl μ →
  rread "x" ρ = Some (r_ad i) → rread "y" ρ = Some (r_ad j) →
  nth_error (cells μ) i = Some (r_cstr "init" rvnil) →
  nth_error (cells μ) j = Some (r_cstr c rvnil) → i = j ∨ c = "opened" →
  ev j0 open_close ρ μ = Some (Done r μ') → ∃ rs, r = r_cstr "closed" rs.
Proof.
  intros W1 W2 Ex Ey Ci Cj A E.
  destruct (cases_result (Some 3) 6 _ _ _ _ _ _ W1 W2 E) as (J & K & p' & I & F & T).
  apply (tells_con _ _ _ _ _ T).
  assert (∀ x n t c0, tr (seen J (Some (ρ, μ))) (at0 (vl_sh (Read (Ans Init) x)) is t) →
    rread x ρ = Some (r_ad n) → nth_error (cells μ) n = Some (r_cstr c0 rvnil) → c0 = t)
    as Hc.
  { intros x n t c0 (s0 & S & Q) E1 E2. exact_part.
    destruct (run_con _ _ _ _ _ _ Q) as (n1 & vs & E3 & E4). congruence. }
  assert (∀ b, tr (seen J (Some (ρ, μ))) (Cmp Y X b) → b = Nat.eqb j i) as Ha.
  { intros b (a0 & b0 & S1 & S2 & Q & _). exact_part.
    destruct (run_cmp _ _ _ _ _ _ Q) as (n1 & n2 & E1 & E2 & ->); congruence. }
  vm_compute in I.
  repeat (destruct I as [I|I]; [injection I as <- <-|]); [..|destruct I];
    try (eexists; reflexivity); exfalso; rewrite !Forall_cons_iff in F.
  all: repeat match goal with H : _ ∧ _ |- _ => destruct H end.
  all: repeat match goal with
    | H : tr _ (at0 X is _) |- _ => pose proof (Hc _ _ _ _ H Ex Ci); clear H
    | H : tr _ (at0 Y is _) |- _ => pose proof (Hc _ _ _ _ H Ey Cj); clear H
    | H : tr _ (Cmp Y X _) |- _ => apply Ha in H
    end; try discriminate.
  all: destruct A as [->| ->]; rewrite ?Nat.eqb_refl in *; try discriminate.
Qed.

(** ** Linking *)

(** A module with the object [x] and the object [e]. *)
Definition objs (e : tm) : tm := Bind "x" (Ref (C0 "init")) (Bind "y" e Mt).

(** The 2 names are 1 object, or [y] is an open object, or [y] is in its first
    type-state. The linking keeps 1 case each time. *)
Example open_close_linked :
  map (fun e => linked2 (objs e) open_close)
    [Var "x"; Ref (C0 "opened"); Ref (C0 "init")] =
  [[([], "closed")]; [([], "closed")]; [([], "error")]].
Proof. now vm_compute. Qed.

(** The environment gives the unknown object [x] to [y]. Linking decides the conditions
    on the alias, and it keeps the conditions on [x]. *)
Example open_close_open :
  show (link_c (Some 3) 10 (nv_bd "y" (wvl_v X) E0) M0 (sum 6 open_close)) =
  show (sum 6 (Seq (opens "x") (closes "x"))).
Proof. now vm_compute. Qed.

(** ** An assumption about aliases *)

(** The first object gets the type-state of the second object, and opens. *)
Definition swap_open : tm := Seq swap (opens "x").
(** Without an assumption, the summary has 2 cases for an object that opens. *)
Example swap_all : only "opened" (show (sum 8 swap_open)) =
  [([Cmp X Y true; at0 X is "init"], "opened");
   ([Cmp X Y false; at0 Y is "init"], "opened")].
Proof. now vm_compute. Qed.
(** Under the assumption, 1 of them stays. *)
Example swap_under : show (under X Y false (sum 8 swap_open)) =
  [([Cmp X Y false; at0 Y is "init"], "opened");
   ([Cmp X Y false; at0 Y is "opened"], "error");
   ([Cmp X Y false; at0 Y is "closed"], "error");
   ([Cmp X Y false; at0 Y is "error"], "error")].
Proof. now vm_compute. Qed.

(** The module [e] satisfies the assumption that [x] and [y] are not aliases. *)
Definition apart_xy (e : tm) : Prop :=
  match sum 6 e with
  | [([], (vl_exp σ, m))] => checked (Some 3) 10 σ m X Y false | _ => False
  end.
(** 2 different objects satisfy the assumption, and 1 object with 2 names does not. *)
Example swap_checked : apart_xy (objs (Ref (C0 "init"))) ∧ ¬ apart_xy (objs (Var "x")).
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

(** ** Threads *)

(** The state that the other threads give at the yield, after the first write. *)
Notation M1 := (st_ans (Others (st_put M0 X (vl_cstr "opened" vnil)))).
(** The first 4 cases start in the type-state ["init"]. *)
Example yield_case :
  firstn 4 (show (sum 6 (Seq (opens "x") (Seq Yield (closes "x"))))) =
  map (fun t => ([at0 X is "init"; Con (Deref M1 X) t 0],
    if String.eqb t "opened" then "closed" else "error"))
    ["init"; "opened"; "closed"; "error"].
Proof. now vm_compute. Qed.
