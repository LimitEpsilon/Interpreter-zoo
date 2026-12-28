(** * Examples for the types as interfaces

    A client uses a function [id] of an unknown library. The client has 1 analysis, and
    2 libraries satisfy its interface.

    ** Main results

    - [client_ok]: the client has the type [C1] in the interface [I_id].
    - [lib1_ok], [lib2_ok]: 2 libraries have the types of the interface.
    - [client_result]: the client gives [C1] with each library of this kind.
    - [cell_ok], [lib_h_ok]: an unknown function keeps the type of a cell. A library that
      writes to the cell has the types of this interface.

    ** Notes

    - The type of [id] is an intersection. So a call with [C1] does not give [C2].
    - The library [lib2] has a branch that the type of the argument excludes. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference.
From Analysis Require Import Signature Framework Types.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The data types. [C1] and [C2] are 2 types with 1 constructor. *)
Definition sg (D : string) (c : cstr) : option (list ty) :=
  if String.eqb D c then if existsb (String.eqb c) ["C1"; "C2"; "unit"] then Some []
    else None else None.
(** Each cell has a value of the type [C1]. *)
Definition κ : ty := [data "C1"].
(** The typing of the examples. *)
Local Notation typed := (typed sg κ).
(** A function with any parameter name. *)
Definition arr (a r : string) : atm := fn (fun _ => True) [data a] [data r].

(** The interface of the library. The function [id] has an intersection of 2 types. *)
Definition I_id : ty := [fld "id" [arr "C1" "C1"; arr "C2" "C2"]].
(** The client. *)
Definition client : tm := App (Var "id") (C0 "C1").
(** 2 libraries. *)
Definition lib1 : tm := Bind "id" (Fn "x" (Var "x")) Mt.
(** The second library examines its argument. *)
Definition lib2 : tm := Bind "id" (Fn "y" (Case (Var "y")
  (brcons "C1" [] (C0 "C1") (brcons "C2" [] (C0 "C2") brnil)))) Mt.

(** The type of a constructor without fields. *)
Lemma t_C0 Γ c : sg c c = Some [] → typed Γ (C0 c) [data c].
Proof. intros H. apply (t_cstr sg κ Γ c tnil c []); [exact H|constructor]. Qed.
(** The analysis of the client. It uses only the interface. *)
Example client_ok : typed I_id client [data "C1"].
Proof.
  apply (t_app sg κ I_id (Var "id") (C0 "C1") (fun _ => True) [data "C1"] [data "C1"]).
  - eapply t_var; [left; reflexivity|]. intros α [<-|[]]. left. reflexivity.
  - apply t_C0. reflexivity.
  - apply sub_refl.
Qed.
(** The condition for a library with 1 function. *)
Lemma lib_ok x e :
  (∀ c, In c ["C1"; "C2"] → ∀ Γ, typed (put_fld x [data c] Γ) e [data c]) →
  typed [] (Bind "id" (Fn x e) Mt) I_id.
Proof.
  intros H. eapply (t_bind sg κ [] "id" _ _ [arr "C1" "C1"; arr "C2" "C2"] []).
  - apply t_fn. intros α [<-|[<-|[]]]; eexists _, _, _;
      (split; [reflexivity|split; [exact I|]]); apply H; simpl; auto.
  - apply t_mt.
  - apply sub_refl.
Qed.
(** The 2 libraries. *)
Example lib1_ok : typed [] lib1 I_id.
Proof.
  apply lib_ok. intros c _ Γ. eapply t_var; [left; reflexivity|apply sub_refl].
Qed.
(** The type of the argument excludes 1 branch. So the rule has no condition for this
    branch. *)
Example lib2_ok : typed [] lib2 I_id.
Proof.
  apply lib_ok. intros c [<-|[<-|[]]] Γ;
    (eapply t_case; [eapply t_var; [left; reflexivity|apply sub_refl]|]);
    intros c xs e τs [[= <- <- <-]|[[= <- <- <-]|[]]] E _; try discriminate E;
    injection E as <-; apply t_C0; reflexivity.
Qed.
(** The result of the client with each library that has the types of the interface. *)
Theorem client_result lib k ω r μ : typed [] lib I_id →
  ev k (Link lib client) rnil (mk [] 0 ω [] None) = Some (Done r μ) →
  r = r_cstr "C1" rvnil.
Proof.
  intros H E. pose proof (interface sg κ _ _ _ _ k ω r μ H client_ok E _
    (or_introl eq_refl)) as K.
  destruct r as [| |c rs|]; simpl in K; try (destruct K; fail).
  destruct K as (τs & Ec & Hl). unfold sg in Ec.
  destruct (String.eqb_spec "C1" c) as [<-|]; [|discriminate]. injection Ec as <-.
  destruct rs; [reflexivity|destruct Hl].
Qed.

(** The term makes a cell with [C1]. It gives the cell to the unknown function [h], and
    then it reads the cell. *)
Definition reads : tm := App (Fn "r" (App (Fn "_" (Get (Var "r")))
  (App (Var "h") (Var "r")))) (Ref (C0 "C1")).
(** The interface of [h]. *)
Definition I_h : ty := [fld "h" [fn (fun _ => True) [adr] [data "unit"]]].
(** The function [h] can write to the cell. But it has the types of the interface only
    when it writes values of the type of the cells. *)
Example cell_ok : typed I_h reads [data "C1"].
Proof.
  eapply (t_app sg κ I_h _ _ (fun _ => True) [adr] [data "C1"]).
  - apply t_fn. intros α [<-|[]]. eexists _, _, _.
    split; [reflexivity|split; [exact I|]].
    eapply (t_app sg κ _ _ _ (fun _ => True) [data "unit"] [data "C1"]).
    + apply t_fn. intros α [<-|[]]. eexists _, _, _.
      split; [reflexivity|split; [exact I|]].
      eapply t_get; [|apply sub_refl].
      eapply (t_var sg κ _ "r" [adr]); [right; left; reflexivity|apply sub_refl].
    + eapply (t_app sg κ _ _ _ (fun _ => True) [adr] [data "unit"]).
      * eapply t_var; [right; left; reflexivity|apply sub_refl].
      * eapply t_var; [left; reflexivity|apply sub_refl].
      * apply sub_refl.
    + apply sub_refl.
  - apply t_ref, t_C0. reflexivity.
  - apply sub_refl.
Qed.
(** This library writes to the cell, and it has the types of the interface. *)
Definition lib_h : tm := Bind "h" (Fn "c" (App (Fn "_" (C0 "unit"))
  (Put (Var "c") (C0 "C1")))) Mt.
(** Its types. *)
Example lib_h_ok : typed [] lib_h I_h.
Proof.
  eapply (t_bind sg κ [] "h" _ _ [fn (fun _ => True) [adr] [data "unit"]] []).
  - apply t_fn. intros α [<-|[]]. eexists _, _, _.
    split; [reflexivity|split; [exact I|]].
    eapply (t_app sg κ _ _ _ (fun _ => True) [data "C1"] [data "unit"]).
    + apply t_fn. intros α [<-|[]]. eexists _, _, _.
      split; [reflexivity|split; [exact I|]]. apply t_C0. reflexivity.
    + eapply (t_put sg κ _ _ _ [adr] [data "C1"]);
        [eapply t_var; [left; reflexivity|apply sub_refl]|apply t_C0; reflexivity| |];
        apply sub_refl.
    + apply sub_refl.
  - apply t_mt.
  - apply sub_refl.
Qed.
