(** * Examples of preconditions

    The examples use the type-states of [TypeState.v]. The term [open_close] opens the
    object [x] and closes the object [y]. The 2 names are unknown.

    ** Main definitions

    - [P_oc]: the 2 preconditions of the result ["closed"].

    ** Main results

    - [pre_oc_ok]: the result is ["closed"] exactly when 1 of the 2 preconditions is true.
    - [pre_link_oc]: the preconditions of 2 callers.
    - [frame_swap]: the swap of 2 cells keeps each other cell. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor
  Examples.
From Analysis Require Import Signature Framework Top Bound Valuation Cases TypeState
  Precond.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Preconditions *)

(** The summary of [open x; close y]. *)
Notation C_oc := (den_in (cases (Some 3) 6) open_close).
(** The preconditions of the result ["closed"]. The 5 cases of the summary become 2
    preconditions, because the type-state of [x] has no effect when [y] is another
    object. *)
Definition P_oc : list (list cnd) :=
  [[at0 X is "init"; Cmp Y X true]; [Cmp Y X false; at0 Y is "opened"]].
Example pre_oc : pre (ends "closed") C_oc = P_oc ∧ decided (ends "closed") C_oc = true ∧
  forallb (fun q => known (snd q)) C_oc = true.
Proof. now vm_compute. Qed.

(** The result is ["closed"] exactly when 1 of the 2 preconditions is true. *)
Theorem pre_oc_ok ρ μ j r μ' : rwf_env anyl 0 ρ → rwf_st anyl μ →
  ev j open_close ρ μ = Some (Done r μ') →
  (∃ rs, r = r_cstr "closed" rs) ↔ ∃ K, In K P_oc ∧ given (Some (ρ, μ)) K.
Proof.
  intros W1 W2 E. destruct pre_oc as (Pe & D & Kn). rewrite <- Pe.
  exact (pre_exact (Some 3) 6 open_close "closed" ρ μ j r μ' W1 W2 D Kn E).
Qed.

(** ** Inference for a caller *)

(** The caller allocates the object [x] in its first type-state. *)
Definition m1 : st := st_ref M0 (vl_cstr "init" vnil).
Notation N1 := (vl_sh (New Init 0)).
Definition with_y (y : vl) : nv := nv_bd "x" (wvl_v N1) (nv_bd "y" (wvl_v y) nv_mt).
(** With an unknown [y], the caller needs that [y] is the object [x] or an open object.
    When the caller gives [x] to [y], it needs nothing. *)
Example pre_link_oc :
  pre_link (Some 3) 6 (with_y Y) m1 (ends "closed") C_oc =
    [[Cmp Y N1 true]; [at0 Y is "opened"]] ∧
  pre_link (Some 3) 6 (with_y N1) m1 (ends "closed") C_oc = [[]].
Proof. now vm_compute. Qed.

(** ** The frame *)

(** The swap of [x] and [y] keeps each cell [z] that is apart from [x] and from [y]. *)
Notation Z := (vl_sh (Read (Ans Init) "z")).
Example frame_swap :
  map (fun p => apart_of [Cmp Z X false; Cmp Z Y false] Z (snd (snd p)))
  (den_in (cases (Some 3) 6) swap) = [true].
Proof. now vm_compute. Qed.
