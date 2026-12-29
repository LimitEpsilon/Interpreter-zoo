(** * Examples of the search for the inputs

    ** Main definitions

    - [s_oc]: the start state of a summary of [open x; close y]. The object [x] is in its
      first type-state, and the object [y] is open.
    - [head]: a term that calls [f] on the first field of the list cell [p].
    - [σ_h], [m_h]: the inputs of a summary of [head]. The fields of the cell and the
      library are names.

    ** Main results

    - [abduce_oc]: the missing condition is about [y] only, and no solution exists when
      [x] and [y] are 1 object.
    - [pre_oc_2]: the conditions that a caller of [open x; close y] must ask.
    - [abduce_h]: the search takes the library and the fields from the inputs of the
      caller.
    - [head_link]: the linked summary has the result of the analysis of [head] in the
      inputs of the caller. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor.
From Analysis Require Import Signature Framework Top Bound Valuation Cases TypeState
  Precond Abduce.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** A name of the unknown inputs, a constructor without fields, a list cell, and an
    allocation of the caller. *)
Notation nm x := (vl_sh (Read (Ans Init) x)).
Notation k0 c := (vl_cstr c vnil).
Notation node v z := (vl_cstr "node" (vcons v (vcons z vnil))).
Notation new i := (vl_sh (New Init i)).

(** ** Type-states *)

Definition s_oc : st := st_put (st_put M0 X (k0 "init")) Y (k0 "opened").
(** The caller allocates [x], and [y] is unknown or the same object. *)
Definition m_1 : st := st_ref M0 (k0 "init").
Definition with_x : nv := nv_bd "x" (wvl_v (new 0)) E0.
Example abduce_oc :
  abduce E0 s_oc with_x m_1 = [([Cmp Y (new 0) false; at0 Y is "opened"], with_x)] ∧
  abduce E0 s_oc (nv_bd "y" (wvl_v (new 0)) with_x) m_1 = [].
Proof. now vm_compute. Qed.
(** The summary from [s_oc] needs an open [y]. The summary from the unknown inputs gives
    a weaker condition, because it also has the case where [y] is [x]. *)
Example pre_oc_2 :
  abduce_pre (Some 3) 6 (ends "closed") E0 s_oc
    (eval (cases (Some 3) 6) open_close E0 s_oc) with_x m_1 =
    [[Cmp Y (new 0) false; at0 Y is "opened"]] ∧
  pre_link (Some 3) 6 with_x m_1 (ends "closed") (den_in (cases (Some 3) 6) open_close) =
    [[Cmp Y (new 0) true]; [at0 Y is "opened"]].
Proof. now vm_compute. Qed.

(** ** A list cell and a library *)

(** [match !p with node v z => p := node (f v) z]. *)
Definition head : tm := Case (Get (Var "p")) (brcons "node" ["v"; "z"] (Put (Var "p")
  (Cstr "node" (tcons (App (Var "f") (Var "v")) (tcons (Var "z") tnil)))) brnil).
(** The summary knows only that [p] is a list cell. The function [f] comes from an
    environment with the name [lib]. *)
Definition σ_h : nv := nv_bd "p" (wvl_v (nm "p")) (nv_sh (Read (Ans Init) "lib")).
Definition m_h : st := st_put M0 (nm "p") (node (nm "v") (nm "z")).
(** The library has a function that changes ["one"] to ["two"]. *)
Definition lib : nv :=
  nv_bd "f" (wvl_v (vl_clos "u" (fun _ => den_in (bounded (Some 6) 6)
    (Case (Var "u") (brcons "one" [] (C0 "two") brnil))) nv_mt)) nv_mt.
(** The caller has a list with 1 cell. *)
Definition σ_1 : nv := nv_bd "p" (wvl_v (new 1)) lib.
Definition m_2 : st := st_ref (st_ref M0 (k0 "nil")) (node (k0 "one") (new 0)).
Example abduce_h : abduce σ_h m_h σ_1 m_2 =
  [([], nv_bd "z" (wvl_v (new 0)) (nv_bd "v" (wvl_v (k0 "one"))
    (nv_bd "lib" (wvl_v (vl_exp lib)) (nv_bd "p" (wvl_v (new 1)) nv_mt))))].
Proof. now vm_compute. Qed.
(** The results of a list of cases. *)
Definition results (C : cs (vl * st)) : cs vl := map (fun p => (fst p, fst (snd p))) C.
Example head_link :
  map (fun p => results (link_c (Some 6) 6 (snd p) m_2
    (eval (cases (Some 6) 6) head σ_h m_h))) (abduce σ_h m_h σ_1 m_2) =
    [[([], node (k0 "two") (new 0))]] ∧
  results (eval (cases (Some 6) 6) head σ_1 m_2) = [([], node (k0 "two") (new 0))].
Proof. now vm_compute. Qed.
