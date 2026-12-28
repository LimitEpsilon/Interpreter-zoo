(** * Syntax

    This file defines the terms of the language. The language has functions,
    modules, recursive bindings, constructors, a store, a choice and threads.

    ** Main definitions

    - [tm]: the terms, with [tms] for a list of terms and [branches] for the
      branches of a match.
    - [tm_mutind]: the induction on the 3 types together.
    - [C0], [Let], [Seq]: short forms of terms. *)
From Stdlib Require Import Utf8 String List.

(** The name of a variable. *)
Definition var := string.

(** The name of a constructor. *)
Definition cstr := string.

(** The terms. The first 3 lines are the terms of a language of modules. The
    other terms are:

    - [Ref e] makes a cell with the value of [e], and gives its address.
    - [Get e] gives the value of the cell at the address [e].
    - [Put e1 e2] writes the value of [e2] to the address [e1], and gives this
      value.
    - [Flip] gives the next answer of the oracle, that is [true] or [false].
    - [Fork e] starts a thread with the function [e], and gives the unit value.
    - [Yield] lets the other threads run, and gives the unit value. *)
Inductive tm :=
  | Var (x : var) | Fn (x : var) (e : tm) | App (e1 e2 : tm)
  | Link (e1 e2 : tm) | Mt | Bind (x : var) (e1 e2 : tm)
  | Cstr (c : cstr) (es : tms) | Case (e : tm) (bs : branches)
  | Ref (e : tm) | Get (e : tm) | Put (e1 e2 : tm) | Flip | Fork (e : tm) | Yield
with tms := tnil | tcons (e : tm) (es : tms)
with branches := brnil | brcons (c : cstr) (xs : list var) (e : tm) (bs : branches).
Scheme tm_ind' := Induction for tm Sort Prop with tms_ind' := Induction for tms Sort Prop
  with branches_ind' := Induction for branches Sort Prop.
Combined Scheme tm_mutind from tm_ind', tms_ind', branches_ind'.

(** ** Short forms *)

(** A constructor without fields. *)
Definition C0 (c : cstr) : tm := Cstr c tnil.

(** [let x = e1 in e2] is the application of a function. *)
Definition Let (x : var) (e1 e2 : tm) : tm := App (Fn x e2) e1.

(** [e1; e2] ignores the value of [e1]. *)
Definition Seq (e1 e2 : tm) : tm := Let "_"%string e1 e2.
