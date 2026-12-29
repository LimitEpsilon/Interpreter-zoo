(** * The translation into the language with threads

    A program of the source language becomes 1 term of the language of [state/]. A
    variable is a cell, a method is a function of a recursive module, and a call is a
    fork. Each step of the source program is 1 turn of 1 thread.

    ** Main definitions

    - [tra], [trb]: the terms for arithmetic and for conditions. They read the cells of
      the variables.
    - [blk s]: the term for the body of an atomic statement. It has no yield.
    - [tr c s]: the term for a statement. The variable ["k"] holds the rest of the program
      as a function. When [c] is true, the thread that runs the term also runs [s]. When
      [c] is false, a fork starts a thread for [s].
    - [tab M]: the module of the methods.
    - [trp P]: the term for a program.

    ** Notes

    - Each statement waits before it runs. A yield waits, and also the start of a thread
      waits. So a thread that waits always has 1 active part of the source program.
    - The term for [Co r s] starts a thread for [s] and runs [r]. The 2 branches share the
      cell ["j"], and its first value is true. The branch that ends first writes false and
      stops. The other branch reads false and runs the rest.
    - The name of a variable has the letter "x" in front, and the name of a method has the
      letter "m". So they are different from the names that the translation adds.
    - The start turn makes the cells and the module, and it stops at the first statement.
    *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax.
From Lagc Require Import Source.
Import ListNotations.
Local Open Scope string_scope.

(** The names of a variable and of a method in the term. *)
Definition pv (x : var) : string := "x" ++ x.
Definition mv (m : mname) : string := "m" ++ m.
(** The unit value and the truth values. *)
Definition unit_ : tm := C0 "unit".
Definition ff : tm := C0 "false".
Definition tt_ : tm := C0 "true".
(** The choice between 2 terms, and a recursive function [f] with the parameter [x]. *)
Definition Cond (e e1 e2 : tm) : tm :=
  Case e (brcons "true" [] e1 (brcons "false" [] e2 brnil)).
Definition Rec (f x : string) (e : tm) : tm := Link (Bind f (Fn x e) Mt) (Var f).
(** Numbers are constructors. [CaseN e e0 x e1] runs [e0] for 0. For a successor it runs
    [e1], and [x] is the number before. *)
Definition Zer : tm := C0 "Z".
Definition Suc (e : tm) : tm := Cstr "S" (tcons e tnil).
Fixpoint num (n : nat) : tm := match n with 0 => Zer | S n => Suc (num n) end.
Definition CaseN (e e0 : tm) (x : string) (e1 : tm) : tm :=
  Case e (brcons "Z" [] e0 (brcons "S" [x] e1 brnil)).
(** A call with 2 arguments, and the functions for the sum, the difference and the
    comparison. *)
Definition call2 (f a b : tm) : tm := App (App f a) b.
Definition add : tm := Rec "f" "a" (Fn "b" (CaseN (Var "a") (Var "b") "a"
  (Suc (call2 (Var "f") (Var "a") (Var "b"))))).
Definition sub : tm := Rec "f" "a" (Fn "b" (CaseN (Var "b") (Var "a") "b"
  (CaseN (Var "a") Zer "a" (call2 (Var "f") (Var "a") (Var "b"))))).
Definition leb : tm := Rec "f" "a" (Fn "b" (CaseN (Var "a") tt_ "a"
  (CaseN (Var "b") ff "b" (call2 (Var "f") (Var "a") (Var "b"))))).

(** The term for an arithmetic term. *)
Fixpoint tra (a : aexp) : tm :=
  match a with
  | AVar x => Get (Var (pv x)) | ANum n => num n | AAdd a b => call2 add (tra a) (tra b)
  | ASub a b => call2 sub (tra a) (tra b)
  end.
(** The term for a condition. *)
Fixpoint trb (b : bexp) : tm :=
  match b with
  | BLe a b => call2 leb (tra a) (tra b) | BNot b => Cond (trb b) ff tt_
  | BAnd b c => Cond (trb b) (trb c) ff
  end.

(** Run the rest of the program. *)
Definition go : tm := App (Var "k") unit_.
(** The call of the method [m]. The thread computes the argument, and it starts a thread
    for the method. *)
Definition call_ (m : mname) (a : aexp) : tm :=
  Let "v" (tra a) (Fork (Fn "_" (App (Link (Var "M") (Var (mv m))) (Var "v")))).
(** The body of an atomic statement. The variable ["stuck"] has no value. It is for the
    statements that [okB] excludes. *)
Fixpoint blk (s : stmt) : tm :=
  match s with
  | Skip => unit_ | Asgn x a => Put (Var (pv x)) (tra a)
  | If b s => Cond (trb b) (blk s) unit_
  | Semi r s => Seq (blk r) (blk s) | Call m a => call_ m a | Atomic s => blk s
  | While _ _ | Co _ _ | Await _ _ => Var "stuck"
  end.
(** Wait, and then run [e]. When [c] is true, this thread waits at a yield. When [c] is
    false, a fork starts a thread for [e]. *)
Definition wait (c : bool) (e : tm) : tm := if c then Seq Yield e else Fork (Fn "_" e).
(** The end of a branch of a parallel composition. *)
Definition join : tm := Cond (Get (Var "j")) (Put (Var "j") ff) go.
(** The next iteration of a loop, after a yield. The variable ["w"] holds the loop. *)
Definition again : tm := Seq Yield (App (Var "w") unit_).
(** The term for a statement. *)
Fixpoint tr (c : bool) (s : stmt) : tm :=
  match s with
  | Semi r s => Let "k" (Fn "_" (tr true s)) (tr c r)
  | Co r s => Let "j" (Ref tt_) (Let "k" (Fn "_" join) (Seq (tr false s) (tr c r)))
  | Skip => wait c go
  | Asgn x a => wait c (Seq (Put (Var (pv x)) (tra a)) go)
  | If b s => wait c (Cond (trb b) (tr true s) go)
  | While b s =>
    wait c (App (Rec "w" "_" (Cond (trb b) (Let "k" (Fn "_" again) (tr true s))
      go)) unit_)
  | Atomic s => wait c (Seq (blk s) go)
  | Call m a => wait c (Seq (call_ m a) go)
  | Await b s => wait c (App (Rec "w" "_" (Cond (trb b) (tr true s) again)) unit_)
  end.
(** The body of a method. The parameter is a cell, and the rest is empty. *)
Definition body (x : var) (s : stmt) : tm :=
  Let (pv x) (Ref (Var "v")) (Let "k" (Fn "_" unit_) (tr true s)).
(** The module of the methods. *)
Fixpoint tab (M : table) : tm :=
  match M with [] => Mt | (m, (x, s)) :: M => Bind (mv m) (Fn "v" (body x s)) (tab M) end.
(** Make a cell with the value 0 for each global variable. *)
Fixpoint alloc (xs : list var) (e : tm) : tm :=
  match xs with [] => e | x :: xs => Let (pv x) (Ref Zer) (alloc xs e) end.
(** The term for a program. *)
Definition trp (P : prog) : tm :=
  alloc (vars P) (Let "M" (Link (Bind "M" (tab (methods P)) Mt) (Var "M"))
    (Let "k" (Fn "_" unit_) (tr true (main P)))).
