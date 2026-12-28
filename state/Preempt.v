(** * Preemption

    In this language a thread switches only at a yield. This file translates a term so
    that another thread can run between 2 memory operations. The translation puts a yield
    immediately before each read and each write of a cell. The semantics does not change.

    ** Main definitions

    - [quiet K e]: a run of [e] does no read, no write, no call and no yield.
    - [pre K e]: the translation of [e]. The list [K] has the variables that are in cells.
    - [preempt e]: the translation of a term without such variables.
    - [Atomic]: a module with the function [update]. This function reads and writes a cell
      in 1 step.

    ** Notes

    - Threads communicate only through cells. So a yield at another place gives no other
      result. An allocation needs no yield, because no other thread has its address.
    - A yield in the right side of [x = e1; e2] shows the dead anchor to other threads,
      because [x] has no value at this time. So the translation computes [e1] before the
      binding when [e1] is not quiet. A quiet term cannot stop, and it stays in the
      binding. So no yield runs in a binding of the result.
    - When [x] occurs in such an [e1], the value of [x] goes to a cell [c]. A read of [x]
      in [e1] waits until [c] has the value.
    - The translation of a link is the link of the translations. So it applies to each
      module separately. A module without a translation can have atomic functions, as
      [Atomic] has. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax.
Import ListNotations.
Local Open Scope string_scope.

(** ** The names of a term *)

(** The variable [x] is in the list [xs]. *)
Definition binds (x : var) (xs : list var) : bool := existsb (String.eqb x) xs.

(** The variable [x] occurs free in the term [e]. The right part of a link reads only the
    module, so it has no free variable. *)
Fixpoint occurs (x : var) (e : tm) : bool :=
  match e with
  | Var y => String.eqb x y | Fn y e => negb (String.eqb x y) && occurs x e
  | App e1 e2 | Put e1 e2 => occurs x e1 || occurs x e2
  | Bind y e1 e2 => negb (String.eqb x y) && (occurs x e1 || occurs x e2)
  | Link e _ | Ref e | Get e | Fork e => occurs x e
  | Cstr _ es => occurs_list x es | Case e bs => occurs x e || occurs_brs x bs
  | Mt | Flip | Yield => false
  end
with occurs_list (x : var) (es : tms) : bool :=
  match es with tnil => false | tcons e es => occurs x e || occurs_list x es end
with occurs_brs (x : var) (bs : branches) : bool :=
  match bs with
  | brnil => false
  | brcons _ xs e bs => negb (binds x xs) && occurs x e || occurs_brs x bs
  end.

(** The length of the longest name in a term. *)
Fixpoint width (e : tm) : nat :=
  match e with
  | Var x => String.length x | Fn x e => Nat.max (String.length x) (width e)
  | App e1 e2 | Link e1 e2 | Put e1 e2 => Nat.max (width e1) (width e2)
  | Bind x e1 e2 => Nat.max (String.length x) (Nat.max (width e1) (width e2))
  | Cstr _ es => width_list es | Case e bs => Nat.max (width e) (width_brs bs)
  | Ref e | Get e | Fork e => width e | Mt | Flip | Yield => 0
  end
with width_list (es : tms) : nat :=
  match es with tnil => 0 | tcons e es => Nat.max (width e) (width_list es) end
with width_brs (bs : branches) : nat :=
  match bs with
  | brnil => 0
  | brcons _ xs e bs =>
    Nat.max (list_max (map String.length xs)) (Nat.max (width e) (width_brs bs))
  end.

(** A name with [n + 1] letters. *)
Fixpoint name (n : nat) : var := match n with 0 => "c" | S n => "c" ++ name n end.

(** ** The variables in cells *)

(** A list of variables. Each variable has the name of its cell. *)
Definition knots := list (var * var).

(** The name of the cell of [x]. *)
Fixpoint cell_of (K : knots) (x : var) : option var :=
  match K with
  | [] => None | (y, c) :: K => if String.eqb x y then Some c else cell_of K x
  end.

(** Remove the variables [xs]. *)
Definition drops (xs : list var) (K : knots) : knots :=
  filter (fun p => negb (binds (fst p) xs)) K.

(** A name for a cell. It is longer than each name of [e] and each cell name of [K]. *)
Definition fresh (K : knots) (e : tm) : var :=
  name (Nat.max (width e) (list_max (map (fun p => String.length (snd p)) K))).

(** ** The translation *)

(** A run of [e] does no read, no write, no call and no yield. So it cannot stop. The body
    of a function does not count, because the run of the function does not enter it. A
    variable in a cell is a read. *)
Fixpoint quiet (K : knots) (e : tm) : bool :=
  match e with
  | Var x => match cell_of K x with None => true | Some _ => false end
  | Fn _ _ | Mt | Flip => true | App _ _ | Get _ | Put _ _ | Yield => false
  | Link e1 e2 => quiet K e1 && quiet [] e2 | Ref e | Fork e => quiet K e
  | Bind x e1 e2 => quiet (drops [x] K) e1 && quiet (drops [x] K) e2
  | Cstr _ es => quiet_list K es | Case e bs => quiet K e && quiet_brs K bs
  end
with quiet_list (K : knots) (es : tms) : bool :=
  match es with tnil => true | tcons e es => quiet K e && quiet_list K es end
with quiet_brs (K : knots) (bs : branches) : bool :=
  match bs with
  | brnil => true | brcons _ xs e bs => quiet (drops xs K) e && quiet_brs K bs
  end.

(** A read with a yield immediately before it. The operand is a value. *)
Definition get_y : tm := Fn "a" (Seq Yield (Get (Var "a"))).
(** The same for a write. *)
Definition put_y : tm := Fn "a" (Fn "v" (Seq Yield (Put (Var "a") (Var "v")))).

(** Wait until the cell [c] has a value [some v], and give [v]. *)
Definition wait (c : var) : tm :=
  App (Link (Bind "w" (Fn "c" (Seq Yield (Case (Get (Var "c"))
    (brcons "none" [] (App (Var "w") (Var "c"))
      (brcons "some" ["v"] (Var "v") brnil))))) Mt) (Var "w")) (Var c).

(** Write the value of [e] to the cell [c], and give this value. The write needs no yield.
    A thread that reads the cell before the write only waits. *)
Definition fill (c : var) (e : tm) : tm :=
  Case (Put (Var c) (Cstr "some" (tcons e tnil))) (brcons "some" ["v"] (Var "v") brnil).

(** The binding [x = e1; e2], where the run of [e1] is before the binding. *)
Definition late (c x : var) (e1 e2 : tm) : tm := Let c e1 (Bind x (Var c) e2).

(** Put a yield immediately before each read and each write. *)
Fixpoint pre (K : knots) (e : tm) : tm :=
  match e with
  | Var x => match cell_of K x with None => e | Some c => wait c end
  | Get e => App get_y (pre K e)
  | Put e1 e2 => App (App put_y (pre K e1)) (pre K e2)
  | Bind x e1 e2 =>
    let K := drops [x] K in let c := fresh K e in
    if quiet K e1 then Bind x (pre K e1) (pre K e2)
    else if occurs x e1 then
      Let c (Ref (C0 "none")) (late c x (fill c (pre ((x, c) :: K) e1)) (pre K e2))
    else late c x (pre K e1) (pre K e2)
  | Fn x e => Fn x (pre (drops [x] K) e) | App e1 e2 => App (pre K e1) (pre K e2)
  | Link e1 e2 => Link (pre K e1) (pre [] e2) | Ref e => Ref (pre K e)
  | Cstr c es => Cstr c (pre_list K es) | Case e bs => Case (pre K e) (pre_brs K bs)
  | Fork e => Fork (pre K e) | Mt | Flip | Yield => e
  end
with pre_list (K : knots) (es : tms) : tms :=
  match es with tnil => tnil | tcons e es => tcons (pre K e) (pre_list K es) end
with pre_brs (K : knots) (bs : branches) : branches :=
  match bs with
  | brnil => brnil
  | brcons c xs e bs => brcons c xs (pre (drops xs K) e) (pre_brs K bs)
  end.
Definition preempt (e : tm) : tm := pre [] e.

(** ** Atomic functions *)

(** The call [update r f] writes [f v] to the cell [r], where [v] is the value of the
    cell. It gives [v]. It is atomic when [f] does no memory operation. *)
Definition Atomic : tm :=
  Bind "update" (Fn "r" (Fn "f" (Seq Yield (Let "v" (Get (Var "r"))
    (Seq (Put (Var "r") (App (Var "f") (Var "v"))) (Var "v")))))) Mt.
