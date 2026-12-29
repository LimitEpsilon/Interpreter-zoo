(** * The source language of the comparison

    A language with loops, shared variables, a parallel composition, atomic statements,
    guards and calls of methods. Its semantics has 2 levels:

    - The local level runs 1 statement up to the next marker. It gives a trace and the
      rest of the statement.
    - The global level puts these traces together.

    [Rules.v] gives the same semantics as relations, in the usual form of rules.

    ** Main definitions

    - [stmt]: the statements. [prog]: a program with its variables and its methods.
    - [trace]: a list of states and events. [chop]: the composition of 2 traces.
    - [leaves s]: the number of active parts of [s]. An active part is a statement inside
      [s] that can make the next step.
    - [lval j σ s]: the local level. The active part number [j] of [s] makes 1 step in the
      state [σ]. The result has a trace and the rest of the statement.
    - [label]: the choice of a step. The step runs an active part, or it starts a method.
    - [gstep M l c]: the global level.
      The configuration after the step with the label [l].
    - [lrun P ls n]: the configuration after [n] steps. The labels are an infinite
      sequence [ls], and the run uses the first [n] labels.
    - [okP P]: the conditions on a program.

    ** Notes

    - An infinite run has a configuration [lrun P ls n] for each [n]. A run that stops has
      no configuration after its last step. So 1 definition is sufficient for finite and
      for infinite runs.
    - The pool of statements is a list. A label can select each position. So the order of
      the pool has no effect on the possible runs.
    - The values are natural numbers, and a subtraction stops at 0. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
Import ListNotations.

(** ** The language *)

(** The names of the variables and of the methods. *)
Definition var := string.
Definition mname := string.
(** Arithmetic terms, conditions and statements. [Co r s] runs [r] and [s] in parallel,
    and it ends when both end. [Atomic s] runs [s] without a switch. [Call m a] starts the
    method [m] and does not wait for its end. [Await b s] waits until [b] is true, and
    then it runs [s]. *)
Inductive aexp := AVar (x : var) | ANum (n : nat) | AAdd (a b : aexp) | ASub (a b : aexp).
Inductive bexp := BLe (a b : aexp) | BNot (b : bexp) | BAnd (b c : bexp).
Inductive stmt :=
  | Skip | Asgn (x : var) (a : aexp) | If (b : bexp) (s : stmt) | Semi (r s : stmt)
  | While (b : bexp) (s : stmt) | Co (r s : stmt) | Atomic (s : stmt)
  | Call (m : mname) (a : aexp) | Await (b : bexp) (s : stmt).

(** The methods, with the parameter and the body of each method. *)
Definition table := list (mname * (var * stmt)).
(** The parameter and the body of the method [m]. *)
Fixpoint meth (M : table) (m : mname) : option (var * stmt) :=
  match M with
  | [] => None | (m', p) :: M => if String.eqb m m' then Some p else meth M m
  end.
(** A program has global variables, methods and a main statement. *)
Record prog := { vars : list var; methods : table; main : stmt }.

(** Replace each variable [z] of a statement by [δ z]. The function [rn x y] replaces only
    the variable [x]. *)
Definition rn (x y : var) (z : var) : var := if String.eqb x z then y else z.
Fixpoint aren (δ : var → var) (a : aexp) : aexp :=
  match a with
  | AVar x => AVar (δ x) | ANum n => ANum n | AAdd a b => AAdd (aren δ a) (aren δ b)
  | ASub a b => ASub (aren δ a) (aren δ b)
  end.
Fixpoint bren (δ : var → var) (b : bexp) : bexp :=
  match b with
  | BLe a b => BLe (aren δ a) (aren δ b) | BNot b => BNot (bren δ b)
  | BAnd b c => BAnd (bren δ b) (bren δ c)
  end.
Fixpoint ren (δ : var → var) (s : stmt) : stmt :=
  match s with
  | Skip => Skip | Asgn x a => Asgn (δ x) (aren δ a) | If b s => If (bren δ b) (ren δ s)
  | Semi r s => Semi (ren δ r) (ren δ s) | While b s => While (bren δ b) (ren δ s)
  | Co r s => Co (ren δ r) (ren δ s) | Atomic s => Atomic (ren δ s)
  | Call m a => Call m (aren δ a) | Await b s => Await (bren δ b) (ren δ s)
  end.

(** ** States and traces *)

(** A state gives a value to some variables. *)
Definition state := var → option nat.
(** The state without variables, a write, and a read. *)
Definition none : state := fun _ => None.
Definition put (σ : state) (x : var) (v : nat) : state :=
  fun y => if String.eqb x y then Some v else σ y.
Definition look (σ : state) (x : var) : nat := match σ x with Some v => v | None => 0 end.
(** The value of a term and of a condition. *)
Fixpoint aval (σ : state) (a : aexp) : nat :=
  match a with
  | AVar x => look σ x | ANum n => n | AAdd a b => aval σ a + aval σ b
  | ASub a b => aval σ a - aval σ b
  end.
Fixpoint bval (σ : state) (b : bexp) : bool :=
  match b with
  | BLe a b => aval σ a <=? aval σ b | BNot b => negb (bval σ b)
  | BAnd b c => bval σ b && bval σ c
  end.

(** An element of a trace is a state, a call of a method, or the start of a method. The 2
    events have the name of the method and the value of its parameter. *)
Inductive item := St (σ : state) | InvE (m : mname) (v : nat)
  | InvR (m : mname) (v : nat).
Definition trace := list item.
(** The last state of a trace. The state [σ] is for a trace without states. *)
Definition last_st (σ : state) (τ : trace) : state :=
  fold_left (fun σ i => match i with St σ => σ | _ => σ end) τ σ.
Definition cur (sh : trace) : state := last_st none sh.
(** Put a trace after the trace [sh]. The first state of [τ] is the last state of [sh],
    and the result has this state 1 time. *)
Definition chop (sh τ : trace) : trace := sh ++ tl τ.
(** The calls of a trace, and the methods that start. *)
Definition calls (τ : trace) : list (mname * nat) :=
  flat_map (fun i => match i with InvE m v => [(m, v)] | _ => [] end) τ.
Definition acts (τ : trace) : list (mname * nat) :=
  flat_map (fun i => match i with InvR m v => [(m, v)] | _ => [] end) τ.
(** How many times a list has the call [p]. *)
Definition number (p : mname * nat) (l : list (mname * nat)) : nat :=
  List.length (filter (fun q => String.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q)) l).

(** ** The local level *)

(** The sequence and the parallel composition of a rest with a statement. The rest [None]
    is a statement that is done. *)
Definition semi (k : option stmt) (s : stmt) : stmt :=
  match k with None => s | Some r => Semi r s end.
Definition co (k l : option stmt) : option stmt :=
  match k, l with None, l => l | k, None => k | Some r, Some s => Some (Co r s) end.

(** The trace of an atomic statement with the body [s]. A loop, a parallel composition and
    a guard have no trace. *)
Fixpoint atom (σ : state) (s : stmt) : option trace :=
  match s with
  | Skip => Some [St σ] | Asgn x a => Some [St σ; St (put σ x (aval σ a))]
  | If b s => if bval σ b then atom σ s else Some [St σ]
  | Semi r s =>
    match atom σ r with
    | Some τ => option_map (chop τ) (atom (last_st σ τ) s) | None => None
    end
  | Call m a => Some [St σ; InvE m (aval σ a); St σ]
  | Atomic s => atom σ s | While _ _ | Co _ _ | Await _ _ => None
  end.

(** The number of active parts of [s]. *)
Fixpoint leaves (s : stmt) : nat :=
  match s with Semi r _ => leaves r | Co r s => leaves r + leaves s | _ => 1 end.
(** The step of a statement that is an active part. *)
Definition lval1 (σ : state) (s : stmt) : option (trace * option stmt) :=
  match s with
  | Skip => Some ([St σ], None)
  | Asgn x a => Some ([St σ; St (put σ x (aval σ a))], None)
  | If b s => Some ([St σ], if bval σ b then Some s else None)
  | While b r => Some ([St σ], if bval σ b then Some (Semi r s) else None)
  | Atomic s => option_map (fun τ => (τ, None)) (atom σ s)
  | Call m a => Some ([St σ; InvE m (aval σ a); St σ], None)
  | Await b r => Some ([St σ], Some (if bval σ b then r else s))
  | Semi _ _ | Co _ _ => None
  end.
(** The step of the active part number [j] of [s] in the state [σ]. *)
Fixpoint lval (j : nat) (σ : state) (s : stmt) : option (trace * option stmt) :=
  match s with
  | Semi r s => option_map (fun p => (fst p, Some (semi (snd p) s))) (lval j σ r)
  | Co r s =>
    if j <? leaves r then option_map (fun p => (fst p, co (snd p) (Some s))) (lval j σ r)
    else option_map (fun p => (fst p, co (Some r) (snd p))) (lval (j - leaves r) σ s)
  | _ => match j with 0 => lval1 σ s | _ => None end
  end.

(** ** The global level *)

(** A trace with a pool of statements. *)
Definition config := (trace * list stmt)%type.
(** The step [Run j] is a step of the active part number [j] of the pool. The step
    [Start m v y] starts the method [m] for a call with the value [v]. The parameter gets
    the name [y]. *)
Inductive label := Run (j : nat) | Start (m : mname) (v : nat) (y : var).
Definition olist {A} (o : option A) : list A :=
  match o with
  | Some a => [a] | None => []
  end.
(** The number of active parts of a pool. *)
Definition width (q : list stmt) : nat := fold_right (fun s n => leaves s + n) 0 q.
(** The step of the active part number [j] of the pool [q]. *)
Fixpoint pick (j : nat) (σ : state) (q : list stmt) : option (trace * list stmt) :=
  match q with
  | [] => None
  | s :: q =>
    if j <? leaves s then option_map (fun p => (fst p, olist (snd p) ++ q)) (lval j σ s)
    else option_map (fun p => (fst p, s :: snd p)) (pick (j - leaves s) σ q)
  end.
(** The configuration after the step [l]. A method can start only when a call of this
    method has no start. The name of the parameter must be fresh. *)
Definition gstep (M : table) (l : label) (c : config) : option config :=
  let (sh, q) := c in let σ := cur sh in
  match l with
  | Run j => option_map (fun p => (chop sh (fst p), snd p)) (pick j σ q)
  | Start m v y =>
    match meth M m, σ y with
    | Some (x, s), None =>
      if number (m, v) (acts sh) <? number (m, v) (calls sh) then
        Some (chop sh [St σ; InvR m v; St σ; St (put σ y v)], q ++ [ren (rn x y) s])
      else None
    | _, _ => None
    end
  end.

(** The start state. Each global variable has the value 0. *)
Definition zero (xs : list var) : state :=
  fun x => if existsb (String.eqb x) xs then Some 0 else None.
Definition lstart (P : prog) : config := ([St (zero (vars P))], [main P]).
(** The configuration after the first [n] steps with the labels [ls]. *)
Fixpoint lrun (P : prog) (ls : nat → label) (n : nat) : option config :=
  match n with
  | 0 => Some (lstart P)
  | S n => match lrun P ls n with
    | Some c => gstep (methods P) (ls n) c | None => None end
  end.
(** The configuration has no step left. The pool is empty, and each call has its start. *)
Definition over (c : config) : Prop :=
  snd c = [] ∧ ∀ p, number p (calls (fst c)) = number p (acts (fst c)).

(** ** The conditions on a program *)

(** The variables of a term and of a condition. *)
Fixpoint avars (a : aexp) : list var :=
  match a with
  | AVar x => [x] | ANum _ => [] | AAdd a b | ASub a b => avars a ++ avars b
  end.
Fixpoint bvars (b : bexp) : list var :=
  match b with BLe a b => avars a ++ avars b | BNot b => bvars b
  | BAnd b c => bvars b ++ bvars c end.
(** The body of an atomic statement has no loop, no parallel composition and no guard. *)
Fixpoint okB (s : stmt) : Prop :=
  match s with
  | While _ _ | Co _ _ | Await _ _ => False | Semi r s => okB r ∧ okB s
  | If _ s | Atomic s => okB s | Skip | Asgn _ _ | Call _ _ => True
  end.
(** The statement has only the variables [X], and each call has a method in [M]. *)
Fixpoint okS (M : table) (X : list var) (s : stmt) : Prop :=
  match s with
  | Skip => True | Asgn x a => In x X ∧ incl (avars a) X
  | If b s | While b s | Await b s => incl (bvars b) X ∧ okS M X s
  | Semi r s | Co r s => okS M X r ∧ okS M X s | Atomic s => okB s ∧ okS M X s
  | Call m a => meth M m ≠ None ∧ incl (avars a) X
  end.
(** The global variables have different names. The main statement has only these
    variables. A method also has its parameter. *)
Record okP (P : prog) : Prop := {
  op_nd : NoDup (vars P); op_main : okS (methods P) (vars P) (main P);
  op_meth : ∀ m x s, meth (methods P) m = Some (x, s) → okS (methods P) (x :: vars P) s }.

(** ** Facts about traces *)

(** The last state and the events of a composition. *)
Lemma last_app τ1 : ∀ σ τ2, last_st σ (τ1 ++ τ2) = last_st (last_st σ τ1) τ2.
Proof. intros. apply fold_left_app. Qed.
Lemma calls_chop σ τ1 τ2 : τ2 = St σ :: tl τ2 → calls (chop τ1 τ2) = calls τ1 ++ calls τ2.
Proof. intros ->. unfold chop, calls. rewrite flat_map_app. reflexivity. Qed.
Lemma acts_chop σ τ1 τ2 : τ2 = St σ :: tl τ2 → acts (chop τ1 τ2) = acts τ1 ++ acts τ2.
Proof. intros ->. unfold chop, acts. rewrite flat_map_app. reflexivity. Qed.
Lemma last_chop σ0 τ1 τ2 : τ2 = St (last_st σ0 τ1) :: tl τ2 →
  last_st σ0 (chop τ1 τ2) = last_st (last_st σ0 τ1) τ2.
Proof. intros E. unfold chop. rewrite last_app. rewrite E at 2. reflexivity. Qed.
Lemma cur_chop sh τ : τ = St (cur sh) :: tl τ → cur (chop sh τ) = last_st (cur sh) τ.
Proof. apply last_chop. Qed.

(** The number of calls in a list. *)
Lemma number_app p l l' : number p (l ++ l') = number p l + number p l'.
Proof. unfold number. rewrite filter_app, length_app. reflexivity. Qed.
Lemma number_in p l : 0 < number p l ↔ In p l.
Proof.
  unfold number. destruct p as [m v]. induction l as [|[m' v'] l IH]; simpl; [lia|].
  destruct (String.eqb_spec m m') as [->|N], (Nat.eqb_spec v v') as [->|N']; simpl;
    rewrite ?IH; split; auto; try lia; intros [[=]|H]; auto; congruence.
Qed.

(** ** Facts about active parts *)

(** Each statement has an active part. *)
Lemma leaves_pos s : 0 < leaves s.
Proof. induction s; simpl; lia. Qed.
(** The active parts of 2 pools. *)
Lemma width_app q q' : width (q ++ q') = width q + width q'.
Proof. induction q as [|s q IH]; simpl; [reflexivity|]. rewrite IH. lia. Qed.
(** A step needs an active part of the statement or of the pool. *)
Lemma lval_lt σ s : ∀ j p, lval j σ s = Some p → j < leaves s.
Proof.
  induction s; intros j p; cbn [lval leaves];
    try (destruct j; [intros _; lia|discriminate]).
  - destruct (lval j σ s1) eqn:E; [|discriminate]. intros _. eauto.
  - destruct (Nat.ltb_spec j (leaves s1)); [lia|].
    destruct (lval _ σ s2) eqn:E; [|discriminate]. intros _. apply IHs2 in E. lia.
Qed.
Lemma pick_lt σ q : ∀ j p, pick j σ q = Some p → j < width q.
Proof.
  induction q as [|s q IH]; intros j p; cbn [pick]; [discriminate|]. simpl.
  destruct (Nat.ltb_spec j (leaves s)); [lia|].
  destruct (pick _ σ q) eqn:E; [|discriminate]. intros _. apply IH in E. lia.
Qed.
