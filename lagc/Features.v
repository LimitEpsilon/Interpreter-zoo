(** * The features that the theorems exclude

    The theorems exclude some features of LAGC: a parallel composition or a guard in an
    atomic statement, local memory, input, and messages. This file gives the rules of LAGC
    for them and a translation into the language of [state/]. It computes all results of
    small programs on the 2 sides. This is a test, and it is not a proof.

    ** Main definitions

    - [xstmt]: the statements.
    - [steps V c s]: all results of 1 step of [s] in the configuration [c].
      The values [V] are the possible inputs.
    - [source]: all results of a program.
    - [xtr], [body_]: the terms for a statement and for the body of an atomic statement.
    - [target]: all results of the translation, for each schedule and for each answer of
      the oracle.

    ** Main results

    - [co_in_atomic], [await_in_atomic], [local_memory], [input], [messages]: the 2 sides
      have the same results. The order in a list of results has no meaning.
    - [blocked], [no_message]: no run ends on the 2 sides.

    ** Notes

    - The oracle selects the order of the steps in an atomic statement, the value of an
      input and the message that a receive takes.
    - A step that is not possible becomes a turn without a result. A match without a
      branch for false gives such a turn.
    - LAGC gives the order of the messages as a condition on the trace. The translation
      has a cell with the messages that no receive took. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Resume Exec Schedule.
From Lagc Require Import Source Translate Examples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The rules *)

(** [XLocal x s] is the block [{ x; s }]. [XSend c a] sends a message on the channel [c],
    and [XRecv c x] receives 1 message. *)
Inductive xstmt :=
  | XSkip | XAsgn (x : var) (a : aexp) | XIf (b : bexp) (s : xstmt) | XSemi (r s : xstmt)
  | XCo (r s : xstmt) | XAtomic (s : xstmt) | XAwait (b : bexp) (s : xstmt)
  | XLocal (x : var) (s : xstmt) | XInput (x : var)
  | XSend (c : string) (a : aexp) | XRecv (c : string) (x : var).
(** Replace the variables, and join a rest with a statement. *)
Fixpoint xren (δ : var → var) (s : xstmt) : xstmt :=
  match s with
  | XSkip => XSkip | XAsgn x a => XAsgn (δ x) (aren δ a)
  | XIf b s => XIf (bren δ b) (xren δ s) | XSemi r s => XSemi (xren δ r) (xren δ s)
  | XCo r s => XCo (xren δ r) (xren δ s) | XAtomic s => XAtomic (xren δ s)
  | XAwait b s => XAwait (bren δ b) (xren δ s)
  | XLocal x s => XLocal x (xren (fun z => if String.eqb z x then z else δ z) s)
  | XInput x => XInput (δ x) | XSend c a => XSend c (aren δ a)
  | XRecv c x => XRecv c (δ x)
  end.
Definition xsemi (k : option xstmt) (s : xstmt) : xstmt :=
  match k with None => s | Some r => XSemi r s end.
Definition xco (k l : option xstmt) : option xstmt :=
  match k, l with None, l => l | k, None => k | Some r, Some s => Some (XCo r s) end.

(** The events of a trace. A message has a channel and a value. *)
Inductive event := Sent (c : string) (v : nat) | Received (c : string) (v : nat).
(** A message can be received when it was sent more times than it was received. *)
Definition count_ (f : event → option (string * nat)) (c : string) (v : nat)
  (h : list event) : nat :=
  List.length (filter (fun e => match f e with
    | Some (d, w) => String.eqb c d && Nat.eqb v w | None => false end) h).
Definition may_receive (c : string) (v : nat) (h : list event) : bool :=
  Nat.ltb
    (count_ (fun e => match e with Received c v => Some (c, v) | _ => None end) c v h)
    (count_ (fun e => match e with Sent c v => Some (c, v) | _ => None end) c v h).

(** The last state, how many fresh names exist, and the events. *)
Definition xconfig := (state * nat * list event)%type.
Fixpoint primes (n : nat) : string :=
  match n with 0 => "'" | S n => String.append "'" (primes n) end.
(** All results of 1 step. The fuel [f] is for the steps in an atomic statement. *)
Fixpoint steps (f : nat) (V : list nat) (c : xconfig) (s : xstmt) :
  list (xconfig * option xstmt) :=
  match f with
  | 0 => []
  | S f =>
    let '(σ, g, h) := c in
    match s with
    | XSkip => [(c, None)] | XAsgn x a => [((put σ x (aval σ a), g, h), None)]
    | XIf b s => [(c, if bval σ b then Some s else None)]
    | XAwait b r => [(c, Some (if bval σ b then r else s))]
    | XSemi r s => map (fun p => (fst p, Some (xsemi (snd p) s))) (steps f V c r)
    | XCo r s => map (fun p => (fst p, xco (snd p) (Some s))) (steps f V c r) ++
        map (fun p => (fst p, xco (Some r) (snd p))) (steps f V c s)
    | XAtomic s => flat_map (fun p => match snd p with
        | None => [p] | Some s' => steps f V (fst p) (XAtomic s') end) (steps f V c s)
    | XLocal x s => let y := String.append x (primes g) in
        [((put σ y 0, S g, h), Some (xren (rn x y) s))]
    | XInput x => map (fun v => ((put σ x v, g, h), None)) V
    | XSend d a => [((σ, g, h ++ [Sent d (aval σ a)]), None)]
    | XRecv d x => flat_map (fun v => if may_receive d v h
        then [((put σ x v, g, h ++ [Received d v]), None)] else []) (seq 0 10)
    end
  end.
(** The values of the variables [xs] at the end of each run with at most [k] steps. *)
Fixpoint source_from (k : nat) (V : list nat) (xs : list var) (c : xconfig)
  (s : option xstmt) : list (list nat) :=
  match s, k with
  | None, _ => [map (look (fst (fst c))) xs] | _, 0 => []
  | Some s, S k => fold_right join_in []
      (map (fun p => source_from k V xs (fst p) (snd p)) (steps 12 V c s))
  end.
Definition source (k : nat) (V : list nat) (xs : list var) (s : xstmt) :
  list (list nat) := source_from k V xs (zero xs, 0, []) (Some s).

(** ** The translation *)

(** Go on with [k] when [e] is true. When [e] is false, the turn has no result. *)
Definition assume (e k : tm) : tm := Case e (brcons "true" [] k brnil).
(** The oracle selects 1 term. *)
Fixpoint choose (l : list tm) : tm :=
  match l with [] => Var "stuck" | [e] => e | e :: l => Cond Flip e (choose l) end.
(** The oracle selects a number. *)
Definition any_number : tm :=
  App (Rec "f" "n" (Cond Flip (App (Var "f") (Suc (Var "n"))) (Var "n"))) Zer.
(** Lists and pairs. The terms add an element at the end, and take 1 element. *)
Definition two (c : string) (a b : tm) : tm := Cstr c (tcons a (tcons b tnil)).
Definition add_last : tm := Rec "f" "l" (Fn "v" (Case (Var "l")
  (brcons "nil" [] (two "cons" (Var "v") (C0 "nil"))
  (brcons "cons" ["h"; "t"]
    (two "cons" (Var "h") (call2 (Var "f") (Var "t") (Var "v"))) brnil)))).
Definition take_one : tm := Rec "f" "l" (Case (Var "l")
  (brcons "cons" ["h"; "t"] (Cond Flip (two "pair" (Var "h") (Var "t"))
    (Case (App (Var "f") (Var "t")) (brcons "pair" ["a"; "r"]
      (two "pair" (Var "a") (two "cons" (Var "h") (Var "r"))) brnil))) brnil)).
(** The cell of a channel, a send and a receive. *)
Definition cv (c : string) : string := String.append "c" c.
Definition send (c : string) (a : aexp) : tm :=
  Let "v" (tra a) (Put (Var (cv c)) (call2 add_last (Get (Var (cv c))) (Var "v"))).
Definition recv (c : string) (x : var) : tm :=
  Case (App take_one (Get (Var (cv c)))) (brcons "pair" ["a"; "r"]
    (Seq (Put (Var (cv c)) (Var "r")) (Put (Var (pv x)) (Var "a"))) brnil).

(** The number of active parts. *)
Fixpoint xleaves (s : xstmt) : nat :=
  match s with XSemi r _ => xleaves r | XCo r s => xleaves r + xleaves s | _ => 1 end.
Fixpoint xsize (s : xstmt) : nat :=
  match s with
  | XIf _ s | XAtomic s | XAwait _ s | XLocal _ s => S (xsize s)
  | XSemi r s | XCo r s => S (xsize r + xsize s) | _ => 1
  end.
(** The step of the active part number [j] in an atomic statement. The term [K k] is for
    the rest [k], and [B] is for an atomic statement inside. *)
Fixpoint act (B : xstmt → tm) (j : nat) (s : xstmt) (K : option xstmt → tm) : tm :=
  match s with
  | XSkip => K None | XAsgn x a => Seq (Put (Var (pv x)) (tra a)) (K None)
  | XIf b s => Cond (trb b) (K (Some s)) (K None)
  | XAwait b s => assume (trb b) (K (Some s)) | XAtomic s => Seq (B s) (K None)
  | XSemi r s => act B j r (fun k => K (Some (xsemi k s)))
  | XCo r s => if Nat.ltb j (xleaves r) then act B j r (fun k => K (xco k (Some s)))
      else act B (j - xleaves r) s (fun k => K (xco (Some r) k))
  | XInput x => Seq (Put (Var (pv x)) any_number) (K None)
  | XSend c a => Seq (send c a) (K None) | XRecv c x => Seq (recv c x) (K None)
  | XLocal _ _ => Var "stuck"
  end.
(** The body of an atomic statement with at most [n] steps. The term has no yield. *)
Fixpoint body_ (n : nat) (s : xstmt) : tm :=
  match n with
  | 0 => Var "stuck"
  | S n => choose (map (fun j => act (body_ n) j s (fun k =>
      match k with None => unit_ | Some s => body_ n s end)) (seq 0 (xleaves s)))
  end.
(** The term for a statement, as [tr] in [Translate.v]. *)
Fixpoint xtr (c : bool) (s : xstmt) : tm :=
  match s with
  | XSemi r s => Let "k" (Fn "_" (xtr true s)) (xtr c r)
  | XCo r s =>
    Let "j" (Ref tt_) (Let "k" (Fn "_" join) (Seq (xtr false s) (xtr c r)))
  | XSkip => wait c go | XAsgn x a => wait c (Seq (Put (Var (pv x)) (tra a)) go)
  | XIf b s => wait c (Cond (trb b) (xtr true s) go)
  | XAtomic s => wait c (Seq (body_ (xsize s) s) go)
  | XAwait b s => wait c (App (Rec "w" "_" (Cond (trb b) (xtr true s) again)) unit_)
  | XLocal x s => wait c (Let (pv x) (Ref Zer) (xtr true s))
  | XInput x => wait c (Seq (Put (Var (pv x)) any_number) go)
  | XSend d a => wait c (Seq (send d a) go) | XRecv d x => wait c (Seq (recv d x) go)
  end.
(** Make the cells of the channels. *)
Fixpoint channels (cs : list string) (e : tm) : tm :=
  match cs with [] => e | c :: cs => Let (cv c) (Ref (C0 "nil")) (channels cs e) end.
(** All lists with [b] answers of the oracle. *)
Fixpoint answers (b : nat) : list (list bool) :=
  match b with
  | 0 => [[]] | S b => flat_map (fun l => [true :: l; false :: l]) (answers b)
  end.
(** The values of the variables [xs] at the end of each run with at most [k] turns. The
    oracle has [b] answers, and each later answer is false. *)
Definition target (k b : nat) (xs : list var) (cs : list string) (s : xstmt) :
  list (list nat) :=
  let e := alloc xs (channels cs (Let "k" (Fn "_" unit_) (xtr true s))) in
  fold_right join_in [] (map (fun l => ends (rstep 30) (fun c => Some (rsee c)) k
    {| vars := xs; methods := []; main := Skip |} (rinit e (fun i => nth i l false)))
    (answers b)).

(** ** Programs *)

Notation Z := (AVar "z").
Notation Two := (ANum 2).
Definition xyz : list var := ["x"; "y"; "z"].

(** [co atomic(co x := 1 || x := 2 oc; y := x) || x := 3 oc]. The result [y = 3] is not
    possible. *)
Definition co_atomic : xstmt := XCo (XAtomic (XSemi (XCo (XAsgn "x" One) (XAsgn "x" Two))
  (XAsgn "y" X))) (XAsgn "x" (ANum 3)).
Example co_in_atomic :
  source 8 [] xyz co_atomic = [[3; 2; 0]; [3; 1; 0]; [2; 2; 0]; [1; 1; 0]] ∧
  target 6 2 xyz [] co_atomic = [[3; 2; 0]; [2; 2; 0]; [3; 1; 0]; [1; 1; 0]].
Proof. vm_compute. auto. Qed.
(** [co atomic(x := 5; await y >= 1 { z := x }) || x := 2; y := x oc]. The atomic
    statement has no step before the write of [y]. So [y] cannot be 5. *)
Definition await_atomic : xstmt := XCo (XAtomic (XSemi (XAsgn "x" (ANum 5))
  (XAwait (BLe One Y) (XAsgn "z" X)))) (XSemi (XAsgn "x" Two) (XAsgn "y" X)).
Example await_in_atomic : source 8 [] xyz await_atomic = [[5; 2; 5]] ∧
  target 7 0 xyz [] await_atomic = [[5; 2; 5]].
Proof. vm_compute. auto. Qed.
(** [atomic(await y >= 1 { skip })]. The guard is never true. *)
Example blocked : let s := XAtomic (XAwait (BLe One Y) XSkip) in
  source 8 [] xyz s = [] ∧ target 6 1 xyz [] s = [].
Proof. vm_compute. auto. Qed.
(** [co { x; x := 1; y := x } || { x; x := 2; z := x } oc]. Each branch has its own [x].
    *)
Definition locals : xstmt := XCo (XLocal "x" (XSemi (XAsgn "x" One) (XAsgn "y" X)))
  (XLocal "x" (XSemi (XAsgn "x" Two) (XAsgn "z" X))).
Example local_memory :
  source 8 [] xyz locals = [[0; 1; 2]] ∧ target 9 0 xyz [] locals = [[0; 1; 2]].
Proof. vm_compute. auto. Qed.
(** [input(x); if x >= 2 { y := 1 }], for the inputs from 0 to 3. *)
Definition ask : xstmt := XSemi (XInput "x") (XIf (BLe Two X) (XAsgn "y" One)).
Example input :
  source 8 [0; 1; 2; 3] xyz ask = [[0; 0; 0]; [1; 0; 0]; [2; 1; 0]; [3; 1; 0]] ∧
  target 6 3 xyz [] ask = [[3; 1; 0]; [2; 1; 0]; [1; 0; 0]; [0; 0; 0]].
Proof. vm_compute. auto. Qed.
(** 2 sends in parallel with 2 receives. The messages arrive in each order. *)
Definition two_messages : xstmt := XCo (XCo (XSend "c" One) (XSend "c" Two))
  (XSemi (XRecv "c" "x") (XRecv "c" "y")).
Example messages : source 8 [] xyz two_messages = [[1; 2; 0]; [2; 1; 0]] ∧
  target 7 3 xyz ["c"] two_messages = [[1; 2; 0]; [2; 1; 0]].
Proof. vm_compute. auto. Qed.
(** 1 send in parallel with 2 receives. The second receive has no step. *)
Example no_message :
  let s := XCo (XSend "c" One) (XSemi (XRecv "c" "x") (XRecv "c" "y")) in
  source 8 [] xyz s = [] ∧ target 7 2 xyz ["c"] s = [].
Proof. vm_compute. auto. Qed.
