(** * Examples of the bound on the rank

    Each example analyzes the 2 parts of a program separately, and then it applies the
    abstract linking. The bound changes the result.

    ** Main definitions

    - [vals k e1 e2]: the values of the program [Link e1 e2] in the analysis with the
      bound [k].
    - [cell_of k e]: the first cell after the program [Link Cell e] in this analysis.

    ** Main results

    - [tag_ok]: the bound 1 gives a smaller result than the bound 0.
    - [own_ok]: a cell and a variable of the term with the bound 0.
    - [call_ok], [swap_ok], [writer_ok]: programs that need the bound 2 or the bound 3.
    - [same_result], [rank_only]: 2 terms have the same outcomes, but the bound 1 gives
      different abstract states for them.
    - [exact_call], [exact_swap]: without a bound, the abstract denotation of these 2
      terms is the denotation.
    - [size_ok], [size_open], [loop_ok]: functions that call themselves. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Interp Examples.
From Analysis Require Import Top Signature Framework Leaves Bound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The leaves of a trace. The trace [Bot] gives [None]. *)
Fixpoint leaves_of {A} (t : trace A) : list (option A) :=
  match t with
  | Bot => [None] | Ret a => [Some a] | Guard _ t => leaves_of t
  | Match _ bs => flat_map (fun b => leaves_of (snd b)) bs
  end.
(** The values of the linked program, with the fuel 8. *)
Definition vals (k : option nat) (e1 e2 : tm) : list (option vl) :=
  map (option_map fst) (leaves_of (apart k 8 (oracle []) e1 e2)).
(** The top value as a leaf. *)
Notation Top := (Some (vl_sh top)).
(** The constructor value without fields as a leaf. *)
Notation Val c := (Some (V0 c)).

(** ** A smaller result with the bound 1 *)

(** A module with a constructor value, and a client that selects a branch with it. *)
Definition Tag : tm := Bind "x" (C0 "A") Mt.
Definition tag_client : tm :=
  Case (Var "x") (brcons "A" [] (C0 "1") (brcons "B" [] (C0 "2") brnil)).
(** The rank of the variable [x] is 1. With the bound 0, the scrutinee is the top value
    and the 2 branches stay. With the bound 1, the linking selects 1 branch. *)
Example tag_ok : vals (Some 0) Tag tag_client = [Val "1"; Val "2"] ∧
  vals (Some 1) Tag tag_client = [Val "1"].
Proof. vm_compute. auto. Qed.
(** So each run of the linked program that has a result gives 1. *)
Example tag_result j r μ :
  ev j (Link Tag tag_client) rnil (mk [] 0 (oracle []) [] None) = Some (Done r μ) →
  ∃ rs, r = r_cstr "1" rs.
Proof.
  intros E.
  assert (leaves (has_con "1") (apart (Some 1) 8 (oracle []) Tag tag_client)) as L.
  { vm_compute. eexists. reflexivity. }
  destruct (apart_result _ _ _ _ _ _ j r μ L E) as (p & T & C).
  exact (tells_con _ _ _ _ _ T C).
Qed.

(** With the bound 0, the analysis keeps a cell that the term allocates. But each variable
    is the top value. This is also true for a variable that the term binds, because the
    analysis of the body comes before the linking. *)
Definition own : tm := Let "x" (Ref (C0 "1")) (Get (Var "x")).
Example own_ok : vals (Some 0) Mt (Get (Ref (C0 "1"))) = [Val "1"] ∧
  vals (Some 0) Mt own = [Top] ∧ vals (Some 2) Mt own = [Val "1"].
Proof. vm_compute. auto. Qed.

(** ** Programs that need a larger bound *)

(** A call of an unknown function has the rank 2. *)
Definition Const : tm := Bind "f" (Fn "z" (C0 "1")) Mt.
Definition call_client : tm := App (Var "f") (C0 "A").
Example call_ok : vals (Some 1) Const call_client = [Top] ∧
  vals (Some 2) Const call_client = [Val "1"].
Proof. vm_compute. auto. Qed.
(** A read of an unknown cell has the rank 2. The analysis then finds the aliases when it
    links. *)
Example swap_ok : vals (Some 1) Cells swap = [Top] ∧
  vals (Some 2) Cells swap = [Val "1"] ∧
  vals (Some 2) Alias swap = [Val "1"].
Proof. vm_compute. auto. Qed.
(** A read of a cell after an unknown call has the rank 3. *)
Example writer_ok : vals (Some 2) Writer unknown_call = [Top] ∧
  vals (Some 3) Writer unknown_call = [Val "2"].
Proof. vm_compute. auto. Qed.

(** ** 2 terms with the same outcomes *)

(** The read of a cell, and a write of the value that the cell has. *)
Definition read_x : tm := Get (Var "x").
Definition write_back : tm := Put (Var "x") (Get (Var "x")).
(** The interpreter gives the same outcomes for the 2 terms, in each environment and in
    each state. *)
Lemma same_result ρ μ o :
  (∃ k, ev k read_x ρ μ = Some o) ↔ (∃ k, ev k write_back ρ μ = Some o).
Proof.
  split; intros (k & E).
  - exists (S k). destruct k as [|[|k]]; try discriminate. simpl in *.
    destruct (rread "x" ρ) as [[]|]; try discriminate; simpl in *.
    destruct (nth_error (cells μ) _) eqn:C; try discriminate. simpl in *.
    rewrite C. simpl. now rewrite rupd_same.
  - exists k. destruct k as [|[|[|k]]]; try discriminate; simpl in *;
      destruct (rread "x" ρ) as [[]|]; try discriminate; simpl in *;
      destruct (nth_error (cells μ) _) eqn:C; try discriminate; simpl in *;
      rewrite C in E; simpl in E; now rewrite rupd_same in E.
Qed.
(** The state of the second term has a write of an unknown cell value, and this value has
    the rank 2. So the bound 1 loses the content of the cell only for the second term. The
    analysis is not a function of the outcomes of the interpreter. *)
Definition Cell : tm := Bind "x" (Ref (C0 "1")) Mt.
Definition cell_of (k : option nat) (e : tm) : list (option ans) :=
  map (option_map (fun p => look (snd p) (vl_ad 0)))
    (leaves_of (apart k 8 (oracle []) Cell e)).
Example rank_only : cell_of (Some 1) read_x = [Some (Known (V0 "1"))] ∧
  cell_of (Some 1) write_back = [Some (Known (vl_sh top))] ∧
  cell_of (Some 2) write_back = [Some (Known (V0 "1"))].
Proof. vm_compute. auto. Qed.

(** ** The abstract denotation of an open term *)

(** The term with the unknown call. With the bound 1, the guard for the function [g]
    stays. The call becomes an unknown demand, and the value and the state after it are
    the top value. *)
Example call_1 : den_in (bounded (Some 1) 6) unknown_call =
  Guard (vl_sh g_) (unknown (Ret (vl_sh top, st_ans top_c))).
Proof. vm_compute. reflexivity. Qed.
(** With the bound 2, the call and the state after it stay. The analysis loses the value
    of the result, so the leaf has an unknown demand. *)
Example call_2 : den_in (bounded (Some 2) 6) unknown_call =
  Guard (vl_sh g_) (Guard (vl_sh (Ans c_)) (unknown (Ret (vl_sh top, st_ans c_)))).
Proof. vm_compute. reflexivity. Qed.
(** Without a bound, the result is the denotation. *)
Example exact_call : den_in (bounded None 6) unknown_call = denote 6 unknown_call.
Proof. vm_compute. reflexivity. Qed.
Example exact_swap : den_in (bounded None 6) swap = denote 6 swap.
Proof. vm_compute. reflexivity. Qed.

(** ** A function that calls itself *)

(** The size of a list, as a number with the constructors [S] and [O]. *)
Definition size : tm :=
  Fn "l" (Case (Var "l") (brcons "nil" [] (C0 "O") (brcons "cons" ["h"; "t"]
    (Cstr "S" (tcons (App (Var "size") (Var "t")) tnil)) brnil))).
(** A module with this function and a list of 2 elements. *)
Definition Size : tm :=
  Bind "size" size (Bind "z" (Cstr "cons" (tcons (C0 "a") (tcons
    (Cstr "cons" (tcons (C0 "b") (tcons (C0 "nil") tnil))) tnil))) Mt).
Definition size_client : tm := App (Var "size") (Var "z").
(** In the body, the call for the rest of the list has the rank 3. With the bound 2, the
    analysis finds only the first constructor. With the bound 3, it finds the size. *)
Example size_ok :
  vals (Some 2) Size size_client = [Some (vl_cstr "S" (vcons (vl_sh top) vnil))] ∧
  vals (Some 3) Size size_client =
    [Some (vl_cstr "S" (vcons (vl_cstr "S" (vcons (V0 "O") vnil)) vnil))].
Proof. vm_compute. auto. Qed.
(** The size of an unknown list [z]. With the bound 2, more fuel does not change the
    abstract denotation. *)
Definition size_z : tm :=
  Link (Bind "size" size (Bind "y" (Var "z") Mt)) (App (Var "size") (Var "y")).
Definition open_size (N : nat) : trace (vl * st) := den_in (bounded (Some 2) N) size_z.
Example size_open : open_size 4 = open_size 12.
Proof. vm_compute. reflexivity. Qed.
(** A function without a result. The fuel of the analysis ends, so the result is the top
    value. *)
Definition Loop : tm := Bind "f" (Fn "x" (App (Var "f") (Var "x"))) Mt.
Example loop_ok : vals (Some 2) Loop call_client = [Top].
Proof. vm_compute. reflexivity. Qed.
