(** * Reference interpreter

    This file defines the interpreter that the semantics must agree with. The
    interpreter has an environment, a state and fuel. It has no shadow, no trace
    and no linking.

    ** Main definitions

    - [rvl], [renv], [rwvl]: the values, the environments and the weak values
      of the interpreter. A closure holds a term.
    - [rst]: the state of the interpreter.
    - [out]: the outcome of a run. The thread is done, or it stops at a yield.
    - [ev]: evaluate a term with fuel.

    ** Notes

    - The operations on anchors have the names of [Domain.v] with the prefix
      [r].
    - A binding evaluates its right side with a fresh anchor, as the semantics
      does. The recursive value then replaces the anchor in the state.
    - The right side can also stop at a yield. Then the recursive value does not
      exist, and the dead anchor replaces the anchor in the state. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain.
Import ListNotations.

(** The values, environments, weak values and lists of values of the
    interpreter. *)
Inductive rvl :=
  | r_exp (ρ : renv) | r_clos (x : var) (e : tm) (ρ : renv)
  | r_cstr (c : cstr) (vs : rvls) | r_ad (k : nat)
with renv :=
  | rnil | rcons (x : var) (w : rwvl) (ρ : renv)
with rwvl :=
  | rw_v (v : rvl) | rw_mu (v : rvl) | rw_an (a : anc)
with rvls :=
  | rvnil | rvcons (v : rvl) (vs : rvls).

Scheme rvl_ind' := Induction for rvl Sort Prop with renv_ind' :=
  Induction for renv Sort Prop
  with rwvl_ind' := Induction for rwvl Sort Prop with rvls_ind' :=
    Induction for rvls Sort Prop.
Combined Scheme rvl_mutind from rvl_ind', renv_ind', rwvl_ind', rvls_ind'.

(** The state of the interpreter:

    - [cells]: the values of the cells. The address of a cell is its position.
    - [cnt]: the number of choices before this point.
    - [orc]: the oracle, that is the answer of each choice.
    - [forks]: the functions of the threads that the program started.
    - [nx]: the state at the end of the next yield, if a state is given. *)
Inductive rst := mk { cells : list rvl; cnt : nat; orc : nat → bool; forks : list rvl;
  nx : option rst }.

(** Replace each anchor [a] under [k] recursive values by [g k a]. *)
Fixpoint rsu (g : nat → anc → rwvl) (k : nat) (v : rvl) : rvl :=
  match v with
  | r_exp ρ => r_exp (rsu_env g k ρ) | r_clos x e ρ => r_clos x e (rsu_env g k ρ)
  | r_cstr c vs => r_cstr c (rsu_vls g k vs) | r_ad i => r_ad i
  end
with rsu_env g k ρ :=
  match ρ with
  | rnil => rnil | rcons x w ρ => rcons x (rsu_w g k w) (rsu_env g k ρ)
  end
with rsu_w g k w :=
  match w with
  | rw_v v => rw_v (rsu g k v) | rw_mu v => rw_mu (rsu g (S k) v) | rw_an a => g k a
  end
with rsu_vls g k vs :=
  match vs with
  | rvnil => rvnil | rvcons v vs => rvcons (rsu g k v) (rsu_vls g k vs)
  end.

(** Replace the anchors of each cell. *)
Fixpoint rsu_st (g : nat → anc → rwvl) (μ : rst) : rst :=
  match μ with
  | mk cs n ω fs μ1 => mk (map (rsu g 0) cs) n ω (map (rsu g 0) fs)
      match μ1 with Some μ1 => Some (rsu_st g μ1) | None => None end
  end.

(** Open, close, replace the names, and unroll, as in [Domain.v]. *)
Definition rop (ℓ : loc) (k : nat) (a : anc) : rwvl :=
  match a with
  | B i => if Nat.eqb i k then rw_an (F ℓ) else rw_an a | F _ => rw_an a
  end.
Definition rcl (ℓ : loc) (k : nat) (a : anc) : rwvl :=
  match a with
  | F ℓ' => if Nat.eqb ℓ' ℓ then rw_an (B k) else rw_an a | B _ => rw_an a
  end.
Definition rnm (h : loc → rwvl) (_ : nat) (a : anc) : rwvl :=
  match a with
  | F ℓ => h ℓ | B _ => rw_an a
  end.
Definition run_ (u : rvl) (k : nat) (a : anc) : rwvl :=
  match a with
  | B i => if Nat.eqb i k then rw_mu u else rw_an a | F _ => rw_an a
  end.
Definition rrn (ξ : loc → loc) (ℓ : loc) : rwvl := rw_an (F (ξ ℓ)).
Definition rsub (ℓ : loc) (w : rwvl) (ℓ' : loc) : rwvl := if Nat.eqb ℓ' ℓ then
  w else rw_an (F ℓ').
Definition runroll (v : rvl) : rvl := rsu (run_ v) 0 v.

(** The largest name of a value. *)
Fixpoint rsup (v : rvl) : nat :=
  match v with
  | r_exp ρ => rsup_env ρ | r_clos _ _ ρ => rsup_env ρ | r_cstr _ vs => rsup_vls vs
  | r_ad _ => 0
  end
with rsup_env ρ :=
  match ρ with
  | rnil => 0 | rcons _ w ρ => Nat.max (rsup_w w) (rsup_env ρ)
  end
with rsup_w w :=
  match w with
  | rw_v v => rsup v | rw_mu v => rsup v | rw_an a => match a with F ℓ => ℓ | B _ => 0 end
  end
with rsup_vls vs :=
  match vs with
  | rvnil => 0 | rvcons v vs => Nat.max (rsup v) (rsup_vls vs)
  end.

(** The largest name of a state. *)
Definition rsup_l (vs : list rvl) : nat :=
  fold_right (fun v n => Nat.max (rsup v) n) 0 vs.
Fixpoint rsup_st (μ : rst) : nat :=
  match μ with
  | mk cs _ _ fs μ1 => Nat.max (rsup_l cs) (Nat.max (rsup_l fs)
      match μ1 with Some μ1 => rsup_st μ1 | None => 0 end)
  end.

(** A name that is fresh for an environment and a state. *)
Definition rfresh (ρ : renv) (μ : rst) : loc := S (Nat.max (rsup_env ρ) (rsup_st μ)).

(** The value of a weak value. *)
Definition rforce (w : rwvl) : option rvl :=
  match w with
  | rw_v v => Some v | rw_mu v => Some (runroll v) | rw_an _ => None
  end.

(** The value of the variable [x]. *)
Fixpoint rread (x : var) (ρ : renv) : option rvl :=
  match ρ with
  | rnil => None | rcons y w ρ => if String.eqb x y then rforce w else rread x ρ
  end.

(** Field number [i] of a list of values. *)
Fixpoint rnth (i : nat) (vs : rvls) {struct vs} : option rvl :=
  match vs with
  | rvnil => None | rvcons v vs => match i with 0 => Some v | S i => rnth i vs end
  end.

(** The length of a list of values. *)
Fixpoint rlen (vs : rvls) : nat :=
  match vs with
  | rvnil => 0 | rvcons _ vs => S (rlen vs)
  end.

(** Bind the pattern variables [xs] to the fields [vs]. *)
Fixpoint rbindV (xs : list var) (vs : rvls) (ρ : renv) : renv :=
  match xs, vs with
  | x :: xs, rvcons v vs => rcons x (rw_v v) (rbindV xs vs ρ) | _, _ => ρ
  end.

(** The constructor value of a boolean. *)
Definition rbool (b : bool) : rvl := r_cstr (if b then "true" else "false")%string rvnil.

(** Change element number [i] of a list. *)
Fixpoint upd {A} (l : list A) (i : nat) (a : A) : list A :=
  match l, i with
  | [], _ => [] | _ :: l, 0 => a :: l | b :: l, S i => b :: upd l i a
  end.

(** Add a cell with the value [v]. *)
Definition ralloc (μ : rst) (v : rvl) : rst :=
  mk (cells μ ++ [v]) (cnt μ) (orc μ) (forks μ) (nx μ).

(** Write [v] to the cell [k]. *)
Definition rupd (μ : rst) (k : nat) (v : rvl) : rst :=
  mk (upd (cells μ) k v) (cnt μ) (orc μ) (forks μ) (nx μ).

(** Make 1 choice. *)
Definition rflip (μ : rst) : rst := mk (cells μ) (S (cnt μ)) (orc μ) (forks μ) (nx μ).

(** Start a thread with the function [v]. *)
Definition rfork (μ : rst) (v : rvl) : rst :=
  mk (cells μ) (cnt μ) (orc μ) (forks μ ++ [v]) (nx μ).

(** Give the state [μ1] to the next yield. *)
Definition rnext (μ μ1 : rst) : rst := mk (cells μ) (cnt μ) (orc μ) (forks μ) (Some μ1).

(** The value of a term that has no other value to give. *)
Definition runit : rvl := r_cstr "unit"%string rvnil.

(** The outcome of a run of 1 thread. The thread is done with a value, or it
    stops at a yield that has no answer. *)
Inductive out (A : Type) := Done (a : A) (μ : rst) | Stop (μ : rst).
Arguments Done {A}. Arguments Stop {A}.

(** Replace the anchor [ℓ] in the state of a stopped thread by the dead anchor. *)
Definition hide {A} (ℓ : loc) (o : option (out A)) : option (out A) :=
  match o with
  | Some (Stop μ) => Some (Stop (rsu_st (rnm (rrn (kap ℓ))) μ)) | _ => o
  end.

(** [let! (a, μ) := t in u] continues with [u] when [t] is done. *)
Notation "'let!' ( a , μ ) ':=' t 'in' u" :=
  (match t with
   | Some (Done a μ) => u | Some (Stop μ1) => Some (Stop μ1) | None => None end)
  (at level 200, a name, μ name, t at level 200, u at level 200).

(** [let? p := t in u] continues with [u] when [t] gives the result [p]. *)
Notation "'let?' p ':=' t 'in' u" :=
  (match t with Some p => u | None => None end) (at level 200, p pattern, t at level 200,
  u at level 200).

(** Evaluate a list of terms with the evaluator [f], from left to right. *)
Fixpoint evs (f : tm → rst → option (out rvl)) (es : tms) (μ : rst) : option (out rvls) :=
  match es with
  | tnil => Some (Done rvnil μ)
  | tcons e es =>
    let! (v, μ) := f e μ in let! (vs, μ) := evs f es μ in Some (Done (rvcons v vs) μ)
  end.

(** The pattern variables and the term of the branch with the constructor name
    [c] and [n] fields. *)
Fixpoint rsel (c : cstr) (n : nat) (bs : branches) : option (list var * tm) :=
  match bs with
  | brnil => None
  | brcons c' xs e bs =>
    if String.eqb c c' && Nat.eqb n (List.length xs) then Some (xs, e) else rsel c n bs
  end.

(** Evaluate the term [e] in the environment [ρ] and the state [μ]. *)
Fixpoint ev (n : nat) (e : tm) (ρ : renv) (μ : rst) : option (out rvl) :=
  match n with
  | 0 => None
  | S n =>
    match e with
    | Var x => let? v := rread x ρ in Some (Done v μ)
    | Fn x e => Some (Done (r_clos x e ρ) μ)
    | App e1 e2 =>
      let! (f, μ) := ev n e1 ρ μ in let! (a, μ) := ev n e2 ρ μ in
      match f with r_clos x e ρ' => ev n e (rcons x (rw_v a) ρ') μ | _ => None end
    | Link e1 e2 =>
      let! (v, μ) := ev n e1 ρ μ in match v with r_exp ρ1 => ev n e2 ρ1 μ | _ => None end
    | Mt => Some (Done (r_exp rnil) μ)
    | Bind x e1 e2 =>
      let ℓ := rfresh ρ μ in
      let! (v1, μ1) := hide ℓ (ev n e1 (rcons x (rw_an (F ℓ)) ρ) μ) in
      let u := rw_mu (rsu (rcl ℓ) 0 v1) in
      let! (v2, μ2) := ev n e2 (rcons x u ρ) (rsu_st (rnm (rsub ℓ u)) μ1) in
      match v2 with r_exp ρ2 => Some (Done (r_exp (rcons x u ρ2)) μ2) | _ => None end
    | Cstr c es =>
      let! (vs, μ) := evs (fun e μ => ev n e ρ μ) es μ in Some (Done (r_cstr c vs) μ)
    | Case e bs =>
      let! (v, μ) := ev n e ρ μ in
      match v with
      | r_cstr c vs => let? (xs, e') := rsel c (rlen vs) bs in ev n e' (rbindV xs vs ρ) μ
      | _ => None
      end
    | Ref e =>
      let! (v, μ) := ev n e ρ μ in Some (Done (r_ad (List.length (cells μ))) (ralloc μ v))
    | Get e =>
      let! (v, μ) := ev n e ρ μ in
        match v with
        | r_ad k => let? v := nth_error (cells μ) k in Some (Done v μ) | _ => None
        end
    | Put e1 e2 =>
      let! (a, μ) := ev n e1 ρ μ in let! (v, μ) := ev n e2 ρ μ in
      match a with
      | r_ad k => let? _ := nth_error (cells μ) k in Some (Done v (rupd μ k v))
      | _ => None
      end
    | Flip => Some (Done (rbool (orc μ (cnt μ))) (rflip μ))
    | Fork e => let! (v, μ) := ev n e ρ μ in Some (Done runit (rfork μ v))
    | Yield => match nx μ with Some μ1 => Some (Done runit μ1) | None => Some (Stop μ) end
    end
  end.
