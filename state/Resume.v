(** * Reference interpreter for threads

    This file defines the interpreter that the run of a program with threads
    must agree with. A thread that stops keeps a function that continues it. The
    interpreter does not run a part of a thread 2 times.

    ** Main definitions

    - [res]: the result of a run up to the next yield.
    - [rv]: evaluate a term up to its next yield.
    - [rstep]: run 1 thread up to its next yield.
    - [rexec]: run the threads of a schedule, in the order of the schedule.
    - [put_th]: change 1 thread in a list of threads. [nth_put] gives the threads after
      this change.

    ** Notes

    - A schedule is a finite list of thread numbers. The number of a thread is
      its position in the list [forks] of the state.
    - The threads share the state. Only 1 thread runs at a time, and it runs up
      to its next yield. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Reference.
Import ListNotations.

(** The result of a run up to the next yield. The run fails, it is done with a
    value and a state, or it pauses. A pause has the state that the thread gives
    to the other threads, and a function that continues with a state. *)
Inductive res (A : Type) :=
  | Fail | Ok (a : A) (μ : rst) | Pause (μ : rst) (k : rst → res A).
Arguments Fail {A}. Arguments Ok {A}. Arguments Pause {A}.

(** Continue with [f] when the run [t] is done. *)
Fixpoint rbind {A B} (t : res A) (f : A → rst → res B) : res B :=
  match t with
  | Fail => Fail | Ok a μ => f a μ | Pause μ k => Pause μ (fun μ' => rbind (k μ') f)
  end.

(** [let% (a, μ) := t in u] is [rbind] with the value [a] and the state [μ]. *)
Notation "'let%' ( a , μ ) ':=' t 'in' u" := (rbind t (fun a μ => u))
  (at level 200, a name, μ name, t at level 200, u at level 200).

(** A partial value as a result. *)
Definition opt {A} (o : option A) (μ : rst) : res A :=
  match o with Some a => Ok a μ | None => Fail end.

(** Replace the anchor [ℓ] by the dead anchor in the state of each pause. *)
Fixpoint rhide {A} (ℓ : loc) (t : res A) : res A :=
  match t with
  | Pause μ k => Pause (rsu_st (rnm (rrn (kap ℓ))) μ) (fun μ' => rhide ℓ (k μ')) | _ => t
  end.

(** Evaluate a list of terms with the evaluator [f], from left to right. *)
Fixpoint rvs (f : tm → rst → res rvl) (es : tms) (μ : rst) : res rvls :=
  match es with
  | tnil => Ok rvnil μ
  | tcons e es => let% (v, μ) := f e μ in let% (vs, μ) := rvs f es μ in Ok (rvcons v vs) μ
  end.

(** Evaluate the term [e] up to its next yield. *)
Fixpoint rv (n : nat) (e : tm) (ρ : renv) (μ : rst) : res rvl :=
  match n with
  | 0 => Fail
  | S n =>
    match e with
    | Var x => opt (rread x ρ) μ
    | Fn x e => Ok (r_clos x e ρ) μ
    | App e1 e2 =>
      let% (f, μ) := rv n e1 ρ μ in let% (a, μ) := rv n e2 ρ μ in
      match f with r_clos x e ρ' => rv n e (rcons x (rw_v a) ρ') μ | _ => Fail end
    | Link e1 e2 =>
      let% (v, μ) := rv n e1 ρ μ in match v with r_exp ρ1 => rv n e2 ρ1 μ | _ => Fail end
    | Mt => Ok (r_exp rnil) μ
    | Bind x e1 e2 =>
      let ℓ := rfresh ρ μ in
      let% (v1, μ1) := rhide ℓ (rv n e1 (rcons x (rw_an (F ℓ)) ρ) μ) in
      let u := rw_mu (rsu (rcl ℓ) 0 v1) in
      let% (v2, μ2) := rv n e2 (rcons x u ρ) (rsu_st (rnm (rsub ℓ u)) μ1) in
      match v2 with r_exp ρ2 => Ok (r_exp (rcons x u ρ2)) μ2 | _ => Fail end
    | Cstr c es => let% (vs, μ) := rvs (fun e μ => rv n e ρ μ) es μ in Ok (r_cstr c vs) μ
    | Case e bs =>
      let% (v, μ) := rv n e ρ μ in
      match v with
      | r_cstr c vs =>
        match rsel c (rlen vs) bs with
        | Some (xs, e') => rv n e' (rbindV xs vs ρ) μ | None => Fail
        end
      | _ => Fail
      end
    | Ref e => let% (v, μ) := rv n e ρ μ in Ok (r_ad (List.length (cells μ))) (ralloc μ v)
    | Get e =>
      let% (v, μ) := rv n e ρ μ in
      match v with r_ad k => opt (nth_error (cells μ) k) μ | _ => Fail end
    | Put e1 e2 =>
      let% (a, μ) := rv n e1 ρ μ in let% (v, μ) := rv n e2 ρ μ in
      match a with
      | r_ad k =>
        match nth_error (cells μ) k with Some _ => Ok v (rupd μ k v) | None => Fail end
      | _ => Fail
      end
    | Flip => Ok (rbool (orc μ (cnt μ))) (rflip μ)
    | Fork e => let% (v, μ) := rv n e ρ μ in Ok runit (rfork μ v)
    | Yield => Pause μ (fun μ => Ok runit μ)
    end
  end.

(** ** The run of a schedule *)

(** A thread that did not start, a thread that stopped at a yield, or a thread
    that is done. *)
Inductive rthread := rstart | rlive (k : rst → res rvl) | rdone (v : rvl).

(** Change element number [i] of a list. The element [d] fills a gap at the
    end. *)
Fixpoint put_th {A} (d : A) (l : list A) (i : nat) (a : A) : list A :=
  match i, l with
  | 0, [] => [a] | 0, _ :: l => a :: l
  | S i, [] => d :: put_th d [] i a | S i, b :: l => b :: put_th d l i a
  end.

(** The threads after a change of 1 thread. *)
Lemma nth_put {A} (d : A) i a : ∀ l j, nth j (put_th d l i a) d = if Nat.eqb j i then a
  else nth j l d.
Proof.
  induction i as [|i IH]; intros [|b l] [|j]; simpl; auto; try (rewrite IH; auto).
  - destruct j; auto. - destruct j; auto.
Qed.

(** Start the thread with the function [f]. The argument is the unit value. *)
Definition rcall (N : nat) (f : rvl) (μ : rst) : res rvl :=
  match f with r_clos x e ρ => rv N e (rcons x (rw_v runit) ρ) μ | _ => Fail end.

(** Run thread number [i] up to its next yield. *)
Definition rstep (N i : nat) (c : rst * list rthread) : option (rst * list rthread) :=
  let (μ, p) := c in
  let? k := match nth i p rstart with
    | rstart => option_map (rcall N) (nth_error (forks μ) i)
    | rlive k => Some k | rdone _ => None
    end in
  match k μ with
  | Fail => None | Ok v μ' => Some (μ', put_th rstart p i (rdone v))
  | Pause μ' k => Some (μ', put_th rstart p i (rlive k))
  end.

(** Run the threads of the schedule [π]. *)
Fixpoint rexec (N : nat) (π : list nat) (c : rst * list rthread) :
  option (rst * list rthread) :=
  match π with [] => Some c | i :: π => let? c := rstep N i c in rexec N π c end.

(** The start of the program [e]. The store is empty, and thread 0 runs [e]. *)
Definition rinit (e : tm) (ω : nat → bool) : rst * list rthread :=
  (mk [] 0 ω [r_clos "_"%string e rnil] None, []).
