(** * Labelled terms

    The closure analysis needs a name for each program point. This file gives a number,
    the label, to each subterm. The semantics of [State] has no labels. So a function
    shows its label with the name of its parameter.

    ** Main definitions

    - [ltm]: the labelled terms. [lab]: the label of a term.
    - [par i]: the parameter name of the function with the label [i].
    - [er]: the term without its labels. The function with the label [i] becomes a
      function with the parameter [par i].
    - [rl s]: apply the function [s] to each label.
    - [num]: give a label to each subterm of a term.

    ** Main results

    - [par_inj]: 2 different labels give 2 different parameter names.
    - [rv_par], [rv_inj]: the effect of a change of the labels on the variables.

    ** Notes

    - A function of the domain holds the denotation of its body and the name of its
      parameter. 2 different terms can have the same denotation, so the denotation does
      not give the program point. The name of the parameter gives it.
    - The theorems of the analysis are about [er e] for a labelled term [e]. [Number.v]
      proves that [num] keeps the meaning of a source program. *)
From Stdlib Require Import Utf8 Ascii String Bool Arith Lia List.
From State Require Import Syntax.
Import ListNotations.

(** A text with [n] marks. *)
Fixpoint ticks (n : nat) : string :=
  match n with 0 => EmptyString | S n => String "'"%char (ticks n) end.
(** The parameter name of the function with the label [ℓ]. It is the character "_" and
    [ℓ] marks. The label 0 gives the name "_". This is the parameter name of thread 0 in
    [State]. *)
Definition par (ℓ : nat) : var := String "_"%char (ticks ℓ).
(** The name gives the label. *)
Lemma par_inj i j : par i = par j → i = j.
Proof.
  unfold par. intros H. injection H as H. revert j H.
  induction i as [|i IH]; intros [|j]; simpl; try discriminate; auto.
  intros H. injection H as H. f_equal. auto.
Qed.

(** The labelled terms. The first argument of each constructor is the label. The
    function [LFn ℓ e] has no parameter name, because its label gives the name. *)
Inductive ltm :=
  | LVar (ℓ : nat) (x : var) | LFn (ℓ : nat) (e : ltm)
  | LApp (ℓ : nat) (e1 e2 : ltm) | LLink (ℓ : nat) (e1 e2 : ltm) | LMt (ℓ : nat)
  | LBind (ℓ : nat) (x : var) (e1 e2 : ltm) | LCstr (ℓ : nat) (c : cstr) (es : ltms)
  | LCase (ℓ : nat) (e : ltm) (bs : lbrs) | LRef (ℓ : nat) (e : ltm)
  | LGet (ℓ : nat) (e : ltm) | LPut (ℓ : nat) (e1 e2 : ltm) | LFlip (ℓ : nat)
  | LFork (ℓ : nat) (e : ltm) | LYield (ℓ : nat)
with ltms := lnil | lcons (e : ltm) (es : ltms)
with lbrs := lbnil | lbcons (c : cstr) (xs : list var) (e : ltm) (bs : lbrs).
Scheme ltm_ind' := Induction for ltm Sort Prop with ltms_ind' :=
  Induction for ltms Sort Prop
  with lbrs_ind' := Induction for lbrs Sort Prop.
Combined Scheme ltm_mutind from ltm_ind', ltms_ind', lbrs_ind'.

(** The label of a term. *)
Definition lab (e : ltm) : nat :=
  match e with
  | LVar ℓ _ | LFn ℓ _ | LApp ℓ _ _ | LLink ℓ _ _ | LMt ℓ | LBind ℓ _ _ _
  | LCstr ℓ _ _ | LCase ℓ _ _ | LRef ℓ _ | LGet ℓ _ | LPut ℓ _ _ | LFlip ℓ | LFork ℓ _
  | LYield ℓ => ℓ
  end.
(** The terms of a list, and the branches of a match. *)
Fixpoint ltms_list (es : ltms) : list ltm :=
  match es with lnil => [] | lcons e es => e :: ltms_list es end.
Fixpoint lbrs_list (bs : lbrs) : list (cstr * list var * ltm) :=
  match bs with lbnil => [] | lbcons c xs e bs => (c, xs, e) :: lbrs_list bs end.

(** Remove the labels. *)
Fixpoint er (e : ltm) : tm :=
  match e with
  | LVar _ x => Var x | LFn ℓ e => Fn (par ℓ) (er e)
  | LApp _ e1 e2 => App (er e1) (er e2) | LLink _ e1 e2 => Link (er e1) (er e2)
  | LMt _ => Mt | LBind _ x e1 e2 => Bind x (er e1) (er e2) | LCstr _ c es =>
    Cstr c (ers es)
  | LCase _ e bs => Case (er e) (erb bs) | LRef _ e => Ref (er e) | LGet _ e => Get (er e)
  | LPut _ e1 e2 => Put (er e1) (er e2) | LFlip _ => Flip | LFork _ e => Fork (er e)
  | LYield _ => Yield
  end
with ers (es : ltms) : tms :=
  match es with lnil => tnil | lcons e es => tcons (er e) (ers es) end
with erb (bs : lbrs) : branches :=
  match bs with lbnil => brnil | lbcons c xs e bs => brcons c xs (er e) (erb bs) end.

(** The number of marks of a text. *)
Fixpoint tick (x : string) : option nat :=
  match x with
  | EmptyString => Some 0
  | String a x => if Ascii.eqb a "'"%char then option_map S (tick x) else None
  end.
(** The label of a parameter name. Other names have no label. *)
Definition unpar (x : var) : option nat :=
  match x with String a x => if Ascii.eqb a "_"%char then tick x else None
    | _ => None end.
(** These 2 functions are inverse. *)
Lemma unpar_par i : unpar (par i) = Some i.
Proof. unfold par, unpar. simpl. induction i; simpl; auto. rewrite IHi. auto. Qed.
Lemma par_unpar x i : unpar x = Some i → x = par i.
Proof.
  destruct x as [|a x]; simpl; [discriminate|].
  destruct (Ascii.eqb_spec a "_"%char) as [->|];
    [|discriminate]. intros H. unfold par. f_equal. revert i H.
  induction x as [|a x IH]; simpl; intros i H; [injection H as <-; auto|].
  destruct (Ascii.eqb_spec a "'"%char) as [->|]; [|discriminate].
  destruct (tick x) as [j|]; [|discriminate]. injection H as <-. simpl. f_equal. auto.
Qed.
(** Change the label of a parameter name with [s]. *)
Definition rv (s : nat → nat) (x : var) : var :=
  match unpar x with Some i => par (s i) | None => x end.
(** The name of a parameter follows the label of its function. *)
Lemma rv_par s i : rv s (par i) = par (s i).
Proof. unfold rv. rewrite unpar_par. reflexivity. Qed.
(** An injective change of the labels keeps 2 different variables different. *)
Lemma rv_inj s (Inj : ∀ i j, s i = s j → i = j) x y : rv s x = rv s y → x = y.
Proof.
  unfold rv. destruct (unpar x) as [i|] eqn:E1, (unpar y) as [j|] eqn:E2; auto.
  - intros H. apply par_inj, Inj in H as <-. apply par_unpar in E1, E2. congruence.
  - intros <-. rewrite unpar_par in E2. discriminate.
  - intros ->. rewrite unpar_par in E1. discriminate.
Qed.

(** Change each label with [s]. *)
Fixpoint rl (s : nat → nat) (e : ltm) : ltm :=
  match e with
  | LVar ℓ x => LVar (s ℓ) (rv s x) | LFn ℓ e => LFn (s ℓ) (rl s e)
  | LApp ℓ e1 e2 => LApp (s ℓ) (rl s e1) (rl s e2)
  | LLink ℓ e1 e2 => LLink (s ℓ) (rl s e1) (rl s e2)
  | LMt ℓ => LMt (s ℓ) | LBind ℓ x e1 e2 => LBind (s ℓ) (rv s x) (rl s e1) (rl s e2)
  | LCstr ℓ c es => LCstr (s ℓ) c (rls s es) | LCase ℓ e bs =>
    LCase (s ℓ) (rl s e) (rlb s bs)
  | LRef ℓ e => LRef (s ℓ) (rl s e) | LGet ℓ e => LGet (s ℓ) (rl s e)
  | LPut ℓ e1 e2 => LPut (s ℓ) (rl s e1) (rl s e2) | LFlip ℓ => LFlip (s ℓ)
  | LFork ℓ e => LFork (s ℓ) (rl s e) | LYield ℓ => LYield (s ℓ)
  end
with rls s (es : ltms) : ltms :=
  match es with lnil => lnil | lcons e es => lcons (rl s e) (rls s es) end
with rlb s (bs : lbrs) : lbrs :=
  match bs with lbnil => lbnil | lbcons c xs e bs =>
    lbcons c (map (rv s) xs) (rl s e) (rlb s bs) end.
(** The label after the change. *)
Lemma lab_rl s e : lab (rl s e) = s (lab e).
Proof. destruct e; reflexivity. Qed.

(** The label of the parameter [x] in a scope. *)
Fixpoint find (x : var) (sc : list (var * nat)) : option nat :=
  match sc with
  | [] => None | (y, i) :: sc => if String.eqb x y then Some i else find x sc
  end.
(** Remove the names [xs] from the scope. *)
Definition hide (xs : list var) (sc : list (var * nat)) : list (var * nat) :=
  filter (fun p => negb (existsb (String.eqb (fst p)) xs)) sc.
(** Number the subterms of a term from [k]. The scope [sc] gives the label of each
    parameter. The result has the labelled term and the next free label. *)
Fixpoint num (sc : list (var * nat)) (k : nat) (e : tm) : ltm * nat :=
  match e with
  | Var x => (LVar k match find x sc with Some i => par i | None => x end, S k)
  | Fn x e => let (e', n) := num ((x, k) :: sc) (S k) e in (LFn k e', n)
  | App e1 e2 => let (a, n) := num sc (S k) e1 in
    let (b, n) := num sc n e2 in (LApp k a b, n)
  | Link e1 e2 => let (a, n) := num sc (S k) e1 in
    let (b, n) := num [] n e2 in (LLink k a b, n)
  | Mt => (LMt k, S k)
  | Bind x e1 e2 =>
    let sc := hide [x] sc in
    let (a, n) := num sc (S k) e1 in let (b, n) := num sc n e2 in (LBind k x a b, n)
  | Cstr c es => let (es, n) := nums sc (S k) es in (LCstr k c es, n)
  | Case e bs => let (a, n) := num sc (S k) e in
    let (bs, n) := numb sc n bs in (LCase k a bs, n)
  | Ref e => let (a, n) := num sc (S k) e in (LRef k a, n)
  | Get e => let (a, n) := num sc (S k) e in (LGet k a, n)
  | Put e1 e2 => let (a, n) := num sc (S k) e1 in
    let (b, n) := num sc n e2 in (LPut k a b, n)
  | Flip => (LFlip k, S k) | Fork e => let (a, n) := num sc (S k) e in (LFork k a, n)
  | Yield => (LYield k, S k)
  end
with nums sc k (es : tms) : ltms * nat :=
  match es with
  | tnil => (lnil, k)
  | tcons e es => let (a, n) := num sc k e in
    let (es, n) := nums sc n es in (lcons a es, n)
  end
with numb sc k (bs : branches) : lbrs * nat :=
  match bs with
  | brnil => (lbnil, k)
  | brcons c xs e bs =>
    let (a, n) := num (hide xs sc) k e in
      let (bs, n) := numb sc n bs in (lbcons c xs a bs, n)
  end.
