(** * The table of the closure analysis

    This file defines the closure analysis without its soundness. A result of the
    analysis is a table. The table gives a set of atoms to each place of a program.
    The rules say which atoms a table must have. The 3 functions of the analysis give
    the smallest table that obeys the rules.

    ** Main definitions

    - [place], [atom], [tab]: the places, the atoms and the tables.
    - [under X S]: the atoms that are in the set [S] below bindings of the names [X].
    - [vals t r0 s]: the atoms of the values that the shadow [s] stands for.
    - [step]: the rule for each term. [obeys]: the table obeys the rule of each term
      that it enters, and it has the call of each thread function.
    - [resolves t u r0]: the table [u] gives a value to each unknown of the table [t].
      The unknown environment is at the place [r0].
    - [cfa_den], [cfa_link], [cfa_eval]: the abstract denotation, the abstract linking
      and the abstract evaluation.
    - [largest u r0]: the largest table that [u] resolves.

    ** Main results

    - [step_largest]: the largest table obeys the rules.
    - [cfa_no_loss]: the abstract linking after the abstract denotation is at least as
      precise as the abstract evaluation.

    ** Notes

    - A label is a program point in a context. The rules permit 2 subterms with the same
      label. Then these subterms share their places. The table is sound, but it is less
      precise.
    - [a_clos ℓ e] has the body [e] of the function with the label [ℓ]. The parameter
      of this function is [par (pt ℓ)].
    - A call enters the body in the context of the call. The context is the call string
      [call ℓ] for the label [ℓ] of the call. With the depth 0, each body has 1 context.
    - A rule has no condition about the constructor of a scrutinee. It enters
      each branch. The theorem about the largest table needs this property.
    - A shadow in an environment has the names that the bindings above it hide. A read of
      a hidden name does not read this shadow.
    - Each started thread is a call of its function with the unit value. So the analysis
      enters the bodies of the thread functions. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics.
From Analysis Require Import Label.
Import ListNotations.
Local Open Scope string_scope.

(** ** Hidden names *)

(** Add a name to a list of names without a copy. *)
Definition ins (x : var) (Y : list var) : list var :=
  if existsb (String.eqb x) Y then Y else x :: Y.
(** Add the names [X] to the list [Y]. *)
Definition add (X Y : list var) : list var := fold_right ins Y X.
(** The names of the 2 lists. *)
Lemma in_ins x y Y : In x (ins y Y) ↔ y = x ∨ In x Y.
Proof.
  unfold ins. destruct (existsb (String.eqb y) Y) eqn:E; [|reflexivity].
  apply existsb_exists in E as (z & H & E). apply String.eqb_eq in E as <-.
  split; [auto|]. intros [<-|]; auto.
Qed.
Lemma in_add x X Y : In x (add X Y) ↔ In x X ∨ In x Y.
Proof. induction X as [|y X IH]; simpl; [tauto|]. rewrite in_ins, IH. tauto. Qed.
(** The order of 2 additions has no effect. *)
Lemma add_assoc X Y Z : add X (add Y Z) = add (add X Y) Z.
Proof.
  induction X as [|x X IH]; simpl; auto. rewrite IH. generalize (add X Y). clear.
  intros V. unfold ins at 2. destruct (existsb (String.eqb x) V) eqn:E; [|reflexivity].
  apply existsb_exists in E as (y & H & E). apply String.eqb_eq in E as <-. unfold ins.
  replace (existsb (String.eqb x) (add V Z)) with true; auto. symmetry.
  apply existsb_exists. exists x. rewrite in_add, String.eqb_refl. auto.
Qed.

(** ** Places, atoms and tables *)

(** The places of a program. [p_out ℓ] has the values of the term with the label [ℓ],
    and [p_env ℓ] has its environments. [p_fld ℓ c i] has field [i] of the constructor
    [c] of the scrutinee with the label [ℓ]. [p_cell] has the values of all cells.
    [p_thr] has the functions of all threads, and [p_unit] has their argument. *)
Inductive place :=
  | p_out (ℓ : lbl) | p_env (ℓ : lbl) | p_fld (ℓ : lbl) (c : cstr) (i : nat)
  | p_cell | p_thr | p_unit.
(** The abstract computations. [c_call γ p q] is a call of a function at [p] with an
    argument at [q]. It enters the body in the context [γ]. *)
Inductive acomp := c_init | c_call (γ : list nat) (p q : place) | c_others.
(** The abstract shadows. Each shadow has the places of its parts. [s_deref p] is a read
    of the cell at the address at [p]. *)
Inductive ashd :=
  | s_ans (c : acomp) | s_read (p : place) (x : var)
  | s_fld (p : place) (c : cstr) (i : nat) | s_deref (p : place)
  | s_new | s_pick.
(** The atoms. They are a function, a constructor value, a binding, the empty module,
    an address and a shadow. The atom [a_sh s X] is a shadow below bindings of the names
    [X]. These bindings hide the names [X] of the shadow. *)
Inductive atom :=
  | a_clos (ℓ : lbl) (e : ltm) | a_con (c : cstr) (ps : list place)
  | a_bd (x : var) (p : place) | a_mt | a_ad | a_sh (s : ashd) (X : list var).
(** The atoms that are in the set [S] when they are below bindings of the names [X]. A
    hidden binding needs no atom in [S]. *)
Definition under (X : list var) (S : atom → Prop) (a : atom) : Prop :=
  match a with
  | a_bd x _ => ¬ In x X → S a | a_sh s Y => S (a_sh s (add X Y)) | _ => S a
  end.
(** The rules for [under]. *)
Lemma under_mono X (S S' : atom → Prop) : (∀ a, S a → S' a) →
  ∀ a, under X S a → under X S' a.
Proof. intros H []; simpl; auto. Qed.
Lemma under_nil S a : under [] S a ↔ S a.
Proof. destruct a; simpl; tauto. Qed.
Lemma under_add X Y S a : under X (under Y S) a ↔ under (add Y X) S a.
Proof.
  destruct a; simpl; try tauto; [rewrite in_add; tauto|rewrite add_assoc; tauto].
Qed.

(** A table. [at_] gives the atoms of a place. [base] has the computations that are
    unknown. [go] has the terms that the analysis enters. [pad] has the places of the
    addresses of the writes. *)
Record tab := { at_ : place → atom → Prop; base : acomp → Prop; go : ltm → Prop;
  pad : place → Prop }.

Section rules.
  Context (t : tab).
  (** The state can be unknown. This is so when a computation is unknown, or when the
      target of a write is possibly not an address. *)
  Definition opn : Prop := (∃ c, base t c) ∨ (∃ q a, pad t q ∧ at_ t q a ∧ a ≠ a_ad).
  (** Each atom of [p] is an atom of [q]. *)
  Definition flows (p q : place) : Prop := ∀ a, at_ t p a → at_ t q a.
  (** The atoms of [p] are at [q], below bindings of the names [X]. *)
  Definition moves (X : list var) (p q : place) : Prop :=
    ∀ a, at_ t p a → under X (at_ t q) a.
  (** The place [p] has an unknown value. *)
  Definition unk (p : place) : Prop := ∃ s X, at_ t p (a_sh s X).
  (** The place [p] has a shadow that does not hide the name [x]. *)
  Definition unkv (p : place) (x : var) : Prop := ∃ s X, at_ t p (a_sh s X) ∧ ¬ In x X.
  (** The table has the calls of the functions at [p] with the argument at [q]. The
      calls enter the bodies in the context [γ]. *)
  Definition enters (γ : list nat) (p q : place) : Prop :=
    (∀ ℓ b, at_ t p (a_clos ℓ b) → let e := inn γ b in
      go t e ∧ moves [par (pt ℓ)] (p_env ℓ) (p_env (lab e)) ∧
      at_ t (p_env (lab e)) (a_bd (par (pt ℓ)) q)) ∧
    (unk p → base t (c_call γ p q)).
  (** The atoms of the values that a shadow stands for. The unknown environment is at
      [r0]. A shadow with an unknown part also stands for itself. *)
  Definition vals (r0 : place) (s : ashd) (a : atom) : Prop :=
    match s with
    | s_ans c_init => at_ t r0 a
    | s_ans (c_call γ p q) =>
      (∃ ℓ b, at_ t p (a_clos ℓ b) ∧ at_ t (p_out (lab (inn γ b))) a) ∨
      (unk p ∧ a = a_sh s [])
    | s_ans c_others => a = a_con "unit" [] ∨ a = a_sh s []
    | s_read p x => (∃ q, at_ t p (a_bd x q) ∧ at_ t q a) ∨ (unkv p x ∧ a = a_sh s [])
    | s_fld p c i =>
      (∃ ps q, at_ t p (a_con c ps) ∧ nth_error ps i = Some q ∧ at_ t q a) ∨
      (unk p ∧ a = a_sh s [])
    | s_deref _ => at_ t p_cell a ∨ (opn ∧ a = a_sh s [])
    | s_new => a = a_ad ∨ (opn ∧ a = a_sh s [])
    | s_pick => a = a_con "true" [] ∨ a = a_con "false" [] ∨ (opn ∧ a = a_sh s [])
    end.
  (** The values of the shadow [s] are at [r]. *)
  Definition gets (s : ashd) (r : place) : Prop := ∀ a, vals r s a → at_ t r a.
  (** The analysis enters [e] in the environments of [E], below bindings of the names
      [X]. *)
  Definition here (X : list var) (E e : ltm) : Prop :=
    go t e ∧ moves X (p_env (lab E)) (p_env (lab e)).

  (** The rule for each term. The value of a variable, a call, a choice or an operation
      on the state is the value of a shadow. Only the rule of a call uses the depth. *)
  Definition step `{dp : depth} (E : ltm) : Prop :=
    match E with
    | LVar ℓ x => gets (s_read (p_env ℓ) x) (p_out ℓ)
    | LFn ℓ e => at_ t (p_out ℓ) (a_clos ℓ e)
    | LApp ℓ e1 e2 => here [] E e1 ∧ here [] E e2 ∧
        enters (call ℓ) (p_out (lab e1)) (p_out (lab e2)) ∧
        gets (s_ans (c_call (call ℓ) (p_out (lab e1)) (p_out (lab e2)))) (p_out ℓ)
    | LLink ℓ e1 e2 => here [] E e1 ∧ go t e2 ∧ flows (p_out (lab e1)) (p_env (lab e2)) ∧
        flows (p_out (lab e2)) (p_out ℓ)
    | LMt ℓ => at_ t (p_out ℓ) a_mt
    | LBind ℓ x e1 e2 => here [x] E e1 ∧ here [x] E e2 ∧
        at_ t (p_env (lab e1)) (a_bd x (p_out (lab e1))) ∧
        at_ t (p_env (lab e2)) (a_bd x (p_out (lab e1))) ∧
        moves [x] (p_out (lab e2)) (p_out ℓ) ∧ at_ t (p_out ℓ) (a_bd x (p_out (lab e1)))
    | LCstr ℓ c es => (∀ e, In e (ltms_list es) → here [] E e) ∧
        at_ t (p_out ℓ) (a_con c (map (fun e => p_out (lab e)) (ltms_list es)))
    | LCase ℓ e bs => here [] E e ∧ ∀ c xs e', In (c, xs, e') (lbrs_list bs) →
        here xs E e' ∧ flows (p_out (lab e')) (p_out ℓ) ∧
        ∀ i x, nth_error xs i = Some x →
          at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
          gets (s_fld (p_out (lab e)) c i) (p_fld (lab e) c i)
    | LRef ℓ e => here [] E e ∧ flows (p_out (lab e)) p_cell ∧ gets s_new (p_out ℓ)
    | LGet ℓ e => here [] E e ∧ gets (s_deref (p_out (lab e))) (p_out ℓ)
    | LPut ℓ e1 e2 => here [] E e1 ∧ here [] E e2 ∧ pad t (p_out (lab e1)) ∧
        flows (p_out (lab e2)) p_cell ∧ flows (p_out (lab e2)) (p_out ℓ)
    | LFlip ℓ => gets s_pick (p_out ℓ)
    | LFork ℓ e => here [] E e ∧ flows (p_out (lab e)) p_thr ∧
        at_ t (p_out ℓ) (a_con "unit" [])
    | LYield ℓ => base t c_others ∧ gets (s_ans c_others) (p_out ℓ)
    end.
  (** The table obeys the rule of each term that it enters. *)
  Definition steps `{dp : depth} : Prop := ∀ E, go t E → step E.
  (** The table has the call of each thread function with the unit value. A thread starts
      in the empty context. *)
  Definition spawns : Prop := at_ t p_unit (a_con "unit" []) ∧ enters [] p_thr p_unit.
  (** The table obeys the rules. *)
  Definition obeys `{dp : depth} : Prop := steps ∧ spawns.

  (** The table has the runs that the computation [c] needs. *)
  Definition runs_c (c : acomp) : Prop :=
    match c with
    | c_init => True | c_call γ p q => enters γ p q | c_others => base t c_others
    end.
  (** The values that the atom [a] stands for are in the set [S]. An atom that is not a
      shadow stands for itself. *)
  Definition resolve (r0 : place) (a : atom) (S : atom → Prop) : Prop :=
    match a with a_sh s X => ∀ b, vals r0 s b → under X S b | _ => S a end.
End rules.

(** The table [u] resolves each unknown of the table [t]. *)
Definition resolves (t u : tab) (r0 : place) : Prop :=
  (∀ p a, at_ t p a → resolve u r0 a (at_ u p)) ∧ (∀ c, base t c → runs_c u c) ∧
    (∀ p, pad t p → pad u p).
(** The table [u] has all facts of [t]. The terms that [t] enters are not facts about
    values, so [u] can omit them. *)
Definition incl (t u : tab) : Prop :=
  (∀ p a, at_ t p a → at_ u p a) ∧ (∀ c, base t c → base u c) ∧
    (∀ p, pad t p → pad u p).
(** Inclusion is an order. *)
Lemma incl_refl t : incl t t. Proof. repeat split; auto. Qed.
Lemma incl_trans t u v : incl t u → incl u v → incl t v.
Proof. intros (?&?&?) (?&?&?). repeat split; auto. Qed.
(** A larger table has more unknowns and more values. *)
Lemma opn_incl t u : incl t u → opn t → opn u.
Proof.
  intros (A & B & C) [[c H]|(q & a & H1 & H2 & H3)]; [left; eauto|].
  right. exists q, a. auto.
Qed.
Lemma unk_incl t u p : incl t u → unk t p → unk u p.
Proof. intros (A & _) (s & X & H). exists s, X. auto. Qed.
Lemma unkv_incl t u p x : incl t u → unkv t p x → unkv u p x.
Proof. intros (A & _) (s & X & H & N). exists s, X. auto. Qed.
(** A larger table has more values for a shadow. *)
Lemma vals_incl t u r0 s a : incl t u → vals t r0 s a → vals u r0 s a.
Proof.
  intros I. pose proof (opn_incl t u I) as O. pose proof (unk_incl t u) as U.
  pose proof (unkv_incl t u) as V. destruct I as (A & B & C).
  assert (incl t u) as I by (split; auto).
  destruct s as [[]| | | | |]; simpl; intros H;
    repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧ _ |- _ => destruct H
      | H : ∃ _, _ |- _ => destruct H end; subst; eauto 9.
Qed.

(** The smallest table among the tables with the property [P]. *)
Definition lfp (P : tab → Prop) : tab :=
  {| at_ p a := ∀ u, P u → at_ u p a; base c := ∀ u, P u → base u c;
     go e := ∀ u, P u → go u e; pad p := ∀ u, P u → pad u p |}.
(** The smallest table is in each table with the property. *)
Lemma lfp_incl P u : P u → incl (lfp P) u.
Proof. intros H. repeat split; simpl; auto. Qed.

(** Each rule holds for the smallest table when it holds for each table with the
    property. *)
Section horn.
  Context (P : tab → Prop).
  Local Notation L := (lfp P).
  Lemma h_under X p a : (∀ u, P u → under X (at_ u p) a) → under X (at_ L p) a.
  Proof. intros H. destruct a; simpl in *; eauto. Qed.
  Lemma h_flows p q : (∀ u, P u → flows u p q) → flows L p q.
  Proof. intros H a K u Hu. apply (H u Hu), (K u Hu). Qed.
  Lemma h_moves X p q : (∀ u, P u → moves u X p q) → moves L X p q.
  Proof. intros H a K. apply h_under. intros u Hu. apply (H u Hu), (K u Hu). Qed.
  Lemma h_gets s r : (∀ u, P u → gets u s r) → gets L s r.
  Proof.
    intros H a K u Hu. apply (H u Hu). eapply vals_incl; [apply lfp_incl, Hu|exact K].
  Qed.
  Lemma h_enters γ p q : (∀ u, P u → enters u γ p q) → enters L γ p q.
  Proof.
    intros H. split.
    - intros ℓ e K. split; [|split; [apply h_moves|]]; intros u Hu;
        apply (proj1 (H u Hu) ℓ e (K u Hu)).
    - intros K u Hu. apply (proj2 (H u Hu)). eapply unk_incl; [apply lfp_incl, Hu|auto].
  Qed.
  Lemma h_here X E e : (∀ u, P u → here u X E e) → here L X E e.
  Proof. intros H. split; [|apply h_moves]; intros u Hu; apply (H u Hu). Qed.
  Lemma h_step `{dp : depth} E : (∀ u, P u → step u E) → step L E.
  Proof.
    destruct E; cbn [step]; intros H;
      repeat match goal with |- _ ∧ _ => split end;
      try match goal with
      | |- here _ _ _ _ => apply h_here; intros u Hu; apply (H u Hu)
      | |- flows _ _ _ => apply h_flows; intros u Hu; apply (H u Hu)
      | |- moves _ _ _ _ => apply h_moves; intros u Hu; apply (H u Hu)
      | |- enters _ _ _ _ => apply h_enters; intros u Hu; apply (H u Hu)
      | |- gets _ _ _ => apply h_gets; intros u Hu; apply (H u Hu)
      | |- at_ _ _ _ => intros u Hu; apply (H u Hu)
      | |- go _ _ => intros u Hu; apply (H u Hu)
      | |- pad _ _ => intros u Hu; apply (H u Hu)
      | |- base _ _ => intros u Hu; apply (H u Hu) end.
    - intros e He. apply h_here. intros u Hu. apply (H u Hu), He.
    - intros c xs e' Hi. split; [|split].
      + apply h_here. intros u Hu. apply (proj2 (H u Hu) c xs e' Hi).
      + apply h_flows. intros u Hu. apply (proj2 (H u Hu) c xs e' Hi).
      + intros i x N. split; [intros u Hu|apply h_gets; intros u Hu];
          destruct (proj2 (H u Hu) c xs e' Hi) as (_ & _ & K); apply (K i x N).
  Qed.
  Lemma h_obeys `{dp : depth} : (∀ u, P u → obeys u) → obeys L.
  Proof.
    intros H. split; [|split].
    - intros E G. apply h_step. intros u Hu. apply (H u Hu), (G u Hu).
    - intros u Hu. apply (H u Hu).
    - apply h_enters. intros u Hu. apply (H u Hu).
  Qed.
  Lemma h_incl t : (∀ u, P u → incl t u) → incl t L.
  Proof. intros H. repeat split; intros; intros u Hu; apply (H u Hu); auto. Qed.
  Lemma h_resolves t r0 : (∀ u, P u → resolves t u r0) → resolves t L r0.
  Proof.
    intros H. split; [|split].
    - intros p a K. assert (∀ u, P u → resolve u r0 a (at_ u p)) as R.
      { intros u Hu. apply (H u Hu), K. }
      destruct a; try exact R. intros b V. apply h_under. intros u Hu.
      apply (R u Hu). eapply vals_incl; [apply lfp_incl, Hu|exact V].
    - intros [|γ p q|] K; simpl; auto.
      + apply h_enters. intros u Hu. apply (proj1 (proj2 (H u Hu)) _ K).
      + intros u Hu. apply (proj1 (proj2 (H u Hu)) _ K).
    - intros p K u Hu. apply (H u Hu), K.
  Qed.
End horn.

(** ** The largest table *)

(** The largest table that [u] resolves. *)
Definition largest (u : tab) (r0 : place) : tab :=
  {| at_ p a := resolve u r0 a (at_ u p); base c := runs_c u c; go := go u;
     pad := pad u |}.
(** The table [u] resolves it. *)
Lemma resolves_largest u r0 : resolves (largest u r0) u r0.
Proof. repeat split; simpl; auto. Qed.
Lemma flows_trans u p q r : flows u p q → flows u q r → flows u p r.
Proof. unfold flows. auto. Qed.
(** An atom also has its values in a larger set. *)
Lemma resolve_up u r0 a (S S' : atom → Prop) : (∀ b, S b → S' b) → resolve u r0 a S →
  resolve u r0 a S'.
Proof.
  intros H. destruct a; simpl; auto. intros K b V. eapply under_mono; eauto.
Qed.
(** An atom below bindings has its values below these bindings. *)
Lemma resolve_under u r0 X S a : resolve u r0 a (under X S) →
  under X (fun b => resolve u r0 b S) a.
Proof.
  destruct a as [| | | | |s Y]; simpl; auto. intros H b V. apply under_add, H, V.
Qed.
(** The largest table obeys each rule that [u] obeys. *)
Lemma flows_largest u r0 p q : flows u p q → flows (largest u r0) p q.
Proof. intros H a. apply resolve_up, H. Qed.
Lemma moves_largest u r0 X p q : moves u X p q → moves (largest u r0) X p q.
Proof. intros H a K. apply resolve_under. eapply resolve_up; [exact H|exact K]. Qed.
Lemma enters_largest u r0 γ p q : enters u γ p q → enters (largest u r0) γ p q.
Proof.
  intros [H1 H2]. split; [|intros _; split; auto]. intros ℓ e K.
  destruct (H1 ℓ e K) as (?&?&?). split; [auto|split; [apply moves_largest; auto|auto]].
Qed.
Lemma gets_largest u r0 s r : gets u s r → gets (largest u r0) s r.
Proof.
  intros H a K. destruct s as [[]| | | | |]; simpl in K; [exact K|..];
    repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧ _ |- _ => destruct H
      | H : ∃ _, _ |- _ => destruct H end; subst;
    try (intros b V; apply under_nil, H, V; fail);
    try (apply H; simpl; auto; fail);
    match goal with
    | K : at_ (largest _ _) ?q a |- _ => apply (flows_largest u r0 q r); [|exact K]
    | K : resolve u r0 a (at_ u ?q) |- _ => apply (flows_largest u r0 q r); [|exact K]
    end;
    intros b B; apply H; simpl; eauto 7.
Qed.
Lemma here_largest u r0 X E e : here u X E e → here (largest u r0) X E e.
Proof. intros [G S]. split; [auto|apply moves_largest, S]. Qed.
Local Hint Resolve flows_largest moves_largest enters_largest gets_largest here_largest :
  core.
Lemma step_largest `{dp : depth} u r0 E : step u E → step (largest u r0) E.
Proof.
  destruct E; cbn [step]; intros H;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end;
    repeat match goal with |- _ ∧ _ => split end; auto.
  intros c xs e' Hi. destruct (H0 c xs e' Hi) as (K1 & K2 & K3).
  split; [|split]; auto. intros i x N. destruct (K3 i x N). auto.
Qed.
(** The largest table obeys the rules when [u] obeys them. *)
Lemma steps_largest `{dp : depth} u r0 : steps u → steps (largest u r0).
Proof. intros H E G. apply step_largest, H, G. Qed.
Lemma obeys_largest `{dp : depth} u r0 : obeys u → obeys (largest u r0).
Proof. intros (H1 & H2 & H3). split; [apply steps_largest, H1|split; auto]. Qed.
(** The unknown environment can be at a smaller place, and the table can have fewer
    facts. *)
Lemma resolves_down t u r0 r1 : flows u r1 r0 → resolves t u r0 → resolves t u r1.
Proof.
  intros S (A & B & C). split; [|auto]. intros p a K. specialize (A p a K).
  destruct a; simpl in *; auto. intros b V. apply A. destruct s as [[]| | | | |]; auto.
  apply S, V.
Qed.
Lemma resolves_incl t t' u r0 : incl t t' → resolves t' u r0 → resolves t u r0.
Proof. intros (?&?&?) (?&?&?). repeat split; auto. Qed.

(** ** The analysis *)

(** An abstract environment is a table and the place of the environment. The result of
    the analysis is a table and the place of the value. *)
Definition aenv : Type := tab * place.
Definition ares : Type := tab * place.
(** The tables for an open term. They start with the unknown environment. *)
Definition is_den `{dp : depth} (e : ltm) (u : tab) : Prop :=
  go u e ∧ at_ u (p_env (lab e)) (a_sh (s_ans c_init) []) ∧ base u c_init ∧ obeys u.
(** The abstract denotation. *)
Definition cfa_den `{dp : depth} (e : ltm) : ares := (lfp (is_den e), p_out (lab e)).
(** The tables for a linking. They have the facts of the environment and of the state,
    and they resolve the table [t]. They also obey the rules for each function that a
    resolved call enters. *)
Definition is_link `{dp : depth} (σ : aenv) (m : tab) (t : tab) (u : tab) : Prop :=
  incl (fst σ) u ∧ incl m u ∧ resolves t u (snd σ) ∧ obeys u.
(** The abstract linking. *)
Definition cfa_link `{dp : depth} (σ : aenv) (m : tab) (t : ares) : ares :=
  (lfp (is_link σ m (fst t)), snd t).
(** The tables for a term in a known environment and in a known state. *)
Definition is_eval `{dp : depth} (e : ltm) (σ : aenv) (m : tab) (u : tab) : Prop :=
  incl (fst σ) u ∧ incl m u ∧ go u e ∧ flows u (snd σ) (p_env (lab e)) ∧ obeys u.
(** The abstract evaluation. *)
Definition cfa_eval `{dp : depth} (e : ltm) (σ : aenv) (m : tab) : ares :=
  (lfp (is_eval e σ m), p_out (lab e)).

(** The 3 smallest tables have the 3 properties. *)
Lemma least_den `{dp : depth} e : is_den e (lfp (is_den e)).
Proof.
  split; [|split; [|split]]; [intros u Hu; apply Hu..|]. apply h_obeys. intros u Hu.
  apply Hu.
Qed.
Lemma least_link `{dp : depth} σ m t : is_link σ m t (lfp (is_link σ m t)).
Proof.
  split; [|split; [|split]]; [apply h_incl|apply h_incl|apply h_resolves|apply h_obeys];
    intros u Hu; apply Hu.
Qed.
Lemma least_eval `{dp : depth} e σ m : is_eval e σ m (lfp (is_eval e σ m)).
Proof.
  split; [|split; [|split; [|split]]];
    [apply h_incl|apply h_incl|intros u Hu|apply h_flows|apply h_obeys];
    try intros u Hu; apply Hu.
Qed.

(** The linking of a separate result is at least as precise as the analysis of the
    term in the known environment. *)
Theorem cfa_no_loss `{dp : depth} e σ m :
  snd (cfa_link σ m (cfa_den e)) = snd (cfa_eval e σ m) ∧
  incl (fst (cfa_link σ m (cfa_den e))) (fst (cfa_eval e σ m)).
Proof.
  split; [reflexivity|]. simpl. apply h_incl. intros w (I1 & I2 & G & S & C).
  apply lfp_incl. split; [|split; [|split]]; auto.
  apply (resolves_down _ _ (p_env (lab e))); auto.
  apply (resolves_incl _ (largest w (p_env (lab e)))); [|apply resolves_largest].
  apply lfp_incl. split; [|split; [|split]]; simpl; auto using obeys_largest.
  intros a K. apply under_nil, K.
Qed.
