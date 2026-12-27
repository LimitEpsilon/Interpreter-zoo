(** * The table of the closure analysis

    This file defines the closure analysis without its soundness. A result of the
    analysis is a table. The table gives a set of atoms to each place of a program.
    The rules say which atoms a table must have. The 3 functions of the analysis give
    the smallest table that obeys the rules.

    ** Main definitions

    - [place], [atom], [tab]: the places, the atoms and the tables.
    - [step]: the rule for each term. [obeys]: the table obeys the rule of each term
      that it enters.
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

    - A program point is a label. The rules permit 2 subterms with the same label. Then
      these subterms share their places. The table is sound, but it is less precise.
    - [a_clos ℓ e] has the body [e] of the function with the label [ℓ]. The parameter
      of this function is [par ℓ].
    - A rule has no condition about the constructor of a scrutinee. It enters
      each branch. The theorem about the largest table needs this property.
    - The atoms of an environment have no order. So a table does not say that a
      parameter hides an unknown binding with the same name. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics.
From Analysis Require Import Label.
Import ListNotations.
Local Open Scope string_scope.

(** The places of a program. [p_out ℓ] has the values of the term with the label [ℓ],
    and [p_env ℓ] has its environments. [p_fld ℓ c i] has field [i] of the constructor
    [c] of the scrutinee with the label [ℓ]. [p_cell] has the values of all cells.
    [p_thr] has the functions of all
    threads. *)
Inductive place :=
  | p_out (ℓ : nat) | p_env (ℓ : nat) | p_fld (ℓ : nat) (c : cstr) (i : nat)
  | p_cell | p_thr.
(** The abstract computations. [c_call p q] is a call of a function at [p] with an
    argument at [q]. *)
Inductive acomp := c_init | c_call (p q : place) | c_others.
(** The abstract shadows. Each shadow has the places of its parts. *)
Inductive ashd :=
  | s_ans (c : acomp) | s_read (p : place) (x : var)
  | s_fld (p : place) (c : cstr) (i : nat) | s_deref | s_new | s_pick.
(** The atoms. They are a function, a constructor value, a binding, the empty module,
    an address and a shadow. *)
Inductive atom :=
  | a_clos (ℓ : nat) (e : ltm) | a_con (c : cstr) (ps : list place)
  | a_bd (x : var) (p : place) | a_mt | a_ad | a_sh (s : ashd).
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
  (** The place [p] has an unknown value. *)
  Definition unk (p : place) : Prop := ∃ s, at_ t p (a_sh s).
  (** The table has the calls of the functions at [p] with the argument at [q]. *)
  Definition enters (p q : place) : Prop :=
    (∀ x e, at_ t p (a_clos x e) →
      go t e ∧ flows (p_env x) (p_env (lab e)) ∧ at_ t (p_env (lab e)) (a_bd (par x) q)) ∧
    (unk p → base t (c_call p q)).
  (** The results of these calls are at [r]. *)
  Definition gives (p q r : place) : Prop :=
    (∀ x e, at_ t p (a_clos x e) → flows (p_out (lab e)) r) ∧
    (unk p → at_ t r (a_sh (s_ans (c_call p q)))).
  (** The variable [x] of the environments at [p] is at [r]. *)
  Definition reads (p : place) (x : var) (r : place) : Prop :=
    (∀ q, at_ t p (a_bd x q) → flows q r) ∧ (unk p → at_ t r (a_sh (s_read p x))).
  (** Field [i] of the values at [p] with the constructor [c] is at [r]. *)
  Definition flds (p : place) (c : cstr) (i : nat) (r : place) : Prop :=
    (∀ ps q, at_ t p (a_con c ps) → nth_error ps i = Some q → flows q r) ∧
    (unk p → at_ t r (a_sh (s_fld p c i))).
  (** The result of a read of a cell is at [r]. *)
  Definition derefs (r : place) : Prop :=
    flows p_cell r ∧ (opn → at_ t r (a_sh s_deref)).
  (** The address of an added cell is at [r]. *)
  Definition news (r : place) : Prop := at_ t r a_ad ∧ (opn → at_ t r (a_sh s_new)).
  (** The answer of a choice is at [r]. *)
  Definition picks (r : place) : Prop :=
    at_ t r (a_con "true" []) ∧ at_ t r (a_con "false" []) ∧
      (opn → at_ t r (a_sh s_pick)).
  (** The analysis enters [e] in the environments of [E]. *)
  Definition here (E e : ltm) : Prop := go t e ∧ flows (p_env (lab E)) (p_env (lab e)).
  (** The value after a yield is at [r]. *)
  Definition waits (r : place) : Prop :=
    at_ t r (a_con "unit" []) ∧ at_ t r (a_sh (s_ans c_others)).

  (** The rule for each term. *)
  Definition step (E : ltm) : Prop :=
    match E with
    | LVar _ x => reads (p_env (lab E)) x (p_out (lab E))
    | LFn ℓ e => at_ t (p_out ℓ) (a_clos ℓ e)
    | LApp _ e1 e2 => here E e1 ∧ here E e2 ∧ enters (p_out (lab e1)) (p_out (lab e2)) ∧
        gives (p_out (lab e1)) (p_out (lab e2)) (p_out (lab E))
    | LLink _ e1 e2 => here E e1 ∧ go t e2 ∧ flows (p_out (lab e1)) (p_env (lab e2)) ∧
        flows (p_out (lab e2)) (p_out (lab E))
    | LMt _ => at_ t (p_out (lab E)) a_mt
    | LBind _ x e1 e2 => here E e1 ∧ here E e2 ∧
      at_ t (p_env (lab e1)) (a_bd x (p_out (lab e1))) ∧
        at_ t (p_env (lab e2)) (a_bd x (p_out (lab e1))) ∧
          flows (p_out (lab e2)) (p_out (lab E)) ∧
        at_ t (p_out (lab E)) (a_bd x (p_out (lab e1)))
    | LCstr _ c es => (∀ e, In e (ltms_list es) → here E e) ∧
        at_ t (p_out (lab E)) (a_con c (map (fun e => p_out (lab e)) (ltms_list es)))
    | LCase _ e bs => here E e ∧ ∀ c xs e', In (c, xs, e') (lbrs_list bs) →
        here E e' ∧ flows (p_out (lab e')) (p_out (lab E)) ∧
          ∀ i x, nth_error xs i = Some x →
          at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
            flds (p_out (lab e)) c i (p_fld (lab e) c i)
    | LRef _ e => here E e ∧ flows (p_out (lab e)) p_cell ∧ news (p_out (lab E))
    | LGet _ e => here E e ∧ derefs (p_out (lab E))
    | LPut _ e1 e2 => here E e1 ∧ here E e2 ∧ pad t (p_out (lab e1)) ∧
      flows (p_out (lab e2)) p_cell ∧
        flows (p_out (lab e2)) (p_out (lab E))
    | LFlip _ => picks (p_out (lab E))
    | LFork _ e => here E e ∧ flows (p_out (lab e)) p_thr ∧
      at_ t (p_out (lab E)) (a_con "unit" [])
    | LYield _ => base t c_others ∧ waits (p_out (lab E))
    end.
  (** The table obeys the rule of each term that it enters. *)
  Definition obeys : Prop := ∀ E, go t E → step E.

  (** The table has the runs that the computation [c] needs. *)
  Definition runs_c (c : acomp) : Prop :=
    match c with
    | c_init => True | c_call p q => enters p q | c_others => base t c_others
    end.
  (** The value of the computation [c] is at [r]. The unknown environment is at [r0].
      *)
  Definition val_c (r0 : place) (c : acomp) (r : place) : Prop :=
    match c with c_init => flows r0 r | c_call p q => gives p q r | c_others =>
      waits r end.
  (** The values that the atom [a] stands for are at [r]. An atom that is not a shadow
      stands for itself. *)
  Definition resolve (r0 : place) (a : atom) (r : place) : Prop :=
    match a with
    | a_sh s =>
      match s with
      | s_ans c => val_c r0 c r | s_read p x => reads p x r
      | s_fld p c i => flds p c i r | s_deref => derefs r | s_new => news r
      | s_pick => picks r
      end
    | _ => at_ t r a
    end.
End rules.

(** The table [u] resolves each unknown of the table [t]. *)
Definition resolves (t u : tab) (r0 : place) : Prop :=
  (∀ p a, at_ t p a → resolve u r0 a p) ∧ (∀ c, base t c → runs_c u c) ∧
    (∀ p, pad t p → pad u p).
(** The table [u] has all facts of [t]. The terms that [t] enters are not facts about
    values, so [u] can omit them. *)
Definition incl (t u : tab) : Prop :=
  (∀ p a, at_ t p a → at_ u p a) ∧ (∀ c, base t c → base u c) ∧
    (∀ p, pad t p → pad u p).
(** Inclusion is an order, and it respects [opn]. *)
Lemma incl_refl t : incl t t. Proof. repeat split; auto. Qed.
Lemma incl_trans t u v : incl t u → incl u v → incl t v.
Proof. intros (?&?&?) (?&?&?). repeat split; auto. Qed.
Lemma opn_incl t u : incl t u → opn t → opn u.
Proof.
  intros (A & B & C) [[c H]|(q & a & H1 & H2 & H3)]; [left; eauto|].
  right. exists q, a. auto.
Qed.

(** The smallest table among the tables with the property [P]. *)
Definition lfp (P : tab → Prop) : tab :=
  {| at_ p a := ∀ u, P u → at_ u p a; base c := ∀ u, P u → base u c;
     go e := ∀ u, P u → go u e; pad p := ∀ u, P u → pad u p |}.
(** The smallest table is in each table with the property. *)
Lemma lfp_incl P u : P u → incl (lfp P) u.
Proof. intros H. repeat split; simpl; auto. Qed.
Lemma unk_lfp P p u : P u → unk (lfp P) p → unk u p.
Proof. intros H [s K]. exists s. apply (K u H). Qed.
Lemma opn_lfp P u : P u → opn (lfp P) → opn u.
Proof. intros H. apply opn_incl, lfp_incl, H. Qed.
Local Hint Resolve unk_lfp opn_lfp : core.

(** Each rule holds for the smallest table when it holds for each table with the
    property. *)
Section horn.
  Context (P : tab → Prop).
  Local Notation L := (lfp P).
  Lemma h_flows p q : (∀ u, P u → flows u p q) → flows L p q.
  Proof. intros H a K u Hu. apply (H u Hu), (K u Hu). Qed.
  Lemma h_enters p q : (∀ u, P u → enters u p q) → enters L p q.
  Proof.
    intros H. split.
    - intros x e K. repeat split.
      + intros u Hu. apply (proj1 (H u Hu) x e (K u Hu)).
      + apply h_flows. intros u Hu. apply (proj1 (H u Hu) x e (K u Hu)).
      + intros u Hu. apply (proj1 (H u Hu) x e (K u Hu)).
    - intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_gives p q r : (∀ u, P u → gives u p q r) → gives L p q r.
  Proof.
    intros H. split.
    - intros x e K. apply h_flows. intros u Hu. apply (proj1 (H u Hu) x e (K u Hu)).
    - intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_reads p x r : (∀ u, P u → reads u p x r) → reads L p x r.
  Proof.
    intros H. split.
    - intros q K. apply h_flows. intros u Hu. apply (proj1 (H u Hu) q (K u Hu)).
    - intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_flds p c i r : (∀ u, P u → flds u p c i r) → flds L p c i r.
  Proof.
    intros H. split.
    - intros ps q K N. apply h_flows. intros u Hu. apply (proj1 (H u Hu) ps q (K u Hu) N).
    - intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_derefs r : (∀ u, P u → derefs u r) → derefs L r.
  Proof.
    intros H. split; [apply h_flows; intros u Hu; apply (H u Hu)|].
    intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_news r : (∀ u, P u → news u r) → news L r.
  Proof.
    intros H. split; [intros u Hu; apply (H u Hu)|].
    intros K u Hu. apply (proj2 (H u Hu)). eauto.
  Qed.
  Lemma h_picks r : (∀ u, P u → picks u r) → picks L r.
  Proof.
    intros H. split; [|split]; [intros u Hu; apply (H u Hu)..|].
    intros K u Hu. apply (proj2 (proj2 (H u Hu))). eauto.
  Qed.
  Lemma h_waits r : (∀ u, P u → waits u r) → waits L r.
  Proof. intros H. split; intros u Hu; apply (H u Hu). Qed.
  Lemma h_here E e : (∀ u, P u → here u E e) → here L E e.
  Proof.
    intros H. split; [intros u Hu; apply (H u Hu)|apply h_flows; intros; apply H; auto].
  Qed.
  Lemma h_step E : (∀ u, P u → step u E) → step L E.
  Proof.
    destruct E; simpl; intros H.
    - apply h_reads, H.
    - exact H.
    - split; [|split; [|split]]; [apply h_here|apply h_here|apply h_enters|apply h_gives];
        intros u Hu; apply (H u Hu).
    - split; [|split; [|split]]; [apply h_here|intros u Hu|apply h_flows|apply h_flows];
        try (intros u Hu); apply (H u Hu).
    - exact H.
    - split; [|split; [|split; [|split; [|split]]]];
        [apply h_here|apply h_here|intros u Hu|intros u Hu|apply h_flows|intros u Hu];
        try (intros u Hu); apply (H u Hu).
    - split; [intros e He; apply h_here|]; intros u Hu; apply (H u Hu); auto.
    - split; [apply h_here; intros u Hu; apply (H u Hu)|]. intros c xs e' Hi.
      split; [|split].
      + apply h_here. intros u Hu. apply (proj2 (H u Hu) c xs e' Hi).
      + apply h_flows. intros u Hu. apply (proj2 (H u Hu) c xs e' Hi).
      + intros i x N. split; [intros u Hu|apply h_flds; intros u Hu];
          destruct (proj2 (H u Hu) c xs e' Hi) as (_ & _ & K); apply (K i x N).
    - split; [apply h_here|split; [apply h_flows|apply h_news]]; intros u Hu;
        apply (H u Hu).
    - split; [apply h_here|apply h_derefs]; intros u Hu; apply (H u Hu).
    - split; [|split; [|split; [|split]]];
        [apply h_here|apply h_here|intros u Hu|apply h_flows|apply h_flows];
        try (intros u Hu); apply (H u Hu).
    - apply h_picks, H.
    - split; [apply h_here|split; [apply h_flows|]]; intros u Hu; apply (H u Hu).
    - split; [|apply h_waits]; intros u Hu; apply (H u Hu).
  Qed.
  Lemma h_obeys : (∀ u, P u → obeys u) → obeys L.
  Proof. intros H E G. apply h_step. intros u Hu. apply (H u Hu), (G u Hu). Qed.
  Lemma h_incl t : (∀ u, P u → incl t u) → incl t L.
  Proof. intros H. repeat split; intros; intros u Hu; apply (H u Hu); auto. Qed.
  Lemma h_resolves t r0 : (∀ u, P u → resolves t u r0) → resolves t L r0.
  Proof.
    intros H. split; [|split].
    - intros p a K. assert (∀ u, P u → resolve u r0 a p) as R.
      { intros u Hu. apply (H u Hu), K. }
      destruct a as [| | | | |[[]| | | | |]]; simpl in *; auto using h_flows, h_gives,
        h_waits,
        h_reads, h_flds, h_derefs, h_news, h_picks.
    - intros [|p q|] K; simpl; auto.
      + apply h_enters. intros u Hu. apply (proj1 (proj2 (H u Hu)) _ K).
      + intros u Hu. apply (proj1 (proj2 (H u Hu)) _ K).
    - intros p K u Hu. apply (H u Hu), K.
  Qed.
End horn.

(** ** The largest table *)

(** The largest table that [u] resolves. *)
Definition largest (u : tab) (r0 : place) : tab :=
  {| at_ p a := resolve u r0 a p; base c := runs_c u c; go := go u; pad := pad u |}.
(** The table [u] resolves it. *)
Lemma resolves_largest u r0 : resolves (largest u r0) u r0.
Proof. repeat split; simpl; auto. Qed.
Lemma flows_trans u p q r : flows u p q → flows u q r → flows u p r.
Proof. unfold flows. auto. Qed.
(** An atom also has its values at a place that has more atoms. *)
Lemma resolve_up u r0 a p q : flows u p q → resolve u r0 a p → resolve u r0 a q.
Proof.
  intros S. destruct a as [| | | | |[[]| | | | |]]; simpl; try (apply S);
    unfold gives, reads, flds, derefs, news, picks, waits; intros H;
      intuition eauto using flows_trans.
Qed.
(** The largest table obeys each rule that [u] obeys. *)
Lemma flows_largest u r0 p q : flows u p q → flows (largest u r0) p q.
Proof. intros S a. apply resolve_up, S. Qed.
Local Hint Resolve flows_largest : core.
Lemma here_largest u r0 E e : here u E e → here (largest u r0) E e.
Proof. intros [G S]. split; auto. Qed.
Lemma flds_largest u r0 p c i r : flds u p c i r → flds (largest u r0) p c i r.
Proof.
  intros H. split; simpl; auto. intros ps q A N. apply flows_largest, (proj1 H ps q A N).
Qed.
Lemma step_largest u r0 E : step u E → step (largest u r0) E.
Proof.
  destruct E; simpl; intros H; auto.
  - split; simpl; auto. intros q K. apply flows_largest, (proj1 H q K).
  - destruct H as (H1 & H2 & H3 & H4). split; [|split; [|split]]; auto using here_largest.
    + split; simpl; auto. intros x e K. destruct (proj1 H3 x e K) as (?&?&?). auto.
    + split; simpl; auto. intros x e K. apply flows_largest, (proj1 H4 x e K).
  - destruct H as (H1 & H2 & H3 & H4). auto using here_largest.
  - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). auto 10 using here_largest.
  - destruct H as (H1 & H2). auto using here_largest.
  - destruct H as (H1 & H2). split; auto using here_largest. intros c xs e' Hi.
    destruct (H2 c xs e' Hi) as (K1 & K2 & K3). split; [|split]; auto using here_largest.
    intros i x N. destruct (K3 i x N). auto using flds_largest.
  - destruct H as (H1 & H2 & H3). split; [|split]; auto using here_largest.
    split; [apply H3|]. simpl. auto.
  - destruct H as (H1 & H2). split; auto using here_largest. split; simpl; auto.
    apply flows_largest, H2.
  - destruct H as (H1 & H2 & H3 & H4 & H5). auto 10 using here_largest.
  - split; [|split]; simpl; auto; apply H.
  - destruct H as (H1 & H2 & H3). auto using here_largest.
  - destruct H as (H1 & H2). split; auto. split; simpl; auto. apply H2.
Qed.
Lemma obeys_largest u r0 : obeys u → obeys (largest u r0).
Proof. intros H E G. apply step_largest, H, G. Qed.
(** The unknown environment can be at a smaller place, and the table can have fewer
    facts. *)
Lemma resolves_down t u r0 r1 : flows u r1 r0 → resolves t u r0 → resolves t u r1.
Proof.
  intros S (A & B & C). split; [|auto]. intros p a K. specialize (A p a K).
  destruct a as [| | | | |[[]| | | | |]]; simpl in *; auto. eauto using flows_trans.
Qed.
Lemma resolves_incl t t' u r0 : incl t t' → resolves t' u r0 → resolves t u r0.
Proof. intros (?&?&?) (?&?&?). repeat split; auto. Qed.

(** ** The analysis *)

(** An abstract environment is a table and the place of the environment. The result of
    the analysis is a table and the place of the value. *)
Definition aenv : Type := tab * place.
Definition ares : Type := tab * place.
(** The tables for an open term. They start with the unknown environment. *)
Definition is_den (e : ltm) (u : tab) : Prop :=
  go u e ∧ at_ u (p_env (lab e)) (a_sh (s_ans c_init)) ∧ base u c_init ∧ obeys u.
(** The abstract denotation. *)
Definition cfa_den (e : ltm) : ares := (lfp (is_den e), p_out (lab e)).
(** The tables for a linking. They have the facts of the environment and of the state,
    and they resolve the table [t]. They also obey the rules for each function that a
    resolved call enters. *)
Definition is_link (σ : aenv) (m : tab) (t : tab) (u : tab) : Prop :=
  incl (fst σ) u ∧ incl m u ∧ resolves t u (snd σ) ∧ obeys u.
(** The abstract linking. *)
Definition cfa_link (σ : aenv) (m : tab) (t : ares) : ares :=
  (lfp (is_link σ m (fst t)), snd t).
(** The tables for a term in a known environment and in a known state. *)
Definition is_eval (e : ltm) (σ : aenv) (m : tab) (u : tab) : Prop :=
  incl (fst σ) u ∧ incl m u ∧ go u e ∧ flows u (snd σ) (p_env (lab e)) ∧ obeys u.
(** The abstract evaluation. *)
Definition cfa_eval (e : ltm) (σ : aenv) (m : tab) : ares :=
  (lfp (is_eval e σ m), p_out (lab e)).

(** The 3 smallest tables have the 3 properties. *)
Lemma least_den e : is_den e (lfp (is_den e)).
Proof.
  split; [|split; [|split]]; [intros u Hu; apply Hu..|]. apply h_obeys. intros u Hu.
  apply Hu.
Qed.
Lemma least_link σ m t : is_link σ m t (lfp (is_link σ m t)).
Proof.
  split; [|split; [|split]]; [apply h_incl|apply h_incl|apply h_resolves|apply h_obeys];
    intros u Hu; apply Hu.
Qed.
Lemma least_eval e σ m : is_eval e σ m (lfp (is_eval e σ m)).
Proof.
  split; [|split; [|split; [|split]]];
    [apply h_incl|apply h_incl|intros u Hu|apply h_flows|apply h_obeys];
    try intros u Hu; apply Hu.
Qed.

(** The linking of a separate result is at least as precise as the analysis of the
    term in the known environment. *)
Theorem cfa_no_loss e σ m : snd (cfa_link σ m (cfa_den e)) = snd (cfa_eval e σ m) ∧
  incl (fst (cfa_link σ m (cfa_den e))) (fst (cfa_eval e σ m)).
Proof.
  split; [reflexivity|]. simpl. apply h_incl. intros w (I1 & I2 & G & S & C).
  apply lfp_incl. split; [|split; [|split]]; auto.
  apply (resolves_down _ _ (p_env (lab e))); auto.
  apply (resolves_incl _ (largest w (p_env (lab e)))); [|apply resolves_largest].
  apply lfp_incl. split; [|split; [|split]]; simpl; auto using obeys_largest.
  intros a K. exact K.
Qed.
