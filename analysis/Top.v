(** * The top value and the abstract linking

    An analysis with the domain of [State] needs a value that says nothing. This file
    selects 1 shadow for this value. Then it defines the relation "sound" on the domain,
    and it proves that linking keeps this relation. The analysis has a finite fuel, but it
    is sound for a run with each fuel.

    ** Main definitions

    - [top]: the shadow for the top value. It is the value after a yield in the empty
      store.
    - [rk_shdw]: the rank of a shadow, that is the number of the unknown operations around
      the unknown inputs. A shadow with the top value in it has no rank.
    - [co_vl T R v v']: the value [v'] is sound for [v]. A shadow of the set [T] is sound
      for each value.
    - [unknown t]: the trace [t] below an unknown demand. An unknown demand is a guard on
      [top]. It says that the path can have more demands at this node and below it.
    - [co_tree]: the same relation for traces. An abstract trace without unknown demands
      has all demands of the trace.
    - [linkb_t], [linkv_t]: the abstract linking. Without fuel it gives an unknown demand
      and the top value.

    ** Main results

    - [acmp_co]: a known comparison of 2 abstract addresses is correct.
    - [look_co]: a read of a cell keeps the relation.
    - [link_all], [link_tr_co]: linking keeps the relation.
    - [linkb_t_co]: the abstract linking with 1 fuel is sound for the linking with each
      fuel.

    ** Notes

    - 2 properties of the domain make the selection of [top] possible. Linking does not
      change this shadow. The comparison [same_comp] is [false] on the empty store. So a
      comparison never says that 2 top values are equal.
    - The program can also have the shadow [top]. This occurs when a closed program starts
      with a yield. The analysis then loses the result of the yield.
    - The relation has no rule for the computation [Turn c]. An unknown demand can hide a
      yield, and [Turn c] must show each stop. The denotation of a term does not have this
      computation. The analysis of a run in [Explore.v] does not use the top value.
    - The top value is sound only below an unknown demand, because an operation on this
      value can hide a demand. The set [late T b] states this. It is empty when no unknown
      demand is above the node ([b = false]).
    - The 2 sides of the relation select different fresh anchors for a recursive value.
      The parameter [R] of the relation is a relation between the 2 sets of names. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv.
Import ListNotations.

(** ** The rank of a shadow *)

(** The larger of 2 ranks. It is [None] when 1 of them is [None]. *)
Definition rmax (a b : option nat) : option nat :=
  match a, b with Some a, Some b => Some (Nat.max a b) | _, _ => None end.
(** The rank of each type of the domain. A call and a yield add 1. A read of a variable,
    of a field or of a cell also adds 1. The end of a turn adds 1. The body of a closure
    does not count. A yield in the empty store has no rank. *)
Fixpoint rk_comp (c : comp) : option nat :=
  match c with
  | Init => Some 0
  | Call s v m => option_map S (rmax (rk_shdw s) (rmax (rk_vl v) (rk_st m)))
  | Others m => match m with st_mt _ => None | _ => option_map S (rk_st m) end
  | Turn c => option_map S (rk_comp c)
  end
with rk_shdw s :=
  match s with
  | Ans c | New c _ | Pick c _ => rk_comp c
  | Read s _ | Dstr s _ _ => option_map S (rk_shdw s)
  | Deref m a => option_map S (rmax (rk_st m) (rk_vl a))
  end
with rk_nv σ :=
  match σ with
  | nv_mt => Some 0 | nv_sh s => rk_shdw s | nv_bd _ w σ => rmax (rk_wvl w) (rk_nv σ)
  end
with rk_wvl w :=
  match w with wvl_v v | wvl_mu v => rk_vl v | wvl_an _ => Some 0 end
with rk_vl v :=
  match v with
  | vl_exp σ | vl_clos _ _ σ => rk_nv σ | vl_sh s => rk_shdw s
  | vl_cstr _ vs => rk_vls vs | vl_ad _ => Some 0
  end
with rk_vls vs :=
  match vs with vnil => Some 0 | vcons v vs => rmax (rk_vl v) (rk_vls vs) end
with rk_st m :=
  match m with
  | st_mt _ => Some 0 | st_ans c => rk_comp c | st_flip m => rk_st m
  | st_ref m v | st_fork m v => rmax (rk_st m) (rk_vl v)
  | st_put m a v => rmax (rk_st m) (rmax (rk_vl a) (rk_vl v))
  | st_next m m1 => rmax (rk_st m) (rk_st m1)
  end.

(** The laws of [rmax] and of the successor. *)
Lemma rmax_some a b : rmax a b ≠ None ↔ a ≠ None ∧ b ≠ None.
Proof. destruct a, b; simpl; intuition congruence. Qed.
Lemma S_some a : option_map S a ≠ None ↔ a ≠ None.
Proof. destruct a; simpl; intuition congruence. Qed.
Lemma rmax_none a b : rmax a b = None ↔ a = None ∨ b = None.
Proof. destruct a, b; simpl; intuition congruence. Qed.
Lemma S_none a : option_map S a = None ↔ a = None.
Proof. destruct a; simpl; intuition congruence. Qed.
(** The rank of the run of the other threads. *)
Lemma rk_others m : rk_st m = None → rk_comp (Others m) = None.
Proof. intros H. destruct m; cbn [rk_comp]; auto; now rewrite H. Qed.
Lemma rk_others_some m : rk_comp (Others m) ≠ None → rk_st m ≠ None.
Proof. intros H E. apply H, rk_others, E. Qed.
(** The computation and the shadow for the top value. Linking keeps them. *)
Definition top_c : comp := Others (st_mt (fun _ => false)).
Definition top : shdw := Ans top_c.
(** The shadow is the top value. *)
Definition is_top (s : shdw) : Prop := s = top.
(** The shadow has no rank, so the top value is a part of it. *)
Definition no_rank (s : shdw) : Prop := rk_shdw s = None.
Lemma top_rank s : is_top s → no_rank s. Proof. now intros ->. Qed.

(** ** The relation *)

(** The guard holds a shadow of the set [T]. *)
Definition open_top (T : shdw → Prop) (u : vl) : Prop :=
  match u with vl_sh s | vl_exp (nv_sh s) => T s | _ => False end.
(** The relation "sound" on traces. The parameters are the relations for a guard, a
    scrutinee and a leaf. An unknown demand is a guard on a shadow of [T]. The boolean
    tells if an unknown demand is above this node. Without an unknown demand, the 2 traces
    have the same nodes. After it, the trace [t] can have more guards and branch nodes.
    The abstract trace can then have a branch node on a shadow of [T], and 1 of its
    branches must be sound for [t]. *)
Inductive co_tree {A A'} (T : shdw → Prop) (PG : bool → vl → vl → Prop)
  (PS : bool → shdw → shdw → Prop) (PA : bool → A → A' → Prop) :
  bool → trace A → trace A' → Prop :=
  | te_bot b t' : co_tree T PG PS PA b Bot t'
  | te_ret b a a' : PA b a a' → co_tree T PG PS PA b (Ret a) (Ret a')
  | te_guard b u u' t t' : PG b u u' → co_tree T PG PS PA b t t' →
      co_tree T PG PS PA b (Guard u t) (Guard u' t')
  | te_match b s s' bs bs' : PS b s s' →
      Forall2 (fun p p' => fst p = fst p' ∧ co_tree T PG PS PA b (snd p) (snd p'))
        bs bs' → co_tree T PG PS PA b (Match s bs) (Match s' bs')
  | te_drop u t t' : co_tree T PG PS PA true t t' → co_tree T PG PS PA true (Guard u t) t'
  | te_split s bs t' : Forall (fun p => co_tree T PG PS PA true (snd p) t') bs →
      co_tree T PG PS PA true (Match s bs) t'
  | te_skip b u' t t' : open_top T u' → co_tree T PG PS PA true t t' →
    co_tree T PG PS PA b t (Guard u' t')
  | te_pick s' bs' p' t : T s' → In p' bs' → co_tree T PG PS PA true t (snd p') →
      co_tree T PG PS PA true t (Match s' bs').
(** The set [T] after an unknown demand. Before it, the set is empty. *)
Definition late (T : shdw → Prop) (b : bool) (s : shdw) : Prop := b = true ∧ T s.

(** The only name in the body of a closure is the dead anchor. *)
Definition dead_pair (a a' : loc) : Prop := a = 0 ∧ a' = 0.
(** The relation "sound" on the 7 types. A shadow of [T] is sound for each value. The
    relation [R] is between the names of the 2 sides. The bodies of 2 closures are related
    at each 2 amounts of fuel, always with [is_top] and [dead_pair]. *)
Inductive co_comp (T : shdw → Prop) (R : loc → loc → Prop) : comp → comp → Prop :=
  | co_init : co_comp T R Init Init
  | co_call s s' v v' m m' : co_shdw T R s s' → co_vl T R v v' → co_st T R m m' →
      co_comp T R (Call s v m) (Call s' v' m')
  | co_others m m' : co_st T R m m' → co_comp T R (Others m) (Others m')
with co_shdw (T : shdw → Prop) (R : loc → loc → Prop) : shdw → shdw → Prop :=
  | co_ans c c' : co_comp T R c c' → co_shdw T R (Ans c) (Ans c')
  | co_read s s' x : co_shdw T R s s' → co_shdw T R (Read s x) (Read s' x)
  | co_dstr s s' c i : co_shdw T R s s' → co_shdw T R (Dstr s c i) (Dstr s' c i)
  | co_deref m m' a a' : co_st T R m m' → co_vl T R a a' →
      co_shdw T R (Deref m a) (Deref m' a')
  | co_new c c' k : co_comp T R c c' → co_shdw T R (New c k) (New c' k)
  | co_pick c c' k : co_comp T R c c' → co_shdw T R (Pick c k) (Pick c' k)
with co_nv (T : shdw → Prop) (R : loc → loc → Prop) : nv → nv → Prop :=
  | co_etop σ s' : T s' → co_nv T R σ (nv_sh s')
  | co_mt : co_nv T R nv_mt nv_mt
  | co_esh s s' : co_shdw T R s s' → co_nv T R (nv_sh s) (nv_sh s')
  | co_bd x w w' σ σ' : co_wvl T R w w' → co_nv T R σ σ' →
      co_nv T R (nv_bd x w σ) (nv_bd x w' σ')
with co_wvl (T : shdw → Prop) (R : loc → loc → Prop) : wvl → wvl → Prop :=
  | co_v v v' : co_vl T R v v' → co_wvl T R (wvl_v v) (wvl_v v')
  | co_mu v v' : co_vl T R v v' → co_wvl T R (wvl_mu v) (wvl_mu v')
  | co_B i : co_wvl T R (wvl_an (B i)) (wvl_an (B i))
  | co_F a a' : R a a' → co_wvl T R (wvl_an (F a)) (wvl_an (F a'))
with co_vl (T : shdw → Prop) (R : loc → loc → Prop) : vl → vl → Prop :=
  | co_top v s' : T s' → co_vl T R v (vl_sh s')
  | co_exp σ σ' : co_nv T R σ σ' → co_vl T R (vl_exp σ) (vl_exp σ')
  | co_sh s s' : co_shdw T R s s' → co_vl T R (vl_sh s) (vl_sh s')
  | co_clos x (b b' : body) σ σ' : co_nv T R σ σ' →
      (∀ n N, co_tree is_top (fun i => co_vl (late is_top i) dead_pair)
        (fun i => co_shdw (late is_top i) dead_pair)
        (fun i p p' => co_vl (late is_top i) dead_pair (fst p) (fst p') ∧
          co_st (late is_top i) dead_pair (snd p) (snd p'))
        false (b n) (b' N)) →
      co_vl T R (vl_clos x b σ) (vl_clos x b' σ')
  | co_cstr c vs vs' : co_vls T R vs vs' → co_vl T R (vl_cstr c vs) (vl_cstr c vs')
  | co_ad i : co_vl T R (vl_ad i) (vl_ad i)
with co_vls (T : shdw → Prop) (R : loc → loc → Prop) : vls → vls → Prop :=
  | co_nil : co_vls T R vnil vnil
  | co_cons v v' vs vs' : co_vl T R v v' → co_vls T R vs vs' →
      co_vls T R (vcons v vs) (vcons v' vs')
with co_st (T : shdw → Prop) (R : loc → loc → Prop) : st → st → Prop :=
  | co_mtop m c' : T (Ans c') → co_st T R m (st_ans c')
  | co_smt ω : co_st T R (st_mt ω) (st_mt ω)
  | co_sans c c' : co_comp T R c c' → co_st T R (st_ans c) (st_ans c')
  | co_ref m m' v v' : co_st T R m m' → co_vl T R v v' →
      co_st T R (st_ref m v) (st_ref m' v')
  | co_put m m' a a' v v' : co_st T R m m' → co_vl T R a a' → co_vl T R v v' →
      co_st T R (st_put m a v) (st_put m' a' v')
  | co_flip m m' : co_st T R m m' → co_st T R (st_flip m) (st_flip m')
  | co_fork m m' v v' : co_st T R m m' → co_vl T R v v' →
      co_st T R (st_fork m v) (st_fork m' v')
  | co_next m m' m1 m1' : co_st T R m m' → co_st T R m1 m1' →
      co_st T R (st_next m m1) (st_next m' m1').
Scheme co_comp_i := Minimality for co_comp Sort Prop
  with co_shdw_i := Minimality for co_shdw Sort Prop
  with co_nv_i := Minimality for co_nv Sort Prop
  with co_wvl_i := Minimality for co_wvl Sort Prop
  with co_vl_i := Minimality for co_vl Sort Prop
  with co_vls_i := Minimality for co_vls Sort Prop
  with co_st_i := Minimality for co_st Sort Prop.
Combined Scheme co_ind from co_comp_i, co_shdw_i, co_nv_i, co_wvl_i, co_vl_i, co_vls_i,
  co_st_i.
(** The induction with a fixed [T] and a fixed [R]. *)
Ltac co_induct :=
  match goal with
  | |- (∀ c c', co_comp ?T ?R c c' → @?P1 c c') ∧
      (∀ c c', co_shdw ?T ?R c c' → @?P2 c c') ∧
      (∀ c c', co_nv ?T ?R c c' → @?P3 c c') ∧ (∀ c c', co_wvl ?T ?R c c' → @?P4 c c') ∧
      (∀ c c', co_vl ?T ?R c c' → @?P5 c c') ∧ (∀ c c', co_vls ?T ?R c c' → @?P6 c c') ∧
      (∀ c c', co_st ?T ?R c c' → @?P7 c c') =>
    let H := fresh in
    pose proof (co_ind (fun T0 R0 c c' => T0 = T → R0 = R → P1 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P2 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P3 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P4 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P5 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P6 c c')
      (fun T0 R0 c c' => T0 = T → R0 = R → P7 c c')) as H;
    cbv beta in H;
    repeat (lazymatch type of H with
      | ?X → _ => let h := fresh in assert (h : X); [clear H|specialize (H h); clear h]
      end);
    [..|specialize (H T R); decompose [and] H; clear H; repeat split; intros; auto]
  end; intros; subst;
  repeat match goal with K : ?x = ?x → _ |- _ => specialize (K eq_refl) end.
(** The hints for the constructors of the relation. *)
Create HintDb cov.
#[export] Hint Constructors co_comp co_shdw co_nv co_wvl co_vl co_vls co_st : cov.

(** The relation on the leaves and on the bodies. *)
Definition co_out T R (p p' : vl * st) : Prop :=
  co_vl T R (fst p) (fst p') ∧ co_st T R (snd p) (snd p').
Notation co_tr T R PA :=
  (co_tree T (fun i => co_vl (late T i) R) (fun i => co_shdw (late T i) R) PA).
Notation co_outs T R := (fun i => co_out (late T i) R).
Definition co_body (b b' : body) : Prop :=
  ∀ n N, co_tr is_top dead_pair (co_outs is_top dead_pair) false (b n) (b' N).

(** ** Traces *)

Section co_tree.
  Context {A A' : Type} (T : shdw → Prop) (PG : bool → vl → vl → Prop).
  Context (PS : bool → shdw → shdw → Prop) (PA : bool → A → A' → Prop).
  Notation tt := (co_tree T PG PS PA).
  (** The induction. *)
  Lemma co_tree_rule (P : bool → trace A → trace A' → Prop) :
    (∀ b t', P b Bot t') → (∀ b a a', PA b a a' → P b (Ret a) (Ret a')) →
    (∀ b u u' t t', PG b u u' → P b t t' → P b (Guard u t) (Guard u' t')) →
    (∀ b s s' bs bs', PS b s s' →
      Forall2 (fun p p' => fst p = fst p' ∧ P b (snd p) (snd p')) bs bs' →
      P b (Match s bs) (Match s' bs')) →
    (∀ u t t', P true t t' → P true (Guard u t) t') →
    (∀ s bs t', Forall (fun p => P true (snd p) t') bs → P true (Match s bs) t') →
    (∀ b u' t t', open_top T u' → P true t t' → P b t (Guard u' t')) →
    (∀ s' bs' p' t, T s' → In p' bs' → P true t (snd p') → P true t (Match s' bs')) →
    ∀ b t t', tt b t t' → P b t t'.
  Proof.
    intros H1 H2 H3 H4 H5 H6 H7 H8. fix IH 4.
    intros b t t' [ | |b0 u u' t0 t0' Hu Ht|b0 s s' bs bs' Hs F|u t0 t0' Ht|s bs t0' F
      | |].
    - apply H1.
    - apply H2; auto.
    - apply H3; [exact Hu|apply IH, Ht].
    - apply H4; [exact Hs|]. induction F as [|p p' bs bs' [E K] _ IHF]; constructor; auto.
    - apply H5, IH, Ht.
    - apply H6. induction F as [|p bs K _ IHF]; constructor; auto.
    - apply H7; auto.
    - eapply H8; eauto.
  Qed.
  (** After an unknown demand, a leaf that is sound for each leaf is sound for each
      trace. *)
  Lemma co_tree_all t a' : (∀ a, PA true a a') → tt true t (Ret a').
  Proof.
    intros H. revert t. fix IH 1. intros [|a|u t|s bs].
    - constructor.
    - constructor. auto.
    - apply te_drop, IH.
    - apply te_split. induction bs as [|p bs IHb]; constructor; auto.
  Qed.
End co_tree.
(** The relations for the parts of a node can only grow after an unknown demand. *)
Definition grows {A A'} (P : bool → A → A' → Prop) : Prop :=
  ∀ b a a', P b a a' → P true a a'.
(** An unknown demand above the 2 traces keeps the relation. *)
Lemma co_up {A A' : Type} T PG PS (PA : bool → A → A' → Prop) b b' t t' :
  grows PG → grows PS → grows PA → (b = true → b' = true) →
  co_tree T PG PS PA b t t' → co_tree T PG PS PA b' t t'.
Proof.
  intros G1 G2 G3 L H. destruct b, b'; auto; [now discriminate L|]. clear L.
  revert H. generalize false. revert t t'.
  assert (∀ b t t', co_tree T PG PS PA b t t' → co_tree T PG PS PA true t t') as X;
    [|eauto].
  apply co_tree_rule; intros; econstructor; eauto.
Qed.
(** The rules for the operations on traces. *)
Lemma co_bind {A A' B B' : Type} T PG PS (PA : bool → A → A' → Prop)
  (PB : bool → B → B' → Prop) b t t' k k' :
  co_tree T PG PS PA b t t' →
  (∀ i a a', (b = true → i = true) → PA i a a' → co_tree T PG PS PB i (k a) (k' a')) →
  co_tree T PG PS PB b (bind t k) (bind t' k').
Proof.
  intros H K. revert b t t' H K. apply (co_tree_rule _ _ _ _ (fun b t t' =>
    (∀ i a a', (b = true → i = true) → PA i a a' → co_tree T PG PS PB i (k a) (k' a')) →
    co_tree T PG PS PB b (bind t k) (bind t' k'))); simpl; intros;
    try (constructor; auto; fail); auto.
  - constructor; auto. induction H0 as [|p p' bs bs' [E Q] _ IH]; simpl; constructor;
    auto.
  - constructor. induction H; simpl; constructor; auto.
  - eapply te_pick with (p' := (fst p', bind (snd p') k')); auto.
    apply in_map_iff. exists p'. auto.
Qed.
Lemma co_left {A B B' : Type} T PG PS (PB : bool → B → B' → Prop) (t : trace A) k t' :
  (∀ a, co_tree T PG PS PB true (k a) t') → co_tree T PG PS PB true (bind t k) t'.
Proof.
  intros K. revert t. fix IH 1.
  intros [|a|u t|s bs]; simpl; auto; try (constructor; auto; fail).
  constructor. induction bs as [|p bs IHb]; simpl; constructor; simpl; auto.
Qed.
Lemma co_tmap {A A' B B' : Type} T T' PG PS (PA : bool → A → A' → Prop) PG' PS'
  (PB : bool → B → B' → Prop) g g' gs gs' h h' b t t' :
  (∀ i u u', PG i u u' → PG' i (g u) (g' u')) →
  (∀ i s s', PS i s s' → PS' i (gs s) (gs' s')) →
  (∀ i a a', PA i a a' → PB i (h a) (h' a')) →
  (∀ u, open_top T u → open_top T' (g' u)) → (∀ s, T s → T' (gs' s)) →
  co_tree T PG PS PA b t t' →
  co_tree T' PG' PS' PB b (tmap g gs h t) (tmap g' gs' h' t').
Proof.
  intros H1 H2 H3 H4 H5. revert b t t'. apply co_tree_rule; simpl; intros;
    try (constructor; auto; fail).
  - constructor; auto. induction H0 as [|p p' bs bs' [E Q] _ IH]; simpl; constructor;
    auto.
  - constructor. induction H; simpl; constructor; auto.
  - eapply te_pick with (p' := (fst p', tmap g' gs' h' (snd p'))); auto.
    apply in_map_iff. exists p'. auto.
Qed.
(** A change of the relations. The relation [QG] is about the guards of [t], and [QS] and
    [QA] are about its scrutinees and its leaves. *)
Lemma co_tree_mono {A A' : Type} (T T' : shdw → Prop) PG PS (PA : bool → A → A' → Prop)
  PG' PS' (PB : bool → A → A' → Prop) QG QS QA b t t' :
  (∀ i u u', PG i u u' → QG u → PG' i u u') → (∀ i s s', PS i s s' → QS s → PS' i s s') →
  (∀ i a a', PA i a a' → QA a → PB i a a') → (∀ s, T s → T' s) →
  co_tree T PG PS PA b t t' → trall QG QS QA t → co_tree T' PG' PS' PB b t t'.
Proof.
  intros H1 H2 H3 H4. revert b t t'.
  assert (∀ u, open_top T u → open_top T' u) as H5 by (intros [[]| | | |]; simpl; auto).
  apply (co_tree_rule _ _ _ _
    (fun b t t' => trall QG QS QA t → co_tree T' PG' PS' PB b t t'));
    simpl; intros; try (constructor; intuition auto; fail).
  - destruct H6 as [Q1 Q2]. constructor; auto. clear Q1.
    induction H0 as [|p p' bs bs' [E Q] _ IH]; simpl in *; constructor; intuition auto.
  - destruct H0 as [_ Q2]. constructor.
    induction H; simpl in *; constructor; intuition auto.
  - eapply te_pick; eauto.
Qed.
Lemma trall_all {A : Type} (t : trace A) :
    trall (fun _ => True) (fun _ => True) (fun _ => True) t.
Proof.
  revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto. split; auto.
  induction bs; simpl; auto.
Qed.

(** ** The relation and the operations on anchors *)

(** A change of the set [T] and of the relation on names. The second relation must hold
    for the related names of the 2 values. *)
Lemma co_mono_all T T' R R' (HT : ∀ s, T s → T' s) :
  (∀ c c', co_comp T R c c' → (∀ a a', R a a' → a ≤ sup_comp c → a' ≤ sup_comp c' →
    R' a a') → co_comp T' R' c c') ∧
  (∀ c c', co_shdw T R c c' → (∀ a a', R a a' → a ≤ sup_shdw c → a' ≤ sup_shdw c' →
    R' a a') → co_shdw T' R' c c') ∧
  (∀ c c', co_nv T R c c' → (∀ a a', R a a' → a ≤ sup_nv c → a' ≤ sup_nv c' →
    R' a a') → co_nv T' R' c c') ∧
  (∀ c c', co_wvl T R c c' → (∀ a a', R a a' → a ≤ sup_wvl c → a' ≤ sup_wvl c' →
    R' a a') → co_wvl T' R' c c') ∧
  (∀ c c', co_vl T R c c' → (∀ a a', R a a' → a ≤ sup_vl c → a' ≤ sup_vl c' →
    R' a a') → co_vl T' R' c c') ∧
  (∀ c c', co_vls T R c c' → (∀ a a', R a a' → a ≤ sup_vls c → a' ≤ sup_vls c' →
    R' a a') → co_vls T' R' c c') ∧
  (∀ c c', co_st T R c c' → (∀ a a', R a a' → a ≤ sup_st c → a' ≤ sup_st c' →
    R' a a') → co_st T' R' c c').
Proof.
  co_induct; simpl in *; intros; constructor; auto;
    match goal with H : (∀ a a', _ → _ → _ → R' a a') → ?G |- ?G =>
      apply H; intros a0 a0' ? ? ?;
      match goal with K : ∀ a a', _ → _ → _ → R' a a' |- _ => apply K; auto; lia end end.
Qed.
Section su.
  Context (T : shdw → Prop) (HT : ∀ g k s, T s → T (su_shdw g k s)).
  Context (R R' : loc → loc → Prop) (g g' : nat → anc → wvl).
  Context (HB : ∀ k i, co_wvl T R' (g k (B i)) (g' k (B i))).
  Context (HF : ∀ k a a', R a a' → co_wvl T R' (g k (F a)) (g' k (F a'))).
  (** Replace the anchors of the 2 sides by related weak values. *)
  Lemma co_su_all :
    (∀ c c', co_comp T R c c' → ∀ k, co_comp T R' (su_comp g k c) (su_comp g' k c')) ∧
    (∀ c c', co_shdw T R c c' → ∀ k, co_shdw T R' (su_shdw g k c) (su_shdw g' k c')) ∧
    (∀ c c', co_nv T R c c' → ∀ k, co_nv T R' (su_nv g k c) (su_nv g' k c')) ∧
    (∀ c c', co_wvl T R c c' → ∀ k, co_wvl T R' (su_wvl g k c) (su_wvl g' k c')) ∧
    (∀ c c', co_vl T R c c' → ∀ k, co_vl T R' (su_vl g k c) (su_vl g' k c')) ∧
    (∀ c c', co_vls T R c c' → ∀ k, co_vls T R' (su_vls g k c) (su_vls g' k c')) ∧
    (∀ c c', co_st T R c c' → ∀ k, co_st T R' (su_st g k c) (su_st g' k c')).
  Proof.
    co_induct; simpl in *; intros; auto; try (constructor; auto; fail).
    constructor. match goal with H : T _ |- _ => exact (HT g' k _ H) end.
  Qed.
End su.
(** A replacement of the anchors keeps a value without a rank. *)
Lemma rk_su_all g :
  (∀ c k, rk_comp c = None → rk_comp (su_comp g k c) = None) ∧
  (∀ c k, rk_shdw c = None → rk_shdw (su_shdw g k c) = None) ∧
  (∀ c k, rk_nv c = None → rk_nv (su_nv g k c) = None) ∧
  (∀ c k, rk_wvl c = None → rk_wvl (su_wvl g k c) = None) ∧
  (∀ c k, rk_vl c = None → rk_vl (su_vl g k c) = None) ∧
  (∀ c k, rk_vls c = None → rk_vls (su_vls g k c) = None) ∧
  (∀ c k, rk_st c = None → rk_st (su_st g k c) = None).
Proof.
  assert (∀ m k, (rk_st m = None → rk_st (su_st g k m) = None) →
    rk_comp (Others m) = None → rk_comp (su_comp g k (Others m)) = None) as Q.
  { intros m k IH H. destruct m; [reflexivity|..]; apply (rk_others (su_st g k _)), IH;
      exact (proj1 (S_none _) H). }
  apply dom_mutind; intros; try (apply Q; auto; fail); simpl in *; try discriminate; auto;
    repeat rewrite ?S_none, ?rmax_none in *; intuition auto.
Qed.
(** The 2 sets of shadows are stable under a replacement of the anchors. *)
Lemma top_su g k s : is_top s → is_top (su_shdw g k s).
Proof. now intros ->. Qed.
Lemma rank_su g k s : no_rank s → no_rank (su_shdw g k s).
Proof. apply (proj1 (proj2 (rk_su_all g))). Qed.
Lemma open_su (T : shdw → Prop) g k u : (∀ s, T s → T (su_shdw g k s)) → open_top T u →
    open_top T (su_vl g k u).
Proof. intros H. destruct u as [[]| | | |]; simpl; auto. Qed.

(** ** The comparison of addresses *)

(** 2 equal values have a rank, because a comparison with the empty store is [false]. *)
Lemma same_rank_r :
  (∀ c c', same_comp c c' = true → rk_comp c' ≠ None) ∧
  (∀ c c', same_shdw c c' = true → rk_shdw c' ≠ None) ∧
  (∀ c c', same_nv c c' = true → rk_nv c' ≠ None) ∧ (∀ w : wvl, True) ∧
  (∀ c c', same_vl c c' = true → rk_vl c' ≠ None) ∧
  (∀ c c', same_vls c c' = true → rk_vls c' ≠ None) ∧
  (∀ c c', same_st c c' = true → rk_st c' ≠ None).
Proof.
  apply dom_mutind; intros; auto;
    match goal with |- _ ?x ≠ None => destruct x end; try discriminate;
    try (match goal with H : same_comp (Others ?m) (Others ?m') = true |- _ =>
      destruct m'; [destruct m; discriminate|..]; cbn [rk_comp]; rewrite S_some;
        eauto end);
    simpl in *; try discriminate;
    rewrite ?andb_true_iff in *; rewrite ?S_some, ?rmax_some; intuition eauto.
Qed.
Lemma same_rank_l :
  (∀ c c', same_comp c c' = true → rk_comp c ≠ None) ∧
  (∀ c c', same_shdw c c' = true → rk_shdw c ≠ None) ∧
  (∀ c c', same_nv c c' = true → rk_nv c ≠ None) ∧ (∀ w : wvl, True) ∧
  (∀ c c', same_vl c c' = true → rk_vl c ≠ None) ∧
  (∀ c c', same_vls c c' = true → rk_vls c ≠ None) ∧
  (∀ c c', same_st c c' = true → rk_st c ≠ None).
Proof.
  apply dom_mutind; intros; auto;
    match goal with H : _ _ ?x = true |- _ => destruct x end; try discriminate;
    try (match goal with H : same_comp (Others ?m) (Others ?m') = true |- _ =>
      destruct m; [destruct m'; discriminate|..]; cbn [rk_comp]; rewrite S_some;
        eauto end);
    simpl in *; try discriminate;
    rewrite ?andb_true_iff in *; rewrite ?S_some, ?rmax_some; intuition eauto.
Qed.
(** The shadow has no rank, and an unknown demand is above this node. *)
Notation nr b := (late no_rank b).
(** The value has a rank, or no unknown demand is above this node. *)
Definition ranked (b : bool) (r : option nat) : Prop := b = true → r ≠ None.
Lemma ranked_max b r r' : ranked b (rmax r r') ↔ ranked b r ∧ ranked b r'.
Proof. unfold ranked. rewrite rmax_some. tauto. Qed.
Lemma ranked_S b r : ranked b (option_map S r) ↔ ranked b r.
Proof. unfold ranked. now rewrite S_some. Qed.
Lemma ranked_others b m : ranked b (rk_comp (Others m)) → ranked b (rk_st m).
Proof. intros H E. apply rk_others_some; auto. Qed.
(** The comparison has the same answer on the 2 sides, when the abstract values have a
    rank. *)
Lemma same_co_all b R R2 :
  (∀ c c', co_comp (nr b) R c c' → ∀ d d', co_comp (nr b) R2 d d' →
    ranked b (rk_comp c') → ranked b (rk_comp d') → same_comp c d = same_comp c' d') ∧
  (∀ c c', co_shdw (nr b) R c c' → ∀ d d', co_shdw (nr b) R2 d d' →
    ranked b (rk_shdw c') → ranked b (rk_shdw d') → same_shdw c d = same_shdw c' d') ∧
  (∀ c c', co_nv (nr b) R c c' → ∀ d d', co_nv (nr b) R2 d d' →
    ranked b (rk_nv c') → ranked b (rk_nv d') → same_nv c d = same_nv c' d') ∧
  (∀ c c', co_wvl (nr b) R c c' → True) ∧
  (∀ c c', co_vl (nr b) R c c' → ∀ d d', co_vl (nr b) R2 d d' →
    ranked b (rk_vl c') → ranked b (rk_vl d') → same_vl c d = same_vl c' d') ∧
  (∀ c c', co_vls (nr b) R c c' → ∀ d d', co_vls (nr b) R2 d d' →
    ranked b (rk_vls c') → ranked b (rk_vls d') → same_vls c d = same_vls c' d') ∧
  (∀ c c', co_st (nr b) R c c' → ∀ d d', co_st (nr b) R2 d d' →
    ranked b (rk_st c') → ranked b (rk_st d') → same_st c d = same_st c' d').
Proof.
  assert (∀ s, nr b s → ranked b (rk_shdw s) → False) as Z.
  { intros s [E H] Q. exact (Q E H). }
  co_induct; auto;
    match goal with H : _ (nr b) R2 _ _ |- _ => destruct H end;
    try (exfalso; eapply Z; eauto; fail);
    try (repeat match goal with H : ranked b (rk_comp (Others _)) |- _ =>
      apply ranked_others in H end; simpl; auto; fail);
    simpl in *; auto; rewrite ?ranked_S, ?ranked_max in *; try reflexivity;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end;
    repeat match goal with K : ∀ d d', _ → _ → _ → _ = _ |- _ =>
      erewrite K by eassumption; clear K end; reflexivity.
Qed.
(** The induction on 1 hypothesis with a fixed [T] and a fixed [R]. *)
Ltac ind H :=
  match type of H with
  | _ ?T ?R _ _ =>
    let is_top := fresh in let R0 := fresh in let E1 := fresh in let E2 := fresh in
    remember T as is_top eqn:E1 in H; remember R as R0 eqn:E2 in H; induction H; subst;
    repeat match goal with K : ?x = ?x → _ |- _ => specialize (K eq_refl) end
  end.
(** 2 addresses with a known comparison have a rank. *)
Lemma acmp_same s s' r : acmp (vl_sh s) (vl_sh s') = Some r → same_shdw s s' = true ∨
  ∃ c i c' j, s = New c i ∧ s' = New c' j ∧ same_comp c c' = true.
Proof.
  destruct s, s'; cbn [acmp]; intros H;
    try (left; destruct (same_shdw _ _); [reflexivity|discriminate]).
  right. destruct (same_comp c c0) eqn:E; [|discriminate]. eauto 10.
Qed.
Lemma acmp_rank a b r : acmp a b = Some r → rk_vl a ≠ None ∧ rk_vl b ≠ None.
Proof.
  intros H. destruct a as [|s| | |], b as [|s'| | |]; try discriminate;
    try (destruct s; discriminate).
  - apply acmp_same in H as [H|(c & i & c' & j & -> & -> & H)].
    + split; [apply same_rank_l in H|apply same_rank_r in H]; auto.
    + split; [apply same_rank_l in H|apply same_rank_r in H]; auto.
  - split; discriminate.
Qed.
(** The comparison of 2 abstract addresses is sound. It has the same answer, or it is not
    known because 1 address has no rank. *)
Lemma acmp_co b R a a' d d' : co_vl (nr b) R a a' → co_vl (nr b) R d d' →
  acmp a' d' = acmp a d ∨
  (b = true ∧ acmp a' d' = None ∧ (rk_vl a' = None ∨ rk_vl d' = None)).
Proof.
  intros H K. assert (ranked b (rk_vl a') → ranked b (rk_vl d') → acmp a' d' = acmp a d)
    as X.
  { intros Ea Eb.
    destruct H as [? ? [E H]|? ? H|? ? H|? ? ? ? ? H|? ? ? H|];
      try (exfalso; exact (Ea E H));
      destruct K as [? ? [E' K]|? ? K|? ? K|? ? ? ? ? K|? ? ? K|];
      try (exfalso; exact (Eb E' K)); try reflexivity; try (destruct H; reflexivity);
      try (destruct K; reflexivity).
    simpl in Ea, Eb.
    assert (same_shdw s s0 = same_shdw s' s'0) as X.
    { eapply (proj1 (proj2 (same_co_all b R R))); eauto. }
    destruct H, K; cbn [acmp]; rewrite ?X; try reflexivity. simpl in Ea, Eb.
    match goal with C1 : co_comp _ _ ?c ?c', C2 :
      co_comp _ _ ?e ?e' |- _ = (if same_comp ?c ?e then _ else _) =>
      replace (same_comp c e) with (same_comp c' e'); [reflexivity|symmetry];
      apply (proj1 (same_co_all b R R) c c' C1 e e' C2); auto end. }
  destruct b; [|left; apply X; discriminate].
  pose proof (acmp_rank a' d') as AR.
  destruct (rk_vl a') as [i|] eqn:Ea;
    [|right; destruct (acmp a' d') as [r|]; auto; destruct (AR r); congruence].
  destruct (rk_vl d') as [j|] eqn:Eb;
    [|right; destruct (acmp a' d') as [r|]; auto; destruct (AR r); congruence].
  left. apply X; intros _; discriminate.
Qed.
(** The address of an allocation, and the answer of a choice. *)
Lemma new_at_co b R m m' k : co_st (nr b) R m m' →
    co_vl (nr b) R (new_at m k) (new_at m' k).
Proof.
  intros H. revert k. ind H; intros k; simpl; auto with cov.
Qed.
Lemma new_at_rank m k : rk_vl (new_at m k) = None → rk_st m = None.
Proof.
  revert k. induction m; intros k; simpl; rewrite ?rmax_none; try discriminate; eauto.
Qed.
Lemma pick_at_co b R m m' k : co_st (nr b) R m m' →
    co_vl (nr b) R (pick_at m k) (pick_at m' k).
Proof.
  intros H. revert k. ind H; intros k; simpl; auto with cov.
  unfold vbool. destruct (ω k); auto with cov.
Qed.

(** ** Reads of cells and variables *)

(** The relation on the answers to a read of a cell. *)
Definition co_answer b R (r r' : ans) : Prop :=
  match r', r with
  | Known v', Known v => co_vl (nr b) R v v'
  | Wait s', _ => nr b s' ∨ ∃ s, r = Wait s ∧ co_shdw (nr b) R s s'
  | Wrong, Wrong => True | _, _ => False
  end.
(** The search in a history is sound. *)
Lemma walk_co b R m m' a a' : co_st (nr b) R m m' → co_vl (nr b) R a a' →
  co_answer b R (walk m a) (walk m' a').
Proof.
  intros H Ha.
  ind H; simpl; auto.
  - left. destruct H as [E H]. split; auto. unfold no_rank in *. simpl in *.
    now rewrite H.
  - right. eexists. split; [reflexivity|]. constructor; auto with cov.
  - destruct (acmp_co b R a a' _ _ Ha (new_at_co b R m m' 0 H)) as [E|[E0 [E1 E2]]].
    + rewrite E. destruct (acmp a (new_at m 0)) as [[]|]; simpl; auto.
      right. eexists. split; [reflexivity|]. constructor; auto with cov.
    + rewrite E1. left. split; auto. unfold no_rank. simpl. rewrite S_none, !rmax_none.
      destruct E2; auto. left. left. eapply new_at_rank; eauto.
  - destruct (acmp_co b R a a' a0 a'0 Ha H0) as [E|[E0 [E1 E2]]].
    + rewrite E. destruct (acmp a a0) as [[]|]; simpl; auto.
      right. eexists. split; [reflexivity|]. constructor; auto with cov.
    + rewrite E1. left. split; auto. unfold no_rank. simpl. rewrite S_none, !rmax_none.
      tauto.
Qed.
(** The search for an address without a rank never finds a value. *)
Lemma walk_top m a : rk_vl a = None →
  match walk m a with Known _ => False | Wait s => no_rank s | Wrong => True end.
Proof.
  intros E. assert (∀ b, acmp a b = None) as N.
  { intros b. destruct (acmp a b) eqn:F; auto. apply acmp_rank in F as [F _].
    congruence. }
  assert (∀ m, no_rank (Deref m a)) as D.
  { intros m1. unfold no_rank. simpl. rewrite S_none, rmax_none. auto. }
  induction m; simpl; auto; rewrite N; auto.
Qed.
(** A read of a cell is sound. *)
Lemma look_co b R m m' a a' : co_st (nr b) R m m' → co_vl (nr b) R a a' →
  co_answer b R (look m a) (look m' a').
Proof.
  intros H Ha. pose proof (walk_co b R m m' a a' H Ha) as W.
  destruct Ha as [v s' [E H0]| | | | |]; simpl; auto; try exact I.
  pose proof (walk_top m' (vl_sh s') H0) as N. destruct (walk m' (vl_sh s')) as [v'|s1|].
  - destruct N.
  - simpl. left. split; auto.
  - simpl in *. destruct v; auto.
Qed.
(** The state for the next yield. *)
Lemma next_co b R m m' : co_st (nr b) R m m' →
  match next m' with
  | Some m1' => ∃ m1, next m = Some m1 ∧ co_st (nr b) R m1 m1'
  | None => (b = true ∧ rk_st m' = None) ∨ next m = None
  end.
Proof.
  intros H. ind H; simpl; eauto;
    match goal with |- match next ?x with _ => _ end => destruct (next x); auto end;
    rewrite ?rmax_none; intuition auto.
Qed.
Lemma resume_co b R m m' : co_st (nr b) R m m' → co_out (nr b) R (resume m) (resume m').
Proof.
  intros H. pose proof (next_co b R m m' H) as N. unfold resume.
  destruct (next m') as [m1'|].
  - destruct N as (m1 & -> & N). split; simpl; auto. repeat constructor.
  - destruct N as [[E N]|N]; [|rewrite N; split; simpl; auto with cov].
    split; [apply co_top|apply co_mtop]; exact (conj E (rk_others _ N)).
Qed.
(** The unrolling of a recursive value. *)
Lemma late_su (T : shdw → Prop) b g k s : (∀ s, T s → T (su_shdw g k s)) → late T b s →
  late T b (su_shdw g k s).
Proof. intros H [E Hs]. split; auto. Qed.
Lemma unroll_co b R v v' : co_vl (nr b) R v v' → co_vl (nr b) R (unroll v) (unroll v').
Proof.
  intros H. unfold unroll. eapply (co_su_all (nr b)) with (R := R); [| | |exact H]; simpl.
  - intros g k s. apply late_su. apply rank_su.
  - intros k i. destruct (Nat.eqb i k); constructor; auto.
  - intros k a a' Ha. constructor; auto.
Qed.
(** The relation on optional values. *)
Definition co_opt {A A'} (P : A → A' → Prop) (o : option A) (o' : option A') : Prop :=
  match o, o' with Some a, Some a' => P a a' | None, _ => True | _, _ => False end.
(** The value of a variable, a field, and the environment of a module. *)
Lemma read_co b R x σ σ' : co_nv (nr b) R σ σ' →
  co_opt (co_vl (nr b) R) (read x σ) (read x σ').
Proof.
  assert (∀ s, nr b s → nr b (Read s x)) as Z.
  { intros s [E0 E]. split; auto. unfold no_rank in *. simpl. now rewrite E. }
  intros H. ind H; simpl; auto with cov.
  - destruct (read x σ); simpl; auto. constructor; auto.
  - destruct (String.eqb x x0); auto. destruct H; simpl; auto. apply unroll_co; auto.
Qed.
Lemma vnth_co T R i vs vs' : co_vls T R vs vs' →
    co_opt (co_vl T R) (vnth i vs) (vnth i vs').
Proof.
  intros H. revert i. ind H; intros i; simpl; auto. destruct i; simpl; auto.
Qed.
Lemma vlen_co T R vs vs' : co_vls T R vs vs' → vlen vs = vlen vs'.
Proof. intros H. ind H; simpl; auto. Qed.
Lemma to_nv_co T R v v' : co_vl T R v v' → co_opt (co_nv T R) (to_nv v) (to_nv v').
Proof. destruct 1; simpl; auto with cov. destruct (to_nv v); simpl; auto with cov. Qed.
Lemma co_oret {A A'} T PG PS (PA : bool → A → A' → Prop) b o o' : co_opt (PA b) o o' →
  co_tree T PG PS PA b (oret o) (oret o').
Proof. destruct o, o'; simpl; intros; try contradiction; constructor; auto. Qed.
(** The demand of a value. *)
Lemma isopen_co T R u u' : co_vl T R u u' → open_top T u' ∨ isopen u = isopen u'.
Proof.
  destruct 1; simpl; auto; destruct H; simpl; auto; destruct H; simpl; auto.
Qed.
Lemma demand_co {A A' : Type} T R (PA : bool → A → A' → Prop) b u u' t t' :
  co_vl (late T b) R u u' → co_tr T R PA b t t' →
  co_tr T R PA b (demand u t) (demand u' t').
Proof.
  intros Hu Ht. unfold demand. destruct (isopen_co _ R u u' Hu) as [O| ->].
  - assert (b = true) as -> by (destruct u' as [[]| | | |]; simpl in O; try contradiction;
      apply O).
    destruct (isopen u), (isopen u'); try (constructor; auto; fail); auto.
    apply te_skip; [destruct u' as [[]| | | |]; simpl in *; try contradiction; apply O|].
    exact Ht.
  - destruct (isopen u'); auto. constructor; auto.
Qed.
Lemma demand_left {A A' : Type} T PG PS (PA : bool → A → A' → Prop) u t t' :
  co_tree T PG PS PA true t t' → co_tree T PG PS PA true (demand u t) t'.
Proof. unfold demand. destruct (isopen u); auto. constructor. auto. Qed.
(** The relations on the types grow after an unknown demand. *)
Lemma late_mono T R b b' : (b = true → b' = true) →
  (∀ c c', co_comp (late T b) R c c' → co_comp (late T b') R c c') ∧
  (∀ c c', co_shdw (late T b) R c c' → co_shdw (late T b') R c c') ∧
  (∀ c c', co_nv (late T b) R c c' → co_nv (late T b') R c c') ∧
  (∀ c c', co_wvl (late T b) R c c' → co_wvl (late T b') R c c') ∧
  (∀ c c', co_vl (late T b) R c c' → co_vl (late T b') R c c') ∧
  (∀ c c', co_vls (late T b) R c c' → co_vls (late T b') R c c') ∧
  (∀ c c', co_st (late T b) R c c' → co_st (late T b') R c c').
Proof.
  intros L. assert (∀ s, late T b s → late T b' s) as K by (intros s [E H]; split; auto).
  destruct (co_mono_all _ _ R R K) as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  repeat match goal with |- _ ∧ _ => split end; auto.
Qed.
Lemma late_grows T R :
  grows (fun i => co_shdw (late T i) R) ∧ grows (fun i => co_nv (late T i) R) ∧
  grows (fun i => co_wvl (late T i) R) ∧ grows (fun i => co_vl (late T i) R) ∧
  grows (fun i => co_vls (late T i) R) ∧ grows (fun i => co_st (late T i) R) ∧
  grows (co_outs T R).
Proof.
  repeat match goal with |- _ ∧ _ => split end; intros i a a' H;
    destruct (late_mono T R i true ltac:(auto)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7);
    try (destruct H; split); auto.
Qed.
(** The same for traces with 1 of these relations on the leaves. *)
Lemma late_up {A A' : Type} T R (PA : bool → A → A' → Prop) b b' t t' : grows PA →
  (b = true → b' = true) → co_tr T R PA b t t' → co_tr T R PA b' t t'.
Proof.
  destruct (late_grows T R) as (G1 & _ & _ & G2 & _). intros. eapply co_up; eauto.
Qed.

(** ** Linking *)

(** The conditions on the 2 functions that linking calls. The input value of [lk] has
    only the shadow [top] as a top value. The other inputs can have each shadow
    without a rank. *)
Definition en_co (en en' : nv → st → body → trace (vl * st)) : Prop :=
  ∀ i R σ σ' m m' b b', (R 0 0 : Prop) → co_nv (nr i) R σ σ' → co_st (nr i) R m m' →
    co_body b b' →
    co_tr no_rank R (co_outs no_rank R) i (en σ m b) (en' σ' m' b').
Definition lk_co (lk lk' : nv → st → vl → trace vl) : Prop :=
  ∀ i R σ σ' m m' v v', (R 0 0 : Prop) → co_nv (nr i) R σ σ' → co_st (nr i) R m m' →
    co_vl (late is_top i) R v v' →
    co_tr no_rank R (fun i => co_vl (nr i) R) i (lk σ m v) (lk' σ' m' v').

(** The top value and the top state are sound for each value and each state. *)
Lemma co_any T R s c : T s → T (Ans c) → ∀ p, co_out T R p (vl_sh s, st_ans c).
Proof. intros H1 H2 p. split; simpl; auto with cov. Qed.

(** An element of the first list has a related element in the second list. *)
Lemma F2_left {A B} (P : A → B → Prop) l l' :
  Forall2 P l l' → ∀ a, In a l → ∃ b, In b l' ∧ P a b.
Proof.
  induction 1 as [|a b l l' H _ IH]; intros a' []; subst; [exists b; simpl; auto|].
  destruct (IH a') as (b' & ? & ?); auto. exists b'. simpl. auto.
Qed.
(** The selection of a branch. *)
Lemma sel_in {A} c n (bs : brs vl shdw A) :
  sel c n bs = Bot ∨ ∃ b, In b bs ∧ sel c n bs = snd b.
Proof.
  induction bs as [|[[c' n'] t] bs IH]; simpl; auto.
  destruct (_ && _)%bool; [right; eauto|].
  destruct IH as [IH|(b & H1 & H2)]; [auto|right; eauto].
Qed.
Lemma branch_left {A A' : Type} T PG PS (PA : bool → A → A' → Prop) v bs t' :
  Forall (fun p => co_tree T PG PS PA true (snd p) t') bs →
    co_tree T PG PS PA true (branch v bs) t'.
Proof.
  intros F. destruct v; simpl; try constructor; auto.
  destruct (sel_in c (vlen vs) bs) as [->|(p & H & ->)]; [constructor|].
  rewrite Forall_forall in F. auto.
Qed.
Lemma branch_co {A A' : Type} T R (PA : bool → A → A' → Prop) b v v' bs bs' :
  co_vl (late T b) R v v' →
  Forall2 (fun p p' => fst p = fst p' ∧ co_tr T R PA b (snd p) (snd p')) bs bs' →
  co_tr T R PA b (branch v bs) (branch v' bs').
Proof.
  intros Hv F.
  destruct Hv as [v s' [-> H]| | | |c vs vs' H|]; try (constructor; auto; fail).
  - apply branch_left, Forall_forall. intros p Hp.
    destruct (F2_left _ _ _ F p Hp) as (p' & H1 & _ & H2).
    eapply te_pick; eauto.
  - simpl. rewrite <- (vlen_co _ _ _ _ H). generalize (vlen vs). intros n.
    induction F as [|[[c1 n1] t] [q t'] bs bs' [E K] F IH]; simpl; [constructor|].
    simpl in E, K. subst q. destruct (_ && _)%bool; auto.
Qed.

Section link.
  Context (en en' : nv → st → body → trace (vl * st)) (lk lk' : nv → st → vl → trace vl).
  Context (Hen : en_co en en') (Hlk : lk_co lk lk').
  Context (R : loc → loc → Prop) (R0 : R 0 0).

  (** The 4 operations that linking does on a shadow. *)
  Lemma ap_co b f f' a a' m m' : co_vl (nr b) R f f' → co_vl (nr b) R a a' →
      co_st (nr b) R m m' →
    co_tr no_rank R (co_outs no_rank R) b (ap en f a m) (ap en' f' a' m').
  Proof.
    intros Hf Ha Hm. destruct Hf as [f s' [-> H]| | | | |]; try (constructor; fail).
    - simpl. apply co_tree_all, co_any; split; auto; unfold no_rank in *; simpl;
        now rewrite H.
    - constructor. split; simpl; auto 7 with cov.
    - simpl. apply Hen; auto with cov.
  Qed.
  Lemma rd_co b x v v' : co_vl (nr b) R v v' →
      co_tr no_rank R (fun i => co_vl (nr i) R) b (rd x v) (rd x v').
  Proof.
    intros H. destruct H as [v s' [-> H]|? ? H| | | |]; try (constructor; fail).
    - simpl. apply co_tree_all. intros a. constructor. split; auto.
      unfold no_rank in *. simpl. now rewrite H.
    - simpl. apply co_oret, read_co, H.
    - constructor. auto with cov.
  Qed.
  Lemma ds_co b c i v v' : co_vl (nr b) R v v' →
      co_tr no_rank R (fun i => co_vl (nr i) R) b (ds c i v) (ds c i v').
  Proof.
    intros H. destruct H as [v s' [-> H]| | | |c0 vs vs' H|]; try (constructor; fail).
    - simpl. apply co_tree_all. intros a. constructor. split; auto.
      unfold no_rank in *. simpl. now rewrite H.
    - constructor. auto with cov.
    - simpl. destruct (String.eqb c c0); [|constructor]. apply co_oret, vnth_co, H.
  Qed.
  Lemma dr_co b m m' a a' : co_st (nr b) R m m' → co_vl (nr b) R a a' →
    co_tr no_rank R (fun i => co_vl (nr i) R) b (dr m a) (dr m' a').
  Proof.
    intros Hm Ha. pose proof (look_co b R m m' a a' Hm Ha) as L. unfold dr.
    destruct (look m' a') as [v'|s'|]; simpl in L.
    - destruct (look m a); try contradiction. now constructor.
    - destruct L as [[-> L]|(s & -> & L)];
        [apply co_tree_all; intros; now constructor|]. constructor. auto with cov.
    - destruct (look m a); try contradiction. constructor.
  Qed.

  Context (σ0 σ0' : nv) (m0 m0' : st) (b : bool).
  Context (Hσ : co_nv (nr b) R σ0 σ0') (Hm : co_st (nr b) R m0 m0').
  (** Linking into a recursive value. The 2 sides select different fresh names, so the
      relation on names gets 1 more pair. *)
  Lemma mu_co v v' : co_vl (late is_top b) R v v' →
    co_tr no_rank R (fun i => co_wvl (nr i) R) b (link_wvl en lk σ0 m0 (wvl_mu v))
      (link_wvl en' lk' σ0' m0' (wvl_mu v')).
  Proof.
    intros Hv. cbn [link_wvl]. set (ℓ := fresh σ0 m0 v). set (ℓ' := fresh σ0' m0' v').
    set (R1 := fun a a' => (R a a' ∧ a ≠ ℓ ∧ a' ≠ ℓ') ∨ (a = ℓ ∧ a' = ℓ')).
    assert (∀ a a', R a a' → a < ℓ → a' < ℓ' → R1 a a') as X.
    { intros a a' H1 H2 H3. left. repeat split; auto; lia. }
    assert (co_tr no_rank R1 (fun i => co_vl (nr i) R1) b (lk σ0 m0 (su_vl (op ℓ) 0 v))
      (lk' σ0' m0' (su_vl (op ℓ') 0 v'))) as L.
    { apply Hlk; [left; unfold ℓ, ℓ', fresh; auto| | |].
      3:{ eapply (co_su_all (late is_top b)) with (R := R1).
          - intros g k s. apply late_su, top_su.
          - intros k i. simpl. destruct (Nat.eqb i k); constructor. right. auto.
          - intros k a a' Ha. constructor. exact Ha.
          - eapply (co_mono_all (late is_top b) (late is_top b) R R1); auto.
            intros a a' H1 H2 H3. apply X; auto; unfold ℓ, ℓ', fresh; lia. }
      all: eapply (co_mono_all (nr b) (nr b) R R1); auto;
        intros a a' H1 H2 H3; apply X; auto; unfold ℓ, ℓ', fresh; lia. }
    assert (∀ i g k s, nr i s → nr i (su_shdw g k s)) as Sn
      by (intros i g k s; apply late_su, rank_su).
    eapply co_bind with (PA := fun i => co_vl (nr i) R1).
    - assert (∀ a a', R1 a a' → R (kap ℓ a) (kap ℓ' a')) as Y.
      { intros a a' [(H1 & H2 & H3)|[-> ->]]; unfold kap; [|now rewrite !Nat.eqb_refl].
        apply Nat.eqb_neq in H2, H3. now rewrite H2, H3. }
      unfold killg. eapply co_tmap; [| | | | |exact L].
      1,2: intros i u u' Hu; eapply (co_su_all (nr i) (Sn i) R1 R); [| |exact Hu]; simpl;
        constructor; auto.
      + auto.
      + intros u. apply open_su. intros s. apply rank_su.
      + intros s. apply rank_su.
    - intros i w w' _ Hw. constructor. constructor.
      eapply (co_su_all (nr i) (Sn i) R1 R); [| |exact Hw]; simpl.
      + constructor.
      + intros k a a' Ha. destruct Ha as [(H1 & H2 & H3)|[-> ->]];
          [|rewrite !Nat.eqb_refl; constructor].
        apply Nat.eqb_neq in H2, H3. rewrite H2, H3. constructor. auto.
  Qed.

  (** Move the hypotheses about the values to the node [j]. *)
  Ltac move_to j := repeat match goal with
    | H : co_out (nr ?i) _ _ _ |- _ => destruct H; cbn [fst snd] in *
    | H : ?P |- _ => match P with
      | co_nv (nr ?i) _ _ _ => tryif constr_eq i j then fail else
          apply (proj1 (proj2 (proj2 (late_mono no_rank R i j ltac:(auto 9))))) in H
      | co_wvl (nr ?i) _ _ _ => tryif constr_eq i j then fail else
          apply (proj1 (proj2 (proj2 (proj2 (late_mono no_rank R i j ltac:(auto 9))))))
            in H
      | co_vl (nr ?i) _ _ _ => tryif constr_eq i j then fail else
          apply (proj1 (proj2 (proj2 (proj2 (proj2 (late_mono no_rank R i j
            ltac:(auto 9))))))) in H
      | co_vls (nr ?i) _ _ _ => tryif constr_eq i j then fail else
          apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (late_mono no_rank R i j
            ltac:(auto 9)))))))) in H
      | co_st (nr ?i) _ _ _ => tryif constr_eq i j then fail else
          apply (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (late_mono no_rank R i j
            ltac:(auto 9)))))))) in H
      end end.
  (** The rule for a sequence, when an unknown demand can come between the 2 parts. *)
  Lemma bind_up {A A' B B'} (PA : bool → A → A' → Prop) (PB : bool → B → B' → Prop)
    i j t t' k k' : grows PA → co_tr no_rank R PA i t t' → (i = true → j = true) →
    (∀ l a a', (j = true → l = true) → PA l a a' →
      co_tr no_rank R PB l (k a) (k' a')) →
    co_tr no_rank R PB j (bind t k) (bind t' k').
  Proof. intros G H L K. eapply co_bind; [|exact K]. eapply late_up; eauto. Qed.

  (** Linking into each type is sound. *)
  Lemma link_all :
    (∀ c c', co_comp (late is_top b) R c c' → co_tr no_rank R (co_outs no_rank R) b
      (link_comp en lk σ0 m0 c) (link_comp en' lk' σ0' m0' c')) ∧
    (∀ c c', co_shdw (late is_top b) R c c' → co_tr no_rank R (fun i => co_vl (nr i) R) b
      (link_shdw en lk σ0 m0 c) (link_shdw en' lk' σ0' m0' c')) ∧
    (∀ c c', co_nv (late is_top b) R c c' → co_tr no_rank R (fun i => co_nv (nr i) R) b
      (link_nv en lk σ0 m0 c) (link_nv en' lk' σ0' m0' c')) ∧
    (∀ c c', co_wvl (late is_top b) R c c' → co_tr no_rank R (fun i => co_wvl (nr i) R) b
      (link_wvl en lk σ0 m0 c) (link_wvl en' lk' σ0' m0' c')) ∧
    (∀ c c', co_vl (late is_top b) R c c' → co_tr no_rank R (fun i => co_vl (nr i) R) b
      (link_vl en lk σ0 m0 c) (link_vl en' lk' σ0' m0' c')) ∧
    (∀ c c', co_vls (late is_top b) R c c' → co_tr no_rank R (fun i => co_vls (nr i) R) b
      (link_vls en lk σ0 m0 c) (link_vls en' lk' σ0' m0' c')) ∧
    (∀ c c', co_st (late is_top b) R c c' → co_tr no_rank R (fun i => co_st (nr i) R) b
      (link_st en lk σ0 m0 c) (link_st en' lk' σ0' m0' c')).
  Proof.
    pose proof (late_grows no_rank R) as (_ & G1 & G2 & G3 & G4 & G5 & G6).
    assert (∀ s, late is_top b s → b = true ∧ s = top) as Z by (intros s H; exact H).
    co_induct; try (apply mu_co; assumption); cbn -[ap ds dr resume to_nv];
      repeat match goal with
      | |- co_tree _ _ _ _ _ (bind _ _) (bind _ _) =>
        eapply bind_up; [|eassumption|solve [auto 9]|]; [assumption|]; intros;
        cbv beta in *
      | H : co_out _ _ _ _ |- _ => destruct H; cbn [fst snd] in *
      | |- context [let (_, _) := ?p in _] => destruct p
      end;
      try (match goal with |- co_tree _ _ _ _ ?j _ _ => move_to j end;
        auto using ap_co, rd_co, ds_co, dr_co;
        constructor; cbv beta;
        auto using new_at_co, pick_at_co, resume_co with cov; fail).
    - constructor. split; simpl; auto with cov.
    - match goal with H : late is_top b _ |- _ => apply Z in H as [Eb ->]; rewrite Eb end.
      apply co_tree_all. intros a. constructor. now split.
    - apply co_oret, to_nv_co. assumption.
    - match goal with H : late is_top b _ |- _ => apply Z in H as [Eb ->]; rewrite Eb end.
      apply co_tree_all. intros a. constructor. now split.
    - match goal with H : late is_top b _ |- _ =>
        apply Z in H as [Eb E]; injection E as ->; rewrite Eb end.
      apply co_tree_all. intros a. constructor. now split.
  Qed.
End link.

(** Linking into a trace is sound. *)
Lemma link_tr_co en en' lk lk' R σ0 σ0' m0 m0' b t t' : en_co en en' → lk_co lk lk' →
  (R 0 0 : Prop) → co_nv (nr b) R σ0 σ0' → co_st (nr b) R m0 m0' →
  co_tr is_top R (co_outs is_top R) b t t' →
  co_tr no_rank R (co_outs no_rank R) b (link_tr en lk σ0 m0 t)
    (link_tr en' lk' σ0' m0' t').
Proof.
  intros Hen Hlk R0 Hσ Hm H. revert b t t' H Hσ Hm.
  pose proof (late_grows no_rank R) as (_ & _ & _ & G3 & _ & G5 & G6).
  assert (∀ b, co_nv (nr b) R σ0 σ0' → co_st (nr b) R m0 m0' →
    co_nv (nr true) R σ0 σ0' ∧ co_st (nr true) R m0 m0') as Up.
  { intros b H1 H2. destruct (late_mono no_rank R b true ltac:(auto))
      as (_ & _ & A & _ & _ & _ & B). auto. }
  apply (co_tree_rule _ _ _ _ (fun b t t' => co_nv (nr b) R σ0 σ0' →
    co_st (nr b) R m0 m0' → co_tr no_rank R (co_outs no_rank R) b
      (link_tr en lk σ0 m0 t) (link_tr en' lk' σ0' m0' t')));
    cbn [link_tr link_tree link_out].
  - constructor.
  - intros b [v m] [v' m'] [H1 H2] Hσ Hm. simpl in H1, H2.
    destruct (link_all _ _ _ _ Hen Hlk R R0 _ _ _ _ b Hσ Hm)
      as (_ & _ & _ & _ & Lv & _ & Lm).
    eapply co_bind; [apply Lv, H1|].
    intros i a a' L Ha.
    eapply co_bind; [eapply late_up; [exact G5|exact L|apply Lm, H2]|].
    intros j c c' L' Hc. constructor. split; auto.
    now apply (late_mono no_rank R i j L').
  - intros b u u' t t' Hu Ht Hσ Hm.
    destruct (link_all _ _ _ _ Hen Hlk R R0 _ _ _ _ b Hσ Hm) as (_ & _ & _ & _ & Lv & _).
    eapply co_bind; [apply Lv, Hu|]. intros i a a' L Ha.
    apply demand_co; auto. eapply late_up; [exact G6|exact L|auto].
  - intros b s s' bs bs' Hs F Hσ Hm.
    destruct (link_all _ _ _ _ Hen Hlk R R0 _ _ _ _ b Hσ Hm) as (_ & Ls & _).
    eapply co_bind; [apply Ls, Hs|]. intros i v v' L Hv. apply branch_co; auto.
    induction F as [|p p' bs bs' [E K] _ IH]; simpl; constructor; auto. split; auto.
    eapply late_up; [exact G6|exact L|auto].
  - intros u t t' Ht Hσ Hm. apply co_left. intros a. apply demand_left. auto.
  - intros s bs t' F Hσ Hm. apply co_left. intros a. apply branch_left, Forall_map.
    eapply Forall_impl; [|exact F]. simpl. auto.
  - intros b u' t t' Hu Ht Hσ Hm. destruct (Up b Hσ Hm).
    destruct u' as [[|s| ]|s| | |]; simpl in Hu; try contradiction; red in Hu;
      subst s; simpl; apply te_skip; auto; reflexivity.
  - intros s' bs' p' t -> Hp Ht Hσ Hm. simpl.
    eapply te_pick with (p' := (fst p', link_tr en' lk' σ0' m0' (snd p')));
      [reflexivity|apply in_map_iff; eauto|auto].
Qed.

(** ** The abstract linking *)

(** The trace without its guards. After an unknown demand, a guard gives no
    information. *)
Fixpoint bare {A} (t : trace A) : trace A :=
  match t with
  | Guard _ t => bare t | Match s bs => Match s (map (fun b => (fst b, bare (snd b))) bs)
  | _ => t
  end.
Lemma bare_co {A A' : Type} T PG PS (PA : bool → A → A' → Prop) b t t' :
  co_tree T PG PS PA b t t' → b = true → co_tree T PG PS PA true t (bare t').
Proof.
  revert b t t'. apply (co_tree_rule _ _ _ _
    (fun b t t' => b = true → co_tree T PG PS PA true t (bare t'))); simpl; intros; subst;
    try (constructor; auto; fail); auto.
  - constructor; auto. induction H0 as [|p p' bs bs' [E Q] _ IH]; simpl; constructor;
    auto.
  - constructor. eapply Forall_impl; [|exact H]. simpl. auto.
  - eapply te_pick with (p' := (fst p', bare (snd p'))); auto. apply in_map_iff. eauto.
Qed.
(** An unknown demand before the trace [t]. *)
Definition unknown {A} (t : trace A) : trace A := Guard (vl_sh top) (bare t).
Lemma unknown_co {A A' : Type} PG PS (PA : bool → A → A' → Prop) (T : shdw → Prop) b
  t t' : T top → co_tree T PG PS PA true t t' → co_tree T PG PS PA b t (unknown t').
Proof. intros H Ht. apply te_skip; [exact H|]. eapply bare_co; eauto. Qed.
(** The abstract trace that is sound for each trace. *)
Definition any_run : trace (vl * st) := unknown (Ret (vl_sh top, st_ans top_c)).
(** The abstract linking into a body and into a value, with the fuel [N]. It is the
    linking of [State], but without fuel the result is an unknown demand and then the top
    value. *)
Fixpoint linkb_t (N : nat) : nv → st → body → trace (vl * st) :=
  match N with
  | 0 => fun _ _ _ => any_run
  | S N => fun σ m b => link_tr (linkb_t N) (linkv_t N) σ m (b N)
  end
with linkv_t (N : nat) : nv → st → vl → trace vl :=
  match N with
  | 0 => fun _ _ _ => unknown (Ret (vl_sh top))
  | S N => fun σ m v => link_vl (linkb_t N) (linkv_t N) σ m v
  end.
(** The bodies of 2 closures are related for each relation on names. *)
Lemma body_co (R : loc → loc → Prop) i b b' n N : R 0 0 → co_body b b' →
  co_tr is_top R (co_outs is_top R) i (b n) (b' N).
Proof.
  intros H0 H. apply late_up with (b := false); [apply late_grows|discriminate|].
  eapply co_tree_mono; [| | | |exact (H n N)|apply trall_all]; auto.
  - intros j u u' Hu _.
    eapply (co_mono_all (late is_top j) _ dead_pair R); [auto|exact Hu|].
    now intros ? ? [-> ->].
  - intros j u u' Hu _.
    eapply (co_mono_all (late is_top j) _ dead_pair R); [auto|exact Hu|].
    now intros ? ? [-> ->].
  - intros j u u' [Hu Hm] _.
    split; (eapply (co_mono_all (late is_top j) _ dead_pair R); [auto|eassumption|]);
      now intros ? ? [-> ->].
Qed.
(** The abstract linking with the fuel [N] is sound for the linking with each fuel [n]. *)
Theorem linkb_t_co N : ∀ n, en_co (linkb n) (linkb_t N) ∧ lk_co (linkv n) (linkv_t N).
Proof.
  induction N as [|N IH]; intros n.
  - split; intros i R σ σ' m m' b b' R0 _ _ _; simpl; apply unknown_co; try reflexivity;
      apply co_tree_all; intros a.
    + now apply co_any.
    + now constructor.
  - destruct n as [|n]; [split; intros i R σ σ' m m' b b' R0 _ _ _; constructor|].
    destruct (IH n) as [H1 H2]. split; intros i R σ σ' m m' b b' R0 Hσ Hm Hb.
    + rewrite linkb_S. cbn [linkb_t]. eapply link_tr_co; eauto. apply body_co; auto.
    + rewrite linkv_S. cbn [linkv_t]. eapply link_all; eauto.
Qed.
