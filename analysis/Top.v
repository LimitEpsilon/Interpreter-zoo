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
    - [co_tree]: the same relation for traces.
    - [linkb_t], [linkv_t]: the abstract linking. Without fuel it gives the top value.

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
    of a field or of a cell also adds 1. The body of a closure does not count. A yield in
    the empty store has no rank. *)
Fixpoint rk_comp (c : comp) : option nat :=
  match c with
  | Init => Some 0
  | Call s v m => option_map S (rmax (rk_shdw s) (rmax (rk_vl v) (rk_st m)))
  | Others m => match m with st_mt _ => None | _ => option_map S (rk_st m) end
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
    scrutinee and a leaf. The trace [t] can have a guard or a branch node that the
    abstract trace does not have. The abstract trace can have a guard or a branch node on
    a shadow of [T]. Then 1 of its branches must be sound for [t]. *)
Inductive co_tree {A A'} (T : shdw → Prop) (PG : vl → vl → Prop) (PS : shdw → shdw → Prop)
  (PA : A → A' → Prop) : trace A → trace A' → Prop :=
  | te_bot t' : co_tree T PG PS PA Bot t'
  | te_ret a a' : PA a a' → co_tree T PG PS PA (Ret a) (Ret a')
  | te_guard u u' t t' : PG u u' → co_tree T PG PS PA t t' →
      co_tree T PG PS PA (Guard u t) (Guard u' t')
  | te_match s s' bs bs' : PS s s' →
      Forall2 (fun b b' => fst b = fst b' ∧ co_tree T PG PS PA (snd b) (snd b')) bs bs' →
      co_tree T PG PS PA (Match s bs) (Match s' bs')
  | te_drop u t t' : co_tree T PG PS PA t t' → co_tree T PG PS PA (Guard u t) t'
  | te_split s bs t' : Forall (fun b => co_tree T PG PS PA (snd b) t') bs →
      co_tree T PG PS PA (Match s bs) t'
  | te_skip u' t t' : open_top T u' → co_tree T PG PS PA t t' →
    co_tree T PG PS PA t (Guard u' t')
  | te_pick s' bs' b' t : T s' → In b' bs' → co_tree T PG PS PA t (snd b') →
      co_tree T PG PS PA t (Match s' bs').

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
      (∀ n N, co_tree is_top (co_vl is_top dead_pair) (co_shdw is_top dead_pair)
        (fun p p' => co_vl is_top dead_pair (fst p) (fst p') ∧
          co_st is_top dead_pair (snd p) (snd p'))
        (b n) (b' N)) →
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
Notation co_tr T R PA := (co_tree T (co_vl T R) (co_shdw T R) PA).
Definition co_body (b b' : body) : Prop :=
  ∀ n N, co_tr is_top dead_pair (co_out is_top dead_pair) (b n) (b' N).

(** ** Traces *)

Section co_tree.
  Context {A A' : Type} (T : shdw → Prop) (PG : vl → vl → Prop) (PS : shdw → shdw → Prop).
  Context (PA : A → A' → Prop).
  Notation tt := (co_tree T PG PS PA).
  (** The induction. *)
  Lemma co_tree_rule (P : trace A → trace A' → Prop) :
    (∀ t', P Bot t') → (∀ a a', PA a a' → P (Ret a) (Ret a')) →
    (∀ u u' t t', PG u u' → P t t' → P (Guard u t) (Guard u' t')) →
    (∀ s s' bs bs', PS s s' →
      Forall2 (fun b b' => fst b = fst b' ∧ P (snd b) (snd b')) bs bs' →
      P (Match s bs) (Match s' bs')) →
    (∀ u t t', P t t' → P (Guard u t) t') →
    (∀ s bs t', Forall (fun b => P (snd b) t') bs → P (Match s bs) t') →
    (∀ u' t t', open_top T u' → P t t' → P t (Guard u' t')) →
    (∀ s' bs' b' t, T s' → In b' bs' → P t (snd b') → P t (Match s' bs')) →
    ∀ t t', tt t t' → P t t'.
  Proof.
    intros H1 H2 H3 H4 H5 H6 H7 H8. fix IH 3.
    intros t t' [ | | u u' t0 t0' Hu Ht|s s' bs bs' Hs F|u t0 t0' Ht|s bs t0' F| |].
    - apply H1.
    - apply H2; auto.
    - apply H3; [exact Hu|apply IH, Ht].
    - apply H4; [exact Hs|]. induction F as [|b b' bs bs' [E K] _ IHF]; constructor; auto.
    - apply H5, IH, Ht.
    - apply H6. induction F as [|b bs K _ IHF]; constructor; auto.
    - apply H7; auto.
    - eapply H8; eauto.
  Qed.
  (** A leaf that is sound for each leaf is sound for each trace. *)
  Lemma co_tree_all t a' : (∀ a, PA a a') → tt t (Ret a').
  Proof.
    intros H. revert t. fix IH 1. intros [|a|u t|s bs].
    - constructor.
    - constructor. auto.
    - apply te_drop, IH.
    - apply te_split. induction bs as [|b bs IHb]; constructor; auto.
  Qed.
End co_tree.
(** The rules for the operations on traces. *)
Lemma co_bind {A A' B B' : Type} T PG PS (PA : A → A' → Prop) (PB : B → B' → Prop)
  t t' k k' :
  co_tree T PG PS PA t t' → (∀ a a', PA a a' → co_tree T PG PS PB (k a) (k' a')) →
  co_tree T PG PS PB (bind t k) (bind t' k').
Proof.
  intros H K. revert t t' H.
  apply co_tree_rule; simpl; intros; try (constructor; auto; fail); auto.
  - constructor; auto. induction H0 as [|b b' bs bs' [E Q] _ IH]; simpl; constructor;
    auto.
  - constructor. induction H; simpl; constructor; auto.
  - eapply te_pick with (b' := (fst b', bind (snd b') k')); auto.
    apply in_map_iff. exists b'. auto.
Qed.
Lemma co_left {A B B' : Type} T PG PS (PB : B → B' → Prop) (t : trace A) k t' :
  (∀ a, co_tree T PG PS PB (k a) t') → co_tree T PG PS PB (bind t k) t'.
Proof.
  intros K. revert t. fix IH 1.
  intros [|a|u t|s bs]; simpl; auto; try (constructor; auto; fail).
  constructor. induction bs as [|b bs IHb]; simpl; constructor; simpl; auto.
Qed.
Lemma co_tmap {A A' B B' : Type} T T' PG PS (PA : A → A' → Prop) PG' PS'
  (PB : B → B' → Prop) g g' gs gs' h h' t t' :
  (∀ u u', PG u u' → PG' (g u) (g' u')) → (∀ s s', PS s s' → PS' (gs s) (gs' s')) →
  (∀ a a', PA a a' → PB (h a) (h' a')) → (∀ u, open_top T u → open_top T' (g' u)) →
  (∀ s, T s → T' (gs' s)) →
  co_tree T PG PS PA t t' → co_tree T' PG' PS' PB (tmap g gs h t) (tmap g' gs' h' t').
Proof.
  intros H1 H2 H3 H4 H5. revert t t'. apply co_tree_rule; simpl; intros;
    try (constructor; auto; fail).
  - constructor; auto. induction H0 as [|b b' bs bs' [E Q] _ IH]; simpl; constructor;
    auto.
  - constructor. induction H; simpl; constructor; auto.
  - eapply te_pick with (b' := (fst b', tmap g' gs' h' (snd b'))); auto.
    apply in_map_iff. exists b'. auto.
Qed.
(** A change of the relations. The relation [QG] is about the guards of [t], and [QS] and
    [QA] are about its scrutinees and its leaves. *)
Lemma co_tree_mono {A A' : Type} (T T' : shdw → Prop) PG PS (PA : A → A' → Prop)
  PG' PS' (PB : A → A' → Prop) QG QS QA t t' :
  (∀ u u', PG u u' → QG u → PG' u u') → (∀ s s', PS s s' → QS s → PS' s s') →
  (∀ a a', PA a a' → QA a → PB a a') → (∀ s, T s → T' s) →
  co_tree T PG PS PA t t' → trall QG QS QA t → co_tree T' PG' PS' PB t t'.
Proof.
  intros H1 H2 H3 H4. revert t t'.
  assert (∀ u, open_top T u → open_top T' u) as H5 by (intros [[]| | | |]; simpl; auto).
  apply (co_tree_rule _ _ _ _
    (fun t t' => trall QG QS QA t → co_tree T' PG' PS' PB t t'));
    simpl; intros; try (constructor; intuition auto; fail).
  - destruct H6 as [Q1 Q2]. constructor; auto. clear Q1.
    induction H0 as [|b b' bs bs' [E Q] _ IH]; simpl in *; constructor; intuition auto.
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
(** The comparison has the same answer on the 2 sides, when the abstract values have a
    rank. *)
Lemma same_co_all R R2 :
  (∀ c c', co_comp no_rank R c c' → ∀ d d', co_comp no_rank R2 d d' → rk_comp c' ≠ None →
    rk_comp d' ≠ None → same_comp c d = same_comp c' d') ∧
  (∀ c c', co_shdw no_rank R c c' → ∀ d d', co_shdw no_rank R2 d d' → rk_shdw c' ≠ None →
    rk_shdw d' ≠ None → same_shdw c d = same_shdw c' d') ∧
  (∀ c c', co_nv no_rank R c c' → ∀ d d', co_nv no_rank R2 d d' → rk_nv c' ≠ None →
    rk_nv d' ≠ None → same_nv c d = same_nv c' d') ∧
  (∀ c c', co_wvl no_rank R c c' → True) ∧
  (∀ c c', co_vl no_rank R c c' → ∀ d d', co_vl no_rank R2 d d' → rk_vl c' ≠ None →
    rk_vl d' ≠ None → same_vl c d = same_vl c' d') ∧
  (∀ c c', co_vls no_rank R c c' → ∀ d d', co_vls no_rank R2 d d' → rk_vls c' ≠ None →
    rk_vls d' ≠ None → same_vls c d = same_vls c' d') ∧
  (∀ c c', co_st no_rank R c c' → ∀ d d', co_st no_rank R2 d d' → rk_st c' ≠ None →
    rk_st d' ≠ None → same_st c d = same_st c' d').
Proof.
  co_induct; auto;
    match goal with H : _ no_rank R2 _ _ |- _ => destruct H end;
    try (repeat match goal with H : rk_comp (Others _) ≠ None |- _ =>
      apply rk_others_some in H end; simpl; auto; fail); simpl in *; auto;
    try contradiction; unfold no_rank in *; simpl in *; try contradiction;
    rewrite ?S_some, ?rmax_some in *; try reflexivity;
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
Lemma acmp_co R a a' b b' : co_vl no_rank R a a' → co_vl no_rank R b b' →
  acmp a' b' = acmp a b ∨ (acmp a' b' = None ∧ (rk_vl a' = None ∨ rk_vl b' = None)).
Proof.
  intros H K. pose proof (acmp_rank a' b') as AR.
  destruct (rk_vl a') as [i|] eqn:Ea;
    [|right; destruct (acmp a' b') as [r|]; auto; destruct (AR r); congruence].
  destruct (rk_vl b') as [j|] eqn:Eb;
    [|right; destruct (acmp a' b') as [r|]; auto; destruct (AR r); congruence].
  left. destruct H; try (simpl in Ea; unfold no_rank in *; congruence);
    destruct K; try (simpl in Eb; unfold no_rank in *; congruence); try reflexivity;
    try (match goal with Q : co_shdw _ _ _ _ |- _ => destruct Q; reflexivity end).
  simpl in Ea, Eb.
  assert (same_shdw s s0 = same_shdw s' s'0) as X.
  { eapply (proj1 (proj2 (same_co_all R R))); eauto; congruence. }
  destruct H, H0; cbn [acmp]; rewrite ?X; try reflexivity.
  simpl in Ea, Eb.
  match goal with C1 : co_comp _ _ ?c ?c', C2 :
    co_comp _ _ ?d ?d' |- _ = (if same_comp ?c ?d then _ else _) =>
    replace (same_comp c d) with (same_comp c' d'); [reflexivity|symmetry];
    apply (proj1 (same_co_all R R) c c' C1 d d' C2); congruence end.
Qed.
(** The address of an allocation, and the answer of a choice. *)
Lemma new_at_co R m m' k : co_st no_rank R m m' →
    co_vl no_rank R (new_at m k) (new_at m' k).
Proof.
  intros H. revert k. ind H; intros k; simpl; auto with cov.
Qed.
Lemma new_at_rank m k : rk_vl (new_at m k) = None → rk_st m = None.
Proof.
  revert k. induction m; intros k; simpl; rewrite ?rmax_none; try discriminate; eauto.
Qed.
Lemma pick_at_co R m m' k : co_st no_rank R m m' →
    co_vl no_rank R (pick_at m k) (pick_at m' k).
Proof.
  intros H. revert k. ind H; intros k; simpl; auto with cov.
  unfold vbool. destruct (ω k); auto with cov.
Qed.

(** ** Reads of cells and variables *)

(** The relation on the answers to a read of a cell. *)
Definition co_answer R (r r' : ans) : Prop :=
  match r', r with
  | Known v', Known v => co_vl no_rank R v v'
  | Wait s', _ => no_rank s' ∨ ∃ s, r = Wait s ∧ co_shdw no_rank R s s'
  | Wrong, Wrong => True | _, _ => False
  end.
(** The search in a history is sound. *)
Lemma walk_co R m m' a a' : co_st no_rank R m m' → co_vl no_rank R a a' →
  co_answer R (walk m a) (walk m' a').
Proof.
  intros H Ha.
  ind H; simpl; auto.
  - left. unfold no_rank in *. simpl in *. now rewrite H.
  - destruct (rk_shdw (Deref (st_ans c') a')) eqn:E; [|now left]. right.
    eexists. split; [reflexivity|]. constructor; auto with cov.
  - destruct (acmp_co R a a' _ _ Ha (new_at_co R m m' 0 H)) as [E|[E1 E2]].
    + rewrite E. destruct (acmp a (new_at m 0)) as [[]|]; simpl; auto.
      right. eexists. split; [reflexivity|]. constructor; auto with cov.
    + rewrite E1. left. unfold no_rank. simpl. rewrite S_none, !rmax_none.
      destruct E2; auto. left. left. eapply new_at_rank; eauto.
  - destruct (acmp_co R a a' a0 a'0 Ha H0) as [E|[E1 E2]].
    + rewrite E. destruct (acmp a a0) as [[]|]; simpl; auto.
      right. eexists. split; [reflexivity|]. constructor; auto with cov.
    + rewrite E1. left. unfold no_rank. simpl. rewrite S_none, !rmax_none. tauto.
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
Lemma look_co R m m' a a' : co_st no_rank R m m' → co_vl no_rank R a a' →
  co_answer R (look m a) (look m' a').
Proof.
  intros H Ha. pose proof (walk_co R m m' a a' H Ha) as W.
  destruct Ha; simpl; auto; try exact I.
  pose proof (walk_top m' (vl_sh s') H0) as N. destruct (walk m' (vl_sh s')) as [v'|s1|].
  - destruct N.
  - simpl. auto.
  - simpl in *. destruct v; auto.
Qed.
(** The state for the next yield. *)
Lemma next_co R m m' : co_st no_rank R m m' →
  match next m' with
  | Some m1' => ∃ m1, next m = Some m1 ∧ co_st no_rank R m1 m1'
  | None => rk_st m' = None ∨ next m = None
  end.
Proof.
  intros H. ind H; simpl; eauto;
    match goal with |- match next ?x with _ => _ end => destruct (next x); auto end;
    rewrite ?rmax_none; intuition auto.
Qed.
Lemma resume_co R m m' : co_st no_rank R m m' → co_out no_rank R (resume m) (resume m').
Proof.
  intros H. pose proof (next_co R m m' H) as N. unfold resume.
  destruct (next m') as [m1'|].
  - destruct N as (m1 & -> & N). split; simpl; auto. repeat constructor.
  - destruct N as [N|N]; [|rewrite N; split; simpl; auto with cov].
    split; [apply co_top|apply co_mtop]; exact (rk_others _ N).
Qed.
(** The unrolling of a recursive value. *)
Lemma unroll_co R v v' : co_vl no_rank R v v' → co_vl no_rank R (unroll v) (unroll v').
Proof.
  intros H. unfold unroll. eapply (co_su_all no_rank rank_su R R); [| |exact H]; simpl.
  - intros k i. destruct (Nat.eqb i k); constructor; auto.
  - intros k a a' Ha. constructor; auto.
Qed.
(** The relation on optional values. *)
Definition co_opt {A A'} (P : A → A' → Prop) (o : option A) (o' : option A') : Prop :=
  match o, o' with Some a, Some a' => P a a' | None, _ => True | _, _ => False end.
(** The value of a variable, a field, and the environment of a module. *)
Lemma read_co R x σ σ' : co_nv no_rank R σ σ' →
  co_opt (co_vl no_rank R) (read x σ) (read x σ').
Proof.
  assert (∀ s, no_rank s → no_rank (Read s x)) as Z.
  { intros s E. unfold no_rank in *. simpl. now rewrite E. }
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
Lemma co_oret {A A'} T PG PS (PA : A → A' → Prop) o o' : co_opt PA o o' →
  co_tree T PG PS PA (oret o) (oret o').
Proof. destruct o, o'; simpl; intros; try contradiction; constructor; auto. Qed.
(** The demand of a value. *)
Lemma isopen_co T R u u' : co_vl T R u u' → open_top T u' ∨ isopen u = isopen u'.
Proof.
  destruct 1; simpl; auto; destruct H; simpl; auto; destruct H; simpl; auto.
Qed.
Lemma demand_co {A A' : Type} T R (PA : A → A' → Prop) u u' t t' : co_vl T R u u' →
  co_tr T R PA t t' → co_tr T R PA (demand u t) (demand u' t').
Proof.
  intros Hu Ht. unfold demand. destruct (isopen_co T R u u' Hu) as [O| ->].
  - destruct (isopen u), (isopen u'); try (constructor; auto; fail); auto.
  - destruct (isopen u'); auto. constructor; auto.
Qed.
Lemma demand_left {A A' : Type} T PG PS (PA : A → A' → Prop) u t t' :
  co_tree T PG PS PA t t' → co_tree T PG PS PA (demand u t) t'.
Proof. unfold demand. destruct (isopen u); auto. constructor. auto. Qed.

(** ** Linking *)

(** The conditions on the 2 functions that linking calls. The input value of [lk] has
    only the shadow [top] as a top value. The other inputs can have each shadow
    without a rank. *)
Definition en_co (en en' : nv → st → body → trace (vl * st)) : Prop :=
  ∀ R σ σ' m m' b b', (R 0 0 : Prop) → co_nv no_rank R σ σ' → co_st no_rank R m m' →
    co_body b b' →
    co_tr no_rank R (co_out no_rank R) (en σ m b) (en' σ' m' b').
Definition lk_co (lk lk' : nv → st → vl → trace vl) : Prop :=
  ∀ R σ σ' m m' v v', (R 0 0 : Prop) → co_nv no_rank R σ σ' → co_st no_rank R m m' →
    co_vl is_top R v v' →
    co_tr no_rank R (co_vl no_rank R) (lk σ m v) (lk' σ' m' v').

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
Lemma branch_left {A A' : Type} T PG PS (PA : A → A' → Prop) v bs t' :
  Forall (fun b => co_tree T PG PS PA (snd b) t') bs →
    co_tree T PG PS PA (branch v bs) t'.
Proof.
  intros F. destruct v; simpl; try constructor; auto.
  destruct (sel_in c (vlen vs) bs) as [->|(b & H & ->)]; [constructor|].
  rewrite Forall_forall in F. auto.
Qed.
Lemma branch_co {A A' : Type} T R (PA : A → A' → Prop) v v' bs bs' : co_vl T R v v' →
  Forall2 (fun b b' => fst b = fst b' ∧ co_tr T R PA (snd b) (snd b')) bs bs' →
  co_tr T R PA (branch v bs) (branch v' bs').
Proof.
  intros Hv F. destruct Hv; try (constructor; auto; fail).
  - apply branch_left, Forall_forall. intros b Hb.
    destruct (F2_left _ _ _ F b Hb) as (b' & H1 & _ & H2).
    eapply te_pick; eauto.
  - simpl. rewrite <- (vlen_co _ _ _ _ H). generalize (vlen vs). intros n.
    induction F as [|[[c1 n1] t] [p t'] bs bs' [E K] F IH]; simpl; [constructor|].
    simpl in E, K. subst p. destruct (_ && _)%bool; auto.
Qed.

Section link.
  Context (en en' : nv → st → body → trace (vl * st)) (lk lk' : nv → st → vl → trace vl).
  Context (Hen : en_co en en') (Hlk : lk_co lk lk').
  Context (R : loc → loc → Prop) (R0 : R 0 0).

  (** The 4 operations that linking does on a shadow. *)
  Lemma ap_co f f' a a' m m' : co_vl no_rank R f f' → co_vl no_rank R a a' →
      co_st no_rank R m m' →
    co_tr no_rank R (co_out no_rank R) (ap en f a m) (ap en' f' a' m').
  Proof.
    intros Hf Ha Hm. destruct Hf; try (constructor; fail).
    - simpl. apply co_tree_all, co_any; unfold no_rank in *; simpl; now rewrite H.
    - constructor. split; simpl; auto 7 with cov.
    - simpl. apply Hen; auto with cov.
  Qed.
  Lemma rd_co x v v' : co_vl no_rank R v v' →
      co_tr no_rank R (co_vl no_rank R) (rd x v) (rd x v').
  Proof.
    intros H. destruct H; try (constructor; fail).
    - simpl. apply co_tree_all. intros a. constructor. unfold no_rank in *. simpl.
      now rewrite H.
    - simpl. apply co_oret, read_co, H.
    - constructor. auto with cov.
  Qed.
  Lemma ds_co c i v v' : co_vl no_rank R v v' →
      co_tr no_rank R (co_vl no_rank R) (ds c i v) (ds c i v').
  Proof.
    intros H. destruct H; try (constructor; fail).
    - simpl. apply co_tree_all. intros a. constructor. unfold no_rank in *. simpl.
      now rewrite H.
    - constructor. auto with cov.
    - simpl. destruct (String.eqb c c0); [|constructor]. apply co_oret, vnth_co, H.
  Qed.
  Lemma dr_co m m' a a' : co_st no_rank R m m' → co_vl no_rank R a a' →
    co_tr no_rank R (co_vl no_rank R) (dr m a) (dr m' a').
  Proof.
    intros Hm Ha. pose proof (look_co R m m' a a' Hm Ha) as L. unfold dr.
    destruct (look m' a') as [v'|s'|]; simpl in L.
    - destruct (look m a); try contradiction. now constructor.
    - destruct L as [L|(s & -> & L)]; [apply co_tree_all; intros; now constructor|].
      constructor. auto with cov.
    - destruct (look m a); try contradiction. constructor.
  Qed.

  Context (σ0 σ0' : nv) (m0 m0' : st).
  Context (Hσ : co_nv no_rank R σ0 σ0') (Hm : co_st no_rank R m0 m0').
  (** Linking into a recursive value. The 2 sides select different fresh names, so the
      relation on names gets 1 more pair. *)
  Lemma mu_co v v' : co_vl is_top R v v' →
    co_tr no_rank R (co_wvl no_rank R) (link_wvl en lk σ0 m0 (wvl_mu v))
      (link_wvl en' lk' σ0' m0' (wvl_mu v')).
  Proof.
    intros Hv. cbn [link_wvl]. set (ℓ := fresh σ0 m0 v). set (ℓ' := fresh σ0' m0' v').
    set (R1 := fun a a' => (R a a' ∧ a ≠ ℓ ∧ a' ≠ ℓ') ∨ (a = ℓ ∧ a' = ℓ')).
    assert (∀ a a', R a a' → a < ℓ → a' < ℓ' → R1 a a') as X.
    { intros a a' H1 H2 H3. left. repeat split; auto; lia. }
    assert (co_tr no_rank R1 (co_vl no_rank R1) (lk σ0 m0 (su_vl (op ℓ) 0 v))
      (lk' σ0' m0' (su_vl (op ℓ') 0 v'))) as L.
    { apply Hlk; [left; unfold ℓ, ℓ', fresh; auto| | |].
      3:{ eapply (co_su_all is_top top_su R1 R1).
          - intros k i. simpl. destruct (Nat.eqb i k); constructor. right. auto.
          - intros k a a' Ha. constructor. exact Ha.
          - eapply (co_mono_all is_top is_top R R1); auto.
            intros a a' H1 H2 H3. apply X; auto; unfold ℓ, ℓ', fresh; lia. }
      all: eapply (co_mono_all no_rank no_rank R R1); auto;
        intros a a' H1 H2 H3; apply X; auto; unfold ℓ, ℓ', fresh; lia. }
    eapply co_bind with (PA := co_vl no_rank R1).
    - assert (∀ a a', R1 a a' → R (kap ℓ a) (kap ℓ' a')) as Y.
      { intros a a' [(H1 & H2 & H3)|[-> ->]]; unfold kap; [|now rewrite !Nat.eqb_refl].
        apply Nat.eqb_neq in H2, H3. now rewrite H2, H3. }
      unfold killg. eapply co_tmap; [| | | | |exact L].
      1,2: intros u u' Hu; eapply (co_su_all no_rank rank_su R1 R); [| |exact Hu]; simpl;
        constructor; auto.
      + auto.
      + intros u. apply open_su. intros s. apply rank_su.
      + intros s. apply rank_su.
    - intros w w' Hw. constructor. constructor.
      eapply (co_su_all no_rank rank_su R1 R); [| |exact Hw]; simpl.
      + constructor.
      + intros k a a' Ha. destruct Ha as [(H1 & H2 & H3)|[-> ->]];
          [|rewrite !Nat.eqb_refl; constructor].
        apply Nat.eqb_neq in H2, H3. rewrite H2, H3. constructor. auto.
  Qed.

  (** Linking into each type is sound. *)
  Lemma link_all :
    (∀ c c', co_comp is_top R c c' → co_tr no_rank R (co_out no_rank R)
      (link_comp en lk σ0 m0 c) (link_comp en' lk' σ0' m0' c')) ∧
    (∀ c c', co_shdw is_top R c c' → co_tr no_rank R (co_vl no_rank R)
      (link_shdw en lk σ0 m0 c) (link_shdw en' lk' σ0' m0' c')) ∧
    (∀ c c', co_nv is_top R c c' → co_tr no_rank R (co_nv no_rank R)
      (link_nv en lk σ0 m0 c) (link_nv en' lk' σ0' m0' c')) ∧
    (∀ c c', co_wvl is_top R c c' → co_tr no_rank R (co_wvl no_rank R)
      (link_wvl en lk σ0 m0 c) (link_wvl en' lk' σ0' m0' c')) ∧
    (∀ c c', co_vl is_top R c c' → co_tr no_rank R (co_vl no_rank R)
      (link_vl en lk σ0 m0 c) (link_vl en' lk' σ0' m0' c')) ∧
    (∀ c c', co_vls is_top R c c' → co_tr no_rank R (co_vls no_rank R)
      (link_vls en lk σ0 m0 c) (link_vls en' lk' σ0' m0' c')) ∧
    (∀ c c', co_st is_top R c c' → co_tr no_rank R (co_st no_rank R)
      (link_st en lk σ0 m0 c) (link_st en' lk' σ0' m0' c')).
  Proof.
    assert (∀ T PG PS A A' B B' (PA : A → A' → Prop) (PB : B → B' → Prop) t t' k k',
      co_tree T PG PS PA t t' → (∀ a a', PA a a' → co_tree T PG PS PB (k a) (k' a')) →
      co_tree T PG PS PB (bind t k) (bind t' k')) as Bd
      by (intros; eapply co_bind; eauto).
    co_induct; try (apply mu_co; assumption); cbn -[ap ds dr resume to_nv];
      repeat match goal with
      | |- co_tree _ _ _ _ (bind _ _) (bind _ _) => eapply Bd; [eassumption|]; intros
      | H : is_top _ |- _ => red in H; try injection H as H; subst
      | |- context [let (_, _) := ?p in _] => destruct p
      | H : co_out _ _ _ _ |- _ => destruct H; cbn [fst snd] in *
      end; auto using ap_co, rd_co, ds_co, dr_co;
      try (constructor; auto using new_at_co, pick_at_co, resume_co with cov; fail).
    - constructor. split; simpl; auto with cov.
    - simpl. apply co_tree_all. intros a. now constructor.
    - apply co_oret, to_nv_co. assumption.
    - simpl. apply co_tree_all. intros a. now constructor.
    - simpl. apply co_tree_all. intros a. now constructor.
  Qed.

  (** Linking into a trace is sound. *)
  Lemma link_tr_co t t' : co_tr is_top R (co_out is_top R) t t' →
    co_tr no_rank R (co_out no_rank R) (link_tr en lk σ0 m0 t)
      (link_tr en' lk' σ0' m0' t').
  Proof.
    destruct link_all as (_ & Ls & _ & _ & Lv & _ & Lm).
    revert t t'. apply co_tree_rule; cbn [link_tr].
    - constructor.
    - intros [v m] [v' m'] [H1 H2]. simpl in H1, H2. eapply co_bind; [apply Lv, H1|].
      intros. eapply co_bind; [apply Lm, H2|]. intros. constructor. split; auto.
    - intros u u' t t' Hu Ht. eapply co_bind; [apply Lv, Hu|]. intros.
      apply demand_co; auto.
    - intros s s' bs bs' Hs F. eapply co_bind; [apply Ls, Hs|]. intros v v' Hv.
      apply branch_co; auto.
      induction F as [|b b' bs bs' [E K] _ IH]; simpl; constructor; auto.
    - intros u t t' Ht. apply co_left. intros a. apply demand_left, Ht.
    - intros s bs t' F. apply co_left. intros a. apply branch_left, Forall_map, F.
    - intros u' t t' Hu Ht.
      destruct u' as [[|s| ]|s| | |]; simpl in Hu; try contradiction; red in Hu;
        subst s; simpl; apply te_skip; auto; reflexivity.
    - intros s' bs' b' t -> Hb Ht. simpl.
      eapply te_pick with (b' := (fst b', link_tr en' lk' σ0' m0' (snd b')));
        [reflexivity|apply in_map_iff; eauto|exact Ht].
  Qed.
End link.

(** ** The abstract linking *)

(** The abstract trace that is sound for each trace. *)
Definition any_run : trace (vl * st) := Ret (vl_sh top, st_ans top_c).
(** The abstract linking into a body and into a value, with the fuel [N]. It is the
    linking of [State], but without fuel the result is the top value. *)
Fixpoint linkb_t (N : nat) : nv → st → body → trace (vl * st) :=
  match N with
  | 0 => fun _ _ _ => any_run
  | S N => fun σ m b => link_tr (linkb_t N) (linkv_t N) σ m (b N)
  end
with linkv_t (N : nat) : nv → st → vl → trace vl :=
  match N with
  | 0 => fun _ _ _ => Ret (vl_sh top)
  | S N => fun σ m v => link_vl (linkb_t N) (linkv_t N) σ m v
  end.
(** The bodies of 2 closures are related for each relation on names. *)
Lemma body_co (R : loc → loc → Prop) b b' n N : R 0 0 → co_body b b' →
  co_tr is_top R (co_out is_top R) (b n) (b' N).
Proof.
  intros H0 H. eapply co_tree_mono; [| | | |exact (H n N)|apply trall_all]; auto.
  - intros u u' Hu _. eapply (co_mono_all is_top is_top dead_pair R); [auto|exact Hu|].
    now intros ? ? [-> ->].
  - intros u u' Hu _. eapply (co_mono_all is_top is_top dead_pair R); [auto|exact Hu|].
    now intros ? ? [-> ->].
  - intros u u' [Hu Hm] _. split; (eapply (co_mono_all is_top is_top dead_pair R);
    [auto|eassumption|]);
      now intros ? ? [-> ->].
Qed.
(** The abstract linking with the fuel [N] is sound for the linking with each fuel [n]. *)
Theorem linkb_t_co N : ∀ n, en_co (linkb n) (linkb_t N) ∧ lk_co (linkv n) (linkv_t N).
Proof.
  induction N as [|N IH]; intros n.
  - split; intros R σ σ' m m' b b' R0 _ _ _; simpl; apply co_tree_all; intros a.
    + now apply co_any.
    + now constructor.
  - destruct n as [|n]; [split; intros R σ σ' m m' b b' R0 _ _ _; constructor|].
    destruct (IH n) as [H1 H2]. split; intros R σ σ' m m' b b' R0 Hσ Hm Hb.
    + rewrite linkb_S. cbn [linkb_t]. eapply link_tr_co; eauto. apply body_co; auto.
    + rewrite linkv_S. cbn [linkv_t]. eapply link_all; eauto.
Qed.
