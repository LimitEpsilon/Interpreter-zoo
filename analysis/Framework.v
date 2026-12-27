(** * The framework for a modular analysis

    This file says what a sound modular analysis is. The key definition of an
    analysis is a sound abstraction of linking. Linking applies to open terms,
    because a shadow holds each unknown part. So the abstract linking also applies
    to open terms. The file proves that its result describes each run of the
    interpreter.

    ** Main definitions

    - [shows gt W o a]: the abstract trace [a] describes the outcome [o] in the
      world [W].
    - [eval_sound], [link_sound]: the 2 conditions of a sound modular analysis.
    - [ops_sound]: 1 condition for each semantic operation of an instance.

    ** Main results

    - [link_key]: a sound linking and a sound denotation give a sound evaluation. So
      the linking is the only condition about the inputs of a term.
    - [modular]: when the 2 conditions hold, an analysis can link an abstract
      environment into an abstract result.
    - [orders]: the 2 orders of 2 linkings describe the same outcome.
    - [denote_sound]: the conditions on the operations make the abstract denotation
      sound at each fuel.
    - [denote_shows]: the abstract denotation of an open term describes its outcome
      in each environment and in each state.
    - [linked]: an analysis can analyze the 2 parts of [Link e1 e2] separately.

    ** Notes

    - An analysis selects its relation [gt] between traces and abstract traces. The
      relation can describe the leaves, the guards or the stops of a trace.
    - The theorems [modular] and [orders] need no signature. They also hold for an
      analysis that is not an instance. *)
From Stdlib Require Import Utf8 String Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature.
Import ListNotations.

(** The trace [t] has the outcome [o] in the world [W]. *)
Definition gives (W : option (renv * rst)) (o : out rvl) (t : trace (vl * st)) : Prop :=
  ∃ J, wp (world J W (ends o)) (leafo J W o) t.

(** The abstract trace [a] is sound for a trace that has the outcome [o]. *)
Definition shows {T'} (gt : trace (vl * st) → T' → Prop) W o (a : T') : Prop :=
  ∃ t, gt t a ∧ gives W o t.

(** The inputs [σ] and [m] stand for [ρ] and [μ] in the world [W]. *)
Definition means (W : option (renv * rst)) (σ : nv) (m : st) (ρ : renv) (μ : rst) :
  Prop :=
  ∃ J, Re J W σ ρ ∧ Rm J W m μ.

(** ** The theorem of modular analysis *)

Section modular.
  (** The terms of the analysis. They can have more data than the terms of [State], for
      example labels. The function [tm_of] removes this data. *)
  Context {X : Type} (tm_of : X → tm).
  (** The abstract environments, the abstract states and the abstract traces. *)
  Context {E' M' T' : Type}.
  (** The relation "sound" for the 3 types. *)
  Context (ge : nv → E' → Prop) (gm : st → M' → Prop) (gt : trace (vl * st) → T' → Prop).
  (** The abstract evaluation and the abstract linking. *)
  Context (eval' : X → E' → M' → T') (link' : E' → M' → T' → T').
  (** The abstract evaluation is sound at each fuel. *)
  Definition eval_sound : Prop := ∀ n e σ m σ' m', ge σ σ' → gm m m' →
    gt (linkb n σ m (den (tm_of e))) (eval' e σ' m').
  (** The abstract linking is sound at each fuel. *)
  Definition link_sound : Prop := ∀ n σ m t σ' m' t', ge σ σ' → gm m m' → gt t t' →
    gt (link_tr (linkb n) (linkv n) σ m t) (link' σ' m' t').
  Context (He : eval_sound) (Hl : link_sound).

  (** The abstract evaluation describes the outcome of the term. *)
  Theorem eval_shows W σ m ρ μ σ' m' k e o : wfw W → means W σ m ρ μ →
    ge σ σ' → gm m m' → ev k (tm_of e) ρ μ = Some o → shows gt W o (eval' e σ' m').
  Proof.
    intros HW (J & H1 & H2) G1 G2 H.
    destruct (adequacy_fwd W J σ m ρ μ k (tm_of e) o HW H1 H2 H) as (J' & n & F).
    exists (linkb n σ m (den (tm_of e))). split; [apply He; auto|exists J'; auto].
  Qed.

  (** The term runs in [(ρ, μ)]. The analysis runs it in [(σ', m')], where some
      values are unknown. Then the abstract linking gives the unknown values. *)
  Theorem modular W σ0 m0 ρ0 μ0 σ m ρ μ σ0' m0' σ' m' k e o : wfw W →
    means W σ0 m0 ρ0 μ0 → means (Some (ρ0, μ0)) σ m ρ μ →
    ge σ0 σ0' → gm m0 m0' → ge σ σ' → gm m m' →
    ev k (tm_of e) ρ μ = Some o → shows gt W o (link' σ0' m0' (eval' e σ' m')).
  Proof.
    intros HW (J & H1 & H2) (K & H3 & H4) G1 G2 G3 G4 H.
    destruct (proj1 (link_link W J K σ0 m0 ρ0 μ0 σ m ρ μ (tm_of e) HW H1 H2 H3 H4) k o H)
      as (J' & n & F).
    exists (link2 n σ0 m0 σ m (tm_of e)). split; [|exists J'; auto].
    apply Hl; auto.
  Qed.

  (** The 2 orders. The first order links the result of the term. The second order
      runs the term in the inputs [(σ1, m1)] after their linking. *)
  Corollary orders W σ0 m0 ρ0 μ0 σ m σ1 m1 ρ μ σ0' m0' σ' m' σ1' m1' k e o : wfw W →
    means W σ0 m0 ρ0 μ0 → means (Some (ρ0, μ0)) σ m ρ μ → means W σ1 m1 ρ μ →
    ge σ0 σ0' → gm m0 m0' → ge σ σ' → gm m m' → ge σ1 σ1' → gm m1 m1' →
    ev k (tm_of e) ρ μ = Some o →
    shows gt W o (link' σ0' m0' (eval' e σ' m')) ∧ shows gt W o (eval' e σ1' m1').
  Proof.
    intros HW H0 H1 H2 G1 G2 G3 G4 G5 G6 E. split.
    - exact (modular W σ0 m0 ρ0 μ0 σ m ρ μ σ0' m0' σ' m' k e o HW H0 H1 G1 G2 G3 G4 E).
    - exact (eval_shows W σ1 m1 ρ μ σ1' m1' k e o HW H2 G5 G6 E).
  Qed.
End modular.

(** The abstract evaluation can be the abstract linking after the abstract
    denotation. Then it is sound when these 2 functions are sound. *)
Theorem link_key {X} (tm_of : X → tm) {E' M' T'} ge gm gt (denote' : X → T')
  (link' : E' → M' → T' → T') : (∀ a, gt Bot a) →
  (∀ n e, gt (denote n (tm_of e)) (denote' e)) → link_sound ge gm gt link' →
  eval_sound tm_of ge gm gt (fun e σ' m' => link' σ' m' (denote' e)).
Proof.
  intros B D L n e σ m σ' m' G1 G2. destruct n as [|n].
  - rewrite linkb_0. apply B.
  - rewrite linkb_S. apply L; auto. exact (D n e).
Qed.

(** In the empty world the outcome is the outcome of the interpreter. *)
Theorem shows_closed {T'} (gt : trace (vl * st) → T' → Prop) o a : shows gt None o a →
  ∃ t p, gt t a ∧ outcome t = Some p ∧ seen p = Some (view_out o).
Proof.
  intros (t & G & J & H). destruct (outcome_empty J o (ends o) (fun _ => True) t)
    as (p & Ep & Hp).
  { eapply wp_ole; [| |exact H]; [apply ole_both|auto]. }
  exists t, p. split; [auto|split; [auto|]]. eapply (seen_R J). exact Hp.
Qed.

(** ** An analysis as an instance of the signature *)

Section analysis.
  (** The instance of the analysis, its relations and its linking. *)
  Context (A : sig).
  Context (gv : vl → V A → Prop) (ge : nv → E A → Prop) (gw : wvl → W A → Prop).
  Context (gm : st → M A → Prop) (gt : trace (vl * st) → T A → Prop).
  Context (link' : E A → M A → T A → T A).
  Notation den' := (den_in A).
  (** Sound continuations. *)
  Definition gk (k : vl → st → trace (vl * st)) (k' : V A → M A → T A) : Prop :=
    ∀ v m v' m', gv v v' → gm m m' → gt (k v m) (k' v' m').
  (** Sound branches. *)
  Definition gbr (b : cstr * nat * (list vl → trace (vl * st)))
    (b' : cstr * nat * (list (V A) → T A)) : Prop :=
    fst b = fst b' ∧ ∀ vs vs', Forall2 gv vs vs' → gt (snd b vs) (snd b' vs').
  (** The abstract trace [t'] is sound for the denotation of [e] at each fuel. *)
  Definition gd (e : tm) (t' : T A) : Prop := ∀ n, gt (denote n e) t'.
  (** Each operation is sound for the operation of the free instance. *)
  Record ops_sound : Prop := {
    o_e0 : ge E0 (e0 A);
    o_m0 : gm M0 (m0 A);
    o_emp : ge nv_mt (emp A);
    o_bd : ∀ x w w' σ σ', gw w w' → ge σ σ' → ge (nv_bd x w σ) (bd A x w' σ');
    o_ent : ∀ v v', gv v v' → gw (wvl_v v) (ent A v');
    o_md : ∀ σ σ', ge σ σ' → gv (vl_exp σ) (md A σ');
    o_clos : ∀ x e t', gd e t' → gv (vl_clos x (den e) E0) (clos A x e t');
    o_con : ∀ c vs vs', Forall2 gv vs vs' → gv (vl_cstr c (vls_of vs)) (con A c vs');
    o_addr : ∀ m m', gm m m' → gv (new_at m 0) (addr A m');
    o_coin : ∀ m m', gm m m' → gv (pick_at m 0) (coin A m');
    o_alloc : ∀ m m' v v', gm m m' → gv v v' → gm (st_ref m v) (alloc A m' v');
    o_toss : ∀ m m', gm m m' → gm (st_flip m) (toss A m');
    o_spawn : ∀ m m' v v', gm m m' → gv v v' → gm (st_fork m v) (spawn A m' v');
    o_ret : gk (fun v m => Ret (v, m)) (ret A);
    o_seq : ∀ n t t' k k', gt t t' → gk k k' → gt (seq (free n) t k) (seq A t' k');
    o_run : ∀ n σ m e t σ' m' t', ge σ σ' → gm m m' → gd e t' →
      gt (run (free n) σ m e t) (run A σ' m' e t');
    o_rd : ∀ n x, gt (rd (free n) x) (rd A x);
    o_ap : ∀ n f f' a a' m m', gv f f' → gv a a' → gm m m' →
      gt (ap (free n) f a m) (ap A f' a' m');
    o_enter : ∀ n v v' k k', gv v v' → (∀ σ σ', ge σ σ' → gt (k σ) (k' σ')) →
      gt (enter (free n) v k) (enter A v' k');
    o_knot : ∀ n x e t t' k k', gd e t' →
      (∀ w m w' m', gw w w' → gm m m' → gt (k w m) (k' w' m')) →
      gt (knot (free n) x e t k) (knot A x e t' k');
    o_sw : ∀ n v v' bs bs', gv v v' → Forall2 gbr bs bs' →
      gt (sw (free n) v bs) (sw A v' bs');
    o_get : ∀ n, gk (get (free n)) (get A);
    o_put : ∀ n a a' v v' m m', gv a a' → gv v v' → gm m m' →
      gt (put (free n) a v m) (put A a' v' m');
    o_yld : ∀ n, gt (yld (free n)) (yld A) }.

  Context (H : ops_sound).
  (** The pattern variables. *)
  Lemma binds_sound n xs vs vs' σ σ' : Forall2 gv vs vs' → ge σ σ' →
    ge (binds (free n) xs vs σ) (binds A xs vs' σ').
  Proof.
    intros F G. revert vs vs' F.
    induction xs as [|x xs IH]; intros vs vs' [|]; simpl; auto.
    apply (o_bd H); auto. apply (o_ent H); auto.
  Qed.

  (** The denotation is sound, by induction on the term. *)
  Lemma sound_all :
    (∀ e, gd e (den' e)) ∧
    (∀ es n m m' k k', gm m m' →
      (∀ vs vs' m m', Forall2 gv vs vs' → gm m m' → gt (k vs m) (k' vs' m')) →
      gt (args_in (free n) es m k) (args_in A es m' k')) ∧
    (∀ bs n m m', gm m m' → Forall2 gbr (brs_in (free n) bs m) (brs_in A bs m')).
  Proof.
    pose proof (o_e0 H) as He0. pose proof (o_m0 H) as Hm0.
    assert (∀ e, (∀ n, gt (den_in (free n) e) (den' e)) → gd e (den' e)) as X.
    { intros e P n. pose proof (P n) as Q. rewrite (proj1 (free_denote n)) in Q.
      exact Q. }
    assert (∀ e t, gd e t → ∀ n, gt (den_in (free n) e) t) as Y.
    { intros e t P n. pose proof (proj1 (free_denote n) e) as Q. rewrite Q. apply P. }
    apply tm_mutind; intros; try (apply X; intros n; cbn [den_in]).
    - exact (o_rd H n x).
    - apply (o_ret H); auto. apply (o_clos H); auto.
    - apply (o_seq H n); auto. intros f m1 f' m1' Hf Hm. apply (o_seq H n);
        [apply (o_run H n); auto|]. intros a m2 a' m2' Ha Hm2. apply (o_ap H n); auto.
    - apply (o_seq H n); auto. intros v m1 v' m1' Hv Hm. apply (o_enter H n); auto.
      intros. apply (o_run H n); auto.
    - apply (o_ret H); auto. apply (o_md H), (o_emp H).
    - apply (o_knot H n); auto. intros w m w' m' Hw Hm.
      apply (o_seq H n); [apply (o_run H n); auto; apply (o_bd H); auto|].
      intros v2 m2 v2' m2' Hv Hm2. apply (o_enter H n); auto. intros σ σ' Hσ.
      apply (o_ret H); auto. apply (o_md H), (o_bd H); auto.
    - apply H0; auto. intros. apply (o_ret H); auto. apply (o_con H); auto.
    - apply (o_seq H n); auto. intros v m v' m' Hv Hm. apply (o_sw H n); auto.
    - apply (o_seq H n); auto. intros v m v' m' Hv Hm. apply (o_ret H);
        [apply (o_addr H)|apply (o_alloc H)]; auto.
    - apply (o_seq H n); auto. apply (o_get H n).
    - apply (o_seq H n); auto. intros a m1 a' m1' Ha Hm. apply (o_seq H n);
        [apply (o_run H n); auto|]. intros v m2 v' m2' Hv Hm2. apply (o_put H n); auto.
    - apply (o_ret H); [apply (o_coin H)|apply (o_toss H)]; auto.
    - apply (o_seq H n); auto. intros v m v' m' Hv Hm. apply (o_ret H);
        [apply (o_con H _ [] []); auto|apply (o_spawn H); auto].
    - exact (o_yld H n).
    - cbn [args_in]. auto.
    - cbn [args_in]. apply (o_seq H n); [apply (o_run H n); auto|].
      intros v m1 v' m1' Hv Hm1.
      apply H1; auto.
    - constructor.
    - cbn [brs_in]. constructor; auto. split; auto. cbn [snd]. intros vs vs' F.
      apply (o_run H n); auto.
      apply binds_sound; auto.
  Qed.
  (** The abstract denotation is sound for [denote]. *)
  Theorem denote_sound e n : gt (denote n e) (den' e).
  Proof. apply (proj1 sound_all). Qed.

  Context (Hl : link_sound ge gm gt link').
  (** The abstract evaluation of an instance. *)
  Definition eval (e : tm) (σ : E A) (m : M A) : T A := run A σ m e (den' e).
  (** It satisfies the first condition of [modular]. *)
  Lemma eval_ok : eval_sound (fun e => e) ge gm gt eval.
  Proof.
    intros n e σ m σ' m' G1 G2. apply (o_run H n σ m e Bot); auto. exact (denote_sound e).
  Qed.

  (** The abstract denotation describes the term in each environment and state. *)
  Theorem denote_shows ρ μ k e o : rwf_env anyl 0 ρ → rwf_st anyl μ →
    ev k e ρ μ = Some o → shows gt (Some (ρ, μ)) o (den' e).
  Proof.
    intros H1 H2 E. assert (wfw (Some (ρ, μ))) as HW by (split; auto).
    destruct (proj2 (forward k) k ρ μ e o HW (ev_lift k) (Nat.le_succ_diag_r k) E)
      as (n & F).
    exists (denote n e). split; [apply denote_sound|exists k; apply F; auto].
  Qed.

  (** The analysis of [e2] does not read [e1]. The abstract linking gives the
      module of [e1] to the abstract denotation of [e2]. *)
  Theorem linked W σ m ρ μ σ' m' k e1 e2 o : wfw W → means W σ m ρ μ → ge σ σ' → gm m m' →
    ev k (Link e1 e2) ρ μ = Some o →
    shows gt W o (seq A (eval e1 σ' m') (fun v m1 =>
      enter A v (fun σ1 => link' σ1 m1 (den' e2)))).
  Proof.
    intros HW (J0 & H1 & H2) G1 G2 E0'. destruct k as [|k]; [discriminate|]. simpl in E0'.
    set (J := Nat.max J0 k).
    assert (Re J W σ ρ) as R1 by (eapply Re_up; [|exact H1]; lia).
    assert (Rm J W m μ) as R2 by (eapply Rm_up; [|exact H2]; lia).
    assert (from (world J W (ends o)) (leafo J W o) (fun n =>
      let* (v, m1) := linkb n σ m (den e1) in
      let* σ1 := oret (to_nv v) in demand (vl_exp σ1) (linkb n σ1 m1 (den e2)))) as F.
    { destruct (ev k e1 ρ μ) as [o1|] eqn:E1; [|discriminate].
      pose proof (proj1 (forward k) J W σ m ρ μ e1 o1 HW (or_intror (ev_lift J))
        (Nat.le_max_r _ _) R1 R2 E1) as F1.
      destruct o1 as [r1 μ1|μ1]; simpl in E0'.
      - destruct r1 as [ρ1| | |]; try discriminate.
        apply (from_bind _ (leafo J W (Done (r_exp ρ1) μ1)) _
          (fun n => linkb n σ m (den e1)) (fun n '(v, m1) =>
          let* σ1 := oret (to_nv v) in demand (vl_exp σ1) (linkb n σ1 m1 (den e2)))).
        + apply chain_linkb; [apply (Re_wf J W HW _ _ R1)|apply (Rm_wf J W HW _ _ R2)|].
          exists e1. reflexivity.
        + eapply from_none. exact F1.
        + intros [v m1] [L1 L2]. simpl in L1, L2.
          assert (∃ σ1, to_nv v = Some σ1 ∧ Re J W σ1 ρ1) as (σ1 & -> & R3).
          { inversion L1; subst; simpl; eauto with real. }
          simpl. apply from_demand; [split; auto; exists (r_exp ρ1); constructor; auto|].
          apply (proj1 (forward k) J W σ1 m1 ρ1 μ1 e2 o HW (or_intror (ev_lift J))
            (Nat.le_max_r _ _)); auto.
      - injection E0' as <-.
        apply (from_stop _ _ (fun n => linkb n σ m (den e1)) (fun n '(v, m1) =>
          let* σ1 := oret (to_nv v) in demand (vl_exp σ1) (linkb n σ1 m1 (den e2)))).
        exact F1. }
    destruct F as (n0 & F). specialize (F (S n0) (Nat.le_succ_diag_r _)).
    eexists. split; [|exists J; exact F].
    apply (o_seq H (S n0) _ _ (fun v m1 => let* σ1 := oret (to_nv v) in
      demand (vl_exp σ1) (linkb (S n0) σ1 m1 (den e2)))); [apply eval_ok; auto|].
    intros v m1 v' m1' Hv Hm.
    apply (o_enter H (S n0) _ _ (fun σ1 => linkb (S n0) σ1 m1 (den e2))); auto.
    intros. rewrite linkb_S. apply Hl; auto. apply denote_sound.
  Qed.
End analysis.

(** An instance can run a subterm with its abstract linking. Then the condition on
    [run] follows from the condition on the linking. *)
Lemma run_link {E' M' T'} ge gm gt (link' : E' → M' → T' → T') :
  (∀ a, gt Bot a) → link_sound ge gm gt link' →
  ∀ n σ m e t σ' m' t', ge σ σ' → gm m m' → (∀ k, gt (denote k e) t') →
    gt (run (free n) σ m e t) (link' σ' m' t').
Proof.
  intros B L n σ m e t σ' m' t' G1 G2 G. cbn. destruct n as [|n].
  - rewrite linkb_0. apply B.
  - rewrite linkb_S. apply L; auto. exact (G n).
Qed.
