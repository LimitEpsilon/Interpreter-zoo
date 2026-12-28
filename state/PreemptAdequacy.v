(** * The translation keeps the results of a program

    This file proves that [preempt e] has each result of [e], for programs with threads
    and choices.

    ** Main definitions

    - [stretch]: a schedule that repeats the turns of a schedule.
    - [alike], [agree]: the 2 runs show the same values, up to the names of addresses and
      the bodies of functions.

    ** Main results

    - [preempt_runs]: the theorem for the interpreter.
    - [preempt_adequate]: the theorem for the semantics.
    - [alike_data]: 2 values that are alike and have only constructors are equal.

    ** Notes

    - The translation can have more results than the term, because a thread can stop at
      more points. So the converse is false ([preempt_race] in [Examples.v]).
    - The theorem says nothing about a schedule without a result. In such a case the
      translation can have a result ([preempt_wait] in [Examples.v]). *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference StandsFor Names Interp.
From State Require Import Adequacy Resume Exec Schedule Preempt.
From State Require Import PreemptRel PreemptRun PreemptSim.
Import ListNotations.
Local Open Scope string_scope.

(** ** Schedules *)

(** The schedule [π'] repeats each turn of [π] 1 or more times. *)
Inductive stretch : list nat → list nat → Prop :=
  | s_nil : stretch [] []
  | s_cons i m π π' : stretch π π' → stretch (i :: π) (repeat i (S m) ++ π')%list.

(** The run of a schedule and then of a second schedule. *)
Lemma rexec_app N π1 π2 : ∀ c, rexec N (π1 ++ π2)%list c = let? c := rexec N π1 c in
  rexec N π2 c.
Proof. induction π1; intros c; simpl; auto. destruct (rstep _ _ _); auto. Qed.

(** The threads after a change of 1 thread. *)
Lemma nth_put {A} (d : A) i a : ∀ l j, nth j (put_th d l i a) d = if Nat.eqb j i then a
  else nth j l d.
Proof.
  induction i as [|i IH]; intros [|b l] [|j]; simpl; auto; try (rewrite IH; auto).
  - destruct j; auto. - destruct j; auto.
Qed.

(** The state and the thread after a turn. *)
Definition out_of (t : res rvl) : option (rst * rthread) :=
  match t with
  | Fail => None | Ok v μ => Some (μ, rdone v) | Pause μ k => Some (μ, rlive k) end.

(** The code that a turn of the thread [i] runs. *)
Definition code (N : nat) (μ : rst) (p : list rthread) (i : nat) : option (rst →
  res rvl) :=
  match nth i p rstart with
  | rstart => option_map (rcall N) (nth_error (forks μ) i) | rlive k => Some k | rdone _
    => None
  end.

(** A turn runs the code of the thread. *)
Lemma rstep_code N i μ p c : rstep N i (μ, p) = Some c ↔ ∃ k μ1 t, code N μ p i = Some k ∧
  out_of (k μ) = Some (μ1, t) ∧ c = (μ1, put_th rstart p i t).
Proof.
  unfold rstep. fold (code N μ p i). destruct (code N μ p i) as [k|]; split.
  - destruct (k μ) eqn:E; intros [= <-]; eexists k, _, _; rewrite E; simpl; auto.
  - intros (k1 & μ1 & t & [= <-] & E & ->). destruct (k μ); simpl in E; congruence.
  - discriminate. - intros (k & μ1 & t & [=] & _).
Qed.

(** The pauses that only the translation has are turns of the same thread. *)
Lemma reach_exec N i t r : reach t r → ∀ μr th, out_of r = Some (μr, th) → ∀ μ p k,
  code N μ p i = Some k → k μ = t → ∃ m p1, rexec N (repeat i (S m)) (μ, p) = Some (μr,
    p1) ∧
    ∀ j, nth j p1 rstart = if Nat.eqb j i then th else nth j p rstart.
Proof.
  induction 1 as [t|μ0 k0 t R IH]; intros μr th E μ p k C Kt.
  - exists 0, (put_th rstart p i th). split; [|apply nth_put]. cbn [repeat rexec].
    rewrite (proj2 (rstep_code N i μ p (μr, put_th rstart p i th))); [reflexivity|].
    exists k, μr, th. rewrite Kt. auto.
  - set (p0 := put_th rstart p i (rlive k0)).
    destruct (IH μr th E μ0 p0 k0) as (m & p1 & F & Hp).
    + unfold code, p0. rewrite nth_put, Nat.eqb_refl. auto. + auto.
    + exists (S m), p1. split.
      * change (repeat i (S (S m))) with (i :: repeat i (S m)). cbn [rexec].
        rewrite (proj2 (rstep_code N i μ p (μ0, p0))); [exact F|].
        exists k, μ0, (rlive k0). rewrite Kt. auto.
      * intros j. rewrite Hp. unfold p0. rewrite nth_put. destruct (Nat.eqb j i); auto.
Qed.

(** ** Threads *)

(** The threads of the 2 runs are related. A thread that stopped continues with a
    simulation. [O] has the cells that it must fill. *)
Definition trel (W : layout) (O : list nat) (t t' : rthread) : Prop :=
  match t, t' with
  | rstart, rstart => True | rdone v, rdone v' => Vr W no_anc [] v v'
  | rlive k, rlive k' => ∀ W2 μ μ', wle W W2 → pend O W2 → St W2 no_anc μ μ' →
    rwf_st dead μ' →
      sim no_anc (RV no_anc dead) [] (k μ) (k' μ') O W2
  | _, _ => False
  end.

(** The states and all threads are related. [own i] has the cells that the thread [i]
    must fill. A cell has at most 1 such thread. *)
Record Pool (W : layout) (own : nat → list nat) (c c' : rst * list rthread) : Prop := {
  p_st : St W no_anc (fst c) (fst c'); p_dead : rwf_st dead (fst c');
  p_thr : ∀ i, trel W (own i) (nth i (snd c) rstart) (nth i (snd c') rstart);
  p_pend : ∀ i, pend (own i) W;
  p_own : ∀ i j a, In a (own i) → In a (own j) → i = j }.

(** A later layout keeps the relation of threads. *)
Lemma trel_up W W2 O t t' : wle W W2 → trel W O t t' → trel W2 O t t'.
Proof.
  intros L. destruct t, t'; simpl; auto.
  - intros H W3 μ μ' L3. apply H. eapply wle_trans; eauto. - apply Vr_up. auto.
Qed.

(** The relation after a turn of the thread [i]. *)
Lemma pool_after W own c c' i O W1 μ1 μ1' t t' p1 p1' : Pool W own c c' →
  move (own i) W O W1 → pend O W1 → St W1 no_anc μ1 μ1' → rwf_st dead μ1' →
    trel W1 O t t' →
  (∀ j, nth j p1 rstart = if Nat.eqb j i then t else nth j (snd c) rstart) →
  (∀ j, nth j p1' rstart = if Nat.eqb j i then t' else nth j (snd c') rstart) →
  Pool W1 (fun j => if Nat.eqb j i then O else own j) (μ1, p1) (μ1', p1').
Proof.
  intros [S0 D0 T0 P0 O0] M P S1 D1 T E E'. constructor; simpl; auto.
  - intros j. rewrite E, E'. destruct (Nat.eqb j i); auto. eapply trel_up; eauto. apply M.
  - intros j. destruct (Nat.eqb_spec j i) as [->|N]; auto. intros a I. apply M.
    + intros I2. apply N. eapply O0; eauto. + eapply P0; eauto.
  - intros j k a. assert (∀ j, In a O → j ≠ i → In a (own j) → False) as X.
    { intros l I N I2. destruct (mv_own _ _ _ _ M a I) as [I3|I3].
      - apply N. eapply O0; eauto. - apply P0 in I2. congruence. }
    destruct (Nat.eqb_spec j i) as [->|N], (Nat.eqb_spec k i) as [->|N2]; intros I1 I2;
      eauto.
    + destruct (X k); auto. + destruct (X j); auto.
Qed.

(** ** A turn and a schedule *)

(** The start of a thread. *)
Lemma call_sim N W μ μ' f f' : Vr W no_anc [] f f' → St W no_anc μ μ' → rwf dead 0 f' →
  rwf_st dead μ' → sim no_anc (RV no_anc dead) [] (rcall N f μ) (rcall (6 * N) f' μ') []
    W.
Proof.
  intros R S0 Df D. inversion R as [|? K x e ρ ρ' HL Hs Hr| |]; subst; try exact I.
  unfold rcall. apply pre_sim; auto.
  - eapply longer_drops; [exact HL|simpl; lia].
  - eapply ER_cons with (e := Fn x e); auto.
    + constructor. constructor. constructor.
    + intros y Oy N0. simpl. rewrite (proj2 (String.eqb_neq y x) N0). auto.
    + simpl. lia.
    + intros y w Oy Ey. destruct (tgt K ρ' y) as [t|] eqn:T; [eauto|].
      destruct (Hs y w Oy Ey T).
  - simpl in *. auto. - reflexivity. - intros a [].
Qed.

(** 1 turn of the original run is 1 or more turns of the translated run. *)
Lemma pool_step W own N i c c' c1 : Pool W own c c' → rstep N i c = Some c1 →
  ∃ m W1 own1 c1', rexec (6 * N) (repeat i (S m)) c' = Some c1' ∧ Pool W1 own1 c1 c1'.
Proof.
  intros G E. destruct c as [μ p], c' as [μ' p']. pose proof G as [S0 D0 T0 P0 O0].
  simpl in S0, D0, T0. apply rstep_code in E as (k & μ1 & t & Ck & Ek & ->).
  assert (∃ k', code (6 * N) μ' p' i = Some k' ∧
    sim no_anc (RV no_anc dead) [] (k μ) (k' μ') (own i) W) as (k' & Ck' & M).
  { specialize (T0 i). unfold code in *.
    destruct (nth i p rstart) as [|kl|v], (nth i p' rstart) as [|kl'|v'];
      try contradiction;
      try discriminate.
    - destruct (nth_error (forks μ) i) as [f|] eqn:Ef; [|discriminate].
      injection Ck as <-.
      assert (∃ f', nth_error (forks μ') i = Some f' ∧
        Vr W no_anc [] f f') as (f' & Ef' & Rf).
      { pose proof (st_thr _ _ _ _ S0) as Th. clear - Th Ef. revert i Ef.
        induction Th; intros [|i] Ef; simpl in *; try discriminate; eauto.
        injection Ef as <-. eauto. }
      rewrite Ef'. exists (rcall (6 * N) f'). split; auto.
      apply (sim_move _ _ _ _ _ _ _ [] W).
      + eapply move_sub; [|apply move_refl]. intros a [].
      + apply call_sim; auto. destruct μ' as [cs n ω fs nxt]. simpl in *.
        destruct D0 as (_ & D0 & _). eapply Forall_forall in D0; eauto.
        eapply nth_error_In; eauto.
    - injection Ck as <-. exists kl'. split; auto. apply T0; auto using wle_refl. }
  destruct (k μ) as [|v μ2|μ2 k2] eqn:Kμ; [discriminate| |]; simpl in Ek;
    injection Ek as <- <-.
  - destruct M as (W1 & v' & μ1' & R & Mv & Pe & Rv & S1 & Dv & D1).
    destruct (reach_exec (6 * N) i _ _ R _ _ eq_refl _ _ _ Ck' eq_refl) as (m & p1' & F &
      Hp).
    eexists m, W1, _, _. split; [exact F|].
    eapply (pool_after _ _ _ _ _ _ _ _ _ (rdone v) (rdone v')); eauto.
    intros j; apply nth_put.
  - destruct M as (W1 & O' & μ1' & k1' & R & Mv & Pe & _ & S1 & D1 & K).
    destruct (reach_exec (6 * N) i _ _ R _ _ eq_refl _ _ _ Ck' eq_refl) as (m & p1' & F &
      Hp).
    eexists m, W1, _, _. split; [exact F|].
    eapply (pool_after _ _ _ _ _ _ _ _ _ (rlive k2) (rlive k1')); eauto.
    intros j; apply nth_put.
Qed.

(** The same for a schedule. *)
Lemma pool_exec N π : ∀ W own c c' c1, Pool W own c c' → rexec N π c = Some c1 →
  ∃ π' W1 own1 c1', stretch π π' ∧ rexec (6 * N) π' c' = Some c1' ∧ Pool W1 own1 c1 c1'.
Proof.
  induction π as [|i π IH]; intros W own c c' c1 G E; cbn [rexec] in E.
  - injection E as <-. exists [], W, own, c'. split; [constructor|]. auto.
  - destruct (rstep N i c) as [c2|] eqn:E2; [|discriminate].
    destruct (pool_step _ _ _ _ _ _ _ G E2) as (m & W1 & own1 & c2' & F & G1).
    destruct (IH _ _ _ _ _ G1 E) as (π' & W2 & own2 & c1' & S2 & F2 & G2).
    exists (repeat i (S m) ++ π')%list, W2, own2, c1'. split; [constructor; auto|].
    rewrite rexec_app, F. auto.
Qed.

(** The start of a program and the start of its translation are related. *)
Lemma pool_init e ω : Pool {| ads := []; kn := fun _ => None |} (fun _ => [])
  (rinit e ω) (rinit (preempt e) ω).
Proof.
  constructor; simpl; auto.
  - constructor; simpl; auto; try discriminate.
    + constructor. + intros []; discriminate.
    + constructor; [|constructor].
      apply (v_clos _ _ [] [] "_" e rnil rnil); [apply longer_nil| |]; discriminate.
  - repeat constructor.
  - intros []; exact I.
  - intros i a []. - intros i j a [].
Qed.

(** ** What the 2 runs show *)

(** 2 values are alike when they have the same constructors. [β] gives the new address
    of each address. A function is alike to a function with the same variable, and a
    module is alike to a module. *)
Inductive alike (β : list nat) : vl → vl → Prop :=
  | a_exp σ σ' : alike β (vl_exp σ) (vl_exp σ')
  | a_clos x b b' σ σ' : alike β (vl_clos x b σ) (vl_clos x b' σ')
  | a_cstr c vs vs' : alikes β vs vs' → alike β (vl_cstr c vs) (vl_cstr c vs')
  | a_ad k k' : nth_error β k = Some k' → alike β (vl_ad k) (vl_ad k')
with alikes (β : list nat) : vls → vls → Prop :=
  | a_nil : alikes β vnil vnil
  | a_cons v v' vs vs' : alike β v v' → alikes β vs vs' →
    alikes β (vcons v vs) (vcons v' vs').

(** The 2 runs show the same. Each cell of the original run has its own cell in the
    translated run, with a value that is alike. The same threads are done, and their
    values are alike. *)
Record agree (β : list nat) (x x' : view * list (option vl)) : Prop := {
  ag_len : List.length β = List.length (vcells (fst x));
  ag_inj : NoDup β;
  ag_cell : ∀ k v, nth_error (vcells (fst x)) k = Some v → ∃ k' v',
    nth_error β k = Some k' ∧ nth_error (vcells (fst x')) k' = Some v' ∧ alike β v v';
  ag_thr : ∀ i, match nth i (snd x) None, nth i (snd x') None with
    | Some v, Some v' => alike β v v' | None, None => True | _, _ => False end }.

(** A value that has only constructors. *)
Fixpoint data (v : vl) : Prop :=
  match v with vl_cstr _ vs => datas vs | _ => False end
with datas (vs : vls) : Prop :=
  match vs with vnil => True | vcons v vs => data v ∧ datas vs end.

(** Induction for the 2 relations. *)
Scheme alike_ind' := Minimality for alike Sort Prop
  with alikes_ind' := Minimality for alikes Sort Prop.

(** A value that has only constructors is alike only to itself. *)
Lemma alike_data β v v' : alike β v v' → data v → v' = v.
Proof.
  revert v v'. apply (alike_ind' β (fun v v' => data v → v' = v) (fun v v' => datas v →
    v' = v));
    simpl; intros; try contradiction; auto.
  - f_equal. auto. - destruct H3. f_equal; auto.
Qed.

(** Related values are alike. *)
Lemma Vr_alike W Φ γ v v' : Vr W Φ γ v v' → alike (ads W) (lift v) (lift v').
Proof.
  revert γ v v'. apply (Vr_ind' W Φ (fun _ v v' => alike (ads W) (lift v) (lift v'))
    (fun _ _ _ => True) (fun _ v v' => alikes (ads W) (lift_vls v) (lift_vls v'))
    (fun _ _ _ => True)); simpl; intros; auto; constructor; auto.
Qed.

(** The cells of a view. *)
Lemma cells_view μ : vcells (view_of μ) = map lift (cells μ).
Proof. destruct μ. reflexivity. Qed.

(** ** The theorems *)

(** For each result of a term in the interpreter, the translation has a schedule with
    the same result. The schedule repeats turns of the original schedule. *)
Theorem preempt_runs N π e ω c : rexec N π (rinit e ω) = Some c → ∃ π' c' β,
  stretch π π' ∧
  rexec (6 * N) π' (rinit (preempt e) ω) = Some c' ∧ agree β (rsee c) (rsee c').
Proof.
  intros E. destruct (pool_exec _ _ _ _ _ _ _ (pool_init e ω) E) as (π' & W & own & c' &
    H1 & H2 & G).
  exists π', c', (ads W). split; auto. split; auto.
  destruct c as [μ p], c' as [μ' p'], G as [S0 D T _ _].
  simpl in *. constructor; cbn [rsee fst snd].
  - rewrite cells_view, length_map. symmetry. apply (st_len _ _ _ _ S0).
  - apply (st_nd _ _ _ _ S0).
  - intros k v. rewrite !cells_view, nth_error_map.
    destruct (nth_error (cells μ) k) as [v0|] eqn:Ev; [|discriminate]. intros [= <-].
    destruct (st_cell _ _ _ _ S0 _ _ Ev) as (k' & v' & E1 & E2 & R).
    exists k', (lift v'). rewrite nth_error_map, E2. split; auto. split; auto.
    eapply Vr_alike; eauto.
  - intros i. set (f := fun t => match t with rdone v => Some (lift v) | _ => None end).
    change None with (f rstart). rewrite !map_nth. specialize (T i).
    destruct (nth i p rstart), (nth i p' rstart); simpl in *; auto. eapply Vr_alike;
      eauto.
Qed.

(** The same for the semantics. *)
Theorem preempt_adequate n π e ω c x : exec n π (init e ω) = Some c → see c = Some x →
  ∃ n' π' c' x' β, stretch π π' ∧ exec n' π' (init (preempt e) ω) = Some c' ∧
    see c' = Some x' ∧ agree β x x'.
Proof.
  intros E H. destruct (proj2 (schedule_adequate e ω π x)) as (N & d & E1 & <-); [eauto|].
  destruct (preempt_runs _ _ _ _ _ E1) as (π' & d' & β & H1 & E2 & A).
  destruct (proj1 (schedule_adequate (preempt e) ω π' (rsee d'))) as (n' & c' & E3 & E4);
    [eauto|].
  exists n', π', c', (rsee d'), β. auto.
Qed.
Print Assumptions preempt_adequate.
