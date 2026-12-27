(** * Adequacy for threads

    This file proves that the run of a program with threads agrees with the
    interpreter of [Resume.v], for each finite schedule.

    ** Main definitions

    - [feed t s]: run the result [t] with the states [s] for its pauses.
    - [mstep], [mexec]: the run of a schedule with the interpreter [ev]. It runs
      each thread from its start, as [step] does.

    ** Main results

    - [feed_rv]: [rv] with the states [s] agrees with [ev] in the state that has
      these states for its yields.
    - [schedule_adequate]: for each program and each finite schedule, the
      semantics and the interpreter have the same final states.

    ** Notes

    - The proof has 2 parts. [rexec] and [mexec] agree at the same fuel. [mexec]
      and [exec] agree by the adequacy theorem for 1 thread. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order.
From State Require Import StandsFor Ops Unique Observer Forward Backward Adequacy.
From State Require Import Resume Exec.
Import ListNotations.

(** ** A run with a script *)

(** The start state of a thread and the states after its yields, as 1 state of
    the interpreter. *)
Fixpoint rscript (s : list rst) (μ : rst) : rst :=
  match s with [] => μ | μ1 :: s => rnext μ1 (rscript s μ) end.

(** The state [μ] with the states [s] for the next yields. *)
Fixpoint ahead (μ : rst) (s : list rst) {struct s} : rst :=
  match s with [] => μ | μ1 :: s => rnext μ (ahead μ1 s) end.

(** A script is a start state with states for the next yields. *)
Lemma rscript_ahead s : ∀ μ1 μ, rscript (μ1 :: s) μ = ahead μ1 (s ++ [μ]).
Proof.
  induction s as [|μ2 s IH]; intros μ1 μ; [reflexivity|]. simpl in *. rewrite IH. auto.
Qed.

(** The result of a run with the states [s] for its pauses. The run is done with
    the rest of the states, or it stops at a pause. *)
Inductive fed (A : Type) := FDone (a : A) (μ : rst) (s : list rst) | FStop (μ : rst).
Arguments FDone {A}. Arguments FStop {A}.

(** Run the result [t] with the states [s] for its pauses. *)
Fixpoint feed {A} (t : res A) (s : list rst) : option (fed A) :=
  match t with
  | Fail => None | Ok a μ => Some (FDone a μ s)
  | Pause μ k => match s with [] => Some (FStop μ) | μ1 :: s => feed (k μ1) s end
  end.

(** The set that has only the dead anchor. *)
Definition dead (ℓ : loc) : Prop := ℓ = 0.

(** A state that the threads share. It has no anchor other than the dead anchor,
    and it has no state for a yield. *)
Definition clean (μ : rst) : Prop := rwf_st dead μ ∧ nx μ = None.

(** The outcome [o] of [ev] agrees with the result [t] of a run with a script. *)
Definition same {A} (t : option (fed A)) (o : option (out A)) : Prop :=
  match t with
  | None => o = None
  | Some (FDone a μ s) => o = Some (Done a (ahead μ s)) ∧ nx μ = None ∧ Forall clean s
  | Some (FStop μ) => o = Some (Stop μ)
  end.

(** The states of a script have no anchor to replace. *)
Lemma clean_su h μ : h 0 = rw_an (F 0) → rwf_st dead μ → rsu_st (rnm h) μ = μ.
Proof.
  intros H0 H. eapply rsu_st_id; [exact H|]. intros k [i|ℓ] Hℓ; simpl in *; auto.
  rewrite Hℓ. exact H0.
Qed.

(** The state of a script has only the dead anchor. *)
Lemma ahead_wf s : ∀ μ, rwf_st dead μ → Forall clean s → rwf_st dead (ahead μ s).
Proof.
  induction s as [|μ1 s IH]; intros μ H Hs; [exact H|]. inversion Hs as [|? ? [H1 _] H2].
  subst. simpl. apply rwf_next; auto.
Qed.

(** A replacement changes only the first state of a script. *)
Lemma ahead_su h μ s : h 0 = rw_an (F 0) → Forall clean s →
  rsu_st (rnm h) (ahead μ s) = ahead (rsu_st (rnm h) μ) s.
Proof.
  intros H0 Hs. destruct s as [|μ1 s]; [reflexivity|]. cbn [ahead]. rewrite rsu_next.
  inversion Hs as [|? ? [H1 _] H2]; subst. f_equal. apply clean_su; auto.
  apply ahead_wf; auto.
Qed.

(** The operations on a state act on the first state of a script. *)
Lemma ahead_parts μ s : cells (ahead μ s) = cells μ ∧ cnt (ahead μ s) = cnt μ ∧
  orc (ahead μ s) = orc μ ∧ forks (ahead μ s) = forks μ.
Proof. destruct s; repeat split; reflexivity. Qed.
Lemma ahead_alloc μ v s : ralloc (ahead μ s) v = ahead (ralloc μ v) s.
Proof. destruct s; reflexivity. Qed.
Lemma ahead_upd μ k v s : rupd (ahead μ s) k v = ahead (rupd μ k v) s.
Proof. destruct s; reflexivity. Qed.
Lemma ahead_flip μ s : rflip (ahead μ s) = ahead (rflip μ) s.
Proof. destruct s; reflexivity. Qed.
Lemma ahead_fork μ v s : rfork (ahead μ s) v = ahead (rfork μ v) s.
Proof. destruct s; reflexivity. Qed.

(** A state that has only the dead anchor has the largest name 0. *)
Lemma dead_sup :
  (∀ v k, rwf dead k v → rsup v = 0) ∧ (∀ ρ k, rwf_env dead k ρ → rsup_env ρ = 0) ∧
  (∀ w k, rwf_w dead k w → rsup_w w = 0) ∧ (∀ vs k, rwf_vls dead k vs → rsup_vls vs = 0).
Proof.
  apply rvl_mutind; simpl; intros; eauto.
  - destruct H1 as [H1 H2]. rewrite (H _ H1), (H0 _ H2). auto.
  - destruct a; auto.
  - destruct H1 as [H1 H2]. rewrite (H _ H1), (H0 _ H2). auto.
Qed.

(** The same fact for a state. *)
Lemma dead_sup_st μ : rwf_st dead μ → rsup_st μ = 0.
Proof.
  assert (∀ vs, Forall (rwf dead 0) vs → rsup_l vs = 0) as L.
  { induction 1 as [|v vs H _ IH]; simpl; auto.
    rewrite (proj1 dead_sup _ _ H). exact IH. }
  induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; intros (H1 & H2 & H3); simpl;
    rewrite (L _ H1), (L _ H2); auto.
Qed.

(** A script does not change the fresh name. *)
Lemma ahead_fresh ρ μ s : nx μ = None → Forall clean s →
  rfresh ρ (ahead μ s) = rfresh ρ μ.
Proof.
  intros Hn Hs. destruct s as [|μ1 s]; [reflexivity|].
  inversion Hs as [|? ? [H1 _] H2]; subst. unfold rfresh. f_equal. f_equal. destruct μ as
    [cs n ω fs nx]. simpl in *. subst. rewrite (dead_sup_st _ (ahead_wf s μ1 H1 H2)).
    auto.
Qed.

(** The run of [rbind] and of [rhide] with a script. *)
Lemma feed_bind {A B} (t : res A) (f : A → rst → res B) : ∀ s, feed (rbind t f) s =
  match feed t s with
  | None => None | Some (FDone a μ s) => feed (f a μ) s | Some (FStop μ) => Some (FStop μ)
  end.
Proof. induction t as [|a μ|μ k IH]; intros [|μ1 s]; simpl; auto. Qed.
Lemma feed_hide {A} ℓ (t : res A) : ∀ s, feed (rhide ℓ t) s =
  match feed t s with
  | Some (FStop μ) => Some (FStop (rsu_st (rnm (rrn (kap ℓ))) μ)) | o => o
  end.
Proof. induction t as [|a μ|μ k IH]; intros [|μ1 s]; simpl; auto. Qed.

(** Use the hypothesis [H] for the first part of a run. *)
Ltac use H := rewrite feed_bind; let X := fresh "X" in pose proof H as X;
  match type of X with same ?t _ => destruct t as [[? ? ?|?]|] end; cbn [same] in X;
  [destruct X as (-> & ? & ?)|rewrite X; reflexivity|rewrite X; reflexivity].

(** The run of a list of terms with a script. *)
Lemma feed_rvs f g (H : ∀ e μ s, nx μ = None → Forall clean s →
  same (feed (f e μ) s) (g e (ahead μ s))) es : ∀ μ s, nx μ = None → Forall clean s →
  same (feed (rvs f es μ) s) (evs g es (ahead μ s)).
Proof.
  induction es as [|e es IH]; intros μ s Hn Hs; cbn [rvs evs]; [simpl; auto|].
  use (H e μ s Hn Hs). use (IH μ0 s0 ltac:(auto) ltac:(auto)). simpl. auto.
Qed.

(** The interpreter with pauses agrees with the interpreter with a script. *)
Theorem feed_rv n : ∀ e ρ μ s, nx μ = None → Forall clean s →
  same (feed (rv n e ρ μ) s) (ev n e ρ (ahead μ s)).
Proof.
  induction n as [|n IH]; [reflexivity|]. intros e ρ μ s Hn Hs.
  destruct e; cbn [rv ev]; try (simpl; auto; fail).
  - destruct (rread x ρ); simpl; auto.
  - use (IH e1 ρ μ s Hn Hs). use (IH e2 ρ μ0 s0 ltac:(auto) ltac:(auto)).
    destruct a; try reflexivity. apply IH; auto.
  - use (IH e1 ρ μ s Hn Hs). destruct a; try reflexivity. apply IH; auto.
  - cbv zeta. rewrite ahead_fresh by auto. set (ℓ := rfresh ρ μ).
    rewrite feed_bind, feed_hide.
    pose proof (IH e1 (rcons x (rw_an (F ℓ)) ρ) μ s Hn Hs) as X.
    destruct (feed _ s) as [[v1 μ1 s1|μ1]|]; cbn [same] in X;
      [destruct X as (-> & ? & ?)|rewrite X; reflexivity|rewrite X; reflexivity].
    cbn [hide]. rewrite ahead_su by auto.
    match goal with |- context [rsu_st ?g μ1] =>
      use (IH e2 (rcons x (rw_mu (rsu (rcl ℓ) 0 v1)) ρ) (rsu_st g μ1) s1
        ltac:(rewrite rsu_nx, H; reflexivity) ltac:(auto)) end.
    destruct a; simpl; auto.
  - use (feed_rvs (fun e μ => rv n e ρ μ) (fun e μ => ev n e ρ μ)
      ltac:(intros; apply IH; auto) es μ s Hn Hs). simpl. auto.
  - use (IH e ρ μ s Hn Hs). destruct a; try reflexivity.
    destruct (rsel _ _ _) as [[xs e']|]; [|reflexivity]. apply IH; auto.
  - use (IH e ρ μ s Hn Hs). rewrite ahead_alloc.
    pose proof (ahead_parts μ0 s0) as (-> & _).
    simpl. auto.
  - use (IH e ρ μ s Hn Hs). destruct a; try reflexivity.
    pose proof (ahead_parts μ0 s0) as (-> & _). destruct (nth_error _ _); simpl; auto.
  - use (IH e1 ρ μ s Hn Hs). use (IH e2 ρ μ0 s0 ltac:(auto) ltac:(auto)).
    destruct a; try reflexivity. pose proof (ahead_parts μ1 s1) as (-> & _).
    rewrite ahead_upd. destruct (nth_error _ _); simpl; auto.
  - rewrite ahead_flip. pose proof (ahead_parts μ s) as (_ & -> & -> & _). simpl. auto.
  - use (IH e ρ μ s Hn Hs). rewrite ahead_fork. simpl. auto.
  - destruct s as [|μ1 s]; simpl; [rewrite Hn; auto|].
    inversion Hs as [|? ? [_ H1] H2]; subst. destruct μ. simpl. auto.
Qed.

(** ** The run of a schedule with scripts *)

(** A thread, as in [Exec.v], with the states of the interpreter. *)
Inductive mthread := mstart | mlive (f : rvl) (s : list rst) | mdone (v : rvl).

(** Start the thread with the function [f]. The argument is the unit value. *)
Definition mcall (N : nat) (f : rvl) (μ : rst) : option (out rvl) :=
  match f with r_clos x e ρ => ev N e (rcons x (rw_v runit) ρ) μ | _ => None end.

(** Run thread number [i] from its start up to its next yield. *)
Definition mstep (N i : nat) (c : rst * list mthread) : option (rst * list mthread) :=
  let (μ, p) := c in
  let? (f, s) := match nth i p mstart with
    | mstart => option_map (fun f => (f, [])) (nth_error (forks μ) i)
    | mlive f s => Some (f, s) | mdone _ => None
    end in
  match mcall N f (rscript s μ) with
  | None => None | Some (Done v μ') => Some (μ', put_th mstart p i (mdone v))
  | Some (Stop μ') => Some (μ', put_th mstart p i (mlive f (s ++ [μ])))
  end.

(** Run the threads of the schedule [π]. *)
Fixpoint mexec (N : nat) (π : list nat) (c : rst * list mthread) :
  option (rst * list mthread) :=
  match π with [] => Some c | i :: π => let? c := mstep N i c in mexec N π c end.

(** 2 lists with related elements have related elements at each position. *)
Lemma F2_nth {A B} (R : A → B → Prop) l l' d d' : Forall2 R l l' → R d d' →
  ∀ i, R (nth i l d) (nth i l' d').
Proof. intros H Hd. induction H; intros [|i]; simpl; auto. Qed.

(** A change at the same position keeps 2 related lists related. *)
Lemma F2_put {A B} (R : A → B → Prop) d d' a a' : R d d' → R a a' → ∀ i l l',
  Forall2 R l l' → Forall2 R (put_th d l i a) (put_th d' l' i a').
Proof.
  intros Hd Ha. induction i as [|i IH]; intros l l' H; destruct H; simpl; constructor;
    auto.
Qed.

(** 2 related lists have an element at the same positions. *)
Lemma F2_err {A B} (R : A → B → Prop) l l' : Forall2 R l l' → ∀ i,
  match nth_error l i, nth_error l' i with
  | Some a, Some b => R a b | None, None => True | _, _ => False
  end.
Proof. induction 1 as [|a b l l' H _ IH]; intros [|i]; simpl; auto. apply IH. Qed.

(** A weaker relation between the elements. *)
Lemma F2_mono {A B} (R R' : A → B → Prop) l l' : (∀ a b, R a b → R' a b) →
  Forall2 R l l' → Forall2 R' l l'.
Proof. intros E. induction 1; constructor; auto. Qed.

(** ** Pauses and scripts *)

(** Run the function [k] from the first state of a script. *)
Definition feeds (k : rst → res rvl) (s : list rst) : option (fed rvl) :=
  match s with [] => None | μ :: s => feed (k μ) s end.

(** The function [k] continues the thread [f] after the script [s]. *)
Definition cont (N : nat) (f : rvl) (s : list rst) (k : rst → res rvl) : Prop :=
  rwf dead 0 f ∧ Forall clean s ∧
  ∀ μ s', feed (k μ) s' = feeds (rcall N f) (s ++ μ :: s').

(** The relation between the 2 forms of a thread. *)
Definition Rt (N : nat) (t : rthread) (t' : mthread) : Prop :=
  match t, t' with
  | rstart, mstart => True | rdone v, mdone v' => v = v'
  | rlive k, mlive f s => cont N f s k | _, _ => False
  end.

(** 1 run from the state [μ], for the 2 forms of a thread. *)
Lemma cont_run N f s k μ : cont N f s k → clean μ →
  match k μ, mcall N f (rscript s μ) with
  | Fail, None => True | Ok v μ1, Some (Done v' μ2) => v = v' ∧ μ1 = μ2 ∧ clean μ1
  | Pause μ1 k', Some (Stop μ2) => μ1 = μ2 ∧ clean μ1 ∧ cont N f (s ++ [μ]) k'
  | _, _ => False
  end.
Proof.
  intros (Hf & Hs & H) Hμ.
  assert (same (feed (k μ) []) (mcall N f (rscript s μ))) as X.
  { rewrite H. destruct f as [|x e ρ| |];
      try (destruct s; simpl; reflexivity).
    destruct s as [|μ1 s]; [apply (feed_rv N _ _ μ []); [apply Hμ|constructor]|].
    rewrite rscript_ahead. inversion Hs as [|? ? [_ H1] H2]; subst.
    apply feed_rv; [exact H1|]. apply Forall_app. auto. }
  assert (rwf_st dead (rscript s μ)) as W.
  { destruct s as [|μ1 s]; [apply Hμ|]. rewrite rscript_ahead.
    inversion Hs as [|? ? [H1 _] H2]; subst. apply ahead_wf; auto. apply Forall_app. auto.
    }
  assert (∀ o, mcall N f (rscript s μ) = Some o → rwfo (rwf dead 0) dead o ∧
    match o with Done _ _ => True | Stop μ' => nx μ' = None end) as C.
  { intros o E. destruct f as [|x e ρ| |]; try discriminate. simpl in E, Hf. split.
    - eapply ev_wfo; [| |exact E]; simpl; auto.
    - destruct o; auto. eapply ev_stop; eauto. }
  destruct (k μ) as [|v μ1|μ1 k'] eqn:E; simpl in X.
  - rewrite X. auto.
  - destruct X as (X & Hn & _). rewrite X. split; auto. split; auto. split; auto.
    apply (C _ X).
  - rewrite X. destruct (C _ X) as [C1 C2]. split; auto. split.
    + split; auto. eapply rwf_st_mono; [exact C1|]. unfold dead. tauto.
    + split; [auto|split; [apply Forall_app; auto|]]. intros μ2 s'. rewrite <- app_assoc.
      simpl. specialize (H μ (μ2 :: s')). rewrite E in H. exact H.
Qed.

(** [rstep] and [mstep] agree at the same fuel. *)
Lemma step_mid N i μ p q : clean μ → Forall2 (Rt N) p q →
  match rstep N i (μ, p), mstep N i (μ, q) with
  | Some (μ1, p1), Some (μ2, q1) => μ1 = μ2 ∧ clean μ1 ∧ Forall2 (Rt N) p1 q1
  | None, None => True | _, _ => False
  end.
Proof.
  intros Hμ Hp. unfold rstep, mstep.
  pose proof (F2_nth _ _ _ rstart mstart Hp I i) as Ht.
  assert (∀ f s k, cont N f s k →
    match (match k μ with
      | Fail => None | Ok v μ' => Some (μ', put_th rstart p i (rdone v))
      | Pause μ' k => Some (μ', put_th rstart p i (rlive k))
      end), (match mcall N f (rscript s μ) with
      | None => None | Some (Done v μ') => Some (μ', put_th mstart q i (mdone v))
      | Some (Stop μ') => Some (μ', put_th mstart q i (mlive f (s ++ [μ])))
      end) with
    | Some (μ1, p1), Some (μ2, q1) => μ1 = μ2 ∧ clean μ1 ∧ Forall2 (Rt N) p1 q1
    | None, None => True | _, _ => False
    end) as R.
  { intros f s k Hk. pose proof (cont_run N f s k μ Hk Hμ) as X.
    destruct (k μ) as [|v μ1|μ1 k'], (mcall N f (rscript s μ)) as [[v' μ2|μ2]|]; auto;
      try contradiction.
    - destruct X as (-> & -> & X). split; auto. split; auto. apply F2_put; simpl; auto.
    - destruct X as (-> & X1 & X2). split; auto. split; auto. apply F2_put; simpl; auto. }
  destruct (nth i p rstart) as [|k|v], (nth i q mstart) as [|f s|v']; try contradiction;
    [|apply R; exact Ht|exact I].
  destruct (nth_error (forks μ) i) as [f|] eqn:E; [|exact I]. apply (R f [] (rcall N f)).
  split; [|split; [constructor|reflexivity]].
  destruct Hμ as [Hμ _]. destruct μ. destruct Hμ as (_ & Hf & _).
  rewrite Forall_forall in Hf. apply Hf. eapply nth_error_In; eauto.
Qed.

(** [rexec] and [mexec] agree at the same fuel. *)
Lemma exec_mid N π : ∀ μ p q, clean μ → Forall2 (Rt N) p q →
  match rexec N π (μ, p), mexec N π (μ, q) with
  | Some (μ1, p1), Some (μ2, q1) => μ1 = μ2 ∧ Forall2 (Rt N) p1 q1
  | None, None => True | _, _ => False
  end.
Proof.
  induction π as [|i π IH]; intros μ p q Hμ Hp; cbn [rexec mexec]; [auto|].
  pose proof (step_mid N i μ p q Hμ Hp) as X.
  destruct (rstep N i (μ, p)) as [[μ1 p1]|], (mstep N i (μ, q)) as [[μ2 q1]|]; auto;
    try contradiction.
  destruct X as (-> & X1 & X2). apply IH; auto.
Qed.

(** ** Scripts of the interpreter and of the semantics *)

(** The relation between a thread of the semantics and a thread of the
    interpreter. *)
Definition Rh (J : nat) (t : thread) (t' : mthread) : Prop :=
  match t, t' with
  | start, mstart => True | done v, mdone r => Rv J None v r
  | live f s, mlive f' s' => Rv J None f f' ∧ Forall2 (Rm J None) s s' | _, _ => False
  end.

(** The relation between 2 states of a run. *)
Definition Rg (J : nat) (c : st * list thread) (d : rst * list mthread) : Prop :=
  Rm J None (fst c) (fst d) ∧ Forall2 (Rh J) (snd c) (snd d).

(** More fuel for the calls keeps the relation. *)
Lemma Rh_up J J' t t' : J ≤ J' → Rh J t t' → Rh J' t t'.
Proof.
  intros L. destruct t, t'; simpl; auto; [|apply Rv_up; auto].
  intros [H1 H2]. split; [eapply Rv_up; eauto|]. eapply F2_mono; [|exact H2].
  intros. eapply Rm_up; eauto.
Qed.

(** The functions of the threads stand for each other. *)
Lemma R_thr J m μ : Rm J None m μ → Forall2 (Rv J None) (thr m) (forks μ).
Proof.
  pose proof (proj1 (R_empty J)) as Nc.
  revert μ. induction m using st_ind1; intros μ H; inversion H; subst; simpl; auto.
  - exfalso. eauto.
  - apply Forall2_app; auto.
Qed.

(** 2 related scripts give 2 related states. *)
Lemma R_script J s s' : Forall2 (Rm J None) s s' → ∀ m μ, Rm J None m μ →
  Rm J None (script s m) (rscript s' μ).
Proof. induction 1; intros m μ Hm; simpl; auto. constructor; auto. Qed.

(** A run of 1 thread, in the 2 directions. *)
Lemma call_fwd J f f' m μ N o : Rv J None f f' → Rm J None m μ → mcall N f' μ = Some o →
  ∃ J' n0 p, Ro J' p o ∧ ∀ n, n0 ≤ n → outcome (ap (linkb n) f vunit m) = Some p.
Proof.
  intros Hf Hm E. destruct f' as [|x e ρ| |]; try discriminate.
  inversion Hf as [|? ? Hs|? ? σ ? Hσ| |]; subst;
    [destruct (proj1 (proj2 (R_empty J)) _ _ Hs)|].
  refine (outcome_fwd J _ _ _ _ _ _ _ _ Hm E). constructor; [|exact Hσ].
  constructor. constructor. constructor.
Qed.
Lemma call_bwd J f f' m μ n p : Rv J None f f' → Rm J None m μ →
  outcome (ap (linkb n) f vunit m) = Some p →
  ∃ N o J', mcall N f' μ = Some o ∧ Ro J' p o.
Proof.
  intros Hf Hm E.
  inversion Hf as [|? ? Hs|x e σ ρ Hσ| |]; subst; try discriminate;
    [destruct (proj1 (proj2 (R_empty J)) _ _ Hs)|].
  refine (outcome_bwd J _ _ (rcons x (rw_v runit) ρ) _ _ _ _ _ Hm E).
  constructor; [|exact Hσ]. constructor. constructor. constructor.
Qed.

(** More fuel keeps the outcome of a call. *)
Lemma call_up J f f' m μ n n' p : Rv J None f f' → Rm J None m μ → n ≤ n' →
  outcome (ap (linkb n) f vunit m) = Some p → outcome (ap (linkb n') f vunit m) = Some p.
Proof.
  intros Hf Hm L. inversion Hf as [|? ? Hs|x e σ ρ Hσ| |]; subst; try discriminate;
    [destruct (proj1 (proj2 (R_empty J)) _ _ Hs)|].
  apply (outcome_up J _ _ (rcons x (rw_v runit) ρ) μ); [|exact Hm|exact L].
  constructor; [|exact Hσ]. constructor. constructor. constructor.
Qed.

(** The thread that a turn runs. *)
Lemma R_pick J m p μ q i : Rg J (m, p) (μ, q) →
  match (match nth i p start with
      | start => option_map (fun f => (f, [])) (nth_error (thr m) i)
      | live f s => Some (f, s) | done _ => None end),
    (match nth i q mstart with
      | mstart => option_map (fun f => (f, [])) (nth_error (forks μ) i)
      | mlive f s => Some (f, s) | mdone _ => None end) with
  | Some (f, s), Some (f', s') => Rv J None f f' ∧ Forall2 (Rm J None) s s'
  | None, None => True | _, _ => False
  end.
Proof.
  intros [Hm Hp]. simpl in *. pose proof (F2_nth _ _ _ start mstart Hp I i) as Ht.
  destruct (nth i p start), (nth i q mstart); try contradiction; auto.
  pose proof (F2_err _ _ _ (R_thr J m μ Hm) i) as X.
  destruct (nth_error (thr m) i), (nth_error (forks μ) i); simpl; auto.
Qed.

(** The state after a turn. *)
Lemma R_after J J' m μ p q i f f' s s' v m' o : Rg J (m, p) (μ, q) → Rv J None f f' →
  Forall2 (Rm J None) s s' → Ro J' (v, m') o →
  Rg (Nat.max J J')
    (m', put_th start p i match v with Some v => done v | None => live f (s ++ [m]) end)
    (match o with
     | Done v μ' => (μ', put_th mstart q i (mdone v))
     | Stop μ' => (μ', put_th mstart q i (mlive f' (s' ++ [μ]))) end).
Proof.
  intros [Hm Hp] Hf Hs Ho. pose proof (Nat.le_max_l J J') as L1.
  pose proof (Nat.le_max_r J J') as L2. simpl in Hm, Hp.
  apply (F2_mono _ _ _ _ (fun a b => Rh_up J _ a b L1)) in Hp.
  destruct o as [r μ'|μ'], v as [v|]; simpl in Ho; try contradiction.
  - destruct Ho as [H1 H2]. split; simpl; [eapply Rm_up; eauto|].
    apply F2_put; simpl; auto. eapply Rv_up; eauto.
  - split; simpl; [eapply Rm_up; eauto|]. apply F2_put; [simpl; auto| |exact Hp].
    apply (Rh_up J _ (live f (s ++ [m])) (mlive f' (s' ++ [μ])) L1).
    split; auto. apply Forall2_app; auto.
Qed.

(** 1 turn, in the 2 directions. *)
Lemma step_fwd J N i c d d' : Rg J c d → mstep N i d = Some d' →
  ∃ J' n0 c', Rg J' c' d' ∧ ∀ n, n0 ≤ n → step n i c = Some c'.
Proof.
  destruct c as [m p], d as [μ q]. intros H E. unfold mstep in E. unfold step.
  pose proof (R_pick J m p μ q i H) as X.
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f' s']|];
    [|discriminate].
  destruct (match nth i p start with start => _ | _ => _ end) as [[f s]|];
    [|contradiction].
  destruct X as [Hf Hs]. pose proof (R_script J s s' Hs m μ (proj1 H)) as Hm.
  destruct (mcall N f' (rscript s' μ)) as [o|] eqn:Ev; [|discriminate].
  destruct (call_fwd J f f' _ _ N o Hf Hm Ev) as (J' & n0 & [v m'] & Ho & F).
  exists (Nat.max J J'), n0. eexists. split.
  - pose proof (R_after J J' m μ p q i f f' s s' v m' o H Hf Hs Ho) as X.
    destruct o; injection E as <-; exact X.
  - intros n Ln. rewrite (F n Ln). reflexivity.
Qed.
Lemma step_bwd J n i c d c' : Rg J c d → step n i c = Some c' →
  ∃ J' N d', Rg J' c' d' ∧ mstep N i d = Some d'.
Proof.
  destruct c as [m p], d as [μ q]. intros H E. unfold step in E. unfold mstep.
  pose proof (R_pick J m p μ q i H) as X.
  destruct (match nth i p start with start => _ | _ => _ end) as [[f s]|];
    [|discriminate].
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f' s']|];
    [|contradiction].
  destruct X as [Hf Hs]. pose proof (R_script J s s' Hs m μ (proj1 H)) as Hm.
  destruct (outcome _) as [[v m']|] eqn:Eo; [|discriminate]. injection E as <-.
  destruct (call_bwd J f f' _ _ n _ Hf Hm Eo) as (N & o & J' & Ev & Ho).
  pose proof (R_after J J' m μ p q i f f' s s' v m' o H Hf Hs Ho) as X.
  exists (Nat.max J J'), N. eexists. split; [exact X|]. rewrite Ev.
  destruct o; reflexivity.
Qed.

(** More fuel keeps the result of a run. *)
Lemma mstep_mono N N' i d d' : N ≤ N' → mstep N i d = Some d' → mstep N' i d = Some d'.
Proof.
  intros L. destruct d as [μ q]. unfold mstep.
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f s]|]; auto.
  destruct (mcall N f (rscript s μ)) as [o|] eqn:E; [|discriminate].
  destruct f; try discriminate. simpl in E |- *. rewrite (ev_mono _ _ _ _ _ _ L E). auto.
Qed.
Lemma mexec_mono N N' π : N ≤ N' → ∀ d d', mexec N π d = Some d' → mexec N' π d = Some d'.
Proof.
  intros L. induction π as [|i π IH]; intros d d'; cbn [mexec]; auto.
  destruct (mstep N i d) as [d1|] eqn:E; [|discriminate].
  rewrite (mstep_mono _ _ _ _ _ L E). apply IH.
Qed.

(** The run of a schedule, in the 2 directions. *)
Lemma exec_fwd N π : ∀ J c d d', Rg J c d → mexec N π d = Some d' →
  ∃ J' n0 c', Rg J' c' d' ∧ ∀ n, n0 ≤ n → exec n π c = Some c'.
Proof.
  induction π as [|i π IH]; intros J c d d' H E; cbn [mexec] in E.
  - injection E as <-. exists J, 0, c. auto.
  - destruct (mstep N i d) as [d1|] eqn:E1; [|discriminate].
    destruct (step_fwd J N i c d d1 H E1) as (J1 & n1 & c1 & H1 & F1).
    destruct (IH J1 c1 d1 d' H1 E) as (J2 & n2 & c2 & H2 & F2).
    exists J2, (Nat.max n1 n2), c2. split; [exact H2|]. intros n Ln. cbn [exec].
    rewrite F1 by lia. apply F2. lia.
Qed.
Lemma exec_bwd n π : ∀ J c d c', Rg J c d → exec n π c = Some c' →
  ∃ J' N d', Rg J' c' d' ∧ mexec N π d = Some d'.
Proof.
  induction π as [|i π IH]; intros J c d c' H E; cbn [exec] in E.
  - injection E as <-. exists J, 0, d. auto.
  - destruct (step n i c) as [c1|] eqn:E1; [|discriminate].
    destruct (step_bwd J n i c d c1 H E1) as (J1 & N1 & d1 & H1 & F1).
    destruct (IH J1 c1 d1 c' H1 E) as (J2 & N2 & d2 & H2 & F2).
    exists J2, (Nat.max N1 N2), d2. split; [exact H2|]. cbn [mexec].
    rewrite (mstep_mono N1 _ _ _ _ (Nat.le_max_l _ _) F1).
    apply (mexec_mono N2); [lia|exact F2].
Qed.

(** ** The theorem *)

(** The state after a run, with the value of each thread that is done. *)
Definition see (c : st * list thread) : option (view * list (option vl)) :=
  let? s := replay (fst c) in
  Some (s, map (fun t => match t with done v => Some v | _ => None end) (snd c)).

(** The same for the interpreter. *)
Definition rsee (c : rst * list rthread) : view * list (option vl) :=
  (view_of (fst c),
    map (fun t => match t with rdone v => Some (lift v) | _ => None end) (snd c)).

(** Related threads show the same values. *)
Lemma see_R J N m p μ q p' : Rg J (m, p) (μ, q) → Forall2 (Rt N) p' q →
  see (m, p) = Some (rsee (μ, p')).
Proof.
  intros [Hm Hp] Hq. unfold see, rsee. simpl in *. rewrite (R_replay _ _ _ Hm).
  do 2 f_equal. clear Hm. revert p' Hq. induction Hp as [|t t' p q Ht _ IH]; intros p' Hq;
    inversion Hq as [|t2 ? p2 ? Ht2 Hq2]; subst; simpl; auto. f_equal; auto.
  destruct t, t', t2; try contradiction; auto. simpl in Ht, Ht2. subst.
  f_equal. apply (R_empty J). exact Ht.
Qed.

(** The start of a program is related in the semantics and in the interpreter. *)
Lemma Rg_init e ω : Rg 0 (init e ω) (fst (rinit e ω), []).
Proof.
  split; [|constructor]. apply (Rm_fork 0 None (st_mt ω) _ (mk [] 0 ω [] None));
    [constructor|]. constructor. constructor.
Qed.

(** For each program and each finite schedule, the semantics and the interpreter
    have the same final states. *)
Theorem schedule_adequate e ω π x :
  (∃ N c, rexec N π (rinit e ω) = Some c ∧ rsee c = x) ↔
  (∃ n c, exec n π (init e ω) = Some c ∧ see c = Some x).
Proof.
  set (μ0 := fst (rinit e ω)).
  assert (clean μ0) as C by (repeat split; simpl; repeat constructor).
  pose proof (Rg_init e ω) as H. fold μ0 in H.
  assert (∀ N, Forall2 (Rt N) [] []) as P by constructor.
  split.
  - intros (N & [μ p'] & E & <-).
    pose proof (exec_mid N π μ0 [] [] C (P N)) as X.
    change (μ0, @nil rthread) with (rinit e ω) in X. rewrite E in X.
    destruct (mexec N π (μ0, [])) as [[μ1 q]|] eqn:E1; [|contradiction].
    destruct X as [<- Hq].
    destruct (exec_fwd N π 0 _ _ _ H E1) as (J & n & [m p] & Hc & F).
    exists n, (m, p). split; [apply F; auto|]. eapply see_R; eauto.
  - intros (n & [m p] & E & Hs).
    destruct (exec_bwd n π 0 _ _ _ H E) as (J & N & [μ q] & Hc & F).
    pose proof (exec_mid N π μ0 [] [] C (P N)) as X. rewrite F in X.
    change (μ0, @nil rthread) with (rinit e ω) in X.
    destruct (rexec N π (rinit e ω)) as [[μ1 p']|] eqn:E1; [|contradiction].
    destruct X as [-> Hq]. exists N, (μ, p'). split; auto.
    rewrite (see_R _ _ _ _ _ _ _ Hc Hq) in Hs. congruence.
Qed.
