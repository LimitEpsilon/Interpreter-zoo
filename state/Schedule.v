(** * Adequacy for threads

    This file proves that the run of a group of threads agrees with the interpreter, in
    each world and for each finite schedule. A closed program is the group in the empty
    world.

    ** Main definitions

    - [feed t s]: run the result [t] with the states [s] for its pauses.
    - [mstep], [mexec]: the run of a schedule with the interpreter [ev]. It runs
      each thread from its start, as [step] does.
    - [mrun]: the run of the moves of a group with the interpreter.
    - [Rg], [Rr]: the relation between 2 configurations, and between 2 residuals.
    - [snoc ν μ]: the state [μ] with 1 more state [ν] at the end of its script.
    - [ends_at J W N d' r]: the residual [r] stands for a residual that has the outcome
      [d'] in the interpreter. In the empty world, no move remains.

    ** Main results

    - [feed_rv]: [rv] with the states [s] agrees with [ev] in the state that has
      these states for its yields.
    - [ev_snoc]: a run that is done has the same value with a longer script.
    - [turn_fwd], [turn_bwd]: a turn agrees with the interpreter in each world.
    - [run_fwd], [run_bwd]: a run agrees with the interpreter in each world.
    - [run_open]: when the functions of the threads are known, the run does all moves,
      also with unknown calls. In each world it has the outcome of the interpreter, and no
      other outcome.
    - [schedule_adequate]: for each program and each finite schedule, the
      semantics and the interpreter have the same final states.

    ** Notes

    - The proof of the last theorem has 2 parts. [rexec] and [mexec] agree at the same
      fuel. [mexec] and [exec] agree by the theorems for a run in the empty world.
    - The theorems for a run have no condition on the code. The run gives a residual when
      a move has a thread whose function is not known. The residual still has the outcome
      of the interpreter. *)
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

(** ** A longer script *)

(** The state [μ] with 1 more state [ν] at the end of its script. *)
Fixpoint snoc (ν μ : rst) : rst :=
  match μ with
  | mk cs n ω fs m => mk cs n ω fs (Some match m with None => ν | Some μ1 => snoc ν μ1 end)
  end.
Lemma snoc_parts ν μ : cells (snoc ν μ) = cells μ ∧ cnt (snoc ν μ) = cnt μ ∧
  orc (snoc ν μ) = orc μ ∧ forks (snoc ν μ) = forks μ ∧
  nx (snoc ν μ) = Some match nx μ with None => ν | Some μ1 => snoc ν μ1 end.
Proof. destruct μ. repeat split; reflexivity. Qed.
Lemma snoc_ahead ν s : ∀ μ, nx μ = None → Forall clean s →
  snoc ν (ahead μ s) = ahead μ (s ++ [ν]).
Proof.
  induction s as [|μ1 s IH]; intros [cs n ω fs m] H F; simpl in H; subst m; [reflexivity|].
  inversion F as [|? ? [_ H1] F1]; subst. cbn [ahead app]. unfold rnext. simpl.
  now rewrite IH.
Qed.

Section longer.
  Context (ν : rst) (Hν : clean ν).
  (** The longer script has the same anchors, and it does not change a fresh name. *)
  Lemma snoc_su g μ : g 0 = rw_an (F 0) → rsu_st (rnm g) (snoc ν μ) =
    snoc ν (rsu_st (rnm g) μ).
  Proof.
    intros H. destruct Hν as [H1 _].
    induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl.
    - now rewrite (clean_su g ν H H1).
    - now rewrite IH.
  Qed.
  Lemma snoc_fresh ρ μ : rfresh ρ (snoc ν μ) = rfresh ρ μ.
  Proof.
    unfold rfresh. do 2 f_equal. destruct Hν as [H _]. apply dead_sup_st in H.
    induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl; rewrite ?H, ?IH; auto.
  Qed.
  (** A run that is done has the same value with a longer script. *)
  Definition longer (o : option (out rvl)) (o' : option (out rvl)) : Prop :=
    ∀ r μ, o = Some (Done r μ) → o' = Some (Done r (snoc ν μ)).
  Lemma evs_snoc f (H : ∀ e μ, longer (f e μ) (f e (snoc ν μ))) es : ∀ μ vs μ',
    evs f es μ = Some (Done vs μ') → evs f es (snoc ν μ) = Some (Done vs (snoc ν μ')).
  Proof.
    induction es as [|e es IH]; simpl; intros μ vs μ' E; [now injection E as <- <-|].
    destruct (f e μ) as [[v μ1|μ1]|] eqn:E1; try discriminate. rewrite (H _ _ _ _ E1).
    destruct (evs f es μ1) as [[vs1 μ2|μ2]|] eqn:E2; try discriminate.
    rewrite (IH _ _ _ E2). now injection E as <- <-.
  Qed.
  Theorem ev_snoc n : ∀ e ρ μ, longer (ev n e ρ μ) (ev n e ρ (snoc ν μ)).
  Proof.
    induction n as [|n IH]; [discriminate|]. intros e ρ μ r μ' E. simpl in E |- *.
    pose proof (snoc_parts ν μ) as (P1 & P2 & P3 & P4 & P5).
    destruct e; try discriminate; rewrite ?snoc_fresh; evd;
      repeat match goal with X : ev n _ _ _ = Some (Done _ _) |- _ =>
        rewrite (IH _ _ _ _ _ X); clear X; cbn [hide] end;
      try (injection E as <- <-; reflexivity); try discriminate; auto.
    - destruct (rread x ρ); [|discriminate]. now injection E as <- <-.
    - destruct a; try discriminate. now apply IH.
    - destruct a; try discriminate. now apply IH.
    - rewrite snoc_su, (IH _ _ _ _ _ E1) by (cbn; reflexivity).
      destruct a0; try discriminate. now injection E as <- <-.
    - destruct (evs _ es μ) as [[vs μ1|μ1]|] eqn:E1; try discriminate.
      erewrite evs_snoc; [|intros; apply IH|exact E1]. now injection E as <- <-.
    - destruct a; try discriminate. destruct (rsel _ _ _) as [[xs e']|]; [|discriminate].
      now apply IH.
    - injection E as <- <-. now destruct μ0.
    - destruct a; try discriminate. destruct (snoc_parts ν μ0) as [-> _].
      destruct (nth_error _ _); [|discriminate]. now injection E as <- <-.
    - destruct a; try discriminate. destruct (snoc_parts ν μ1) as [-> _].
      destruct (nth_error _ _); [|discriminate]. injection E as <- <-. now destruct μ1.
    - injection E as <- <-. rewrite P2, P3. now destruct μ.
    - injection E as <- <-. now destruct μ0.
    - rewrite P5. destruct (nx μ); [|discriminate]. now injection E as <- <-.
  Qed.
End longer.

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
    interpreter, in the world [W]. *)
Definition Rh (J : nat) (W : option (renv * rst)) (t : thread) (t' : mthread) : Prop :=
  match t, t' with
  | start, mstart => True | done v, mdone r => Rv J W v r
  | live f s, mlive f' s' => Rv J W f f' ∧ Forall2 (Rm J W) s s' | _, _ => False
  end.

(** The relation between 2 states of a run. *)
Definition Rg (J : nat) (W : option (renv * rst)) (c : st * list thread)
  (d : rst * list mthread) : Prop :=
  Rm J W (fst c) (fst d) ∧ Forall2 (Rh J W) (snd c) (snd d).

(** More fuel for the calls keeps the relation. *)
Lemma Rh_up J J' W t t' : J ≤ J' → Rh J W t t' → Rh J' W t t'.
Proof.
  intros L. destruct t, t'; simpl; auto; [|apply Rv_up; auto].
  intros [H1 H2]. split; [eapply Rv_up; eauto|]. eapply F2_mono; [|exact H2].
  intros. eapply Rm_up; eauto.
Qed.

(** The functions of the threads stand for each other, when the start is known. *)
Lemma R_thr J W m μ : Rm J W m μ → known m = true → Forall2 (Rv J W) (thr m) (forks μ).
Proof.
  intros H. induction H; simpl; intros E; auto; [discriminate|].
  apply Forall2_app; auto.
Qed.
(** The empty world has no unknown start. *)
Lemma R_known J m μ : Rm J None m μ → known m = true.
Proof.
  revert μ. induction m using st_ind1; intros μ H; inversion H; subst; simpl; eauto.
  exfalso. eapply (proj1 (R_empty J)); eauto.
Qed.
(** 2 related scripts give 2 related states. *)
Lemma R_script J W s s' : Forall2 (Rm J W) s s' → ∀ m μ, Rm J W m μ →
  Rm J W (script s m) (rscript s' μ).
Proof. induction 1; intros m μ Hm; simpl; auto. constructor; auto. Qed.

(** The state after a turn. *)
Lemma R_after J J' W m μ p q i f f' s s' v m' o : Rg J W (m, p) (μ, q) →
  Rv J W f f' → Forall2 (Rm J W) s s' → Ro J' W (v, m') o →
  Rg (Nat.max J J') W
    (m', put_th start p i match v with Some v => done v | None => live f (s ++ [m]) end)
    (match o with
     | Done v μ' => (μ', put_th mstart q i (mdone v))
     | Stop μ' => (μ', put_th mstart q i (mlive f' (s' ++ [μ]))) end).
Proof.
  intros [Hm Hp] Hf Hs Ho. pose proof (Nat.le_max_l J J') as L1.
  pose proof (Nat.le_max_r J J') as L2. simpl in Hm, Hp.
  apply (F2_mono _ _ _ _ (fun a b => Rh_up J _ W a b L1)) in Hp.
  destruct o as [r μ'|μ'], v as [v|]; simpl in Ho; try contradiction.
  - destruct Ho as [H1 H2]. split; simpl; [eapply Rm_up; eauto|].
    apply F2_put; simpl; auto. eapply Rv_up; eauto.
  - split; simpl; [eapply Rm_up; eauto|]. apply F2_put; [simpl; auto| |exact Hp].
    apply (Rh_up J _ W (live f (s ++ [m])) (mlive f' (s' ++ [μ])) L1).
    split; auto. apply Forall2_app; auto.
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

(** ** A turn in a world *)

(** The call of a known function. *)
Lemma bind_id {A} : (∀ t : trace A, bind t (fun a => Ret a) = t) ∧
  (∀ bs : brs vl shdw A, map (fun b => (fst b, bind (snd b) (fun a => Ret a))) bs = bs).
Proof. apply tree_mutind; simpl; intros; f_equal; auto. f_equal; auto. Qed.
Lemma app_clos n x b σ a m : app n (vl_clos x b σ) a m =
  linkb n (nv_bd x (wvl_v a) σ) m b.
Proof.
  unfold app. cbn [ap]. rewrite (bind_ext _ (fun p => Ret p)) by (intros [? ?]; auto).
  apply bind_id.
Qed.

(** The call of the function of a thread, in the 2 directions. *)
Lemma app_fwd J W N f f' m μ o : wfw W → N ≤ J → Rv J W f f' → Rm J W m μ →
  mcall N f' μ = Some o →
  from (world J W (ends o)) (leafo J W o) (fun n => app n f vunit m).
Proof.
  intros HW L Hf Hm E. destruct f' as [|x e ρ| |]; try discriminate. cbn [mcall] in E.
  assert (Rv J W vunit runit) as U by repeat constructor.
  inversion Hf as [|s ? Hs|? ? σ ? Hσ| |]; subst.
  - pose proof (ev_mono _ _ _ _ _ _ L E) as E'. exists 0. intros n _. unfold app. cbn.
    destruct o as [r μ'|μ'].
    + assert (Rc J W (Call s vunit m) r μ') as Hc by (econstructor; eauto).
      right. split; [split; [reflexivity|]; eauto with real|].
      split; simpl; eauto with real.
    + left. exists (Call s vunit m), μ'. split; [reflexivity|]. split; [|reflexivity].
      econstructor; eauto.
  - destruct (proj1 (forward N) J W (nv_bd x (wvl_v vunit) σ) m
      (rcons x (rw_v runit) ρ) μ e o HW (or_intror (ev_lift J)) L) as (n0 & F);
      [constructor; [constructor; exact U|exact Hσ]|exact Hm|exact E|].
    exists n0. intros n Ln. rewrite app_clos. exact (F n Ln).
Qed.
Lemma app_bwd O J W n f f' m μ : wfw W → sound O W → Rv J W f f' → Rm J W m μ →
  wp O (fun _ => True) (app n f vunit m) → ∃ N o, mcall N f' μ = Some o.
Proof.
  intros HW HO Hf Hm H. assert (Rv J W vunit runit) as U by repeat constructor.
  inversion Hf as [|s ? Hs|x e σ ρ Hσ| |]; subst; try contradiction.
  - assert (takes O (vl_sh (Ans (Call s vunit m)))) as T
      by (destruct H as [H|[H _]]; [right|left]; exact H).
    destruct (so_call _ _ HO _ _ _ _ _ _ _ Hs U Hm T) as (x & e & ρ & -> & N & o & E).
    exists N, o. exact E.
  - rewrite app_clos in H.
    destruct (backward n O W J (nv_bd x (wvl_v vunit) σ) m (rcons x (rw_v runit) ρ) μ e
      HW HO) as (N & o & E);
      [constructor; [constructor; exact U|exact Hσ]|exact Hm|exact H|].
    exists N, o. exact E.
Qed.

(** The threads and their functions. *)
Lemma pick_R J W m t t' μ i : Rm J W m μ → Rh J W t t' →
  match pick m t i, (match t' with
      | mstart => option_map (fun f => (f, [])) (nth_error (forks μ) i)
      | mlive f s => Some (f, s) | mdone _ => None end) with
  | Ret (Some (f, s)), Some (f', s') => Rv J W f f' ∧ Forall2 (Rm J W) s s'
  | Ret None, _ => W ≠ None | Bot, None => True | _, _ => False
  end.
Proof.
  intros Hm Ht. destruct t as [|f s|v], t' as [|f' s'|v']; try contradiction; simpl; auto.
  destruct (known m) eqn:Kn.
  - pose proof (F2_err _ _ _ (R_thr J W m μ Hm Kn) i) as X.
    destruct (nth_error (thr m) i), (nth_error (forks μ) i); simpl; auto.
  - intros ->. rewrite (R_known _ _ _ Hm) in Kn. discriminate.
Qed.

(** 1 turn, in the 2 directions. *)
Lemma turn_fwd J W N i c d d' : wfw W → N ≤ J → Rg J W c d → mstep N i d = Some d' →
  from (world J W none)
    (fun o => match o with Some c' => Rg J W c' d' | None => W ≠ None end)
    (fun n => turn n i c).
Proof.
  destruct c as [m p], d as [μ q]. intros HW L H E. unfold mstep in E. unfold turn.
  pose proof H as [Hm Hp]. simpl in Hm, Hp.
  pose proof (pick_R J W m _ _ μ i Hm (F2_nth _ _ _ start mstart Hp Logic.I i)) as X.
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f' s']|];
    [|discriminate].
  destruct (pick m (nth i p start) i) as [|[[f s]|]| |]; try contradiction;
    [|apply from_ret; exact X].
  destruct X as [Hf Hs]. pose proof (R_script J W s s' Hs m μ Hm) as Hm1.
  destruct (mcall N f' (rscript s' μ)) as [o|] eqn:Ev; [|discriminate]. cbn [bind].
  destruct (from_cut J W (ends o) (fun p => (Some (fst p), snd p)) (fun m => (None, m))
    (leafo J W o) (fun e => Ro J W e o) (fun n => app n f vunit (script s m)))
    as (n0 & F); [| |exact (app_fwd J W N f f' _ _ o HW L Hf Hm1 Ev)|].
  { intros [v m'] Ho. destruct o; exact Ho. }
  { intros m' μ' Z Hm'. destruct o; [contradiction|]. simpl in Z. subst. exact Hm'. }
  exists n0. intros n Ln. apply wp_bind. eapply wp_imp; [|exact (F n Ln)].
  intros [v m'] Ho. cbn [fst snd wp].
  pose proof (R_after J J W m μ p q i _ _ s s' v m' o H Hf Hs Ho) as X.
  rewrite Nat.max_id in X. destruct o; injection E as <-; exact X.
Qed.
Lemma turn_bwd O J W n i c d (P : option config → Prop) : wfw W → sound O W →
  Rg J W c d → wp O P (turn n i c) → P None ∨ ∃ N d', mstep N i d = Some d'.
Proof.
  destruct c as [m p], d as [μ q]. intros HW HO H E. unfold turn in E. unfold mstep.
  pose proof H as [Hm Hp]. simpl in Hm, Hp.
  pose proof (pick_R J W m _ _ μ i Hm (F2_nth _ _ _ start mstart Hp Logic.I i)) as X.
  destruct (pick m (nth i p start) i) as [|[[f s]|]| |]; try contradiction;
    [|left; exact E].
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f' s']|];
    [|contradiction].
  destruct X as [Hf Hs]. pose proof (R_script J W s s' Hs m μ Hm) as Hm1.
  cbn [bind] in E. apply wp_bind in E.
  apply wp_cut_inv in E. right.
  destruct (app_bwd (turning O) J W n f f' _ _ HW (sound_turning O W HO) Hf Hm1
    (wp_true _ _ _ E)) as (N & o & Ev). exists N. rewrite Ev. destruct o; eauto.
Qed.

(** ** A run in a world *)

(** The moves of a group in the interpreter. *)
Inductive rmove := rmv_go (i : nat) | rmv_put (k : nat) (v : rvl).
Fixpoint mrun (N : nat) (π : list rmove) (d : rst * list mthread) :
  option (rst * list mthread) :=
  match π with
  | [] => Some d | rmv_go i :: π => let? d := mstep N i d in mrun N π d
  | rmv_put k v :: π =>
    match nth_error (cells (fst d)) k with
    | Some _ => mrun N π (rupd (fst d) k v, snd d) | None => None
    end
  end.
Lemma mrun_exec N π : ∀ d, mrun N (map rmv_go π) d = mexec N π d.
Proof.
  induction π as [|i π IH]; intros d; cbn [map mrun mexec]; [reflexivity|].
  destruct (mstep N i d); [apply IH|reflexivity].
Qed.
Lemma mrun_mono N N' π : N ≤ N' → ∀ d d', mrun N π d = Some d' → mrun N' π d = Some d'.
Proof.
  intros L. induction π as [|[i|k v] π IH]; intros d d'; cbn [mrun]; auto.
  - destruct (mstep N i d) as [d1|] eqn:E; [|discriminate].
    rewrite (mstep_mono _ _ _ _ _ L E). apply IH.
  - destruct (nth_error (cells (fst d)) k); [apply IH|discriminate].
Qed.

(** The relation between 2 moves, and between 2 residuals. *)
Definition Rmv (J : nat) (W : option (renv * rst)) (a : move) (b : rmove) : Prop :=
  match a, b with
  | mv_go i, rmv_go j => i = j | mv_put a v, rmv_put k r => Rv J W a (r_ad k) ∧ Rv J W v r
  | _, _ => False
  end.
Definition Rr (J : nat) (W : option (renv * rst)) (r : residual)
  (r' : list rmove * (rst * list mthread)) : Prop :=
  Forall2 (Rmv J W) (fst r) (fst r') ∧ Rg J W (snd r) (snd r').
Lemma Rmv_up J J' W a b : J ≤ J' → Rmv J W a b → Rmv J' W a b.
Proof.
  intros L. destruct a, b; simpl; auto. intros [H1 H2]. split; eapply Rv_up; eauto.
Qed.
Lemma Rg_up J J' W c d : J ≤ J' → Rg J W c d → Rg J' W c d.
Proof.
  intros L [H1 H2]. split; [eapply Rm_up; eauto|]. eapply F2_mono; [|exact H2].
  intros a b. apply Rh_up, L.
Qed.
Lemma Rg_wf J W c d : wfw W → Rg J W c d → wf_cf c.
Proof.
  intros HW [Hm Hp]. split; [apply (Rm_wf J W HW _ _ Hm)|].
  induction Hp as [|t t' p q Ht _ IH]; constructor; auto.
  destruct t, t'; try contradiction; simpl in *; auto.
  - destruct Ht as [Hf Hs]. split; [apply (Rv_wf J W HW _ _ Hf)|].
    clear -Hs HW. induction Hs; constructor; auto. eapply Rm_wf; eauto.
  - apply (Rv_wf J W HW _ _ Ht).
Qed.
Lemma Rmv_wf J W π π' : wfw W → Forall2 (Rmv J W) π π' → Forall wf_mv π.
Proof.
  intros HW. induction 1 as [|a b π π' H _ IH]; constructor; auto.
  destruct a, b; try contradiction; simpl; auto. destruct H as [H1 H2].
  split; eapply Rv_wf; eauto.
Qed.

(** A write, in the 2 directions. *)
Lemma write_fwd J W m a v μ k r x : wfw W → Rm J W m μ → Rv J W a (r_ad k) → Rv J W v r →
  nth_error (cells μ) k = Some x →
  from (world J W none) (fun m' => Rm J W m' (rupd μ k r)) (fun _ => write m a v).
Proof.
  intros HW Hm Ha Hv E.
  pose proof (dr_fwd J W HW (or_intror (ev_lift J)) m a μ k x Hm Ha E) as D.
  assert (Rm J W (st_put m a v) (rupd μ k r)) as H.
  { constructor; auto. apply nth_error_Some. congruence. }
  unfold write, dr. destruct (look m a) as [w|s|]; try contradiction; cbn [bind].
  - apply from_ret, H.
  - apply from_demand; [|apply from_ret, H]. intros E'. split; [exact E'|].
    exists x. constructor. exact D.
Qed.
Lemma write_bwd O J W m a v μ k r (P : st → Prop) : wfw W → sound O W → Rm J W m μ →
  Rv J W a (r_ad k) → Rv J W v r → wp O P (write m a v) →
  P (st_put m a v) ∧ ∃ x, nth_error (cells μ) k = Some x.
Proof.
  intros HW HO Hm Ha Hv H.
  assert (match look m a with Known _ => True | Wait s => pass O (vl_sh s)
    | Wrong => False end) as D.
  { unfold write, dr in H. destruct (look m a); cbn [bind] in H; auto.
    exact (wp_pass O P _ _ H). }
  destruct (dr_bwd O W HW HO J m a μ _ Hm Ha D) as (k' & x & [= <-] & E).
  split; [|eauto]. pose proof (dr_fwd J W HW (or_intror (ev_lift J)) m a μ k x Hm Ha E)
    as X. unfold write, dr in H. destruct (look m a); try contradiction; cbn [bind] in H.
  - exact H.
  - refine (wp_next O W HO J P _ _ x _ H). constructor. exact X.
Qed.

(** The result of a run stands for a residual that has the outcome [d'] in the
    interpreter. In the empty world, no move remains. *)
Definition ends_at (J : nat) (W : option (renv * rst)) (N : nat) (d' : rst * list mthread)
  (r : residual) : Prop :=
  (W = None → fst r = []) ∧ ∃ r', Rr J W r r' ∧ mrun N (fst r') (snd r') = Some d'.

(** The run of a group, in the 2 directions. The property [P] is for a
    residual. *)
Theorem run_fwd J W N : wfw W → N ≤ J → ∀ π π' c d d', Rr J W (π, c) (π', d) →
  mrun N π' d = Some d' → from (world J W none) (ends_at J W N d') (fun n => run n π c).
Proof.
  intros HW L π. induction π as [|a π IH]; intros π' c d d' [Hπ Hc] E;
    cbn [fst snd] in *; inversion Hπ as [|? b ? π1 Ha Hπ1]; subst; cbn [run].
  - apply from_ret. split; [reflexivity|]. exists ([], d). split; [split; auto|exact E].
  - pose proof (Rg_wf J W c d HW Hc) as Wc.
    destruct a as [i|a v], b as [i'|k r]; try contradiction; cbn [mrun] in E.
    + simpl in Ha. subst i'. destruct (mstep N i d) as [d1|] eqn:E1; [|discriminate].
      eapply from_bind; [apply chain_turn, Wc|apply (turn_fwd J W N i c d d1); auto|].
      intros [c1|] H1; [apply (IH π1 c1 d1); auto; split; auto|].
      apply from_ret. split; [intros X; destruct (H1 X)|]. exists (rmv_go i :: π1, d).
      split; [split; auto; constructor; simpl; auto|]. cbn [fst snd mrun]. rewrite E1.
      exact E.
    + destruct Ha as [Ha Hv], c as [m p], d as [μ q], Hc as [Hm Hp]. cbn [fst snd] in *.
      destruct (nth_error (cells μ) k) as [x|] eqn:Ex; [|discriminate].
      eapply from_bind; [apply chain_const|eapply write_fwd; eauto|].
      intros m1 Hm1. apply (IH π1 _ (rupd μ k r, q)); auto. repeat split; auto.
Qed.
Theorem run_bwd O J W n (P : residual → Prop) : wfw W → sound O W →
  (∀ J' r r', Rr J' W r r' → P r → ∃ N d', mrun N (fst r') (snd r') = Some d') →
  ∀ π π' c d, Rr J W (π, c) (π', d) → wp O P (run n π c) → ∃ N d', mrun N π' d = Some d'.
Proof.
  intros HW HO HP π. revert J. induction π as [|a π IH]; intros J π' c d H E;
    pose proof H as [Hπ Hc]; cbn [fst snd] in *;
    inversion Hπ as [|? b ? π1 Ha Hπ1]; subst; cbn [run] in E.
  - exists 0, d. reflexivity.
  - pose proof (Rg_wf J W c d HW Hc) as Wc.
    destruct a as [i|a v], b as [i'|k r]; try contradiction; cbn [mrun].
    + simpl in Ha. subst i'. apply wp_bind in E.
      destruct (turn_bwd O J W n i c d _ HW HO Hc E) as [X|(N & d1 & E1)].
      { apply (HP J _ (rmv_go i :: π1, d) H X). }
      set (J1 := Nat.max J N).
      pose proof (turn_fwd J1 W N i c d d1 HW (Nat.le_max_r _ _)
        (Rg_up _ _ _ _ _ (Nat.le_max_l J N) Hc) E1) as F.
      pose proof (up1 O J1 W HO (fun n => turn n i c) _ _ n (chain_turn i c Wc) F E) as X.
      destruct X as ([c1|] & R1 & X); cbn [wp] in X.
      * destruct (IH J1 π1 c1 d1) as (N2 & d' & E2); [split; [|exact R1]|exact X|].
        { eapply F2_mono; [|exact Hπ1]. intros ? ?. apply Rmv_up, Nat.le_max_l. }
        exists (Nat.max N N2), d'. rewrite (mstep_mono N _ i d d1 (Nat.le_max_l _ _) E1).
        apply (mrun_mono N2); [apply Nat.le_max_r|exact E2].
      * apply (HP J _ (rmv_go i :: π1, d) H X).
    + destruct Ha as [Ha Hv], c as [m p], d as [μ q], Hc as [Hm Hp]. cbn [fst snd] in *.
      apply wp_bind in E.
      destruct (write_bwd O J W m a v μ k r _ HW HO Hm Ha Hv E) as (X & x & Ex).
      rewrite Ex. apply (IH J π1 (st_put m a v, p) (rupd μ k r, q)); [|exact X].
      split; [exact Hπ1|]. split; [|exact Hp]. constructor; auto.
      apply nth_error_Some. congruence.
Qed.

(** ** Groups of threads with known functions *)

(** The function of each thread that moves is known. The function can be a shadow, or it
    can call unknown functions. *)
Definition begun (p : list thread) (a : move) : Prop :=
  match a with mv_go i => nth i p start ≠ start | mv_put _ _ => True end.
Lemma begun_put p i t : t ≠ start → ∀ a, begun p a → begun (put_th start p i t) a.
Proof.
  intros N [j|a v]; simpl; auto. rewrite nth_put. destruct (Nat.eqb j i); auto.
Qed.

(** A property of each leaf of a trace. *)
Notation each P := (trall (fun _ => True) (fun _ => True) P).
Lemma each_all {A} (P : A → Prop) (H : ∀ a, P a) :
  (∀ t : trace A, each P t) ∧ (∀ bs : brs vl shdw A,
    trall_brs (fun _ => True) (fun _ => True) P bs).
Proof. apply tree_mutind; simpl; auto. Qed.
Lemma each_bind {A B} (P : A → Prop) (Q : B → Prop) (t : trace A) k : each P t →
  (∀ a, P a → each Q (k a)) → each Q (bind t k).
Proof. intros H Hk. exact (proj1 (trall_bind _ _ P Q k Hk) t H). Qed.
Lemma wp_each {A} O (P Q : A → Prop) :
  (∀ t : trace A, each Q t → wp O P t → wp O (fun a => P a ∧ Q a) t) ∧
  (∀ (bs : brs vl shdw A) c n, trall_brs (fun _ => True) (fun _ => True) Q bs →
    wp O P (sel c n bs) → wp O (fun a => P a ∧ Q a) (sel c n bs)).
Proof.
  apply tree_mutind; try (simpl; tauto).
  - intros s bs IH [_ H] E. apply wp_match in E as [E|(c & k & M & E)]; apply wp_match;
      eauto. right. exists c, k. auto.
  - intros c' n' t bs IH1 IH2 c n [H1 H2]. simpl. destruct (_ && _); auto.
Qed.
Lemma run_begun n π : ∀ c, Forall (begun (snd c)) π →
  each (fun r => fst r = []) (run n π c).
Proof.
  induction π as [|[i|a v] π IH]; intros [m p] H; cbn [run]; [reflexivity| |];
    inversion H as [|? ? Hi Hπ]; subst; cbn [snd] in *.
  - apply (each_bind (fun o => ∃ m' t, t ≠ start ∧ o = Some (m', put_th start p i t))).
    + unfold turn. simpl in Hi. destruct (nth i p start) as [|f s|v]; [tauto| |exact I].
      cbn [pick bind]. apply (each_bind (fun _ => True)); [apply each_all; auto|].
      intros [[v|] m'] _; simpl; eexists _, _; (split; [|reflexivity]); discriminate.
    + intros ? (m' & t & Ht & ->). apply IH. cbn [snd]. eapply Forall_impl; [|exact Hπ].
      apply begun_put, Ht.
  - apply (each_bind (fun _ => True)); [apply each_all; auto|]. intros m' _.
    apply IH. exact Hπ.
Qed.

(** The run of such a group does all moves. In each world it has the outcome of the
    interpreter, and no other outcome. *)
Theorem run_open J W π π' c d : wfw W → Rr J W (π, c) (π', d) → Forall (begun (snd c)) π →
  (∀ N d', mrun N π' d = Some d' → ∃ J', from (world J' W none)
    (fun r => fst r = [] ∧ Rg J' W (snd r) d') (fun n => run n π c)) ∧
  (∀ O n, sound O W → wp O (fun _ => True) (run n π c) → ∃ N d', mrun N π' d = Some d').
Proof.
  intros HW H Hb. split.
  - intros N d' E. exists (Nat.max J N).
    assert (Rr (Nat.max J N) W (π, c) (π', d)) as H'.
    { destruct H as [Hπ Hc]. split; [|exact (Rg_up _ _ _ _ _ (Nat.le_max_l J N) Hc)].
      eapply F2_mono; [|exact Hπ]. intros ? ?. apply Rmv_up, Nat.le_max_l. }
    destruct (run_fwd _ W N HW (Nat.le_max_r J N) π π' c d d' H' E) as (n0 & F).
    exists n0. intros n Ln. eapply wp_imp; [|exact (proj1 (wp_each _ _ _) _
      (run_begun n π c Hb) (F n Ln))].
    intros [π1 c1] [[_ ([π2 d2] & [R1 R2] & E2)] X]. cbn [fst snd] in *. subst.
    inversion R1; subst. injection E2 as ->. auto.
  - intros O n HO E. apply (run_bwd O J W n (fun r => fst r = []) HW HO) with (2 := H).
    + intros J1 [π1 c1] [π2 d2] [R _] X. cbn [fst snd] in *. subst. inversion R; subst.
      exists 0, d2. reflexivity.
    + eapply wp_imp; [|exact (proj1 (wp_each _ _ _) _ (run_begun n π c Hb) E)].
      intros r [_ X]. exact X.
Qed.

(** ** Closed groups *)

(** In the empty world, a chain of residuals with the outcome [d'] is 1 leaf without
    moves. *)
Lemma leaf_closed J N d' (t : nat → trace residual) : chain t →
  from (world J None none) (ends_at J None N d') t →
  ∃ n0 c', Rg J None c' d' ∧ ∀ n, n0 ≤ n → t n = Ret ([], c').
Proof.
  intros C (n0 & F). pose proof (F n0 (le_n _)) as X.
  apply wp_empty in X as [([π1 c'] & X & Hr & [π2 d2] & [R1 R2] & E2)|
    (? & ? & ? & _ & _ & _ & [])].
  cbn [fst snd] in *. rewrite (Hr eq_refl) in *. inversion R1; subst.
  injection E2 as ->. exists n0, c'. split; [exact R2|]. intros n Ln.
  pose proof (C n0 n Ln) as T. rewrite X in T. exact T.
Qed.
Lemma run_closed J N π π' c d d' : Rr J None (π, c) (π', d) → mrun N π' d = Some d' →
  ∃ J' n0 c', Rg J' None c' d' ∧ ∀ n, n0 ≤ n → run n π c = Ret ([], c').
Proof.
  intros [Hπ Hc] E. cbn [fst snd] in *. set (J1 := Nat.max J N).
  assert (Rr J1 None (π, c) (π', d)) as H.
  { split; [|exact (Rg_up _ _ _ _ _ (Nat.le_max_l J N) Hc)].
    eapply F2_mono; [|exact Hπ]. intros ? ?. apply Rmv_up, Nat.le_max_l. }
  exists J1. apply (leaf_closed J1 N d' (fun n => run n π c)).
  - apply chain_run; [exact (Rmv_wf J None _ _ Logic.I Hπ)|
      exact (Rg_wf J None c d Logic.I Hc)].
  - exact (run_fwd J1 None N Logic.I (Nat.le_max_r _ _) π π' c d d' H E).
Qed.

(** The run of a schedule, in the 2 directions. *)
Lemma go_R J W π : Forall2 (Rmv J W) (map mv_go π) (map rmv_go π).
Proof. induction π; constructor; simpl; auto. Qed.
Lemma exec_fwd N π J c d d' : Rg J None c d → mexec N π d = Some d' →
  ∃ J' n0 c', Rg J' None c' d' ∧ ∀ n, n0 ≤ n → exec n π c = Some c'.
Proof.
  intros H E. rewrite <- mrun_exec in E.
  destruct (run_closed J N (map mv_go π) (map rmv_go π) c d d')
    as (J' & n0 & c' & Hc & F); [split; [apply go_R|exact H]|exact E|].
  exists J', n0, c'. split; [exact Hc|]. intros n Ln. apply run_exec, F, Ln.
Qed.
Lemma exec_bwd n π J c d c' : Rg J None c d → exec n π c = Some c' →
  ∃ J' N d', Rg J' None c' d' ∧ mexec N π d = Some d'.
Proof.
  intros H E. apply run_exec in E.
  destruct (run_bwd _ J None n (fun r => fst r = []) Logic.I (sound_empty 0 none))
    with (π := map mv_go π) (π' := map rmv_go π) (c := c) (d := d) as (N & d' & E').
  { intros J' [π1 c1] [π2 d2] [R _] X. cbn [fst snd] in *. subst. inversion R; subst.
    exists 0, d2. reflexivity. }
  { split; [apply go_R|exact H]. }
  { rewrite E. reflexivity. }
  rewrite mrun_exec in E'.
  destruct (exec_fwd N π J c d d' H E') as (J' & n0 & c1 & Hc & F).
  exists J', N, d'. split; [|exact E']. specialize (F (Nat.max n n0) ltac:(lia)).
  apply run_exec in F.
  pose proof (chain_run (map mv_go π) c (Rmv_wf J None _ _ Logic.I (go_R J None π))
    (Rg_wf J None c d Logic.I H) n (Nat.max n n0) (Nat.le_max_l _ _)) as T.
  cbv beta in T. rewrite E, F in T. injection T as ->. exact Hc.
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
Lemma see_R J N m p μ q p' : Rg J None (m, p) (μ, q) → Forall2 (Rt N) p' q →
  see (m, p) = Some (rsee (μ, p')).
Proof.
  intros [Hm Hp] Hq. unfold see, rsee. simpl in *. rewrite (R_replay _ _ _ Hm).
  do 2 f_equal. clear Hm. revert p' Hq. induction Hp as [|t t' p q Ht _ IH]; intros p' Hq;
    inversion Hq as [|t2 ? p2 ? Ht2 Hq2]; subst; simpl; auto. f_equal; auto.
  destruct t, t', t2; try contradiction; auto. simpl in Ht, Ht2. subst.
  f_equal. apply (R_empty J). exact Ht.
Qed.

(** The start of a program is related in the semantics and in the interpreter. *)
Lemma Rg_init e ω : Rg 0 None (init e ω) (fst (rinit e ω), []).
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
