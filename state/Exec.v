(** * Threads

    This file defines the run of a program with threads, and the run of a group of
    threads. The denotation of a thread does not include the other threads. A run links
    the states that the other threads give into this denotation.

    ** Main definitions

    - [script s m]: the state [m] of a thread that starts, with the states [s]
      for its yields.
    - [known m]: the start of the history [m] is known.
    - [pause t]: the trace [t] of a thread up to the end of its turn.
    - [turn]: 1 turn, that is the run of 1 thread up to its next yield, as a trace.
    - [step], [exec]: a turn and a schedule of a closed program.
    - [run]: a schedule of a group. The group can have unknown parts. Other threads of
      the program can write to the store between 2 turns.

    ** Notes

    - A turn runs the thread from its start, with 1 more state in its script. The
      semantics is deterministic, so the thread gets to the same yield, and it
      continues there.
    - A thread stops at a guard for the computation [Others m]. The state [m] is
      the state that the thread gives to the other threads.
    - A call of an unknown function can stop inside this function. Then the turn has 1
      branch for each outcome of the call, and the computation [Turn c] names the outcome.
    - Unknown code can start threads. So a move of a thread that did not start needs the
      list of all threads. When this list is not known, the run gives a residual, that is
      the moves that remain and the threads before them. A later linking continues
      there. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain Semantics Reference Names Wf Order Observer
  Forward Resume.
Import ListNotations.

(** The start state of a thread and the states after its yields, as 1 state. The
    list [s] has the start state and the states after the first yields. The
    state [m] is the last state. *)
Fixpoint script (s : list st) (m : st) : st :=
  match s with [] => m | m1 :: s => st_next m1 (script s m) end.

(** The functions of the threads that the history [m] starts. *)
Fixpoint thr (m : st) : list vl :=
  match m with
  | st_mt _ | st_ans _ => []
  | st_ref m _ | st_put m _ _ | st_flip m | st_next m _ => thr m
  | st_fork m v => thr m ++ [v]
  end.

(** The start of the history [m] is known. Then [thr m] has all threads, and [next m]
    finds the state for a yield when it exists. *)
Fixpoint known (m : st) : bool :=
  match m with
  | st_mt _ => true | st_ans _ => false
  | st_ref m _ | st_put m _ _ | st_flip m | st_fork m _ | st_next m _ => known m
  end.

(** ** A turn *)

(** The end of a turn: the state, and the value of the thread when it is done. *)
Definition stop : Type := option vl * st.
(** The trace of a thread up to the end of its turn. *)
Definition pause : trace (vl * st) → trace stop :=
  cut (fun p => (Some (fst p), snd p)) (fun m => (None, m)).

(** A thread that did not start, a thread that stopped at a yield, or a thread
    that is done. A thread that stopped has its function and the states of its
    earlier turns. *)
Inductive thread := start | live (f : vl) (s : list st) | done (v : vl).
(** The state and the threads. *)
Definition config : Type := st * list thread.

(** The function of thread number [i], and the states of its earlier turns. It is [None]
    when the history does not show the threads. *)
Definition pick (m : st) (t : thread) (i : nat) : trace (option (vl * list st)) :=
  match t with
  | start => if known m then let* f := oret (nth_error (thr m) i) in Ret (Some (f, []))
    else Ret None
  | live f s => Ret (Some (f, s)) | done _ => Bot
  end.
(** Run thread number [i] up to its next yield. The result is [None] when the function of
    the thread is not known. *)
Definition turn (n i : nat) (c : config) : trace (option config) :=
  let (m, p) := c in
  let* o := pick m (nth i p start) i in
  match o with
  | None => Ret None
  | Some (f, s) =>
    let* e := pause (app n f vunit (script s m)) in
    Ret (Some (snd e, put_th start p i
      match fst e with Some v => done v | None => live f (s ++ [m]) end))
  end.

(** ** Closed programs *)

(** 1 turn of a closed program. *)
Definition step (n i : nat) (c : config) : option config :=
  match turn n i c with Ret o => o | _ => None end.

(** Run the threads of the schedule [π]. *)
Fixpoint exec (n : nat) (π : list nat) (c : config) : option config :=
  match π with [] => Some c | i :: π => let? c := step n i c in exec n π c end.

(** The start of the program [e]. The store is empty, and thread 0 runs [e]. *)
Definition init (e : tm) (ω : nat → bool) : config :=
  (st_fork (st_mt ω) (vl_clos "_"%string (den e) nv_mt), []).

(** ** Groups of threads *)

(** 1 element of the schedule of a group. It is a turn of a thread of the group, or a
    write of a thread outside the group. *)
Inductive move := mv_go (i : nat) | mv_put (a v : vl).
(** Write [v] to the cell [a] of the state [m]. The cell must exist. *)
Definition write (m : st) (a v : vl) : trace st :=
  let* v' := dr m a in
  match look m a with
  | Wait _ => demand v' (Ret (st_put m a v)) | _ => Ret (st_put m a v)
  end.
(** The residual of a run: the moves that remain, and the state and the threads. *)
Definition residual : Type := list move * config.
(** Run the moves [π]. A run does all moves, or it ends at a move of a thread whose
    function is not known. *)
Fixpoint run (n : nat) (π : list move) (c : config) : trace residual :=
  match π with
  | [] => Ret ([], c)
  | mv_go i :: π' =>
    let* o := turn n i c in match o with Some c' => run n π' c' | None => Ret (π, c) end
  | mv_put a v :: π' => let* m := write (fst c) a v in run n π' (m, snd c)
  end.

(** A run without writes that does all moves is a run of a closed program. *)
Lemma run_exec n π : ∀ c c', run n (map mv_go π) c = Ret ([], c') ↔ exec n π c = Some c'.
Proof.
  induction π as [|i π IH]; intros c c'; cbn [map run exec].
  - split; intros [= ->]; reflexivity.
  - unfold step. destruct (turn n i c) as [|[c1|]|u t|s bs]; cbn [bind]; try apply IH;
      split; discriminate.
Qed.

(** ** The order and the names of a run *)

(** The names of a thread, of a configuration and of a move. *)
Definition wf_th (t : thread) : Prop :=
  match t with
  | start => True | live f s => wf_vl anyl 0 f ∧ Forall (wf_st anyl 0) s
  | done v => wf_vl anyl 0 v
  end.
Definition wf_cf (c : config) : Prop := wf_st anyl 0 (fst c) ∧ Forall wf_th (snd c).
Definition wf_mv (a : move) : Prop :=
  match a with mv_go _ => True | mv_put a v => wf_vl anyl 0 a ∧ wf_vl anyl 0 v end.
(** A property of a result that is known. *)
Definition when {A} (P : A → Prop) (o : option A) : Prop :=
  match o with Some a => P a | None => True end.
Definition wf_stop (e : stop) : Prop :=
  when (wf_vl anyl 0) (fst e) ∧ wf_st anyl 0 (snd e).

Lemma wf_script s m : Forall (wf_st anyl 0) s → wf_st anyl 0 m →
  wf_st anyl 0 (script s m).
Proof. induction 1; simpl; auto. Qed.
Lemma wf_thr m : wf_st anyl 0 m → Forall (wf_vl anyl 0) (thr m).
Proof.
  induction m using st_ind1; simpl; intros H; auto; try (apply IHm; tauto).
  - apply Forall_app. split; [apply IHm; tauto|]. constructor; [tauto|constructor].
  - apply IHm1. tauto.
Qed.
(** A change of 1 thread keeps a property of all threads. *)
Lemma Forall_put {A} (P : A → Prop) d p i t : P d → Forall P p → P t →
  Forall P (put_th d p i t).
Proof.
  intros Hd H Ht. revert p H. induction i as [|i IH]; intros p H; destruct H; simpl;
    constructor; auto.
Qed.
Lemma Forall_get {A} (P : A → Prop) d p i : P d → Forall P p → P (nth i p d).
Proof.
  intros Hd H. destruct (nth_in_or_default i p d) as [I| ->]; [|exact Hd].
  rewrite Forall_forall in H. auto.
Qed.
Lemma wf_pick m t i : wf_st anyl 0 m → wf_th t → wft anyl
  (when (fun a => wf_vl anyl 0 (fst a) ∧ Forall (wf_st anyl 0) (snd a))) (pick m t i).
Proof.
  intros Hm Ht. destruct t as [|f s|v]; simpl; auto. destruct (known m); simpl; auto.
  apply (wft_bind anyl (wf_vl anyl 0)); [|simpl; auto]. apply wft_oret. intros f E.
  pose proof (wf_thr m Hm) as H. rewrite Forall_forall in H.
  apply H. eapply nth_error_In; eauto.
Qed.

(** The end of a turn is well formed. *)
Lemma wf_pause t : wft anyl (pw anyl) t → wft anyl wf_stop (pause t).
Proof.
  intros H. apply wft_cut; [|intros m Hm; split; simpl; auto|exact H].
  intros p [Hv Hm]. split; auto.
Qed.

(** A turn. *)
Lemma wf_turn n i c : wf_cf c → wft anyl (when wf_cf) (turn n i c).
Proof.
  destruct c as [m p]. intros [Hm Hp]. simpl in Hm, Hp. unfold turn. eapply wft_bind;
    [apply wf_pick; [exact Hm|apply Forall_get; [exact I|exact Hp]]|].
  intros [[f s]|]; [|simpl; auto]. intros [Hf Hs]. simpl in Hf, Hs.
  eapply wft_bind.
  - apply wf_pause, wf_app; [apply wf_linkb|exact I|exact Hf|simpl; auto|].
    apply wf_script; auto.
  - intros [v m'] [Hv Hm']. split; [exact Hm'|].
    apply Forall_put; [exact I|exact Hp|]. destruct v; [exact Hv|]. split; [exact Hf|].
    apply Forall_app. auto.
Qed.
Lemma chain_turn i c : wf_cf c → chain (fun n => turn n i c).
Proof.
  destruct c as [m p]. intros [Hm Hp] n n' L. simpl in Hm, Hp. unfold turn.
  eapply tle_bind;
    [apply tle_refl|apply wf_pick; [exact Hm|apply Forall_get; [exact I|exact Hp]]|].
  intros [[f s]|]; [|intros _; apply tle_refl]. intros [Hf Hs]. simpl in Hf, Hs.
  eapply tle_bind.
  - apply tle_cut, tle_app; [|exact Hf|simpl; auto|apply wf_script; auto].
    intros. apply tle_linkb; auto.
  - apply wf_pause, wf_app; [apply wf_linkb|exact I|exact Hf|simpl; auto|].
    apply wf_script; auto.
  - intros e _. apply tle_refl.
Qed.

(** A write and a run. *)
Lemma wf_write m a v : wf_st anyl 0 m → wf_vl anyl 0 a → wf_vl anyl 0 v →
  wft anyl (wf_st anyl 0) (write m a v).
Proof.
  intros Hm Ha Hv. unfold write. eapply wft_bind; [apply wf_dr; auto|].
  intros v' Hv'. destruct (look m a); try (simpl; auto; fail).
  apply wft_demand; simpl; auto.
Qed.
Definition wf_residual (r : residual) : Prop := Forall wf_mv (fst r) ∧ wf_cf (snd r).
Lemma wf_run n π : ∀ c, Forall wf_mv π → wf_cf c → wft anyl wf_residual (run n π c).
Proof.
  induction π as [|[i|a v] π IH]; intros c H Hc; cbn [run].
  - split; [constructor|exact Hc].
  - inversion H; subst. eapply wft_bind; [apply wf_turn, Hc|].
    intros [c'|] Hc'; [apply IH; auto|split; auto].
  - inversion H as [|? ? Hw]; subst. destruct Hw as [Ha Hv], Hc as [Hm Hp].
    eapply wft_bind; [apply wf_write; auto|]. intros m Hm'. apply IH; [auto|].
    split; auto.
Qed.
Lemma chain_run π : ∀ c, Forall wf_mv π → wf_cf c → chain (fun n => run n π c).
Proof.
  induction π as [|[i|a v] π IH]; intros c H Hc n n' L; cbn [run].
  - apply tle_refl.
  - inversion H; subst. eapply tle_bind; [apply chain_turn; auto|apply wf_turn, Hc|].
    intros [c'|] Hc'; [apply IH; auto|apply tle_refl].
  - inversion H as [|? ? Hw]; subst. destruct Hw as [Ha Hv], Hc as [Hm Hp].
    eapply tle_bind; [apply tle_refl|apply wf_write; auto|]. intros m Hm'. apply IH; auto.
    split; auto.
Qed.
