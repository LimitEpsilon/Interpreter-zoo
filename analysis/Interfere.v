(** * An analysis of threads

    This analysis is modular in the threads. The summary of a thread comes from its code
    only. The actions of a thread are the changes that its turns can make to the shared
    cells. A check examines 1 thread at a time, with the actions of the other threads at
    each yield. When the check is true for each thread, the result holds for each
    schedule.

    ** Main definitions

    - [safe d j f s Q]: thread [j] keeps the rule for [d] more turns, when the set [Q]
      describes the state at its next turn.
    - [kind], [store]: the kind of a value, and the kinds of the shared cells.
    - [act]: an action. It has the store at the start of a turn and the writes of the
      turn.
    - [may], [mays]: a condition of a summary can be true for the history of the thread.
    - [describes f T]: the summary [T] describes each turn of the thread with the function
      [f].
    - [check]: the check of all threads, with a list of actions for each thread.
    - [search]: a function that finds the actions.
    - [thread_sum f]: the summary of the thread with the closed function [f].
    - [analyze]: the analysis of a program.

    ** Main results

    - [schedule_ok]: when each thread is safe, the run of each schedule keeps the
      invariant.
    - [chk_safe], [check_ok]: a true check implies that each thread is safe.
    - [describes_eval], [thread_sum_ok]: the summary of a thread is sound.
    - [program_ok], [analyze_ok]: the analysis tells the states and the results of each
      schedule of the program in the interpreter.

    ** Notes

    - The interpreter of [State.Schedule] runs a thread again from its start at each
      turn, with a list of the states of its earlier turns. So a condition of a summary
      can speak about each earlier turn. The abstract history has 1 store for each turn.
    - The demand [Ans (Others m)] is the stop of a turn. The state [m] has the writes
      since the last yield, and these writes are the action of the turn.
    - The search has no proof, because [check] examines its result.
    - The first thread must be done at the end of its first turn, and no other thread can
      start a thread. For other programs, the check fails.
    - The fuel cuts the summary of a function that calls itself. This summary has an
      unknown demand, so the check fails. It also becomes much larger with each unit of
      fuel. The rule [safe] has no such limit, because it speaks about each finite number
      of turns.
    - An address or a function in a shared cell has an unknown kind. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy Resume Exec Schedule.
From State Require PreemptRel PreemptAdequacy.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases Stops.
Import ListNotations.
Local Open Scope list_scope.

(** ** The rule for a schedule *)

Section rule.
  (** An abstract store [b] describes a state. An action [a] changes an abstract store. *)
  Context {B A : Type} (γ : B → rst → Prop) (app : A → B → option B).
  (** The action [a] describes the change from [μ] to [μ']. *)
  Definition does (a : A) (μ μ' : rst) : Prop :=
    ∀ b, γ b μ → ∃ b', app a b = Some b' ∧ γ b' μ'.
  (** The set [Q] is closed under the actions in [R]. *)
  Definition stable (R : A → Prop) (Q : B → Prop) : Prop :=
    ∀ a b b', R a → Q b → app a b = Some b' → Q b'.
  (** The set [Q] describes the state [μ]. *)
  Definition holds (Q : B → Prop) (μ : rst) : Prop := ∃ b, Q b ∧ γ b μ.
  (** An action in [R] keeps a stable set. *)
  Lemma holds_step R Q a μ μ' : stable R Q → R a → does a μ μ' → holds Q μ → holds Q μ'.
  Proof.
    intros H Ha D (b & Hb & G). destruct (D b G) as (b' & E & G'). exists b'. eauto.
  Qed.

  (** The functions of the threads, the actions of each thread, and the property of its
      result. *)
  Context (fs : list rvl) (G : nat → A → Prop) (post : nat → rvl → Prop).
  (** The actions of the other threads. *)
  Definition rely (j : nat) (a : A) : Prop := ∃ i, i ≠ j ∧ G i a.
  (** Thread [j] is safe for [d] more turns. The list [s] has the states of its earlier
      turns, and [Q] describes the state at its next turn. *)
  Fixpoint safe (d j : nat) (f : rvl) (s : list rst) (Q : B → Prop) : Prop :=
    match d with
    | 0 => True
    | S d => stable (rely j) Q ∧ ∀ N μ o, Forall clean s → clean μ → holds Q μ →
      forks μ = fs → mcall N f (rscript s μ) = Some o →
      match o with
      | Done v μ' => nx μ' = None → forks μ' = fs ∧ post j v ∧ ∃ a, G j a ∧ does a μ μ'
      | Stop μ' => nx μ' = None → forks μ' = fs ∧ ∃ a, G j a ∧ does a μ μ' ∧
          ∃ Q', holds Q' μ' ∧ safe d j f (s ++ [μ]) Q'
      end
    end.
  (** A safe thread is also safe for fewer turns. *)
  Lemma safe_down d : ∀ j f s Q, safe (S d) j f s Q → safe d j f s Q.
  Proof.
    induction d as [|d IH]; [simpl; auto|]. intros j f s Q [H1 H2]. split; auto.
    intros N μ o C1 C2 HS Hf E. specialize (H2 N μ o C1 C2 HS Hf E). destruct o; auto.
    intros Hn. destruct (H2 Hn) as (F & a & Ha & D & Q' & HS' & K). split; auto.
    exists a. repeat split; auto. exists Q'. split; auto.
  Qed.

  (** The invariant of a run, for [d] more turns. *)
  Definition thread_ok (d : nat) (μ : rst) (j : nat) (t : mthread) : Prop :=
    match t with
    | mstart => ∀ f, nth_error fs j = Some f → ∃ Q, holds Q μ ∧ safe d j f [] Q
    | mlive f s => Forall clean s ∧ ∃ Q, holds Q μ ∧ safe d j f s Q
    | mdone v => post j v
    end.
  Definition run_ok (d : nat) (c : rst * list mthread) : Prop :=
    forks (fst c) = fs ∧ ∀ j, thread_ok d (fst c) j (nth j (snd c) mstart).

  (** 1 turn keeps the invariant. *)
  Lemma turn_ok N d i c c' p : clean (fst c) → Forall2 (Rt N) p (snd c) →
    run_ok (S d) c → mstep N i c = Some c' →
    clean (fst c') ∧ (∃ p', Forall2 (Rt N) p' (snd c')) ∧ run_ok d c' ∧
    ∃ a, G i a ∧ does a (fst c) (fst c').
  Proof.
    destruct c as [μ q]. cbn [fst snd]. intros Hμ Hp [Hf Ht] E. cbn [fst snd] in Hf, Ht.
    pose proof (step_mid N i μ p q Hμ Hp) as X. rewrite E in X.
    destruct c' as [μ' q']. destruct (rstep N i (μ, p)) as [[μ1 p1]|]; [|contradiction].
    destruct X as (-> & Hμ' & Hp'). split; [exact Hμ'|]. split; [eauto|].
    unfold mstep in E.
    assert (∀ f s, Forall clean s → (∃ Q, holds Q μ ∧ safe (S d) i f s Q) →
      match mcall N f (rscript s μ) with
      | None => None | Some (Done v μ') => Some (μ', put_th mstart q i (mdone v))
      | Some (Stop μ') => Some (μ', put_th mstart q i (mlive f (s ++ [μ])))
      end = Some (μ', q') → run_ok d (μ', q') ∧ ∃ a, G i a ∧ does a μ μ') as Go.
    { intros f s Hs (Q & HS & [H1 H2]) E1.
      destruct (mcall N f (rscript s μ)) as [o|] eqn:Ec; [|discriminate].
      specialize (H2 N μ o Hs Hμ HS Hf Ec).
      assert (∀ t, forks μ' = fs → thread_ok d μ' i t → (∃ a, G i a ∧ does a μ μ') →
        run_ok d (μ', put_th mstart q i t)) as Put.
      { intros t F T (a & Ha & D). split; auto. simpl. intros j.
        rewrite PreemptAdequacy.nth_put.
        destruct (Nat.eqb_spec j i) as [->|L]; auto. specialize (Ht j).
        assert (∀ f s, (∃ Q, holds Q μ ∧ safe (S d) j f s Q) →
          ∃ Q, holds Q μ' ∧ safe d j f s Q) as K.
        { intros f1 s1 (Q1 & HS1 & K). exists Q1. split; [|now apply safe_down].
          destruct K as [K1 _]. eapply holds_step; eauto. exists i. auto. }
        destruct (nth j q mstart); simpl in *; auto. destruct Ht. auto. }
      destruct Hμ' as [_ Hn]. destruct o as [v μ1|μ1]; injection E1 as -> <-.
      - destruct (H2 Hn) as (F & P & Ha). split; auto.
      - destruct (H2 Hn) as (F & a & Ha & D & Q' & HS' & K). split; eauto.
        apply Put; eauto. simpl. split; [apply Forall_app; auto|eauto]. }
    pose proof (Ht i) as Hi. destruct (nth i q mstart) as [|f s|v]; [| |discriminate].
    - rewrite Hf in E. simpl in Hi. destruct (nth_error fs i) as [f|]; [|discriminate].
      exact (Go f [] (Forall_nil _) (Hi f eq_refl) E).
    - destruct Hi as [Hs Hi]. eapply Go; eauto.
  Qed.
  (** The run of each schedule keeps the invariant. A set that is closed under all actions
      describes each state of the run. *)
  Theorem schedule_ok N π : ∀ d c c' p Q,
    stable (fun a => ∃ i, G i a) Q → holds Q (fst c) →
    clean (fst c) → Forall2 (Rt N) p (snd c) → run_ok (List.length π + d) c →
    mexec N π c = Some c' → holds Q (fst c') ∧ run_ok d c'.
  Proof.
    induction π as [|i π IH]; intros d c c' p Q HS H0 Hc Hp Hr E; cbn [mexec] in E.
    - injection E as <-. auto.
    - destruct (mstep N i c) as [c1|] eqn:E1; [|discriminate].
      destruct (turn_ok N (List.length π + d) i c c1 p Hc Hp Hr E1)
        as (Hc1 & (p1 & Hp1) & Hr1 & a & Ha & D).
      eapply (IH d c1 c' p1 Q); eauto. eapply holds_step; eauto. simpl. eauto.
  Qed.
End rule.

(** ** Abstract stores *)

(** The kind of a value: a constructor with its number of fields, or an unknown kind. *)
Inductive kind := KT | KC (c : cstr) (n : nat).
Definition kin (k : kind) (r : rvl) : Prop :=
  match k with KT => True | KC c n => ∃ vs, r = r_cstr c vs ∧ rlen vs = n end.
(** The kinds of the shared cells. The shared cells are the first [n0] cells. *)
Definition store := list kind.
Definition abs (n0 : nat) (b : store) (μ : rst) : Prop :=
  n0 ≤ List.length (cells μ) ∧ Forall2 kin b (firstn n0 (cells μ)).
(** A write to 1 shared cell, or a write to an unknown address. *)
Inductive up := St (i : nat) (k : kind) | Any.
Definition ups1 (b : store) (u : up) : store :=
  match u with St i k => upd b i k | Any => map (fun _ => KT) b end.
Definition ups (us : list up) (b : store) : store := fold_left ups1 us b.
(** An action has the store at the start of the turn and the writes of the turn. *)
Definition act := (store * list up)%type.
(** The common information of 2 kinds and of 2 stores. *)
Definition meet (k k' : kind) : option kind :=
  match k, k' with
  | KT, _ => Some k' | _, KT => Some k
  | KC c n, KC c' n' => if String.eqb c c' && Nat.eqb n n' then Some k else None
  end%bool.
Fixpoint meets (b b' : store) : option store :=
  match b, b' with
  | [], [] => Some []
  | k :: b, k' :: b' => match meet k k', meets b b' with
    | Some k, Some b => Some (k :: b) | _, _ => None end
  | _, _ => None
  end.
(** The action applies to each store that can describe the same state. *)
Definition apply (a : act) (b : store) : option store :=
  option_map (ups (snd a)) (meets (fst a) b).

Lemma meet_ok k k' r : kin k r → kin k' r → ∃ k2, meet k k' = Some k2 ∧ kin k2 r.
Proof.
  destruct k as [|c n], k' as [|c' n']; simpl; eauto.
  intros (vs & -> & <-) (vs' & E & <-). injection E as <- <-.
  rewrite String.eqb_refl, Nat.eqb_refl. simpl. eexists. split; [reflexivity|].
  exists vs. auto.
Qed.
Lemma meets_ok b b' l : Forall2 kin b l → Forall2 kin b' l →
  ∃ b2, meets b b' = Some b2 ∧ Forall2 kin b2 l.
Proof.
  intros F. revert b'. induction F as [|k r b l H F IH]; intros b' F';
    inversion F' as [|k' ? b1 ? K' F1]; subst; simpl; eauto.
  destruct (IH _ F1) as (b2 & -> & F2).
  destruct (meet_ok _ _ _ H K') as (k2 & -> & K). eauto.
Qed.
(** The kind of a shared cell describes the value of this cell. *)
Lemma abs_nth n0 b μ i k : abs n0 b μ → nth_error b i = Some k →
  i < n0 ∧ ∃ r, nth_error (cells μ) i = Some r ∧ kin k r.
Proof.
  intros [L F] E. assert (i < n0) as Li.
  { apply Forall2_length in F. rewrite firstn_length_le in F by auto. rewrite <- F.
    apply nth_error_Some. congruence. }
  split; auto. pose proof (F2_err _ _ _ F i) as X. rewrite E in X.
  rewrite nth_error_firstn in X. apply Nat.ltb_lt in Li. rewrite Li in X.
  destruct (nth_error (cells μ) i); [eauto|contradiction].
Qed.
(** The change of the shared cells. *)
Lemma F2_upd b l i k r : Forall2 kin b l → kin k r → Forall2 kin (upd b i k) (upd l i r).
Proof. intros F H. revert i. induction F; intros [|i]; simpl; constructor; auto. Qed.
Lemma F2_any (b : store) l l' : Forall2 kin b l → List.length l' = List.length l →
  Forall2 kin (map (fun _ => KT) b) l'.
Proof.
  intros F. revert l'. induction F; intros [|r1 l1] L; simpl in *; try discriminate;
    constructor; simpl; auto.
Qed.
(** Lists after a change of 1 element. *)
Lemma firstn_upd {T} (l : list T) n i r : firstn n (upd l i r) = upd (firstn n l) i r.
Proof.
  revert n i. induction l as [|a l IH]; intros [|n] [|i]; simpl; auto. now rewrite IH.
Qed.
Lemma upd_out {T} (l : list T) i r : List.length l ≤ i → upd l i r = l.
Proof.
  revert i. induction l; intros [|i] L; simpl in *; auto; [lia|]. rewrite IHl; auto. lia.
Qed.

(** ** Positions in the history of a thread *)

(** The turn at which a computation or a state starts. [Init] is the start of turn 0, and
    [Others m] is the start of the turn after [m]. A state after the start of a thread has
    no position. *)
Fixpoint pos_c (c : comp) : option nat :=
  match c with
  | Init => Some 0 | Call _ _ _ => None | Others m => option_map S (pos_m m)
  end
with pos_m (m : st) : option nat :=
  match m with
  | st_ans c => pos_c c | st_ref m _ | st_put m _ _ | st_flip m => pos_m m
  | st_mt _ | st_fork _ _ | st_next _ _ => None
  end.
(** The position does not depend on the parts that the analysis replaces. *)
Lemma pos_co T R : (∀ s, T s → s = top) →
  (∀ c c', co_comp T R c c' → ∀ d, pos_c c' = Some d → pos_c c = Some d) ∧
  (∀ s s', co_shdw T R s s' → True) ∧ (∀ σ σ', co_nv T R σ σ' → True) ∧
  (∀ w w', co_wvl T R w w' → True) ∧ (∀ v v', co_vl T R v v' → True) ∧
  (∀ vs vs', co_vls T R vs vs' → True) ∧
  (∀ m m', co_st T R m m' → ∀ d, pos_m m' = Some d → pos_m m = Some d).
Proof.
  intros HT. co_induct; simpl in *; auto; try discriminate.
  - destruct (pos_m m') as [i|]; [|discriminate]. now rewrite (H0 _ eq_refl).
  - match goal with H : T _ |- _ => apply HT in H; injection H as -> end. discriminate.
  - eauto.
  - eauto.
Qed.

Section history.
  (** The states [s] of the earlier turns, and the state [μ] of this turn. *)
  Context (n0 : nat) (s : list rst) (μ : rst) (Hn : nx μ = None).
  Notation W1 := (Some (rnil, rscript s μ)).
  (** The state at the start of turn [d], with the states of the later turns. *)
  Definition rest (d : nat) : rst := rscript (skipn d s) μ.
  Lemma rest_nx d : d ≤ List.length s →
    nx (rest d) = if Nat.eqb d (List.length s) then None else Some (rest (S d)).
  Proof.
    unfold rest. revert d.
    induction s as [|μ1 s1 IH]; intros [|d] L; simpl in *; auto; try lia.
    apply IH. lia.
  Qed.
  Lemma pos_ok J :
    (∀ c r μ1, Rc J W1 c r μ1 → ∀ d, pos_c c = Some d →
      d ≤ List.length s ∧ μ1 = rest d) ∧
    (∀ s0 r, Rs J W1 s0 r → True) ∧ (∀ σ ρ, Re J W1 σ ρ → True) ∧
    (∀ w r, Rw J W1 w r → True) ∧ (∀ v r, Rv J W1 v r → True) ∧
    (∀ vs rs, Rl J W1 vs rs → True) ∧
    (∀ m μ1, Rm J W1 m μ1 → ∀ d, pos_m m = Some d → d ≤ List.length s ∧
      nx μ1 = nx (rest d) ∧ List.length (cells (rest d)) ≤ List.length (cells μ1) ∧
      forks μ1 = forks (rest d)).
  Proof.
    apply R_mutind; simpl; auto; try discriminate.
    - intros ρ0 μ0 [= <- <-] d [= <-]. split; [lia|reflexivity].
    - intros m μ1 μ' _ _ IH E d P. destruct (pos_m m) as [i|]; [|discriminate].
      injection P as <-. destruct (IH i eq_refl) as (L & E1 & _).
      rewrite E1, rest_nx in E by auto.
      destruct (Nat.eqb_spec i (List.length s)); [discriminate|]. injection E as <-.
      split; [lia|reflexivity].
    - intros c r μ1 _ IH d P. destruct (IH d P) as [L ->]. auto.
    - intros m v μ1 r _ IH _ _ d P. destruct (IH d P) as (L & E & L1 & F).
      repeat split; auto. rewrite length_app. lia.
    - intros m a v μ1 i r _ IH _ _ _ _ _ d P. destruct (IH d P) as (L & E & L1 & F).
      repeat split; auto. now rewrite PreemptRel.upd_len.
  Qed.

  (** The abstract history [h] describes the state at the start of each turn. *)
  Context (h : list store) (Hh : Forall2 (abs n0) h (s ++ [μ])).
  Lemma hist_nth d : d ≤ List.length s → ∃ b, nth_error h d = Some b ∧ abs n0 b (rest d).
  Proof.
    unfold rest. revert h Hh d. clear Hn.
    induction s as [|μ1 s1 IH]; intros h1 F d L; simpl in *.
    - inversion F; subst. assert (d = 0) as -> by lia. simpl. eauto.
    - inversion F as [|b ? h2 ? A F1]; subst. destruct d as [|d]; simpl.
      + exists b. split; auto.
      + apply IH; auto. lia.
  Qed.
  Lemma hist_len : List.length h = S (List.length s).
  Proof. apply Forall2_length in Hh. rewrite length_app in Hh. simpl in Hh. lia. Qed.
  Lemma top_only s0 : is_top s0 → s0 = top. Proof. auto. Qed.
  Notation pc := (pos_co is_top eq top_only).

  (** The address of a shared cell, or the address of a later cell. *)
  Definition adr (a : vl) : option (option nat) :=
    match a with
    | vl_ad i => Some (Some i)
    | vl_sh (New c _) => match pos_c c with Some _ => Some None | None => None end
    | _ => None
    end.
  Lemma adr_ok J a a' j x : co_vl is_top eq a a' → Rv J W1 a (r_ad j) → adr a' = Some x →
    match x with Some i => j = i | None => n0 ≤ j end.
  Proof.
    intros G R E. destruct a' as [|s'| | |i]; try discriminate.
    - destruct s' as [| | | |c' k|]; try discriminate. simpl in E.
      destruct (pos_c c') as [d|] eqn:P; [|discriminate]. injection E as <-.
      inversion G as [? ? X| |? ? X| | |]; subst; [discriminate X|].
      inversion X as [| | | |c ? ? Y|]; subst. inversion R as [|? ? R1| | |]; subst.
      inversion R1 as [| | | |? ? r μ1 R2|]; subst.
      destruct (proj1 (pos_ok J) _ _ _ R2 d (proj1 pc _ _ Y d P)) as [L ->].
      destruct (hist_nth d L) as (b & _ & A & _). lia.
    - simpl in E. injection E as <-. inversion G; subst. now inversion R.
  Qed.
  (** The kind of the shared cell [i] in the state after the computation [c]. *)
  Definition look (h : list store) (c : comp) (i : nat) : kind :=
    match pos_c c with
    | None => KT
    | Some d => match nth_error h d with
      | None => KT | Some b => match nth_error b i with Some k => k | None => KT end end
    end.
  Definition kind_of (h : list store) (v : vl) : kind :=
    match v with
    | vl_cstr c vs => KC c (vlen vs)
    | vl_sh (Deref (st_ans c) (vl_ad i)) => look h c i | _ => KT
    end.
  Lemma look_ok J m c i r : co_st is_top eq m (st_ans c) →
    Rs J W1 (Deref m (vl_ad i)) r → kin (look h c i) r.
  Proof.
    intros G R. unfold look. destruct (pos_c c) as [d|] eqn:P; [|exact I].
    destruct (nth_error h d) as [b|] eqn:E; [|exact I].
    destruct (nth_error b i) as [k|] eqn:Ek; [|exact I].
    inversion R as [| | |? ? μ1 j ? _ R1 R2 E1| |]; subst. inversion R2; subst.
    inversion G as [? ? X| |c0 ? Y| | | | |]; subst.
    - injection X as ->. discriminate.
    - inversion R1 as [|? r1 ? R3| | | | |]; subst.
      destruct (proj1 (pos_ok J) _ _ _ R3 d (proj1 pc _ _ Y d P)) as [L ->].
      destruct (hist_nth d L) as (b' & E' & A). rewrite E in E'. injection E' as <-.
      destruct (abs_nth _ _ _ _ _ A Ek) as (_ & r' & E2 & K). congruence.
  Qed.
  Lemma kind_ok J v v' r : co_vl is_top eq v v' → Rv J W1 v r → kin (kind_of h v') r.
  Proof.
    intros G R. destruct v' as [|s'| |c vs|]; try exact I.
    - destruct s' as [| | |m' a'| |]; try exact I.
      destruct m' as [|c| | | | |]; try exact I.
      destruct a' as [| | | |i]; try exact I. cbn [kind_of].
      inversion G as [? ? X| |? ? X| | |]; subst; [discriminate X|].
      inversion X as [| | |m ? a ? Y Z| |]; subst. inversion Z; subst.
      inversion R; subst. eapply look_ok; eauto.
    - inversion G as [| | | |? vs0 ? X|]; subst. inversion R as [| | |? ? rs R1|]; subst.
      simpl. exists rs. split; auto. rewrite <- (vlen_co _ _ _ _ X). symmetry.
      eapply R_len; eauto.
  Qed.

  (** The condition can be true for the history. *)
  Definition may (h : list store) (q : cnd) : bool :=
    match q with
    | Con (Deref (st_ans c) (vl_ad i)) c1 n => match look h c i with
      | KT => true | KC c2 n2 => String.eqb c1 c2 && Nat.eqb n n2 end
    | Con _ _ _ => true
    | Cmp a b r => match adr a, adr b with
      | Some (Some i), Some (Some j) => eqb r (Nat.eqb i j)
      | Some (Some i), Some None | Some None, Some (Some i) => negb (Nat.ltb i n0 && r)
      | _, _ => true end
    end%bool.
  Lemma may_ok J q : tr (seen J W1) q → may h q = true.
  Proof.
    destruct up_none as [Uv Us]. destruct q as [a b r|s0 c n]; simpl.
    - intros (a0 & b0 & A & B & [(i & j & Ra & Rb & ->)|E] & E'); [|congruence].
      apply Uv in A as [_ A]. apply Uv in B as [_ B].
      pose proof (fun x => adr_ok J _ _ _ x A Ra) as Xa.
      pose proof (fun x => adr_ok J _ _ _ x B Rb) as Xb.
      destruct (adr a) as [[i'|]|], (adr b) as [[j'|]|]; auto;
        specialize (Xa _ eq_refl); specialize (Xb _ eq_refl); simpl in Xa, Xb; subst;
        [apply eqb_reflx| |].
      + destruct (Nat.ltb_spec i' n0), (Nat.eqb_spec i' j); auto; lia.
      + destruct (Nat.ltb_spec j' n0), (Nat.eqb_spec i j'); auto; lia.
    - intros (s1 & A & vs & R & <-). destruct s0 as [| | |m a| |]; auto.
      destruct m as [|c0| | | | |]; auto. destruct a as [| | | |i]; auto.
      apply Us in A as [_ A]. inversion A as [| | |m1 ? a1 ? A1 A2| |]; subst.
      inversion A2; subst. pose proof (look_ok J _ _ _ _ A1 R) as K.
      destruct (look h c0 i) as [|c2 n2]; auto. destruct K as (vs' & [= -> ->] & <-).
      now rewrite String.eqb_refl, Nat.eqb_refl.
  Qed.

  (** The writes of a turn. A turn that starts a thread has no abstraction. *)
  Fixpoint us_of (h : list store) (m : st) : option (list up) :=
    match m with
    | st_ans _ => Some [] | st_ref m _ | st_flip m => us_of h m
    | st_put m a v => match us_of h m with
      | None => None
      | Some us => Some match adr a with
        | Some (Some i) => us ++ [St i (kind_of h v)] | Some None => us
        | None => us ++ [Any] end end
    | _ => None
    end.
  Lemma us_ok J b d : abs n0 b (rest d) → ∀ m' m μ1 us, co_st is_top eq m m' →
    Rm J W1 m μ1 → pos_m m' = Some d → us_of h m' = Some us → abs n0 (ups us b) μ1.
  Proof.
    intros A m'. induction m' as [ω|c'|m' v' IH|m' a' v' IH|m' IH|m' v' IH|m' m1' IH _]
      using st_ind1; intros m μ1 us G R P E; cbn [pos_m us_of] in *; try discriminate.
    - injection E as <-. inversion G as [? ? X| |c ? Y| | | | |]; subst.
      + injection X as ->. discriminate.
      + inversion R as [|? r1 ? R3| | | | |]; subst.
        now destruct (proj1 (pos_ok J) _ _ _ R3 d (proj1 pc _ _ Y d P)) as [L ->].
    - inversion G as [| | |m0 ? v0 ? G1 _| | | |]; subst.
      inversion R as [| |? ? μ2 r R1 _| | | |]; subst.
      destruct (IH _ _ _ G1 R1 P E) as [L F]. split; simpl; [rewrite length_app; lia|].
      rewrite firstn_app. replace (n0 - List.length (cells μ2)) with 0 by lia. simpl.
      now rewrite app_nil_r.
    - destruct (us_of h m') as [us1|]; [|discriminate].
      inversion G as [| | | |m0 ? a0 ? v0 ? G1 G2 G3| | |]; subst.
      inversion R as [| | |? ? ? μ2 i r R1 R2 L2 R3| | |]; subst.
      destruct (IH _ _ _ G1 R1 P eq_refl) as [L F].
      pose proof (fun x => adr_ok J _ _ _ x G2 R2) as Xa.
      injection E as <-. split; simpl; [now rewrite PreemptRel.upd_len|].
      rewrite firstn_upd.
      destruct (adr a') as [[j|]|]; try specialize (Xa _ eq_refl); simpl in Xa.
      + subst j. unfold ups. rewrite fold_left_app. simpl. apply F2_upd; auto.
        eapply kind_ok; eauto.
      + rewrite upd_out; auto. rewrite length_firstn. lia.
      + unfold ups. rewrite fold_left_app. simpl. eapply F2_any; eauto.
        apply PreemptRel.upd_len.
    - inversion G; subst. inversion R as [| | | |? μ2 R1| |]; subst.
      change (abs n0 (ups us b) μ2). eapply IH; eauto.
  Qed.

  (** A demand that can stop the thread. *)
  Inductive stp := SNo | SUnk | SAt (m : st).
  Definition stop_of (u : vl) : stp :=
    match u with
    | vl_sh (Ans (Others m)) => match pos_m m with Some _ => SAt m | None => SUnk end
    | vl_sh (Ans (Call _ _ _)) => SUnk | _ => SNo
    end.
  (** A state without a next state is the state of the last turn. *)
  Lemma last_turn J m μ1 d : Rm J W1 m μ1 → pos_m m = Some d → nx μ1 = None →
    d = List.length s ∧ forks μ1 = forks μ ∧ rest d = μ.
  Proof.
    intros R P E.
    destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (pos_ok J)))))) _ _ R d P)
      as (L & E1 & _ & F).
    rewrite E1, rest_nx in E by auto. destruct (Nat.eqb_spec d (List.length s)) as [->|];
      [|discriminate].
    assert (rest (List.length s) = μ) as X by (unfold rest; now rewrite skipn_all).
    rewrite X in F. auto.
  Qed.
  Lemma stop_ok J μ' u : halts J W1 μ' u → match stop_of u with
    | SNo => False | SUnk => True
    | SAt m' => ∃ m d, Rm J W1 m μ' ∧ co_st is_top eq m m' ∧ pos_m m = Some d ∧
        pos_m m' = Some d ∧ nx μ' = None end.
  Proof.
    intros (c & Z & G). inversion G as [? ? X| |? ? X| | |]; subst.
    - red in X. subst. exact I.
    - inversion X as [? c' Y| | | | |]; subst.
      destruct Z as [s0 v m x e ρ a μ1 μ2|m μ1 R E].
      + inversion Y; subst. exact I.
      + inversion Y as [| |? m' Q]; subst. simpl. destruct (pos_m m') as [d|] eqn:P; auto.
        exists m, d. repeat split; auto.
        exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 pc))))) _ _ Q d P).
  Qed.
End history.

(** ** The check of a list of threads *)

Definition kind_dec (k k' : kind) : {k = k'} + {k ≠ k'}.
Proof. decide equality; [apply Nat.eq_dec|apply string_dec]. Defined.
(** Equality on stores and on actions. *)
Definition store_dec : ∀ b b' : store, {b = b'} + {b ≠ b'} := list_eq_dec kind_dec.
Definition up_dec (u u' : up) : {u = u'} + {u ≠ u'}.
Proof. decide equality; [apply kind_dec|apply Nat.eq_dec]. Defined.
Definition act_dec (a a' : act) : {a = a'} + {a ≠ a'}.
Proof. decide equality; [apply (list_eq_dec up_dec)|apply store_dec]. Defined.
(** The element [a] is in the list [l]. *)
Definition inb {T} (dec : ∀ a b : T, {a = b} + {a ≠ b}) (a : T) (l : list T) : bool :=
  if in_dec dec a l then true else false.
Lemma inb_ok {T} dec (a : T) l : inb dec a l = true → In a l.
Proof. unfold inb. destruct (in_dec dec a l); [auto|discriminate]. Qed.

Section reach.
  (** The actions of the other threads. *)
  Context (As : list act).
  (** The stores after 1 action. *)
  Definition nexts (Q : list store) : list store :=
    flat_map (fun b => flat_map (fun a =>
      match apply a b with Some b' => [b'] | None => [] end) As) Q.
  (** The stores after a finite number of actions. The result is [None] when [n] rounds
      are not sufficient. *)
  Fixpoint reach (n : nat) (Q : list store) : option (list store) :=
    let new := filter (fun b => negb (inb store_dec b Q)) (nexts Q) in
    match new, n with
    | [], _ => Some Q | _, 0 => None | _, S n => reach n (nodup store_dec (Q ++ new))
    end.
  Lemma reach_ok n : ∀ Q Q', reach n Q = Some Q' → incl Q Q' ∧
    stable apply (fun a => In a As) (fun b => In b Q').
  Proof.
    induction n as [|n IH]; intros Q Q' E; simpl in E;
      destruct (filter _ (nexts Q)) as [|b0 new] eqn:F; try discriminate;
      try (injection E as <-; split; [apply incl_refl|]; intros a b b' Ha Hb Eb;
        destruct (inb store_dec b' Q) eqn:X; [now apply inb_ok in X|];
        assert (In b' (filter (fun b => negb (inb store_dec b Q)) (nexts Q))) as Y;
        [apply filter_In; rewrite X; split; auto; apply in_flat_map; exists b;
         split; auto; apply in_flat_map; exists a; rewrite Eb; simpl; auto|];
        rewrite F in Y; destruct Y).
    destruct (IH _ _ E) as [I1 I2]. split; auto. intros b Hb. apply I1, nodup_In.
    apply in_or_app. auto.
  Qed.
End reach.
(** An action describes a turn that starts in its store and that makes its writes. *)
Lemma apply_ok n0 b us μ μ' : abs n0 b μ → (∀ b, abs n0 b μ → abs n0 (ups us b) μ') →
  does (abs n0) apply (b, us) μ μ'.
Proof.
  intros [L F] H b' [_ F']. destruct (meets_ok _ _ _ F F') as (b2 & E & F2).
  exists (ups us b2). unfold apply. simpl. rewrite E. split; auto. apply H. split; auto.
Qed.

(** The summary [T] describes each turn of the thread with the function [f]. *)
Definition describes (f : rvl) (T : cdem) : Prop := ∀ s μ N o, Forall clean s → clean μ →
  mcall N f (rscript s μ) = Some o → shows gds (Some (rnil, rscript s μ)) o T.
(** The abstract evaluation of the body of a function describes a thread. The environment
    [σ] has no unknown part. *)
Theorem describes_eval k N x e ρ σ σ' :
  (∀ W, ∃ J, Re J W σ (rcons x (rw_v runit) ρ)) → co_nv is_top eq σ σ' →
  describes (r_clos x e ρ) (eval (stops k N) e σ' M0).
Proof.
  intros H G s μ n o Hs Hμ E.
  assert (rwf_st dead (rscript s μ)) as W.
  { destruct s as [|μ1 s]; [apply Hμ|]. rewrite rscript_ahead.
    inversion Hs as [|? ? [H1 _] H2]; subst. apply ahead_wf; auto.
    apply Forall_app. auto. }
  destruct (H (Some (rnil, rscript s μ))) as (J & R).
  refine (eval_shows (fun e => e) _ _ _ _ (eval_ok _ _ _ _ _ _ (stops_ops k N))
    _ σ M0 _ _ σ' M0 n e o _ _ G (o_m0 _ _ _ _ _ _ (stops_ops k N)) E).
  - split; [exact I|]. eapply rwf_st_mono; [exact W|]. intros ℓ _. exact I.
  - exists J. split; [exact R|]. econstructor. constructor. reflexivity.
Qed.

Section check.
  (** The first [n0] cells are the shared cells. [Ts] has the summaries, and [okv j] is
      the property of the result of thread [j]. [AA] has the actions of each thread, and
      [F] is the number of rounds. A thread without a summary does not run. *)
  Context (n0 : nat) (Ts : list (option cdem)) (okv : nat → kind → bool).
  Context (AA : list (list act)) (F : nat).
  (** The actions of thread [j], and the actions of the other threads. *)
  Definition acts (j : nat) : list act := nth j AA [].
  Definition others (j : nat) : list act :=
    flat_map (fun i => if Nat.eqb i j then [] else acts i) (List.seq 0 (List.length AA)).
  (** The conditions are all possible for the history [h]. *)
  Definition mays (h : list store) (K : list cnd) : bool := forallb (may n0 h) K.
  (** The action of a turn from the store [b] to the state [m]. The result is [None] when
      the state is unknown. A state of another turn has no action. *)
  Definition turn (h : list store) (b : store) (m : st) : option (list act) :=
    match pos_m m with
    | None => None
    | Some d => if Nat.eqb (S d) (List.length h) then
        match us_of h m with None => None | Some us => Some [(b, us)] end else Some []
    end.
  Definition on_turn (j : nat) (h : list store) (b : store) (m : st) (q : act → bool) :=
    match turn h b m with
    | None => false | Some l => forallb (fun a => inb act_dec a (acts j) && q a) l
    end.
  (** Each turn of thread [j] with at most [d] more turns has an action in the list. The
      other threads can act between 2 turns. *)
  Fixpoint chk (T : cdem) (j d : nat) (h : list store) (b : store) : bool :=
    match d with
    | 0 => false
    | S d => let h1 := h ++ [b] in
      forallb (fun p => if mays h1 (fst p) then
        match stop_of (snd p) with
        | SNo => true | SUnk => false
        | SAt m => on_turn j h1 b m (fun a =>
          match reach (others j) F [ups (snd a) b] with
            | None => false | Some Q => forallb (chk T j d h1) Q end) end
        else true) (snd T) &&
      forallb (fun p => if mays h1 (fst p) then
        on_turn j h1 b (snd (snd p)) (fun _ => okv j (kind_of h1 (fst (snd p))))
        else true) (fst T)
    end.
  (** The check of all threads from the store [b0]. *)
  Definition check (b0 : store) : bool :=
    forallb (fun j => match nth j Ts None with
      | None => true
      | Some T => match reach (others j) F [b0] with
        | None => false | Some Q => forallb (chk T j F []) Q end
      end) (List.seq 0 (List.length Ts)).

  Notation G := (fun j a => In a (acts j)).
  (** The list [others j] has all actions of the other threads. *)
  Lemma rely_others j a : rely G j a → In a (others j).
  Proof.
    intros (i & L & I). unfold others. apply in_flat_map. exists i. split.
    - apply in_seq. split; [lia|]. unfold acts in I.
      destruct (Nat.lt_ge_cases i (List.length AA)); auto.
      rewrite nth_overflow in I by auto.
      destruct I.
    - destruct (Nat.eqb_spec i j); [contradiction|exact I].
  Qed.
  (** The functions of the threads, and the threads at the start of the run. *)
  Context (fs : list rvl) (q0 : list mthread).
  Definition post (j : nat) (v : rvl) : Prop := nth j q0 mstart = mdone v ∨
    ∃ k, okv j k = true ∧ kin k v.
  (** The check implies the property of the rule for schedules. *)
  Lemma chk_safe T j f : describes f T → ∀ d' d h s Q, Forall2 (abs n0) h s →
    stable apply (rely G j) Q → (∀ b, Q b → chk T j d h b = true) →
    safe (abs n0) apply fs G post d' j f s Q.
  Proof.
    intros HT. induction d' as [|d' IH]; intros d h s Q Hh HQ Hc; [exact I|].
    split; [exact HQ|]. intros n μ o Hs Hμ (b & Hb & A) Hf E.
    specialize (Hc b Hb). destruct d as [|d]; [discriminate|]. cbn [chk] in Hc.
    cbv zeta in Hc.
    apply andb_prop in Hc as [C1 C2]. rewrite forallb_forall in C1, C2.
    assert (Forall2 (abs n0) (h ++ [b]) (s ++ [μ])) as Hh1 by (apply Forall2_app; auto).
    pose proof (proj2 Hμ) as Hn.
    assert (wfw (Some (rnil, rscript s μ))) as HW.
    { split; [exact I|]. destruct s as [|μ1 s1].
      - eapply rwf_st_mono; [apply Hμ|]. intros ℓ _. exact I.
      - rewrite rscript_ahead. inversion Hs as [|? ? [H1 _] H2]; subst.
        eapply rwf_st_mono; [apply ahead_wf; auto; apply Forall_app; auto|].
        intros ℓ _. exact I. }
    assert (∀ J K, Forall (tr (seen J (Some (rnil, rscript s μ)))) K →
      mays (h ++ [b]) K = true) as May.
    { intros J K FK. apply forallb_forall. rewrite Forall_forall in FK. intros q Iq.
      eapply may_ok; eauto. }
    assert (∀ J m m' μ' q, Rm J (Some (rnil, rscript s μ)) m μ' → co_st is_top eq m m' →
      nx μ' = None → on_turn j (h ++ [b]) b m' q = true →
      forks μ' = fs ∧ ∃ us, In (b, us) (acts j) ∧ does (abs n0) apply (b, us) μ μ' ∧
        abs n0 (ups us b) μ' ∧ q (b, us) = true) as Turn.
    { intros J m m' μ' q R Y Hn' O. unfold on_turn, turn in O.
      destruct (pos_m m') as [i|] eqn:P; [|discriminate].
      pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
        (pos_co is_top eq top_only)))))) _ _ Y i P) as P0.
      destruct (last_turn s μ Hn J m μ' i R P0 Hn') as (-> & Fk & Rs1).
      pose proof (hist_len n0 s μ _ Hh1) as L. rewrite <- L, Nat.eqb_refl in O.
      destruct (us_of _ m') as [us|] eqn:U; [|discriminate]. simpl in O.
      rewrite andb_true_r in O. apply andb_prop in O as [O1 O2]. apply inb_ok in O1.
      assert (∀ b1, abs n0 b1 μ → abs n0 (ups us b1) μ') as X.
      { intros b1 A1. eapply (us_ok n0 s μ Hn _ Hh1 J b1); eauto. now rewrite Rs1. }
      split; [congruence|]. exists us. split; [exact O1|].
      split; [apply apply_ok; auto|]. split; [apply X; auto|exact O2]. }
    pose proof (HT s μ n o Hs Hμ E) as Sh. destruct o as [v μ'|μ'].
    - intros Hn'. destruct (shows_done _ _ _ _ HW Sh) as (J & K & p' & Ip & FK & Te).
      specialize (C2 _ Ip). cbn [fst snd] in C2. rewrite (May _ _ FK) in C2.
      destruct Te as (J' & p & [Lv Lm] & [Gv Gm]).
      destruct (Turn J' _ _ _ _ Lm Gm Hn' C2) as (Fk & us & Ia & D & _ & Ok).
      split; [exact Fk|]. split; [|eauto]. right. eexists. split; [exact Ok|].
      eapply (kind_ok n0 s μ Hn _ Hh1); eauto.
    - intros _. destruct (shows_stop _ _ _ HW Sh) as (J & K & u' & Ip & FK & Te).
      specialize (C1 _ Ip). cbn [fst snd] in C1. rewrite (May _ _ FK) in C1.
      apply (stop_ok s μ) in Te. destruct (stop_of u') as [| |m']; try discriminate;
        [contradiction|]. destruct Te as (m & i & R & Y & _ & _ & Hn').
      destruct (Turn J _ _ _ _ R Y Hn' C1) as (Fk & us & Ia & D & A' & Ok).
      split; [exact Fk|]. exists (b, us). repeat split; auto. cbn [snd] in Ok.
      destruct (reach _ F _) as [Q'|] eqn:Er; [|discriminate].
      destruct (reach_ok _ _ _ _ Er) as [I1 I2]. exists (fun b => In b Q'). split.
      + exists (ups us b). split; auto. apply I1. simpl. auto.
      + rewrite forallb_forall in Ok. eapply (IH d (h ++ [b])); eauto.
        intros a b1 b2 Ha. apply I2. now apply rely_others.
  Qed.

  (** The run of the threads starts in the state [μ0]. The threads without a summary are
      done. The check holds for a store [b0] of this state. Then each state of each run is
      in the set [Q] of the reachable stores, and the result of each thread has its
      property. *)
  Theorem check_ok N π μ0 b0 Q μ q : clean μ0 → forks μ0 = fs → abs n0 b0 μ0 →
    (∀ j, match nth j Ts None with
      | None => (∃ v, nth j q0 mstart = mdone v) ∨
          (nth j q0 mstart = mstart ∧ nth_error fs j = None)
      | Some T => nth j q0 mstart = mstart ∧
          ∀ f, nth_error fs j = Some f → describes f T end) →
    check b0 = true → reach (concat AA) F [b0] = Some Q →
    mexec N π (μ0, q0) = Some (μ, q) →
    (∃ b, In b Q ∧ abs n0 b μ) ∧ ∀ j v, nth j q mstart = mdone v → post j v.
  Proof.
    intros Hc Hf A Ht Ck Er E.
    destruct (reach_ok _ _ _ _ Er) as [I1 I2].
    assert (∃ p, Forall2 (Rt N) p q0) as (p & Hp).
    { assert (∀ i, match nth i q0 mstart with mlive _ _ => False | _ => True end) as X.
      { intros i. specialize (Ht i). destruct (nth i Ts None);
          [destruct Ht as [-> _]; exact I|].
        destruct Ht as [(v & ->)|[-> _]]; exact I. }
      clear - X. induction q0 as [|t q1 IH]; [exists []; constructor|].
      destruct IH as (p & Hp); [intros i; exact (X (S i))|]. specialize (X 0). simpl in X.
      destruct t as [|f s|v]; [exists (rstart :: p)|contradiction|exists (rdone v :: p)];
        constructor; simpl; auto. }
    destruct (schedule_ok (abs n0) apply fs G post N π 0 (μ0, q0) (μ, q) p
      (fun b => In b Q)) as [(b & Hb & Ab) [_ R]]; auto.
    - intros a b b' (i & Ia) Hb Eb. eapply I2; eauto. apply in_concat.
      unfold acts in Ia. exists (nth i AA []). split; auto.
      destruct (Nat.lt_ge_cases i (List.length AA)); [now apply nth_In|].
      rewrite nth_overflow in Ia by auto. destruct Ia.
    - exists b0. split; auto. apply I1. simpl. auto.
    - split; auto. cbn [fst snd]. intros j. specialize (Ht j).
      destruct (nth j Ts None) as [T|] eqn:ET.
      + destruct Ht as [-> Ht]. intros f Ef. specialize (Ht f Ef).
        assert (In j (List.seq 0 (List.length Ts))) as Ij.
        { apply in_seq. destruct (Nat.lt_ge_cases j (List.length Ts)); [lia|].
          rewrite nth_overflow in ET by auto. discriminate. }
        unfold check in Ck. rewrite forallb_forall in Ck. specialize (Ck j Ij).
        rewrite ET in Ck. destruct (reach (others j) F [b0]) as [Q1|] eqn:E1;
          [|discriminate]. destruct (reach_ok _ _ _ _ E1) as [I3 I4].
        exists (fun b => In b Q1).
        split; [exists b0; split; auto; apply I3; simpl; auto|].
        rewrite forallb_forall in Ck. apply (chk_safe T j f Ht _ F []); auto.
        intros a b1 b2 Ha. apply I4. now apply rely_others.
      + destruct Ht as [(v & Ht)|[-> Ht]]; [rewrite Ht; left; exact Ht|].
        intros f Ef. congruence.
    - split; [eauto|]. intros j v Ej. specialize (R j). simpl in R. rewrite Ej in R.
      exact R.
  Qed.
End check.

(** ** A search for the actions *)

Section search.
  (** The search repeats the turns of the check and collects the actions. It needs no
      proof, because [check] examines its result. *)
  Context (n0 : nat) (Ts : list (option cdem)) (F : nat) (b0 : store).
  Fixpoint turns (AA : list (list act)) (T : cdem) (j d : nat) (h : list store)
    (b : store) : list act :=
    match d with
    | 0 => []
    | S d => let h1 := h ++ [b] in
      flat_map (fun p => if mays n0 h1 (fst p) then match stop_of (snd p) with
        | SAt m => match turn h1 b m with
          | Some [a] => a :: match reach (others AA j) F [ups (snd a) b] with
            | Some Q => flat_map (turns AA T j d h1) Q | None => [] end
          | _ => [] end
        | _ => [] end else []) (snd T) ++
      flat_map (fun p => if mays n0 h1 (fst p) then match turn h1 b (snd (snd p)) with
        | Some l => l | None => [] end else []) (fst T)
    end.
  Definition round (AA : list (list act)) : list (list act) :=
    map (fun j => match nth j Ts None with
      | None => []
      | Some T => match reach (others AA j) F [b0] with
        | None => nth j AA []
        | Some Q => nodup act_dec (nth j AA [] ++ flat_map (turns AA T j F []) Q) end
      end) (List.seq 0 (List.length Ts)).
  Fixpoint search (n : nat) (AA : list (list act)) : list (list act) :=
    match n with 0 => AA | S n => search n (round AA) end.
End search.

(** ** The analysis of a program *)

Section program.
  Context (k : option nat) (N : nat).
  (** The abstract value of a closed value. The body of each closure becomes its abstract
      denotation. *)
  Fixpoint alift (v : rvl) : vl :=
    match v with
    | r_exp ρ => vl_exp (alift_env ρ)
    | r_clos x e ρ => let t := den_in (bounded k N) e in
      vl_clos x (fun _ => t) (alift_env ρ)
    | r_cstr c vs => vl_cstr c (alift_vls vs) | r_ad i => vl_ad i
    end
  with alift_env ρ :=
    match ρ with
    | rnil => nv_mt | rcons x w ρ => nv_bd x (alift_w w) (alift_env ρ)
    end
  with alift_w w :=
    match w with
    | rw_v v => wvl_v (alift v) | rw_mu v => wvl_mu (alift v) | rw_an a => wvl_an a
    end
  with alift_vls vs :=
    match vs with
    | rvnil => vnil | rvcons v vs => vcons (alift v) (alift_vls vs)
    end.
  Lemma alift_ok :
    (∀ v, co_vl is_top eq (lift v) (alift v)) ∧
    (∀ ρ, co_nv is_top eq (lift_env ρ) (alift_env ρ)) ∧
    (∀ w, co_wvl is_top eq (lift_w w) (alift_w w)) ∧
    (∀ vs, co_vls is_top eq (lift_vls vs) (alift_vls vs)).
  Proof.
    apply rvl_mutind; intros; cbn; auto with cov.
    - apply co_clos; auto. apply body_ok. intros n.
      exact (denote_sound _ _ _ _ _ _ (bounded_ok k N) e n).
    - destruct a; auto with cov.
  Qed.
  (** The summary of the thread that calls the closed function [f]. It links the
      environment of [f] into the summary of the body of [f]. *)
  Definition thread_sum (f : rvl) : cdem :=
    match f with
    | r_clos x e ρ => eval (stops k N) e (alift_env (rcons x (rw_v runit) ρ)) M0
    | _ => ([], [])
    end.
  Theorem thread_sum_ok f : rwf dead 0 f → describes f (thread_sum f).
  Proof.
    intros W. destruct f as [ρ|x e ρ|c vs|i]; try (intros s μ n o _ _ E; discriminate).
    apply (describes_eval k N x e ρ (lift_env (rcons x (rw_v runit) ρ)));
      [|apply alift_ok]. intros W1. exists 0. apply R_lift_env. simpl. split; [split|].
    change (rwf anyl 0 (r_clos x e ρ)). eapply rwf_mono; [exact W|]. intros ℓ _. exact I.
  Qed.

  (** The abstract store of a state. *)
  Definition kind_r (r : rvl) : kind :=
    match r with r_cstr c vs => KC c (rlen vs) | _ => KT end.
  (** The kinds of the first [n0] cells. *)
  Definition store_of (n0 : nat) (μ : rst) : store := map kind_r (firstn n0 (cells μ)).
  Lemma store_ok n0 μ : n0 ≤ List.length (cells μ) → abs n0 (store_of n0 μ) μ.
  Proof.
    intros L. split; auto. unfold store_of. induction (firstn n0 (cells μ)) as [|r l IH];
      simpl; constructor; auto. destruct r; simpl; eauto.
  Qed.

  (** The first thread of the program starts the other threads, and it is done at the end
      of its first turn. *)
  Context (e : tm) (ω : nat → bool) (M : nat) (μ0 : rst) (v0 : rvl).
  Context (H0 : ev M e (rcons "_"%string (rw_v runit) rnil) (fst (rinit e ω)) =
    Some (Done v0 μ0)).
  (** The summaries of the other threads. *)
  Definition sums : list (option cdem) :=
    None :: map (fun f => Some (thread_sum f)) (tl (forks μ0)).
  (** Each state of each schedule is in the set [Q], and the result of each thread has its
      property. *)
  Theorem program_ok n0 okv AA F Q n π μ p : n0 ≤ List.length (cells μ0) →
    check n0 sums okv AA F (store_of n0 μ0) = true →
    reach (concat AA) F [store_of n0 μ0] = Some Q →
    rexec n π (rinit e ω) = Some (μ, p) → π ≠ [] →
    (∃ b, In b Q ∧ abs n0 b μ) ∧
    ∀ j v, nth (S j) p rstart = rdone v → ∃ k, okv (S j) k = true ∧ kin k v.
  Proof.
    intros Ln Ck Er E Hπ. set (μi := fst (rinit e ω)) in *.
    assert (clean μi) as C by (repeat split; simpl; repeat constructor).
    pose proof (exec_mid n π μi [] [] C (Forall2_nil _)) as X.
    change (μi, @nil rthread) with (rinit e ω) in X. rewrite E in X.
    destruct (mexec n π (μi, [])) as [[μ1 q]|] eqn:E1; [|contradiction].
    destruct X as [<- Hq]. destruct π as [|i π]; [congruence|]. cbn [mexec] in E1.
    destruct (mstep n i (μi, [])) as [c1|] eqn:E2; [|discriminate].
    assert (i = 0) as -> by (destruct i as [|[|i]]; [reflexivity|discriminate..]).
    assert (c1 = (μ0, [mdone v0])) as ->.
    { apply (mstep_mono n (Nat.max n M)) in E2; [|lia].
      apply (ev_mono M (Nat.max n M)) in H0; [|lia]. generalize dependent (Nat.max n M).
      intros K H1 E2. change (mstep K 0 (μi, [])) with
        (match ev K e (rcons "_"%string (rw_v runit) rnil) μi with
         | None => None | Some (Done v μ') => Some (μ', [mdone v])
         | Some (Stop μ') => Some (μ', [mlive (r_clos "_"%string e rnil) [μi]])
         end) in E2.
      rewrite H1 in E2. congruence. }
    pose proof (step_mid n 0 μi [] [] C (Forall2_nil _)) as X. rewrite E2 in X.
    destruct (rstep n 0 (μi, [])) as [[μ2 p2]|]; [|contradiction].
    destruct X as (-> & C0 & _).
    destruct (check_ok n0 sums okv AA F (forks μ0) [mdone v0] n π μ0 (store_of n0 μ0)
      Q μ q)
      as [R1 R2]; auto using store_ok.
    - intros j. unfold sums. destruct j as [|j]; [left; exists v0; reflexivity|].
      assert (nth (S j) [mdone v0] mstart = mstart) as -> by now destruct j.
      change (nth (S j) (None :: map (fun f => Some (thread_sum f)) (tl (forks μ0))) None)
        with (nth j (map (fun f => Some (thread_sum f)) (tl (forks μ0))) None).
      destruct (nth_error (tl (forks μ0)) j) as [f|] eqn:Ef.
      + erewrite nth_error_nth; [|rewrite nth_error_map, Ef; reflexivity].
        cbn iota. split; auto. intros f' Ef'. assert (f' = f) as ->.
        { destruct (forks μ0); simpl in *; [now destruct j|congruence]. }
        apply thread_sum_ok. destruct C0 as [C0 _]. destruct μ0 as [cs c o fs nx].
        destruct C0 as (_ & C0 & _). rewrite Forall_forall in C0. apply C0.
        exact (nth_error_In fs (S j) Ef').
      + rewrite nth_overflow; [|rewrite length_map; now apply nth_error_None].
        right. split; auto. destruct (forks μ0); simpl in *; auto.
    - split; [exact R1|]. intros j v Ej.
      pose proof (F2_nth _ _ _ rstart mstart Hq I (S j)) as Y. rewrite Ej in Y.
      destruct (nth (S j) q mstart) as [|f s|v'] eqn:Eq; try contradiction.
      simpl in Y. subst v'. destruct (R2 _ _ Eq) as [Z|Z]; [|exact Z].
      simpl in Z. now destruct j.
  Qed.
End program.

Section analysis.
  (** The numbers [k] and [N] bound the summaries, and [M] is the fuel of the first
      thread. [F] bounds the turns of a thread, and [s] bounds the search. The first [n0]
      cells are the shared cells. *)
  Context (k : option nat) (N M F s n0 : nat).
  (** The result of the first thread with the oracle [ω]. *)
  Definition first (e : tm) (ω : nat → bool) : option (out rvl) :=
    ev M e (rcons "_"%string (rw_v runit) rnil) (fst (rinit e ω)).
  (** The analysis of the program [e]. When the check is true, the result is the set of
      the abstract stores of all states. *)
  Definition analyze (okv : nat → kind → bool) (e : tm) : option (list store) :=
    match first e (fun _ => false) with
    | Some (Done v μ) =>
      let Ts := sums k N μ in let b := store_of n0 μ in
      let AA := search n0 Ts F b s [] in
      if check n0 Ts okv AA F b then reach (concat AA) F [b] else None
    | _ => None
    end.
  (** The first thread makes the same cells and the same threads with the oracle [ω]. *)
  Definition steady (e : tm) (ω : nat → bool) : Prop :=
    match first e ω, first e (fun _ => false) with
    | Some (Done _ μ), Some (Done _ μ') =>
      cells μ = cells μ' ∧ forks μ = forks μ' ∧ n0 ≤ List.length (cells μ)
    | _, _ => False
    end.
  (** The analysis tells the states and the results of each schedule. *)
  Theorem analyze_ok okv e Q ω n π μ p : steady e ω → analyze okv e = Some Q →
    rexec n π (rinit e ω) = Some (μ, p) →
    (π ≠ [] → ∃ b, In b Q ∧ abs n0 b μ) ∧
    ∀ j v, nth (S j) p rstart = rdone v → ∃ c, okv (S j) c = true ∧ kin c v.
  Proof.
    unfold steady, analyze. intros St Hs E.
    destruct (first e ω) as [[v0 μ0|]|] eqn:E0; try contradiction.
    destruct (first e (fun _ => false)) as [[v1 μ1|]|]; try contradiction.
    destruct St as (Ec & Ef & L). cbv zeta in Hs.
    destruct (check _ _ _ _ _ _) eqn:Ck; [|discriminate].
    assert (sums k N μ1 = sums k N μ0) as Es by (unfold sums; now rewrite Ef).
    assert (store_of n0 μ1 = store_of n0 μ0) as Eb by (unfold store_of; now rewrite Ec).
    rewrite Es, Eb in *. destruct π as [|i π].
    - injection E as <- <-. split; [congruence|]. intros [|j] v H; discriminate.
    - assert (i :: π ≠ []) as Hπ by discriminate.
      destruct (program_ok k N e ω M μ0 v0 E0 n0 okv _ F Q n _ μ p L Ck Hs E Hπ). auto.
  Qed.
End analysis.
