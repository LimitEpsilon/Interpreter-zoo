(** * Contracts for the turns of a function

    A contract describes the code of 1 function, without the code of the other threads.
    It is a finite automaton. A state of the automaton is a point where the function
    waits, and a step is the part of a run between 2 yields. A thread is a call with the
    unit value, so threads and library functions have the same kind of contract. This file
    also checks a group of threads from its contracts only.

    ** Main definitions

    - [kind], [store]: the kind of a value, and the kinds of the shared cells.
    - [abs b μ]: the store [b] describes the first cells of the state [μ].
    - [seg]: a segment. It has a state of the automaton, the store at its start, its
      writes, and its end. A contract is a list of segments.
    - [good n C q μ t]: the run [t] keeps the contract [C] from the state [q].
    - [spec]: the contracts of a function, 1 for each kind of argument.
    - [offers n0 Sp f]: the function [f] keeps the contracts [Sp].
    - [group_chk]: the check of a group of threads.

    ** Main results

    - [group_ok]: when each thread keeps its contract and the check is true, each schedule
      has the stores and the results that the check tells.

    ** Notes

    - A contract describes the outcome of the shadow [Turn c]. The end [FStop q] is the
      outcome ["stop"], and the end [FDone k] is the outcome ["done"].
    - A contract can have a loop. So 1 contract can describe a function that yields each
      number of times.
    - The segment of a turn also gives its precondition. A contract says nothing about a
      store that no segment describes, and the check of the group must exclude this store.
      The end [FNone] gives a precondition without an outcome.
    - The number [n] is the number of the shared cells. The writes of a turn also describe
      the cells that the contract does not name, because these cells do not change. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule.
From State Require PreemptRel.
Import ListNotations.
Local Open Scope list_scope.

(** ** Abstract stores *)

(** The kind of a value: a constructor with its number of fields, or an unknown kind. *)
Inductive kind := KT | KC (c : cstr) (n : nat).
Definition kin (k : kind) (r : rvl) : Prop :=
  match k with KT => True | KC c n => ∃ vs, r = r_cstr c vs ∧ rlen vs = n end.
(** The kinds of the shared cells. The shared cells are the first cells of a state. *)
Definition store := list kind.
Fixpoint pre (b : store) (l : list rvl) : Prop :=
  match b, l with
  | [], _ => True | k :: b, r :: l => kin k r ∧ pre b l | _, [] => False
  end.
Definition abs (b : store) (μ : rst) : Prop := pre b (cells μ).
(** A write to 1 shared cell, or a write to an unknown address. *)
Inductive up := St (i : nat) (k : kind) | Any.
Definition ups1 (b : store) (u : up) : store :=
  match u with St i k => upd b i k | Any => map (fun _ => KT) b end.
Definition ups (us : list up) (b : store) : store := fold_left ups1 us b.

(** Equality on kinds, on stores and on lists of writes. *)
Definition kind_dec (k k' : kind) : {k = k'} + {k ≠ k'}.
Proof. decide equality; [apply Nat.eq_dec|apply string_dec]. Defined.
Definition store_dec : ∀ b b' : store, {b = b'} + {b ≠ b'} := list_eq_dec kind_dec.
Definition up_dec (u u' : up) : {u = u'} + {u ≠ u'}.
Proof. decide equality; [apply kind_dec|apply Nat.eq_dec]. Defined.
Definition ups_dec : ∀ us us' : list up, {us = us'} + {us ≠ us'} := list_eq_dec up_dec.

(** The kind [k] describes each value that [k'] describes. The same test for stores. *)
Definition wide1 (k k' : kind) : bool :=
  match k with KT => true | _ => if kind_dec k k' then true else false end.
Fixpoint wide (b b' : store) : bool :=
  match b, b' with
  | [], _ => true | k :: b, k' :: b' => wide1 k k' && wide b b' | _, [] => false
  end%bool.
(** The common information of 2 kinds and of 2 stores. The result for stores has the
    cells of the second store. *)
Definition meet (k k' : kind) : option kind :=
  match k, k' with
  | KT, _ => Some k' | _, KT => Some k
  | KC c n, KC c' n' => if String.eqb c c' && Nat.eqb n n' then Some k else None
  end%bool.
Fixpoint meets (b b' : store) : option store :=
  match b, b' with
  | [], _ => Some b' | _, [] => Some []
  | k :: b, k' :: b' => match meet k k', meets b b' with
    | Some k, Some b => Some (k :: b) | _, _ => None end
  end.

Lemma wide1_ok k k' r : wide1 k k' = true → kin k' r → kin k r.
Proof.
  destruct k as [|c i]; [simpl; auto|]. cbn [wide1].
  destruct (kind_dec (KC c i) k') as [<-|]; [auto|discriminate].
Qed.
Lemma wide_ok b b' l : wide b b' = true → pre b' l → pre b l.
Proof.
  revert b' l. induction b as [|k b IH]; intros [|k' b'] [|r l]; simpl; auto; try easy.
  intros [H1 H2]%andb_prop [K P]. split; [eapply wide1_ok; eauto|eauto].
Qed.
Lemma meet_ok k k' r : kin k r → kin k' r → ∃ k2, meet k k' = Some k2 ∧ kin k2 r.
Proof.
  destruct k as [|c n], k' as [|c' n']; simpl; eauto.
  intros (vs & -> & <-) (vs' & E & <-). injection E as <- <-.
  rewrite String.eqb_refl, Nat.eqb_refl. simpl. eexists. split; [reflexivity|].
  exists vs. auto.
Qed.
Lemma meets_ok b b' l : pre b l → pre b' l →
  ∃ b2, meets b b' = Some b2 ∧ pre b2 l ∧ List.length b2 = List.length b'.
Proof.
  revert b' l. induction b as [|k b IH]; intros [|k' b'] [|r l]; simpl; eauto; try easy.
  intros [K P] [K' P']. destruct (IH _ _ P P') as (b2 & -> & P2 & L).
  destruct (meet_ok _ _ _ K K') as (k2 & -> & K2). exists (k2 :: b2).
  simpl. auto.
Qed.
Lemma pre_len b l : pre b l → List.length b ≤ List.length l.
Proof.
  revert l. induction b as [|k b IH]; intros [|r l]; simpl; try easy; [lia|].
  intros [_ H]. apply IH in H. lia.
Qed.
(** The kind of a cell describes the value of this cell. *)
Lemma pre_nth b l i r : pre b l → nth_error l i = Some r → kin (nth i b KT) r.
Proof.
  revert l i. induction b as [|k b IH]; intros [|r1 l] [|i]; simpl; try easy.
  - intros [H _] [= <-]. exact H.
  - intros [_ H]. apply IH, H.
Qed.
Lemma pre_app b l l' : pre b l → pre b (l ++ l').
Proof. revert l. induction b; intros [|r l]; simpl; try easy. intros []. auto. Qed.
Lemma pre_upd b l i k r : pre b l → kin k r → pre (upd b i k) (upd l i r).
Proof.
  intros P K. revert l i P. induction b as [|k1 b IH]; intros [|r1 l] [|i]; simpl;
    try easy.
  intros []. auto.
Qed.
(** A write to a later cell does not change the shared cells. *)
Lemma pre_out b l i r : pre b l → List.length b ≤ i → pre b (upd l i r).
Proof.
  revert l i. induction b as [|k b IH]; intros [|r1 l] [|i]; simpl; try easy.
  intros [] L. split; auto. apply IH; auto. lia.
Qed.
Lemma pre_any (b : store) (l : list rvl) : List.length b ≤ List.length l →
  pre (map (fun _ => KT) b) l.
Proof.
  revert l. induction b as [|k b IH]; intros [|r l]; simpl; try easy.
  intros L. split; auto. apply IH. lia.
Qed.
Lemma ups_len us : ∀ b, List.length (ups us b) = List.length b.
Proof.
  induction us as [|u us IH]; intros b; [reflexivity|]. simpl. rewrite IH.
  destruct u; simpl; [apply PreemptRel.upd_len|apply length_map].
Qed.

(** ** Contracts *)

(** The writes [us] describe the change from [μ] to [μ'], for each store with at most [n]
    cells. The turn starts no thread. *)
Definition moves (n : nat) (us : list up) (μ μ' : rst) : Prop :=
  (∀ b, List.length b ≤ n → abs b μ → abs (ups us b) μ') ∧ forks μ' = forks μ.
Lemma moves_nil n μ : moves n [] μ μ. Proof. split; auto. Qed.
Lemma moves_app n us us' μ μ1 μ2 : moves n us μ μ1 → moves n us' μ1 μ2 →
  moves n (us ++ us') μ μ2.
Proof.
  intros [H1 F1] [H2 F2]. split; [|congruence]. intros b L A. unfold ups.
  rewrite fold_left_app. apply H2; [change (List.length (ups us b) ≤ n);
    now rewrite ups_len|]. apply H1; auto.
Qed.
(** A turn keeps the number of the shared cells. *)
Lemma moves_len n us μ μ' : moves n us μ μ' → n ≤ List.length (cells μ) →
  n ≤ List.length (cells μ').
Proof.
  intros [H _] L. assert (List.length (repeat KT n) = n) as E by apply repeat_length.
  rewrite <- E at 1. rewrite <- (ups_len us). apply pre_len, H; [lia|].
  clear H. unfold abs. revert L. generalize (cells μ) as l. clear.
  induction n as [|n IH]; intros [|r l] L; simpl in *; auto; [lia|].
  split; auto. apply IH. lia.
Qed.

(** The end of a segment. The function yields and waits at the state [q], or it is done
    with a value of the kind [k]. The end [FNone] says that there is no outcome. *)
Inductive fate := FStop (q : nat) | FDone (k : kind) | FNone.
Record seg := Seg { sg_q : nat; sg_b : store; sg_us : list up; sg_f : fate }.
(** Equality on contracts. *)
Definition seg_dec (s s' : seg) : {s = s'} + {s ≠ s'}.
Proof.
  repeat decide equality; try apply Nat.eq_dec; apply string_dec.
Defined.
Definition segs_dec : ∀ C C' : list seg, {C = C'} + {C ≠ C'} := list_eq_dec seg_dec.

Section good.
  Context (n : nat) (C : list seg).
  (** The contract says something about the state [μ] at the point [q]. *)
  Definition speaks (q : nat) (μ : rst) : Prop :=
    ∃ s, In s C ∧ sg_q s = q ∧ abs (sg_b s) μ.
  (** A segment of the contract describes the turn from [μ] to [μ']. *)
  Definition turns (q : nat) (μ : rst) (f : fate) (μ' : rst) : Prop :=
    ∃ s, In s C ∧ sg_q s = q ∧ abs (sg_b s) μ ∧ sg_f s = f ∧ moves n (sg_us s) μ μ'.
  (** The run [t] from the state [μ] keeps the contract. After a yield, the other threads
      give a state that the contract speaks about. *)
  Fixpoint good (q : nat) (μ : rst) (t : res rvl) : Prop :=
    match t with
    | Fail => True
    | Ok r μ' => ∃ k, turns q μ (FDone k) μ' ∧ kin k r
    | Pause μ' c => ∃ q', turns q μ (FStop q') μ' ∧
        ∀ ν, clean ν → n ≤ List.length (cells ν) → speaks q' ν → good q' ν (c ν)
    end.
End good.

(** The contracts of a function, for the kinds of its argument. *)
Definition spec := list (kind * list seg).
(** The function [f] keeps the contracts [Sp]. The contracts are about the first [n0]
    cells, and the group can have more shared cells. *)
Definition offers (n0 : nat) (Sp : spec) (f : rvl) : Prop :=
  ∀ x e ρ k C a, f = r_clos x e ρ → In (k, C) Sp → kin k a → rwf anyl 0 a →
  ∀ N n μ, n0 ≤ n → n ≤ List.length (cells μ) → rwf_st anyl μ → nx μ = None →
  speaks C 0 μ → good n C 0 μ (rv N e (rcons x (rw_v a) ρ) μ).

(** ** The check of a group *)

(** An action has the store at the start of a turn and the writes of the turn. *)
Definition act := (store * list up)%type.
Definition act_dec (a a' : act) : {a = a'} + {a ≠ a'}.
Proof. decide equality; [apply ups_dec|apply store_dec]. Defined.
Definition act_of (s : seg) : act := (sg_b s, sg_us s).
(** The action applies to each store that can describe the same state. *)
Definition apply (a : act) (b : store) : option store :=
  option_map (ups (snd a)) (meets (fst a) b).
(** A store of the list [Q] is wider than [b]. *)
Definition covs (Q : list store) (b : store) : bool := existsb (fun b' => wide b' b) Q.
(** The contract speaks about each state that [b] describes. *)
Definition speaksb (C : list seg) (q : nat) (b : store) : bool :=
  existsb (fun s => Nat.eqb (sg_q s) q && wide (sg_b s) b)%bool C.

Section group.
  (** The threads have the contracts [Cs]. The table [nth j tabs] has a list of stores for
      each point of thread [j]. [okv j] is the property of the result of thread [j]. The
      first thread is done, so its contract is empty. *)
  Context (n : nat) (Cs : list (list seg)) (tabs : list (list (list store))).
  Context (okv : nat → kind → bool).
  (** The actions of thread [j], and the actions of the other threads. *)
  Definition acts (j : nat) : list act := nodup act_dec (map act_of (nth j Cs [])).
  Definition others (j : nat) : list act :=
    flat_map (fun i => if Nat.eqb i j then [] else acts i) (List.seq 0 (List.length Cs)).
  (** The list [Q] is closed under the actions in [A]. *)
  Definition closed (A : list act) (Q : list store) : bool :=
    forallb (fun b => Nat.leb (List.length b) n && forallb (fun a =>
      match apply a b with Some b' => covs Q b' | None => true end) A)%bool Q.
  (** The table of thread [j] is closed under the actions of the other threads. The
      contract speaks about each store of the table, and its segments stay in the
      table. *)
  Definition thread_chk (b0 : store) (j : nat) : bool :=
    let C := nth j Cs [] in let tab := nth j tabs [] in
    (covs (nth 0 tab []) b0 && forallb (closed (others j)) tab &&
     forallb (fun q => forallb (speaksb C q) (nth q tab []))
       (List.seq 0 (List.length tab)) &&
     forallb (fun s => forallb (fun b => match apply (act_of s) b with
       | None => true
       | Some b' => match sg_f s with
         | FStop q => covs (nth q tab []) b' | FDone k => okv j k | FNone => true end
       end) (nth (sg_q s) tab [])) C)%bool.
  (** The check for the start store [b0] and the list [Q] of the stores of all states. *)
  Definition group_chk (b0 : store) (Q : list store) : bool :=
    (forallb (thread_chk b0) (tl (List.seq 0 (List.length Cs))) && covs Q b0 &&
     closed (flat_map acts (List.seq 0 (List.length Cs))) Q)%bool.

  (** Some store of [Q] describes [μ]. *)
  Definition holds (Q : list store) (μ : rst) : Prop := ∃ b, In b Q ∧ abs b μ.
  Lemma covs_ok Q b μ : covs Q b = true → abs b μ → holds Q μ.
  Proof.
    intros (b' & I & W)%existsb_exists A. exists b'. split; auto. eapply wide_ok; eauto.
  Qed.
  (** The action [a] describes the turn from [μ] to [μ']. *)
  Definition does (a : act) (μ μ' : rst) : Prop :=
    abs (fst a) μ ∧ moves n (snd a) μ μ'.
  Lemma does_ok a b μ μ' : does a μ μ' → List.length b ≤ n → abs b μ →
    ∃ b', apply a b = Some b' ∧ abs b' μ'.
  Proof.
    intros [A [M _]] L B. destruct (meets_ok _ _ _ A B) as (b2 & E & P & L2).
    unfold apply. rewrite E. simpl. eexists. split; [reflexivity|]. apply M; auto. lia.
  Qed.
  Lemma closed_ok A Q a μ μ' : closed A Q = true → In a A → does a μ μ' → holds Q μ →
    holds Q μ'.
  Proof.
    intros H Ia D (b & Ib & B). unfold closed in H. rewrite forallb_forall in H.
    apply H in Ib as [L H1]%andb_prop. apply Nat.leb_le in L.
    destruct (does_ok _ _ _ _ D L B) as (b' & E & B').
    rewrite forallb_forall in H1. specialize (H1 _ Ia). rewrite E in H1.
    eapply covs_ok; eauto.
  Qed.
  Lemma others_ok i j a : i ≠ j → In a (acts i) → In a (others j).
  Proof.
    intros N I. apply in_flat_map. exists i. split.
    - apply in_seq. split; [lia|]. destruct (Nat.lt_ge_cases i (List.length Cs)); auto.
      unfold acts in I. rewrite nth_overflow in I by auto. destruct I.
    - destruct (Nat.eqb_spec i j); [contradiction|exact I].
  Qed.
  Lemma speaksb_ok C q b μ : speaksb C q b = true → abs b μ → speaks C q μ.
  Proof.
    intros (s & I & [E W]%andb_prop)%existsb_exists A. apply Nat.eqb_eq in E.
    exists s. repeat split; auto. eapply wide_ok; eauto.
  Qed.

  (** The run uses the fuel [N]. The threads have the functions [fs]. *)
  Context (N : nat) (fs : list rvl).
  (** The property of the result of thread [j]. *)
  Definition post (j : nat) (v : rvl) : Prop := ∃ k, okv j k = true ∧ kin k v.
  (** Thread [j] waits at the point [q] and continues with [c]. The state [μ] is in the
      table. *)
  Definition waits (j : nat) (μ : rst) (c : rst → res rvl) : Prop :=
    (0 < j ∧ j < List.length fs) ∧ ∃ q, holds (nth q (nth j tabs []) []) μ ∧ ∀ ν,
      clean ν →
      n ≤ List.length (cells ν) → speaks (nth j Cs []) q ν →
        good n (nth j Cs []) q ν (c ν).
  Definition thread_ok (μ : rst) (j : nat) (t : rthread) : Prop :=
    match t with
    | rstart => ∀ f, nth_error fs j = Some f → waits j μ (rcall N f)
    | rlive c => waits j μ c | rdone v => j = 0 ∨ post j v
    end.
  (** The invariant of a run. The list [q] has the threads in the form with scripts. *)
  Definition run_ok (c : rst * list rthread) : Prop :=
    clean (fst c) ∧ n ≤ List.length (cells (fst c)) ∧ forks (fst c) = fs ∧
    (∃ q, Forall2 (Rt N) (snd c) q) ∧ ∀ j, thread_ok (fst c) j (nth j (snd c) rstart).

  Context (b0 : store) (Ck : ∀ j, 0 < j ∧ j < List.length fs → thread_chk b0 j = true).
  (** 1 turn of a thread that waits has an action, and the thread stays in its table. *)
  Lemma wait_ok j μ c : clean μ → n ≤ List.length (cells μ) → waits j μ c →
    match c μ with
    | Fail => True
    | Ok v μ' => post j v ∧ forks μ' = forks μ ∧ ∃ a, In a (acts j) ∧ does a μ μ'
    | Pause μ' c' => waits j μ' c' ∧ forks μ' = forks μ ∧
        ∃ a, In a (acts j) ∧ does a μ μ'
    end.
  Proof.
    intros Hμ Ln (Lj & q & (b & Ib & B) & G). pose proof (Ck j Lj) as K.
    unfold thread_chk in K.
    apply andb_prop in K as [K K4]. apply andb_prop in K as [K K3].
    apply andb_prop in K as [_ K2].
    rewrite forallb_forall in K2, K3, K4.
    assert (q < List.length (nth j tabs [])) as Lq.
    { destruct (Nat.lt_ge_cases q (List.length (nth j tabs []))); auto.
      rewrite nth_overflow in Ib by auto. destruct Ib. }
    assert (speaks (nth j Cs []) q μ) as Sp.
    { specialize (K3 q). rewrite forallb_forall in K3. eapply speaksb_ok; [|exact B].
      apply K3; [apply in_seq; lia|exact Ib]. }
    specialize (G μ Hμ Ln Sp).
    assert (List.length b ≤ n) as Lb.
    { specialize (K2 _ (nth_In _ []
      Lq)). unfold closed in K2. rewrite forallb_forall in K2.
      apply K2 in Ib as [L _]%andb_prop. now apply Nat.leb_le in L. }
    assert (∀ f μ', turns n (nth j Cs []) q μ f μ' →
      forks μ' = forks μ ∧ (∃ a, In a (acts j) ∧ does a μ μ') ∧
      match f with
      | FStop q' => holds (nth q' (nth j tabs []) []) μ' | FDone k => okv j k = true
      | FNone => True end) as T.
    { intros f μ' (s & Is & Eq & A & Ef & M). split; [apply M|].
      assert (does (act_of s) μ μ') as D by (split; auto).
      split; [exists (act_of s); split; auto; now apply nodup_In, in_map|].
      specialize (K4 _ Is). rewrite Eq, forallb_forall in K4. specialize (K4 _ Ib).
      destruct (does_ok _ _ _ _ D Lb B) as (b' & E & B'). rewrite E, Ef in K4.
      destruct f; auto. eapply covs_ok; eauto. }
    destruct (c μ) as [|v μ'|μ' c']; auto; simpl in G.
    - destruct G as (k & Tu & Kv). destruct (T _ _ Tu) as (F & D & O). split; auto.
      exists k. auto.
    - destruct G as (q' & Tu & Gd). destruct (T _ _ Tu) as (F & D & O). split; auto.
      split; auto. exists q'. auto.
  Qed.
  (** The action of another thread keeps the table of a thread that waits. *)
  Lemma wait_other i j a μ μ' c : i ≠ j → In a (acts i) → does a μ μ' → waits j μ c →
    waits j μ' c.
  Proof.
    intros N1 Ia D (L & q & H1 & H2). split; auto. exists q. split; auto.
    pose proof (Ck j L) as K. unfold thread_chk in K.
    apply andb_prop in K as [K _]. apply andb_prop in K as [K _].
    apply andb_prop in K as [_ K]. rewrite forallb_forall in K.
    destruct (Nat.lt_ge_cases q (List.length (nth j tabs []))) as [Lq|Lq].
    - eapply closed_ok; [apply K, nth_In, Lq|eapply others_ok; eauto|exact D|exact H1].
    - rewrite nth_overflow in H1 by auto. destruct H1 as (b & [] & _).
  Qed.

  (** 1 turn keeps the invariant, and it has an action. *)
  Lemma turn_ok i c c' : run_ok c → rstep N i c = Some c' → run_ok c' ∧
    ∃ a, In a (acts i) ∧ does a (fst c) (fst c').
  Proof.
    destruct c as [μ p]. intros (Hμ & Ln & Hf & (q & Hq) & Ht) E. cbn [fst snd] in *.
    pose proof (step_mid N i μ p q Hμ Hq) as X. rewrite E in X.
    destruct c' as [μ' p']. destruct (mstep N i (μ, q)) as [[μ1 q']|]; [|contradiction].
    destruct X as (<- & Hμ' & Hq'). cbn [fst snd].
    assert (∃ c t, waits i μ c ∧ p' = put_th rstart p i t ∧
      match c μ with
      | Fail => False | Ok v μ2 => μ' = μ2 ∧ t = rdone v
      | Pause μ2 c2 => μ' = μ2 ∧ t = rlive c2 end) as (c & t & W & -> & Ec).
    { unfold rstep in E. pose proof (Ht i) as Hi.
      destruct (nth i p rstart) as [|c|v]; [|exists c|discriminate].
      - destruct (nth_error (forks μ) i) as [f|] eqn:Ef; [|discriminate].
        cbn [option_map] in E. rewrite Hf in Ef. exists (rcall N f).
        destruct (rcall N f μ) as [|v μ2|μ2 c2]; [discriminate|exists (rdone v)|
          exists (rlive c2)]; injection E as <- <-; auto.
      - destruct (c μ) as [|v μ2|μ2 c2]; [discriminate|exists (rdone v)|
          exists (rlive c2)]; injection E as <- <-; auto. }
    pose proof (wait_ok i μ c Hμ Ln W) as Y.
    assert (thread_ok μ' i t ∧ forks μ' = forks μ ∧ ∃ a, In a (acts i) ∧ does a μ μ')
      as (T & F & a & Ia & D).
    { destruct (c μ) as [|v μ2|μ2 c2]; [contradiction| |]; destruct Ec as [-> ->];
        destruct Y as (Y1 & Y2 & Y3); split; simpl; auto. }
    split; [|eauto]. split; [exact Hμ'|]. split;
      [exact (moves_len _ _ _ _ (proj2 D) Ln)|].
    split; [cbn [fst]; congruence|]. split; [eauto|]. cbn [fst snd]. intros j.
    rewrite nth_put. destruct (Nat.eqb_spec j i) as [->|Nj]; auto. specialize (Ht j).
    destruct (nth j p rstart); simpl in *; eauto using wait_other.
  Qed.

  (** The theorem for a list [Q] that is closed under all actions. *)
  Lemma runs_ok Q : closed (flat_map acts (List.seq 0 (List.length Cs))) Q = true →
    ∀ π c c', run_ok c → holds Q (fst c) → rexec N π c = Some c' →
    run_ok c' ∧ holds Q (fst c').
  Proof.
    intros HQ. induction π as [|i π IH]; intros c c' Hc H E; cbn [rexec] in E.
    - injection E as <-. auto.
    - destruct (rstep N i c) as [c1|] eqn:E1; [|discriminate].
      destruct (turn_ok i c c1 Hc E1) as (Hc1 & a & Ia & D).
      apply (IH c1 c'); auto. eapply closed_ok; eauto. apply in_flat_map. exists i.
      split; auto. apply in_seq. split; [lia|].
      destruct (Nat.lt_ge_cases i (List.length Cs)); auto.
      unfold acts in Ia. rewrite nth_overflow in Ia by auto. destruct Ia.
  Qed.
End group.

(** The run of a group from the state [μ0], where the first thread is done. Each thread
    keeps its contract, and the check holds for a store of [μ0]. Then each state of each
    schedule is in [Q], and the result of each thread has its property. *)
Theorem group_ok Cs tabs okv b0 Q N π μ0 v0 μ p :
  group_chk (List.length b0) Cs tabs okv b0 Q = true → clean μ0 → abs b0 μ0 →
  List.length (forks μ0) ≤ List.length Cs →
  (∀ j f ν, nth_error (forks μ0) (S j) = Some f → clean ν →
    List.length b0 ≤ List.length (cells ν) → speaks (nth (S j) Cs []) 0 ν →
    good (List.length b0) (nth (S j) Cs []) 0 ν (rcall N f ν)) →
  rexec N π (μ0, [rdone v0]) = Some (μ, p) →
  holds Q μ ∧ ∀ j v, nth (S j) p rstart = rdone v → post okv (S j) v.
Proof.
  intros K Hμ A L HC E. unfold group_chk in K.
  apply andb_prop in K as [K K3]. apply andb_prop in K as [K1 K2].
  assert (∀ j, 0 < j ∧ j < List.length (forks μ0) →
    thread_chk (List.length b0) Cs tabs okv b0 j = true) as Ck.
  { intros j Lj. rewrite forallb_forall in K1. apply K1.
    destruct Cs as [|C0 Cs']; simpl in *; [lia|]. apply in_seq. lia. }
  destruct (runs_ok (List.length b0) Cs tabs okv N (forks μ0) b0 Ck Q K3 π (μ0,
    [rdone v0])
    (μ, p)) as [(_ & _ & _ & _ & R) H]; auto.
  - split; [exact Hμ|]. split; [apply pre_len, A|]. split; [reflexivity|].
    split; [exists [mdone v0]; repeat constructor|]. cbn [fst snd].
    intros [|j]; simpl; auto.
    replace (match j with 0 | _ => rstart end) with rstart by now destruct j.
    intros f Ef. assert (0 < S j ∧ S j < List.length (forks μ0)) as Lj.
    { split; [lia|]. apply nth_error_Some. congruence. }
    split; auto. exists 0. split; [|intros ν; apply HC, Ef].
    specialize (Ck _ Lj). unfold thread_chk in Ck.
    apply andb_prop in Ck as [Ck _]. apply andb_prop in Ck as [Ck _].
    apply andb_prop in Ck as [Ck _]. eapply covs_ok; eauto.
  - eapply covs_ok; eauto.
  - split; [exact H|]. intros j v Ej. specialize (R (S j)). cbn [snd] in R.
    rewrite Ej in R. destruct R as [R|R]; [discriminate|exact R].
Qed.
