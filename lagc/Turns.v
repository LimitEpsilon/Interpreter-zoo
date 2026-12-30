(** * The step of a configuration is 1 turn

    This file relates a configuration of the source program to a state of the interpreter
    with all its threads. A step of the configuration is 1 turn of the interpreter, and
    the relation stays true.

    ** Main definitions

    - [exact cds P]: the list [P] has the threads that can run, with their code. The list
      [cds] has all threads, and a thread that is done has no code.
    - [fits b N μ cds p]: the threads [p] of the interpreter have the codes [cds], and
      they have at least [b] units of fuel.
    - [ghost]: the number of the thread of each active part, and of each call without a
      start.
    - [gnext i l c c' g]: these numbers after the step [l] of the thread [i] from [c] to
      [c'].
    - [matches g l i]: the step [l] is a turn of the thread [i].
    - [unstarted μ p]: the state [μ] has a thread for the call [p], and this thread did
      not run.
    - [sim θ c g μ cds]: the relation between a configuration and a state of the
      interpreter.

    ** Main results

    - [turn_ok]: the interpreter does each turn that ends, with sufficient fuel.
    - [sim_run]: the step of an active part is possible. It is a turn of its thread, and
      the relation stays true. This needs no condition on the methods.
    - [sim_start]: the same for the start of a method.
    - [sim_step]: these 2 results together.

    ** Notes

    - The function [gnext] computes the numbers of the threads from the configurations
      only. So the schedule for an infinite run is a function of the labels. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia Permutation.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel.
From State Require PreemptAdequacy.
From Lagc Require Import Source Translate Run Expr Methods Relate Step Pool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation len := List.length.

(** ** The threads of a run *)

(** The list [P] has each thread that can run, with its code. *)
Record exact (cds : list (option cd)) (P : list (nat * cd)) : Prop := {
  ex_nd : NoDup (map fst P);
  ex_in : ∀ i c, In (i, c) P ↔ nth_error cds i = Some (Some c) }.
(** The order of the threads has no effect. *)
Lemma exact_perm cds P P' : Permutation P P' → exact cds P → exact cds P'.
Proof.
  intros H [N E]. split.
  - eapply Permutation_NoDup; [|exact N]. apply Permutation_map, H.
  - intros i c. rewrite <- E. split; apply Permutation_in; auto using Permutation_sym.
Qed.
(** The threads [L] with the numbers from [n]. *)
Definition from (n : nat) (L : list cd) : list (nat * cd) := combine (seq n (len L)) L.
(** The elements of this list. *)
Lemma from_in L : ∀ n i c, In (i, c) (from n L) ↔ n ≤ i ∧ nth_error L (i - n) = Some c.
Proof.
  unfold from. induction L as [|b L IH]; intros n i c; simpl.
  - split; [contradiction|]. intros [_ H]. destruct (i - n); discriminate.
  - rewrite IH. split.
    + intros [[= <- <-]|[H1 H2]]; [split; [lia|]; rewrite Nat.sub_diag; reflexivity|].
      split; [lia|]. replace (i - n) with (S (i - S n)) by lia. exact H2.
    + intros [H1 H2]. destruct (Nat.eq_dec i n) as [->|N].
      * left. rewrite Nat.sub_diag in H2. injection H2 as ->. reflexivity.
      * right. split; [lia|]. replace (i - n) with (S (i - S n)) in H2 by lia. exact H2.
Qed.
Lemma from_fst L n : map fst (from n L) = seq n (len L).
Proof.
  unfold from. revert n. induction L as [|b L IH]; intros n; simpl; f_equal; auto.
Qed.
Lemma from_app L1 L2 n : from n (L1 ++ L2) = from n L1 ++ from (n + len L1) L2.
Proof.
  unfold from. revert n. induction L1 as [|b L1 IH]; intros n; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH, Nat.add_succ_comm. reflexivity.
Qed.
(** The parts of pairs of calls and threads. *)
Lemma from_calls {A} L : ∀ n (l : list A), len l = len L →
  map fst (combine l (from n L)) = l ∧ map snd (combine l (from n L)) = from n L ∧
  map (fun p => (fst p, fst (snd p))) (combine l (from n L)) = combine l (seq n (len L)).
Proof.
  unfold from. induction L as [|b L IH]; intros n [|a l] E; simpl in *; try lia; auto.
  destruct (IH (S n) l) as (E1 & E2 & E3); [lia|]. rewrite E1, E2, E3. auto.
Qed.
(** The 2 orders of the threads that a turn starts. *)
Lemma ids_perm L : ∀ n, Permutation (ids n L) (from n L).
Proof.
  unfold from. induction L as [|b L IH]; intros n; simpl; [constructor|].
  eapply Permutation_trans; [apply Permutation_app_comm|]. simpl. constructor. apply IH.
Qed.
(** An order of the threads. *)
Lemma shuffle {A} (a b c d e l l' : list A) : Permutation l l' →
  Permutation (a ++ ((b ++ c) ++ d) ++ (e ++ l')) ((b ++ (a ++ l) ++ c) ++ d ++ e).
Proof.
  intros H. rewrite <- !app_assoc.
  eapply Permutation_trans; [apply Permutation_app_swap_app|]. apply Permutation_app_head.
  apply Permutation_app_head.
  eapply Permutation_trans; [|apply Permutation_app_tail, Permutation_sym, H].
  replace (c ++ d ++ e ++ l') with ((c ++ d ++ e) ++ l') by (rewrite <- !app_assoc; auto).
  apply Permutation_app_comm.
Qed.
(** The threads after a turn of the thread [i]. *)
Lemma exact_step (cds : list (option cd)) i (c : cd) w L P : exact cds ((i, c) :: P) →
  exact (upd cds i w ++ map Some L) (self_ i w ++ P ++ from (len cds) L).
Proof.
  intros [N E]. simpl in N. inversion N as [|? ? Ni N']; subst.
  assert (nth_error cds i = Some (Some c)) as Ei by (apply E; left; auto).
  assert (i < len cds) as Li by (apply nth_error_Some; congruence).
  assert (∀ k b, In (k, b) P → k ≠ i ∧ nth_error cds k = Some (Some b)) as EP.
  { intros k b H. split; [|apply E; right; exact H]. intros ->.
    apply Ni, in_map_iff. exists (i, b). auto. }
  split.
  - rewrite !map_app, from_fst. apply NoDup_app.
    + unfold self_. destruct w; simpl; repeat constructor. auto.
    + apply NoDup_app; [exact N'|apply seq_NoDup|]. intros k Hk Hs.
      apply in_map_iff in Hk as ([k' b] & <- & Hk). apply EP in Hk as [_ Hk].
      apply in_seq in Hs. simpl in Hs.
      assert (k' < len cds) by (apply nth_error_Some; congruence). lia.
    + intros k Hk. assert (k = i) as ->.
      { unfold self_ in Hk. destruct w; simpl in Hk; intuition congruence. }
      intros H. apply in_app_or in H as [H|H]; [contradiction|]. apply in_seq in H. lia.
  - intros k b. rewrite !in_app_iff, from_in.
    destruct (lt_dec k (len cds)) as [Lk|Lk].
    + rewrite nth_error_app1 by (rewrite upd_len; exact Lk).
      destruct (Nat.eq_dec i k) as [<-|Nk].
      * rewrite upd_eq by exact Li. unfold self_. split.
        -- intros [H|[H|[H _]]]; [|apply EP in H as [[] _]; auto|lia].
           destruct w; simpl in H; [|contradiction]. destruct H as [[= <-]|[]]. auto.
        -- intros [= ->]. left. simpl. auto.
      * rewrite upd_ne by exact Nk. rewrite <- E. unfold self_. split.
        -- intros [H|[H|[H _]]]; [|right; exact H|lia].
           destruct w; simpl in H; [|contradiction]. destruct H as [[= -> _]|[]].
           congruence.
        -- intros [[= -> _]|H]; [congruence|auto].
    + rewrite nth_error_app2 by (rewrite upd_len; lia). rewrite upd_len, nth_error_map.
      split.
      * intros [H|[H|[_ H]]].
        -- unfold self_ in H. destruct w; simpl in H; [|contradiction].
           destruct H as [[= -> _]|[]]. lia.
        -- apply EP in H as [_ H]. exfalso. apply Lk, nth_error_Some. congruence.
        -- rewrite H. reflexivity.
      * intros H. right. right. split; [lia|]. destruct (nth_error L _); simpl in H;
          congruence.
Qed.

(** ** The runs of the interpreter *)

(** Thread number [i] continues with the code [c]. The fuel is at least [b]. *)
Definition ready (b N : nat) (μ : rst) (p : list rthread) (i : nat) (c : cd) : Prop :=
  match nth i p rstart with
  | rstart => nth_error (forks μ) i = Some (clo c)
  | rlive k => ∃ n, b ≤ n ∧ ∀ μ1, k μ1 = rv n (fst c) (up (snd c)) μ1 | rdone _ => False
  end.
(** The threads [p] of the interpreter agree with the codes [cds]. *)
Record fits (b N : nat) (μ : rst) (cds : list (option cd)) (p : list rthread) : Prop := {
  ft_fuel : b ≤ N;
  ft_len : len cds = len (forks μ);
  ft_th : ∀ i, match nth_error cds i with
    | Some (Some c) => ready b N μ p i c | Some None => ∃ v, nth i p rstart = rdone v
    | None => nth i p rstart = rstart end }.
(** A turn that ends is a turn of the interpreter, with sufficient fuel. For each [b], the
    fuel after the turn is at least [b] when the fuel before the turn is at least [b0]. *)
Lemma turn_ok (cds : list (option cd)) i (c : cd) w L μ μ' : nth_error cds i = Some
  (Some c) →
  fin (fst c) (up (snd c)) μ μ' w → forks μ' = forks μ ++ map clo L →
  ∀ b, ∃ b0, ∀ N p, fits b0 N μ cds p → ∃ p', rstep N i (μ, p) = Some (μ', p') ∧
    fits b N μ' (upd cds i w ++ map Some L) p'.
Proof.
  intros Ei F Fk b.
  assert (∃ d, ∀ n, d ≤ n → ∃ t, (∃ n', n ≤ n' + d ∧ match w with
    | None => ∃ v, t = rdone v ∧ rv n (fst c) (up (snd c)) μ = Ok v μ'
    | Some c' => ∃ k, t = rlive k ∧ rv n (fst c) (up (snd c)) μ = Pause μ' k ∧
        ∀ μ1, k μ1 = rv n' (fst c') (up (snd c')) μ1
    end)) as [d D].
  { destruct w as [c'|]; simpl in F.
    - destruct F as [d D]. exists d. intros n Ln.
      destruct (D n Ln) as (n' & k & ? & ? & ?).
      exists (rlive k), n'. split; auto. exists k. auto.
    - destruct F as (v & d & D). exists d. intros n Ln. exists (rdone v), n.
      split; [lia|]. exists v. auto. }
  exists (b + d). intros N p [Hb Hl Ht]. pose proof (Ht i) as Hi. rewrite Ei in Hi.
  assert (∃ k n, b + d ≤ n ∧ rstep N i (μ, p) = match k μ with
    | Fail => None | Ok v μ' => Some (μ', put_th rstart p i (rdone v))
    | Pause μ' k => Some (μ', put_th rstart p i (rlive k)) end ∧
    k μ = rv n (fst c) (up (snd c)) μ) as (k & n & Ln & -> & Ek).
  { unfold ready in Hi. unfold rstep.
    destruct (nth i p rstart) as [|k|v]; [| |contradiction].
    - rewrite Hi. exists (rcall N (clo c)), N. split; [exact Hb|]. split; reflexivity.
    - destruct Hi as (n & Ln & Hk). exists k, n. split; [exact Ln|]. split; auto. }
  destruct (D n ltac:(lia)) as (t & n' & Ln' & T). exists (put_th rstart p i t). split.
  { rewrite Ek.
  destruct w; [destruct T as (k' & -> & -> & _)|destruct T as (v & -> & ->)];
      reflexivity. }
  assert (i < len cds) as Li by (apply nth_error_Some; congruence).
  split; [lia|rewrite length_app, upd_len, Fk, length_app, !length_map; lia|].
  intros j. unfold ready. rewrite PreemptAdequacy.nth_put.
  destruct (lt_dec j (len cds)) as [Lj|Lj].
  - rewrite nth_error_app1 by (rewrite upd_len; exact Lj).
    destruct (Nat.eqb_spec j i) as [->|N1].
    + rewrite upd_eq by exact Li. destruct w as [c'|].
      * destruct T as (k' & -> & _ & Hk'). exists n'. split; [lia|exact Hk'].
      * destruct T as (v & -> & _). eauto.
    + rewrite upd_ne by auto. specialize (Ht j).
      destruct (nth_error cds j) as [[c'|]|] eqn:E; [|exact Ht|exact Ht].
      unfold ready in Ht. destruct (nth j p rstart) as [|k'|v]; auto.
      * rewrite Fk. rewrite nth_error_app1; [exact Ht|]. rewrite <- Hl. exact Lj.
      * destruct Ht as (n1 & L1 & H1). exists n1. split; [lia|exact H1].
  - rewrite nth_error_app2 by (rewrite upd_len; lia). rewrite upd_len, nth_error_map.
    destruct (Nat.eqb_spec j i) as [->|N1]; [lia|]. specialize (Ht j).
    rewrite (proj2 (nth_error_None cds j)) in Ht by lia. rewrite Ht.
    destruct (nth_error L (j - len cds)) as [c'|] eqn:E; simpl; [|reflexivity].
    rewrite Fk, nth_error_app2, nth_error_map by lia. rewrite <- Hl, E. reflexivity.
Qed.

(** The parts of a list before and after an element. *)
Lemma mid_list {A} (l : list A) a l' : firstn (len l) (l ++ a :: l') = l ∧
  skipn (S (len l)) (l ++ a :: l') = l'.
Proof. induction l as [|b l [H1 H2]]; split; simpl in *; congruence. Qed.

(** ** The threads of a configuration *)

(** The numbers of the threads:

    - [gi]: the thread of each active part of the pool, in their order.
    - [gc]: the thread of each call without a start.
    - [gn]: the number of threads. *)
Record ghost := { gi : list nat; gc : list ((mname * nat) * nat); gn : nat }.
(** Remove the call of the thread [i]. *)
Fixpoint drop (i : nat) (l : list ((mname * nat) * nat)) : list ((mname * nat) * nat) :=
  match l with [] => [] | p :: l => if Nat.eqb (snd p) i then l else p :: drop i l end.
(** The threads after the step [l] of the thread [i], from [c] to [c']. *)
Definition gnext (i : nat) (l : label) (c c' : config) (g : ghost) : ghost :=
  match l with
  | Run j =>
    let ev := skipn (len (calls (fst c))) (calls (fst c')) in let n := gn g + len ev in
    let new := match S (width (snd c')) - width (snd c) with
      | 0 => [] | S r => i :: rev (seq n r) end in
    {| gi := firstn j (gi g) ++ new ++ skipn (S j) (gi g);
       gc := gc g ++ combine ev (seq (gn g) (len ev)); gn := n + pred (len new) |}
  | Start _ _ _ =>
    let r := pred (width (snd c') - width (snd c)) in
    {| gi := gi g ++ i :: rev (seq (gn g) r); gc := drop i (gc g); gn := gn g + r |}
  end.
(** The step [l] is a turn of the thread [i]. *)
Definition matches (g : ghost) (l : label) (i : nat) : Prop :=
  match l with
  | Run j => nth_error (gi g) j = Some i | Start m v _ => In ((m, v), i) (gc g)
  end.

(** Remove a call from the middle of a list. *)
Lemma drop_mid p i l1 l2 : ¬ In i (map snd l1) → drop i (l1 ++ (p, i) :: l2) = l1 ++ l2.
Proof.
  induction l1 as [|[q k] l1 IH]; simpl; intros H; [rewrite Nat.eqb_refl; auto|].
  destruct (Nat.eqb_spec k i) as [->|N]; [exfalso; auto|]. f_equal. auto.
Qed.
Section sim.
  Context (M : table) (vM : rvl) (θ0 : names).

  (** The thread for a call without a start. The state has its function. *)
  Definition unstarted (μ : rst) (p : (mname * nat) * (nat * cd)) : Prop :=
    pend M vM (fst p) (snd (snd p)) ∧
    nth_error (forks μ) (fst (snd p)) = Some (clo (snd (snd p))).
  Lemma unstarted_ext μ μ' L C : forks μ' = forks μ ++ L → Forall (unstarted μ) C →
    Forall (unstarted μ') C.
  Proof.
    intros E. apply Forall_impl. intros p [H1 H2]. split; [exact H1|]. rewrite E.
    rewrite nth_error_app1; [exact H2|]. apply nth_error_Some. congruence.
  Qed.
  Lemma unstarted_new μ l L2 Lc : Forall2 (pend M vM) l Lc →
    ∀ F, forks μ = F ++ map clo (Lc ++ L2) →
      Forall (unstarted μ) (combine l (from (len F) Lc)).
  Proof.
    induction 1 as [|p c l Lc H _ IH]; intros F E; simpl; [constructor|]. constructor.
    - split; [exact H|]. simpl. rewrite E, nth_error_app2, Nat.sub_diag by lia.
      reflexivity.
    - specialize (IH (F ++ [clo c])). rewrite length_app, Nat.add_comm in IH. apply IH.
      rewrite <- app_assoc. exact E.
  Qed.

  (** The configuration [c] agrees with the state [μ]. The threads that can run are the
      active parts of the pool and the calls without a start. *)
  Record sim (θ : names) (c : config) (g : ghost) (μ : rst) (cds : list (option cd)) :
    Prop := {
    si_ex : ∃ I J C,
      agree θ (cur (fst c)) μ ∧ RQ M vM θ (cells μ) (snd c) I J ∧ NoDup J ∧
      (∀ j x, In j J → θ x ≠ Some j) ∧ (∀ x a, θ0 x = Some a → θ x = Some a) ∧
      Forall (unstarted μ) C ∧
      exact cds (I ++ map snd C) ∧
      gi g = map fst I ∧ gc g = map (fun p => (fst p, fst (snd p))) C ∧
      ∀ p, number p (calls (fst c)) = number p (acts (fst c)) + number p (map fst C);
    si_cl : clean μ; si_gn : gn g = len cds; si_len : len cds = len (forks μ) }.

  (** A step of an active part is possible, and it is a turn of its thread. *)
  Lemma sim_run θ c g μ cds j i : sim θ c g μ cds → nth_error (gi g) j = Some i →
    ∃ c' b w μ' L, gstep M (Run j) c = Some c' ∧ nth_error cds i = Some (Some b) ∧
      fin (fst b) (up (snd b)) μ μ' w ∧ forks μ' = forks μ ++ map clo L ∧
      sim θ c' (gnext i (Run j) c c' g) μ' (upd cds i w ++ map Some L).
  Proof.
    destruct c as [sh q].
    intros [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn Ln] Ma.
    simpl fst in *. simpl snd in *.
    rewrite Gi, nth_error_map in Ma.
    destruct (nth_error I j) as [[i' b]|] eqn:Ej; [|discriminate]. injection Ma as ->.
    apply nth_error_split in Ej as (I1 & I2 & -> & <-).
    destruct (step_Q M vM θ (cur sh) μ i b A Cl q _ _ HQ Dj Nd I1 I2 eq_refl)
      as (τ & q' & μ1 & Lc & F1 & F2 & F3).
    destruct F3 as (w & L & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    assert (exact cds ((i, b) :: (I1 ++ I2) ++ map snd C)) as X'.
    { eapply exact_perm; [|exact X]. rewrite <- !app_assoc.
      apply Permutation_sym, Permutation_middle. }
    pose proof (ef_hd _ _ _ _ _ _ _ _ F2) as Hd.
    pose proof (ef_fk _ _ _ _ _ _ _ _ F2) as Fk.
    pose proof (ef_ev _ _ _ _ _ _ _ _ F2) as Ev.
    pose proof (Forall2_length Ev) as Lev.
    exists (chop sh τ, q'), b, w, μ', (Lc ++ L).
    split; [cbn [gstep]; rewrite F1; reflexivity|].
    split; [apply (ex_in _ _ X'); left; auto|]. split; [exact G1|].
    split; [rewrite G4, Fk, map_app, app_assoc; reflexivity|].
    assert (gnext i (Run (len I1)) (sh, q) (chop sh τ, q') g =
      {| gi := map fst (I1 ++ (self_ i w ++ ids (len (forks μ1)) L) ++ I2);
         gc := gc g ++ combine (calls τ) (seq (len cds) (len Lc));
         gn := len cds + len Lc + len L |}) as ->.
    { cbn [gnext fst snd].
    rewrite (calls_chop _ _ _ Hd), skipn_app, skipn_all, Nat.sub_diag.
      rewrite skipn_O, app_nil_l, Lev, Gn.
      assert (len (forks μ1) = len cds + len Lc) as Lf
        by (rewrite Fk, length_app, length_map, Ln; reflexivity).
      assert (match S (width q') - width q with
        | 0 => [] | S r => i :: rev (seq (len cds + len Lc) r) end =
        map fst (self_ i w ++ ids (len (forks μ1)) L)) as En.
      { rewrite <- (RQ_width _ _ _ _ _ _ _ G9), <- (RQ_width _ _ _ _ _ _ _ HQ), Lf.
        rewrite !length_app, ids_len. destruct w as [b'|].
        - match goal with |- match ?x with _ => _ end = _ =>
            replace x with (S (len L)) by
              (change (len (self_ i (Some b'))) with 1; change (len ((i, b) :: I2)) with
                (S (len I2)); lia) end.
          rewrite map_app, ids_fst. reflexivity.
        - rewrite (G2 eq_refl). match goal with |- match ?x with _ => _ end = _ =>
            replace x with 0 by
              (change (len (self_ i None)) with 0; change (len ((i, b) :: I2)) with
                (S (len I2)); change (len (@nil cd)) with 0; lia) end. reflexivity. }
      rewrite En, Gi. destruct (mid_list (map fst I1) i (map fst I2)) as [X1 X2].
      rewrite length_map in X1, X2. rewrite (map_app fst I1 ((i, b) :: I2)).
      change (map fst ((i, b) :: I2)) with (i :: map fst I2). rewrite X1, X2.
      f_equal; [rewrite !map_app; reflexivity|].
      rewrite map_app, length_app, ids_fst, length_rev, length_seq.
      destruct w as [b'|]; simpl; [lia|]. rewrite (G2 eq_refl). simpl. lia. }
    split; [|exact G3|cbn [gn]; rewrite length_app, upd_len, length_map, length_app;
      lia|
      rewrite G4, Fk, !length_app, upd_len, !length_map, length_app; lia].
    exists (I1 ++ (self_ i w ++ ids (len (forks μ1)) L) ++ I2), J',
      (C ++ combine (calls τ) (from (len cds) Lc)).
    cbn [fst snd].
    split.
    { rewrite cur_chop by exact Hd. eapply agree_eq; [apply F2|]. intros x a E.
      apply G6; [eapply agree_lt; [apply F2|exact E]|]. intros Ha. exact (Dj _ _ Ha E).
      }
    split; [exact G9|]. split; [exact G7|]. split.
    { intros j x Hj E. apply G8 in Hj as [Hj|Hj]; [exact (Dj _ _ Hj E)|].
      apply (agree_lt _ _ _ _ _ (ef_ag _ _ _ _ _ _ _ _ F2)) in E. lia. }
    split; [exact Hθ|]. split.
    { assert (forks μ' = forks μ ++ map clo (Lc ++ L)) as Fk'
        by (rewrite G4, Fk, map_app, app_assoc; reflexivity).
      apply Forall_app. split; [eapply unstarted_ext; eauto|]. rewrite Ln.
      eapply unstarted_new; eauto. }
    destruct (from_calls Lc (len cds) (calls τ) Lev) as (P1 & P2 & P3).
    split.
    { eapply exact_perm; [|apply (exact_step _ _ _ w (Lc ++ L) _ X')].
      rewrite map_app, P2, from_app.
      assert (len (forks μ1) = len cds + len Lc) as ->
        by (rewrite Fk, length_app, length_map, Ln; reflexivity).
      apply shuffle, ids_perm. }
    split; [reflexivity|]. split; [cbn [gc]; rewrite Gc, map_app, P3; reflexivity|].
    intros p. rewrite (calls_chop _ _ _ Hd), (acts_chop _ _ _ Hd).
    rewrite (ef_act _ _ _ _ _ _ _ _ F2), app_nil_r, map_app, !number_app, Nu, P1. lia.
  Qed.

  Context (G : list var) (HM : good_table M vM G θ0).
  (** The start of a method is possible, and it is the first turn of its thread. *)
  Lemma sim_start θ c g μ cds m v y i : sim θ c g μ cds → In ((m, v), i) (gc g) →
    cur (fst c) y = None →
    ∃ c' b w μ' L, gstep M (Start m v y) c = Some c' ∧ nth_error cds i = Some (Some b) ∧
      fin (fst b) (up (snd b)) μ μ' w ∧ forks μ' = forks μ ++ map clo L ∧
      sim (bind_name θ y (len (cells μ))) c' (gnext i (Start m v y) c c' g) μ'
        (upd cds i w ++ map Some L).
  Proof.
    destruct c as [sh q].
    intros [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn Ln] Ma Fr.
    simpl fst in *. simpl snd in *.
    rewrite Gc in Ma. apply in_map_iff in Ma as ([p [i' b]] & E & HI). simpl in E.
    injection E as -> ->. apply in_split in HI as (C1 & C2 & ->).
    apply Forall_app in HC as [HC1 HC2]. inversion HC2 as [|? ? [Hp _] HC3]; subst.
    cbn [fst snd] in Hp.
    destruct (meth M m) as [[x s]|] eqn:Em; [|exfalso; apply Hp; exact Em].
    destruct (start_ok M vM G θ0 HM θ (cur sh) μ i b q I J (m, v) y x s A Cl HQ Dj Nd Hθ
      Hp
      Fr Em) as (μ1 & Sub & A' & Fk1 & Lc1 & Dj' & w & L & J' & μ' & G1 & G2 & G3 & G4 &
        G5 &
      G6 & G7 & G8 & G9). cbn [fst snd] in *.
    set (θ' := bind_name θ y (len (cells μ))) in *.
    set (τ := [St (cur sh); InvR m v; St (cur sh); St (put (cur sh) y v)]).
    assert (exact cds ((i, b) :: (I ++ []) ++ map snd (C1 ++ C2))) as X'.
    { eapply exact_perm; [|exact X]. rewrite app_nil_r, !map_app. cbn [map snd].
      rewrite app_assoc. eapply Permutation_trans; [apply Permutation_sym,
        Permutation_middle|]. rewrite <- app_assoc. apply Permutation_refl. }
    exists (chop sh τ, q ++ [ren (rn x y) s]), b, w, μ', L.
    assert (number (m, v) (acts sh) < number (m, v) (calls sh)) as Lt.
    { rewrite Nu. rewrite map_app. cbn [map fst].
      pose proof (proj2 (number_in (m, v) _) (in_elt (m, v) (map fst C1) (map fst C2))).
      lia. }
    split.
    { cbn [gstep]. rewrite Em, Fr, (proj2 (Nat.ltb_lt _ _) Lt). reflexivity. }
    split; [apply (ex_in _ _ X'); left; auto|]. split; [exact G1|].
    split; [rewrite G4, Fk1; reflexivity|].
    pose proof (RQ_width _ _ _ _ _ _ _ G9) as W'.
    pose proof (RQ_width _ _ _ _ _ _ _ HQ) as W.
    assert (∃ b', w = Some b') as [b' ->].
    { destruct w as [b'|]; [eauto|]. rewrite (G2 eq_refl), app_nil_r in W'. simpl in W'.
      rewrite W, width_app in W'. simpl in W'.
      pose proof (leaves_pos (ren (rn x y) s)). lia. }
    assert (gnext i (Start m v y) (sh, q) (chop sh τ, q ++ [ren (rn x y) s]) g =
      {| gi := map fst (I ++ (self_ i (Some b') ++ ids (len (forks μ1)) L) ++ []);
         gc := map (fun p => (fst p, fst (snd p))) (C1 ++ C2);
         gn := len cds + len L |}) as ->.
    { cbn [gnext fst snd].
      assert (pred (width (q ++ [ren (rn x y) s]) - width q) = len L) as ->.
      { rewrite <- W', <- W, !length_app, ids_len.
        change (len (self_ i (Some b'))) with 1. simpl len. lia. }
      rewrite Gi, Gc, Gn, !map_app, ids_fst, Fk1, <- Ln, app_nil_r. f_equal.
      cbn [map fst snd]. apply drop_mid. intros H. apply in_map_iff in H as (p & E & H).
      apply in_map_iff in H as ([p' [k b1]] & <- & H). simpl in E. subst k.
      pose proof (ex_nd _ _ X') as N. simpl in N. inversion N as [|? ? N1 _]; subst.
      apply N1. rewrite app_nil_r, !map_app. apply in_or_app. right. apply in_or_app.
      left.
      apply in_map_iff. exists (i, b1). split; auto. apply in_map_iff.
      exists (p', (i, b1)). auto. }
    split; [|exact G3|cbn [gn]; rewrite length_app, upd_len, length_map; lia|
      rewrite G4, Fk1, !length_app, upd_len, !length_map; lia].
    exists (I ++ (self_ i (Some b') ++ ids (len (forks μ1)) L) ++ []), J', (C1 ++ C2).
    cbn [fst snd]. split.
    { rewrite cur_chop by reflexivity. eapply agree_eq; [exact A'|]. intros z a E.
      apply G6; [eapply agree_lt; [exact A'|exact E]|]. intros Ha. exact (Dj' _ _ Ha E).
      }
    split; [exact G9|]. split; [exact G7|]. split.
    { intros j z Hj E. apply G8 in Hj as [Hj|Hj]; [exact (Dj' _ _ Hj E)|].
      apply (agree_lt _ _ _ _ _ A') in E. lia. }
    split; [auto|]. split.
    { eapply unstarted_ext; [rewrite G4, Fk1; reflexivity|]. apply Forall_app. auto. }
    split.
    { eapply exact_perm; [|apply (exact_step _ _ _ (Some b') L _ X')].
      rewrite Fk1, <- Ln.
      pose proof (shuffle (self_ i (Some b')) I [] (map snd (C1 ++ C2)) []
        (ids (len cds) L) (from (len cds) L) (ids_perm _ _)) as Sh.
      rewrite (app_nil_r (map snd (C1 ++ C2))) in Sh. exact Sh. }
    split; [reflexivity|]. split; [reflexivity|].
    intros p. rewrite (calls_chop (cur sh)), (acts_chop (cur sh)) by reflexivity.
    change (calls τ) with (@nil (mname * nat)). change (acts τ) with [(m, v)].
    specialize (Nu p). rewrite map_app in Nu |- *. cbn [map fst] in Nu.
    change ((m, v) :: map fst C2) with ([(m, v)] ++ map fst C2) in Nu.
    rewrite !number_app in *. simpl (number p []). unfold number at 2. simpl. lia.
  Qed.
  (** A step with a thread is possible, and it is a turn of this thread. *)
  Lemma sim_step θ c g μ cds l i : sim θ c g μ cds → matches g l i →
    match l with Run _ => True | Start _ _ y => cur (fst c) y = None end →
    ∃ c' b w μ' L, gstep M l c = Some c' ∧ nth_error cds i = Some (Some b) ∧
      fin (fst b) (up (snd b)) μ μ' w ∧ forks μ' = forks μ ++ map clo L ∧
      sim (match l with Run _ => θ | Start _ _ y => bind_name θ y (len (cells μ)) end)
        c' (gnext i l c c' g) μ' (upd cds i w ++ map Some L).
  Proof. destruct l; intros H Ma Fr; [apply sim_run|apply sim_start]; auto. Qed.
End sim.
