(** * Aliases

    This file has 2 facts about aliases for the analyses of open terms. The
    semantics delays the comparison of 2 unknown addresses. An analysis can
    split the cases, and it can use that the allocations of a term are
    different cells.

    ** Main definitions

    - [split m a K]: the cases of a read of the cell [a] in the state [m]. Each
      case has a value and the conditions on the addresses.
    - [holds J W c]: the condition [c] is true in the world [W].
    - [own m]: the addresses of the allocations in the history [m].
    - [grows J W m]: no computation in the history [m] makes the store smaller.

    ** Main results

    - [split_exact]: in each world exactly 1 case has true conditions, and its
      value stands for the value of the cell.
    - [own_apart]: 2 addresses of [own m] stand for 2 different cells in each
      world with [grows J W m].
    - [grows_seq]: a history without a yield has this property.

    ** Notes

    - A world can give each state to a thread at a yield, also a state with fewer
      cells. Thus [own_apart] has a condition for the computations in the
      history. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp StandsFor Ops.
From State Require Import Unique Forward.
Import ListNotations.
Local Open Scope string_scope.

(** ** The cases of a read *)

(** A condition on 2 addresses: [Same a b] or [Apart a b]. *)
Inductive cond := Same (a b : vl) | Apart (a b : vl).

(** The cases of a read of the cell [a] in the state [m], under the conditions
    [K]. A write at an address that can alias gives 2 cases. *)
Fixpoint split (m : st) (a : vl) (K : list cond) : list (vl * list cond) :=
  match m with
  | st_mt _ => []
  | st_ans c => [(vl_sh (Deref (st_ans c) a), K)]
  | st_ref m v =>
    let b := new_at m 0 in
    match acmp a b with
    | Some true => [(v, K)] | Some false => split m a K
    | None => (v, Same a b :: K) :: split m a (Apart a b :: K)
    end
  | st_put m b v =>
    match acmp a b with
    | Some true => [(v, K)] | Some false => split m a K
    | None => (v, Same a b :: K) :: split m a (Apart a b :: K)
    end
  | st_flip m | st_fork m _ | st_next m _ => split m a K
  end.

(** The condition [c] is true in the world [W]. *)
Definition holds (J : nat) (W : option (renv * rst)) (c : cond) : Prop :=
  match c with
  | Same a b => ∃ i, Rv J W a (r_ad i) ∧ Rv J W b (r_ad i)
  | Apart a b => ∃ i j, Rv J W a (r_ad i) ∧ Rv J W b (r_ad j) ∧ i ≠ j
  end.

Section split.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J).

  (** 2 opposite conditions are not true together. *)
  Lemma holds_not a b : holds J W (Same a b) → holds J W (Apart a b) → False.
  Proof.
    intros (i & A & B) (i' & j & A' & B' & N).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (R_det J W HW HE)))))) as D.
    pose proof (D _ _ A _ A') as E1. pose proof (D _ _ B _ B') as E2. simpl in E1, E2.
    congruence.
  Qed.

  (** The conditions of a case include the conditions at the start. *)
  Lemma split_incl m a : ∀ K v K', In (v, K') (split m a K) → incl K K'.
  Proof.
    induction m using st_ind1; intros K v' K' H; simpl in H.
    - contradiction.
    - destruct H as [[= <- <-]|[]]. apply incl_refl.
    - destruct (acmp a (new_at m 0)) as [[]|]; [|eauto|].
      + destruct H as [[= <- <-]|[]]. apply incl_refl.
      + destruct H as [[= <- <-]|H]; [apply incl_tl, incl_refl|].
        apply IHm in H. intros x Hx. apply H. right. auto.
    - destruct (acmp a a0) as [[]|]; [|eauto|].
      + destruct H as [[= <- <-]|[]]. apply incl_refl.
      + destruct H as [[= <- <-]|H]; [apply incl_tl, incl_refl|].
        apply IHm in H. intros x Hx. apply H. right. auto.
    - eauto.
    - eauto.
    - eauto.
  Qed.

  (** The step of [split_exact] for 1 write of [v] to [b]. *)
  Lemma split_step m a b v K k j r (P : vl → Prop) :
    Rv J W a (r_ad k) → Rv J W b (r_ad j) → Forall (holds J W) K →
    (k = j → P v ∧ r = true) → (k ≠ j → r = false) →
    (r = false → ∀ K, Forall (holds J W) K →
      ∃ p, In p (split m a K) ∧ Forall (holds J W) (snd p) ∧ P (fst p) ∧
        ∀ q, In q (split m a K) → Forall (holds J W) (snd q) → q = p) →
    let cs := match acmp a b with
      | Some true => [(v, K)] | Some false => split m a K
      | None => (v, Same a b :: K) :: split m a (Apart a b :: K)
      end in
    ∃ p, In p cs ∧ Forall (holds J W) (snd p) ∧ P (fst p) ∧
      ∀ q, In q cs → Forall (holds J W) (snd q) → q = p.
  Proof.
    intros Ha Hb HK H1 H2 IH. pose proof (acmp_R J W HW HE _ _ _ _ Ha Hb) as A.
    destruct (acmp a b) as [[]|]; simpl.
    - symmetry in A. apply Nat.eqb_eq in A. exists (v, K). simpl. repeat split; auto.
      + apply H1; auto.
      + intros q [<-|[]]; auto.
    - symmetry in A. apply Nat.eqb_neq in A. auto.
    - destruct (Nat.eq_dec k j) as [->|N].
      + exists (v, Same a b :: K). simpl.
        assert (holds J W (Same a b)) as S by (exists j; auto).
        repeat split; auto; [apply H1; auto|]. intros q [<-|Hq] Fq; auto. exfalso.
        destruct q as [v' K']. apply split_incl in Hq. rewrite Forall_forall in Fq.
        apply (holds_not a b S). apply Fq, Hq. left. auto.
      + assert (holds J W (Apart a b)) as S by (exists k, j; auto).
        destruct (IH (H2 N) (Apart a b :: K)) as (p & I & F & Hp & U); auto.
        exists p. simpl. repeat split; auto. intros q [<-|Hq] Fq; auto. exfalso.
        simpl in Fq. inversion Fq; subst. eapply holds_not; eauto.
  Qed.

  (** In each world that gives a value to the cell, exactly 1 case has true
      conditions. Its value stands for the value of the cell. *)
  Theorem split_exact m a μ k r K : W ≠ None → Rm J W m μ → Rv J W a (r_ad k) →
    nth_error (cells μ) k = Some r → Forall (holds J W) K →
    ∃ p, In p (split m a K) ∧ Forall (holds J W) (snd p) ∧ Rv J W (fst p) r ∧
      ∀ q, In q (split m a K) → Forall (holds J W) (snd q) → q = p.
  Proof.
    intros HN Hm Ha E. revert μ Hm E K.
    induction m using st_ind1; intros μ Hm E K HK; simpl.
    - inversion Hm; subst. simpl in E. destruct k; discriminate.
    - exists (vl_sh (Deref (st_ans c) a), K). simpl. repeat split; eauto with real.
      intros q [<-|[]]; auto.
    - inversion Hm as [| |? ? μ1 r1 H1 H2| | | |]; subst.
      pose proof (R_new_at J W m μ1 0 H1) as Hn. rewrite Nat.add_0_r in Hn.
      apply (split_step m a _ v K k _ (Nat.eqb k (List.length (cells μ1)))
        (fun v => Rv J W v r) Ha Hn HK).
      + intros ->. rewrite Nat.eqb_refl. split; auto. simpl in E.
        rewrite nth_error_app2, Nat.sub_diag in E; auto. injection E as <-. auto.
      + apply Nat.eqb_neq.
      + intros N. apply Nat.eqb_neq in N. apply (IHm μ1 H1). simpl in E.
        assert (k < List.length (cells μ1)) as L.
        { assert (k < List.length (cells μ1 ++ [r1])) as L
            by (apply nth_error_Some; congruence).
          rewrite length_app in L. simpl in L. lia. }
        rewrite nth_error_app1 in E; auto.
    - inversion Hm as [| | |? ? ? μ1 j r1 H1 H2 H3 H4| | |]; subst.
      apply (split_step m a _ v K k _ (Nat.eqb k j) (fun v => Rv J W v r) Ha H2 HK).
      + intros ->. rewrite Nat.eqb_refl. split; auto. simpl in E.
        assert (nth_error (upd (cells μ1) j r1) j = Some r1) as E'.
        { clear -H3. revert j H3. induction (cells μ1); intros [|j]; simpl; auto; try lia.
          intros. apply IHl. lia. }
        congruence.
      + apply Nat.eqb_neq.
      + intros N. apply Nat.eqb_neq in N. apply (IHm μ1 H1). simpl in E. rewrite <- E.
        clear -N. revert j k N.
        induction (cells μ1); intros [|j] [|k] N; simpl; auto; try lia.
        all: apply IHl; lia.
    - inversion Hm; subst. eauto.
    - inversion Hm; subst. eauto.
    - inversion Hm; subst. eauto.
  Qed.
End split.

(** The state at the end of the swap of [x] and [y]. A read of [y] has 1 case. A
    read of [x] has 2 cases, that is 1 cell with 2 names and 2 cells. *)
Example swap_cases :
  let X := vl_sh (Read (Ans Init) "x") in let Y := vl_sh (Read (Ans Init) "y") in
  let m := st_put (st_put M0 X (vl_sh (Deref M0 Y))) Y (vl_sh (Deref M0 X)) in
  split m Y [] = [(vl_sh (Deref M0 X), [])] ∧
  split m X [] = [(vl_sh (Deref M0 X), [Same X Y]); (vl_sh (Deref M0 Y), [Apart X Y])].
Proof. vm_compute. auto. Qed.

(** ** The allocations of a term *)

(** The addresses of the allocations in the history [m]. The history of an
    unknown computation that is done includes the history before it. *)
Fixpoint own (m : st) : list vl :=
  match m with
  | st_mt _ => []
  | st_ans c => match c with Init | Turn _ => [] | Call _ _ m | Others m => own m end
  | st_ref m _ => new_at m 0 :: own m
  | st_put m _ _ | st_flip m | st_fork m _ | st_next m _ => own m
  end.

(** No computation in the history [m] makes the store smaller. *)
Fixpoint grows (J : nat) (W : option (renv * rst)) (m : st) : Prop :=
  match m with
  | st_mt _ => True
  | st_ans c =>
    match c with
    | Init | Turn _ => True
    | Call _ _ m | Others m => grows J W m ∧ ∀ r μ μ', Rm J W m μ → Rc J W c r μ' →
        List.length (cells μ) ≤ List.length (cells μ')
    end
  | st_ref m _ | st_put m _ _ | st_flip m | st_fork m _ | st_next m _ => grows J W m
  end.

(** Each address of the list [l] stands for a cell of the store, and 2 addresses
    stand for different cells. *)
Definition apart (J : nat) (W : option (renv * rst)) (l : list vl) (μ : rst) : Prop :=
  Forall (fun a => ∃ k, k < List.length (cells μ) ∧ Rv J W a (r_ad k)) l ∧
  ForallOrdPairs (fun a b => holds J W (Apart a b)) l.

(** A larger store keeps the property. *)
Lemma apart_grow J W l μ μ' : List.length (cells μ) ≤ List.length (cells μ') →
  apart J W l μ → apart J W l μ'.
Proof.
  intros L [H1 H2]. split; auto. eapply Forall_impl; [|exact H1].
  intros a (k & Hk & Ha). exists k. split; auto. lia.
Qed.

(** A write keeps the number of cells. *)
Lemma upd_length {A} (l : list A) k v : List.length (upd l k v) = List.length l.
Proof. revert k. induction l as [|x l IH]; intros [|k]; simpl; auto. Qed.

(** The addresses of [own m] stand for different cells of the store. *)
Theorem own_apart J W m μ : grows J W m → Rm J W m μ → apart J W (own m) μ.
Proof.
  revert m μ. pose (P := fun m => ∀ μ, grows J W m → Rm J W m μ → apart J W (own m) μ).
  assert ((∀ c, P (st_ans c)) ∧
    (∀ s : shdw, True) ∧ (∀ σ : nv, True) ∧ (∀ w : wvl, True) ∧ (∀ v : vl, True) ∧
    (∀ vs : vls, True) ∧ (∀ m, P m)) as H; [|apply H].
  apply dom_mutind; unfold P; auto.
  - intros μ _ _. split; constructor.
  - intros s _ v _ m IH μ [G1 G2] H. inversion H as [|? r ? Hc| | | | |]; subst.
    inversion Hc; subst. eapply apart_grow; [|apply IH; [exact G1|eassumption]].
    eapply G2; eauto.
  - intros m IH μ [G1 G2] H. inversion H as [|? r ? Hc| | | | |]; subst.
    inversion Hc; subst. eapply apart_grow; [|apply IH; [exact G1|eassumption]].
    eapply G2; eauto.
  - intros c _ μ _ _. split; constructor.
  - intros ω μ _ _. split; constructor.
  - intros m IH v _ μ G H. inversion H as [| |? ? μ1 r H1 H2| | | |]; subst.
    pose proof (R_new_at J W m μ1 0 H1) as Hn. rewrite Nat.add_0_r in Hn.
    destruct (IH _ G H1) as [F1 F2]. simpl.
    assert (List.length (cells (ralloc μ1 r)) = S (List.length (cells μ1))) as L
      by (simpl; rewrite length_app; simpl; lia).
    split; constructor; auto.
    + exists (List.length (cells μ1)). rewrite L. auto.
    + eapply Forall_impl; [|exact F1]. intros a (k & Hk & Ha). exists k.
      rewrite L. split; auto.
    + eapply Forall_impl; [|exact F1]. intros a (k & Hk & Ha).
      exists (List.length (cells μ1)), k. repeat split; auto. lia.
  - intros m IH a _ v _ μ G H. inversion H; subst.
    eapply apart_grow; [|eapply IH; eauto]. simpl. rewrite upd_length. auto.
  - intros m IH μ G H. inversion H; subst. eapply apart_grow; [|eapply IH; eauto]. auto.
  - intros m IH v _ μ G H. inversion H; subst.
    eapply apart_grow; [|eapply IH; eauto]. auto.
  - intros m IH m1 _ μ G H. inversion H; subst.
    eapply apart_grow; [|eapply IH; eauto]. auto.
Qed.

(** ** Histories without a yield *)

(** A run that does not stop, from a state without a state for a yield, does not
    yield. Its store only grows. *)
Lemma ev_grow n : ∀ e ρ μ r μ', nx μ = None → ev n e ρ μ = Some (Done r μ') →
  nx μ' = None ∧ List.length (cells μ) ≤ List.length (cells μ').
Proof.
  induction n as [|n IH]; intros e ρ μ r μ' Hn E; [discriminate|].
  assert (∀ es μ vs μ', nx μ = None →
    evs (fun e μ => ev n e ρ μ) es μ = Some (Done vs μ') →
    nx μ' = None ∧ List.length (cells μ) ≤ List.length (cells μ')) as IHs.
  { induction es as [|e1 es IHes]; intros μ0 vs μ1 H0 F; simpl in F.
    - injection F as <- <-. auto.
    - destruct (ev n e1 ρ μ0) as [[v1 μ2|μ2]|] eqn:E1; try discriminate.
      destruct (evs _ es μ2) as [[vs2 μ3|μ3]|] eqn:E2; try discriminate.
      injection F as <- <-. apply IH in E1 as [N1 L1]; auto.
      apply IHes in E2 as [N2 L2]; auto. split; auto. lia. }
  (** Use the induction hypothesis for the first run. *)
  Ltac run1 IH E := let X := fresh "X" in let N := fresh "N" in let L := fresh "L" in
    match type of E with
    | context [match ev ?n ?e ?ρ ?μ with _ => _ end] =>
      destruct (ev n e ρ μ) as [[? ?|?]|] eqn:X; try discriminate;
      apply IH in X as [N L]; [|assumption]
    end.
  destruct e; cbn [ev] in E.
  - destruct (rread x ρ); [|discriminate]. injection E as <- <-. auto.
  - injection E as <- <-. auto.
  - run1 IH E. run1 IH E. destruct a; try discriminate.
    apply IH in E as [N2 L2]; auto. split; auto. lia.
  - run1 IH E. destruct a; try discriminate.
    apply IH in E as [N2 L2]; auto. split; auto. lia.
  - injection E as <- <-. auto.
  - cbv zeta in E.
    destruct (ev n e1 _ μ) as [[v1 μ1|μ1]|] eqn:E1; cbn [hide] in E; try discriminate.
    destruct (ev n e2 _ _) as [[v2 μ2|μ2]|] eqn:E2; try discriminate.
    destruct v2; try discriminate. injection E as <- <-.
    apply IH in E1 as [N1 L1]; auto.
    apply IH in E2 as [N2 L2]; [|rewrite rsu_nx, N1; reflexivity].
    rewrite rsu_cells, length_map in L2. split; auto. lia.
  - destruct (evs _ es μ) as [[vs μ1|μ1]|] eqn:E1; try discriminate.
    injection E as <- <-. eapply IHs; eauto.
  - run1 IH E. destruct a; try discriminate.
    destruct (rsel _ _ _) as [[xs e']|]; [|discriminate].
    apply IH in E as [N2 L2]; auto. split; auto. lia.
  - run1 IH E. injection E as <- <-. simpl. rewrite length_app. split; auto. lia.
  - run1 IH E. destruct a; try discriminate.
    destruct (nth_error _ _); [|discriminate]. injection E as <- <-. auto.
  - run1 IH E. run1 IH E. destruct a; try discriminate.
    destruct (nth_error _ _); [|discriminate]. injection E as <- <-. simpl.
    rewrite upd_length. split; auto. lia.
  - injection E as <- <-. auto.
  - run1 IH E. injection E as <- <-. auto.
  - rewrite Hn in E. discriminate.
Qed.

(** The history [m] has no state for a yield. *)
Fixpoint plain (m : st) : Prop :=
  match m with
  | st_mt _ => True
  | st_ans c =>
    match c with Init => True | Call _ _ m | Others m => plain m | Turn _ => False end
  | st_ref m _ | st_put m _ _ | st_flip m | st_fork m _ => plain m
  | st_next _ _ => False
  end.

(** 2 states that 1 history stands for have the same number of cells. *)
Lemma same_cells J W m μ μ' : wfw W → Rm J W m μ → Rm J W m μ' →
  List.length (cells μ) = List.length (cells μ').
Proof.
  intros HW H H'.
  destruct (R_det J W HW (or_intror (ev_lift J))) as (_ & _ & _ & _ & _ & _ & D & _).
  pose proof (D _ _ H _ H') as (E & _)%meq_parts.
  apply (f_equal (@List.length _)) in E. rewrite !length_map in E. exact E.
Qed.

(** In a world without a state for a yield, such a history has the property. *)
Theorem grows_seq J ρ μ0 m μ : wfw (Some (ρ, μ0)) → nx μ0 = None → plain m →
  Rm J (Some (ρ, μ0)) m μ →
  grows J (Some (ρ, μ0)) m ∧ nx μ = None.
Proof.
  set (W := Some (ρ, μ0)). intros HW H0. revert m μ.
  pose (P := fun m => plain m → ∀ μ, Rm J W m μ → grows J W m ∧ nx μ = None).
  assert ((∀ c, P (st_ans c)) ∧
    (∀ s : shdw, True) ∧ (∀ σ : nv, True) ∧ (∀ w : wvl, True) ∧ (∀ v : vl, True) ∧
    (∀ vs : vls, True) ∧ (∀ m, P m)) as H; [|intros; apply H; auto].
  apply dom_mutind; unfold P; auto.
  - intros _ μ H. inversion H as [|? r ? Hc| | | | |]; subst. inversion Hc; subst.
    split; [exact I|]. unfold W in *. congruence.
  - intros s _ v _ m IH Hp μ H. inversion H as [|? r ? Hc| | | | |]; subst.
    inversion Hc as [|? ? ? ? ? ? ? μ1 ? ? ? ? Hm E| | |]; subst.
    destruct (IH Hp μ1 Hm) as [G N]. split; [split; [exact G|]|eapply ev_grow; eauto].
    intros r1 μ2 μ' Hm2 Hc'.
    inversion Hc' as [|? ? ? ? ? ? ? μ3 ? ? ? ? Hm3 E3| | |]; subst.
    destruct (IH Hp μ3 Hm3) as [_ N3]. apply ev_grow in E3 as [_ L]; auto.
    pose proof (same_cells J W m μ2 μ3 HW Hm2 Hm3). lia.
  - intros m IH Hp μ H. inversion H as [|? r ? Hc| | | | |]; subst.
    inversion Hc as [| |? ? ? ? Hm E| |]; subst. destruct (IH Hp _ Hm) as [_ N].
    congruence.
  - intros c _ [].
  - intros ω _ μ H. inversion H; subst. simpl. auto.
  - intros m IH v _ Hp μ H. inversion H; subst. simpl. eapply IH; eauto.
  - intros m IH a _ v _ Hp μ H. inversion H; subst. simpl. eapply IH; eauto.
  - intros m IH Hp μ H. inversion H; subst. simpl. eapply IH; eauto.
  - intros m IH v _ Hp μ H. inversion H; subst. simpl. eapply IH; eauto.
  - intros m _ m1 _ [].
Qed.
