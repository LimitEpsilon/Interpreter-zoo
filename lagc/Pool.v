(** * The step of a pool is 1 turn

    This file extends the step of a statement to a pool of statements. It also proves that
    the first turn of a thread for a call starts the method.

    ** Main definitions

    - [good_table]: each function of the module has the global variables, and the source
      program is correct for its methods.
    - [RQ θ cs q I J]: the threads [I] run the statements of the pool [q].
    - [bind_name θ y a]: the name [y] has the address [a].

    ** Main results

    - [step_Q]: the turn of a thread does the step that [pick] gives.
    - [start_ok]: the first turn of the thread for a call does the start of the method. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel.
From Lagc Require Import Source Translate Run Expr Methods Relate Step.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section pool.
  Context (M : table) (vM : rvl) (G : list var) (θ0 : names).
  Notation R := (R M vM).
  Notation eff := (eff M vM).

  (** The methods can use their parameter and the globals [G]. *)
  Definition good_table : Prop := ∀ m x s, meth M m = Some (x, s) →
    okS M (x :: G) s ∧ ∃ ρM ρ', vM = r_exp ρM ∧
      rread (mv m) ρM = Some (r_clos "v" (body x s) ρ') ∧ cl ρ' ∧ rread "M" ρ' = Some vM ∧
      ∀ g, In g G → ∃ a, rread (pv g) ρ' = Some (r_ad a) ∧ θ0 g = Some a.
  Context (HM : good_table).

  (** The threads [I] run the continuations [q]. *)
  Inductive RQ (θ : names) (cs : list rvl) :
    list stmt → list (nat * cd) → list nat → Prop :=
    | RQ_nil : RQ θ cs [] [] []
    | RQ_cons s q ρe I J I' J' : R θ cs s (unit_, ρe) I J → RQ θ cs q I' J' →
      RQ θ cs (s :: q) (I ++ I') (J ++ J').
  (** The relation needs only the join cells. *)
  Lemma RQ_frame θ θ' cs cs' q I J : RQ θ cs q I J →
    (∀ x a, θ x = Some a → θ' x = Some a) →
    (∀ j, In j J → nth_error cs' j = nth_error cs j) → RQ θ' cs' q I J.
  Proof.
    intros H Hθ. induction H as [|s q ρe I J I' J' H H' IH]; intros F; econstructor.
    - eapply R_frame; eauto. intros. apply F, in_or_app. auto.
    - apply IH. intros. apply F, in_or_app. auto.
  Qed.
  (** The join cells are in the store. *)
  Lemma RQ_join θ cs q I J : RQ θ cs q I J → ∀ j, In j J → j < List.length cs.
  Proof.
    intros H. induction H as [|s q ρe I J I' J' H H' IH]; intros j Hj; [contradiction|].
    apply in_app_or in Hj as [Hj|Hj]; [eapply R_join; eauto|auto].
  Qed.
  (** The threads of 2 pools. *)
  Lemma RQ_app θ cs q I J q' I' J' : RQ θ cs q I J → RQ θ cs q' I' J' →
    RQ θ cs (q ++ q') (I ++ I') (J ++ J').
  Proof.
    intros H H'. induction H as [|s q ρe I J I1 J1 H H1 IH]; simpl; [exact H'|].
    rewrite <- !app_assoc. econstructor; eauto.
  Qed.
  (** The threads are as many as the active parts. *)
  Lemma RQ_width θ cs q I J : RQ θ cs q I J → List.length I = width q.
  Proof.
    intros H. induction H as [|s q ρe I J I1 J1 H H1 IH]; simpl; auto.
    rewrite length_app, IH, (R_leaves _ _ _ _ _ _ _ _ H). reflexivity.
  Qed.

  (** The end of a turn, for the pool. *)
  Definition ends (θ : names) (c : cd) (μ μ1 : rst) (J : list nat) (i : nat)
    (I1 I2 : list (nat * cd)) (q : list stmt) : Prop :=
    ∃ w L J' μ', fin (fst c) (up (snd c)) μ μ' w ∧ (w = None → L = []) ∧ clean μ' ∧
      forks μ' = forks μ1 ++ map clo L ∧ List.length (cells μ1) ≤ List.length (cells μ') ∧
      (∀ a, a < List.length (cells μ1) → ¬ In a J →
        nth_error (cells μ') a = nth_error (cells μ1) a) ∧
      NoDup J' ∧ (∀ j, In j J' → In j J ∨ List.length (cells μ1) ≤ j) ∧
      RQ θ (cells μ') q (I1 ++ (self_ i w ++ ids (List.length (forks μ1)) L) ++ I2) J'.

  (** The turn of a thread does the step of its active part. *)
  Lemma step_Q θ σ μ i c : agree θ σ μ → clean μ → ∀ q I J, RQ θ (cells μ) q I J →
    (∀ j x, In j J → θ x ≠ Some j) → NoDup J → ∀ I1 I2, I = I1 ++ (i, c) :: I2 →
    ∃ τ q' μ1 Lc, pick (List.length I1) σ q = Some (τ, q') ∧ eff θ σ μ τ μ1 Lc ∧
      ends θ c μ μ1 J i I1 I2 q'.
  Proof.
    intros A C q I J H. induction H as [|s q ρe I J I' J' H1 H2 IH]; intros Dj Nd I1 I2 E;
      [destruct I1; discriminate|].
    apply nodup_app in Nd as (Nr & Ns & Nrs).
    assert (∀ j' x, In j' J → θ x ≠ Some j') as Dr
      by (intros; apply Dj, in_or_app; auto).
    assert (∀ j' x, In j' J' → θ x ≠ Some j') as Ds
      by (intros; apply Dj, in_or_app; auto).
    pose proof (R_leaves _ _ _ _ _ _ _ _ H1) as Lr.
    pose proof (R_join _ _ _ _ _ _ _ _ H1) as Jl.
    pose proof (RQ_join _ _ _ _ _ H2) as Jl'.
    cbn [pick]. destruct (split_app _ _ _ _ _ E) as [(I0 & -> & ->)|(I0 & -> & ->)].
    - destruct (step_R M vM θ σ μ i c A C s _ _ _ H1 Dr Nr I1 I0 eq_refl)
        as (τ & k & μ1 & Lc & F1 & F2 & F3).
      rewrite length_app in Lr. simpl in Lr.
      rewrite (proj2 (Nat.ltb_lt _ _)) by lia. rewrite F1.
      exists τ, (olist k ++ q), μ1, Lc. split; [reflexivity|]. split; [exact F2|].
      assert (∀ j', In j' J' → nth_error (cells μ1) j' = nth_error (cells μ) j') as Fs.
      { intros j' Hj'. apply (ef_out _ _ _ _ _ _ _ _ F2). intros x. apply Ds, Hj'. }
      pose proof (ef_len _ _ _ _ _ _ _ _ F2) as Ll.
      destruct k as [r'|]; cbn [olist List.app].
      + destruct F3 as (w & L & J1 & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & _ & G9).
        exists w, L, (J1 ++ J'), μ'. do 5 (split; [assumption|]). split.
        { intros a La Na. apply G6; auto. intros Ha. apply Na, in_or_app. auto. }
        split.
        { apply NoDup_app; auto. intros a Ha Hb. apply G8 in Ha as [Ha|Ha].
          - eapply Nrs; eauto. - specialize (Jl' _ Hb). lia. }
        split.
        { intros a Ha. apply in_app_or in Ha as [Ha|Ha].
          - apply G8 in Ha as [Ha|Ha]; [left; apply in_or_app|right]; auto.
          - left. apply in_or_app. auto. }
        rewrite !app_assoc. econstructor.
        * rewrite <- !app_assoc in *. exact G9.
        * eapply RQ_frame; [exact H2|auto|]. intros a Ha. rewrite G6; [auto| |].
          -- specialize (Jl' _ Ha). lia. -- intros Hb. eapply Nrs; eauto.
      + destruct F3 as (-> & -> & F3). exists None, [], J', μ1.
        split; [eexists; eapply red_val; [exact F3|apply val_c0]|].
        split; [auto|]. split; [apply F2|]. split; [simpl; rewrite app_nil_r; auto|].
        split; [auto|]. split; [auto|]. split; [exact Ns|].
        split; [intros a Ha; left; apply in_or_app; auto|]. simpl.
        eapply RQ_frame; [exact H2|auto|exact Fs].
    - destruct (IH Ds Ns I0 I2 eq_refl) as (τ & q' & μ1 & Lc & F1 & F2 & F3).
      rewrite length_app, (proj2 (Nat.ltb_ge _ _)) by lia.
      replace (List.length I + List.length I0 - leaves s) with (List.length I0) by lia.
      rewrite F1. exists τ, (s :: q'), μ1, Lc. split; [reflexivity|]. split; [exact F2|].
      assert (∀ j', In j' J → nth_error (cells μ1) j' = nth_error (cells μ) j') as Fs.
      { intros j' Hj'. apply (ef_out _ _ _ _ _ _ _ _ F2). intros x. apply Dr, Hj'. }
      pose proof (ef_len _ _ _ _ _ _ _ _ F2) as Ll.
      destruct F3 as (w & L & J1 & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
      exists w, L, (J ++ J1), μ'. do 5 (split; [assumption|]). split.
      { intros a La Na. apply G6; auto. intros Ha. apply Na, in_or_app. auto. }
      split.
      { apply NoDup_app; auto. intros a Ha Hb. apply G8 in Hb as [Hb|Hb].
        - eapply Nrs; eauto. - specialize (Jl _ Ha). lia. }
      split.
      { intros a Ha. apply in_app_or in Ha as [Ha|Ha].
        - left. apply in_or_app. auto.
        - apply G8 in Ha as [Ha|Ha]; [left; apply in_or_app|right]; auto. }
      rewrite <- app_assoc. econstructor; [|exact G9].
      eapply R_frame; [exact H1|auto|]. intros a Ha. rewrite G6; [auto| |].
      + specialize (Jl _ Ha). lia. + intros Hb. eapply Nrs; eauto.
  Qed.

  (** ** The start of a method *)
  (** The parameter of a method is a cell that the turn makes. *)
  Definition bind_name (θ : names) (y : var) (a : nat) : names :=
    fun z => if String.eqb y z then Some a else θ z.
  (** The first turn of the thread for the call [p] starts the method with the parameter
      [y]. *)
  Lemma start_ok θ σ μ i c q I J p y x s : agree θ σ μ → clean μ → RQ θ (cells μ) q I J →
    (∀ j x, In j J → θ x ≠ Some j) → NoDup J → (∀ x a, θ0 x = Some a → θ x = Some a) →
    pend M vM p c → σ y = None → meth M (fst p) = Some (x, s) →
    ∃ μ1, let θ' := bind_name θ y (List.length (cells μ)) in
      (∀ x a, θ x = Some a → θ' x = Some a) ∧ agree θ' (put σ y (snd p)) μ1 ∧
      forks μ1 = forks μ ∧ List.length (cells μ1) = S (List.length (cells μ)) ∧
      (∀ j x, In j J → θ' x ≠ Some j) ∧
      ends θ' c μ μ1 J i I [] (q ++ [ren (rn x y) s]).
  Proof.
    intros A C HQ Dj Nd Hθ (E1 & Cc & E2 & E3 & _) Ny Hm.
    destruct (HM _ _ _ Hm) as (K & ρM & ρ' & EM & ER & Cr & EM' & Eg).
    set (a := List.length (cells μ)). set (v := snd p) in *.
    set (μ1 := ralloc μ (rnum v)). exists μ1. set (θ' := bind_name θ y a). cbv zeta.
    assert (θ y = None) as Nθ.
    { destruct (θ y) as [b|] eqn:E; auto. destruct (ag_dom _ _ _ A _ _ E). congruence. }
    assert (∀ x a, θ x = Some a → θ' x = Some a) as Sub.
    { intros z b E. unfold θ', bind_name. destruct (String.eqb_spec y z); congruence. }
    assert (agree θ' (put σ y v) μ1) as A'.
    { split.
      - intros z w. unfold put, θ', bind_name. destruct (String.eqb_spec y z) as [->|N].
        + intros [= <-]. exists a. split; auto. cbn.
          rewrite nth_error_app2 by (unfold a; lia).
          unfold a. rewrite Nat.sub_diag. reflexivity.
        + intros E. destruct (ag_val _ _ _ A _ _ E) as (b & F1 & F2). exists b.
          split; auto.
          cbn. rewrite nth_error_app1; [exact F2|]. eapply agree_lt; eauto.
      - intros z b. unfold put, θ', bind_name. destruct (String.eqb y z); [eauto|].
        apply (ag_dom _ _ _ A).
      - intros z1 z2 b. unfold θ', bind_name.
        destruct (String.eqb_spec y z1) as [<-|N1], (String.eqb_spec y z2) as [<-|N2];
          auto.
        + intros [= <-] F. apply (agree_lt _ _ _ _ _ A) in F. unfold a in F. lia.
        + intros F [= <-]. apply (agree_lt _ _ _ _ _ A) in F. unfold a in F. lia.
        + apply (ag_inj _ _ _ A). }
    assert (clean μ1) as C1 by (apply clean_alloc; [exact C|apply rnum_cl]).
    assert (∀ j x, In j J → θ' x ≠ Some j) as Dj'.
    { intros j z Hj. unfold θ', bind_name. destruct (String.eqb y z); [|apply Dj, Hj].
      intros [= <-]. apply (RQ_join _ _ _ _ _ HQ) in Hj. unfold a in Hj. lia. }
    split; [exact Sub|]. split; [exact A'|]. split; [reflexivity|].
    split; [cbn; rewrite length_app; simpl; lia|]. split; [exact Dj'|].
    set (ρ1 := rcons (pv x) (rw_v (r_ad a)) (rcons "v" (rw_v (rnum v)) ρ')).
    set (ρ2 := rcons "k" (rw_v (clo (unit_, ρ1))) ρ1).
    assert (cl ρ1) as Cl1 by (split; [exact Logic.I|split; [apply rnum_cl|exact Cr]]).
    assert (env vM θ' (x :: G) (rn x y) ρ2) as Env.
    { split; [split; [exact Cl1|exact Cl1]|exact EM'|].
      intros g Hg. unfold ρ2, ρ1. cbn [rread].
      change (String.eqb (pv g) "k") with false.
      change (String.eqb (pv g) "v") with false.
      change (String.eqb (pv g) (pv x)) with (String.eqb g x). cbv iota.
      unfold rn, θ', bind_name. rewrite (String.eqb_sym g x).
      destruct (String.eqb_spec x g) as [->|N].
      - exists a. rewrite String.eqb_refl. auto.
      - destruct Hg as [->|Hg]; [congruence|]. destruct (Eg g Hg) as (b & F1 & F2).
        exists b. split; auto. destruct (String.eqb_spec y g) as [->|]; [|auto].
        apply Hθ in F2. congruence. }
    destruct (goes_tr M vM (x :: G) (rn x y) θ' ρ2 (unit_, ρ1) μ1 i s _ K Env eq_refl C1
      A')
      as (w & L & J1 & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & _ & G9).
    exists w, L, (J ++ J1), μ'.
    split.
    { eapply red_fin; [|exact G1]. rewrite E1.
      eapply red_trans; [eapply red_app|].
      - eapply red_val; [apply red_link; apply val_var|apply val_var, ER].
        cbn [up rread String.eqb Ascii.eqb Bool.eqb]. rewrite E2, EM. reflexivity.
      - apply val_var. cbn [up rread String.eqb Ascii.eqb Bool.eqb]. exact E3.
      - eapply red_trans; [apply red_let, val_ref, val_var; reflexivity|].
        apply red_let, val_fn. }
    do 4 (split; [assumption|]). split; [intros b Lb _; apply G6; auto|].
    assert (∀ j, In j J → j < a) as Jl by (apply (RQ_join _ _ _ _ _ HQ)).
    assert (List.length (cells μ1) = S a) as L1
      by (cbn; rewrite length_app; simpl; unfold a; lia).
    split.
    { apply NoDup_app; auto. intros b Ha Hb. apply G8 in Hb as [[]|Hb].
      specialize (Jl _ Ha). lia. }
    split.
    { intros b Hb. apply in_app_or in Hb as [Hb|Hb]; [auto|].
      apply G8 in Hb as [[]|Hb]. auto. }
    rewrite app_nil_r. apply RQ_app.
    - eapply RQ_frame; [exact HQ|exact Sub|]. intros b Hb. specialize (Jl _ Hb).
      rewrite G6 by (auto; lia). cbn. apply nth_error_app1. exact Jl.
    - simpl in G9. rewrite app_nil_r in G9.
      rewrite <- (app_nil_r (self_ i w ++ _)), <- (app_nil_r J1).
      econstructor; [exact G9|constructor].
  Qed.
End pool.
