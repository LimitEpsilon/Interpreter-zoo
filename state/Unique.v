(** * Uniqueness, and reads of a state

    This file proves that a value stands for at most 1 value of the
    interpreter, up to the lift. It then proves that a read of a cell agrees
    with the interpreter.

    ** Main definitions

    - [meq]: 2 states of the interpreter have the same lift.
    - [EvL J]: evaluation with the fuel [J] respects the lift.

    ** Main results

    - [R_det]: 2 values that 1 value stands for have the same lift.
    - [R_det_all]: a computation that has a value does not stop.
    - [acmp_R]: the comparison of 2 addresses is correct.
    - [R_look], [R_look_bad]: the answer to a read of a cell is correct.

    ** Notes

    - 2 different terms can have the same denotation. Thus uniqueness holds
      only up to the lift. The condition [EvL J] is a result of the main
      theorem at a smaller fuel, so the proof has no circle. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Equiv
  StandsFor Ops.
Import ListNotations.

(** 2 states of the interpreter with the same lift. *)
Definition meq (μ μ' : rst) : Prop := view_of μ = view_of μ'.

(** The parts of 2 states with the same lift. *)
Lemma meq_parts μ μ' : meq μ μ' ↔ map lift (cells μ) = map lift (cells μ') ∧
  cnt μ = cnt μ' ∧ orc μ = orc μ' ∧ map lift (forks μ) = map lift (forks μ') ∧
  option_map view_of (nx μ) = option_map view_of (nx μ').
Proof.
  destruct μ as [cs n ω fs m1], μ' as [cs' n' ω' fs' m1']. unfold meq. simpl. split.
  - intros [= -> -> -> -> E]. destruct m1, m1'; simpl; auto.
  - intros (-> & -> & -> & -> & E). f_equal. destruct m1, m1'; simpl in *; congruence.
Qed.

(** States with the same lift. *)
Lemma meq_lift μ μ' : meq μ μ' → lift_st μ = lift_st μ'.
Proof. unfold meq, lift_st. congruence. Qed.
(** States with the same lift have the same number of cells. *)
Lemma meq_len μ μ' : meq μ μ' → List.length (cells μ) = List.length (cells μ').
Proof.
  intros (E & _)%meq_parts. apply (f_equal (@List.length _)) in E.
  rewrite !length_map in E. auto.
Qed.

(** 2 outcomes with the same lift. *)
Definition oeq (o o' : out rvl) : Prop :=
  match o, o' with
  | Done r μ, Done r' μ' => lift r = lift r' ∧ meq μ μ' | Stop μ, Stop μ' => meq μ μ'
  | _, _ => False
  end.

(** Evaluation respects the lift. 2 terms with the same denotation, in inputs
    with the same lift, have outcomes with the same lift. *)
Definition EvL (J : nat) : Prop := ∀ e e' ρ ρ' μ μ' o o', den e = den e' →
  lift_env ρ = lift_env ρ' → meq μ μ' →
  rwf_env anyl 0 ρ → rwf_env anyl 0 ρ' → rwf_st anyl μ → rwf_st anyl μ' →
  ev J e ρ μ = Some o → ev J e' ρ' μ' = Some o' → oeq o o'.

(** The lift commutes with an unrolling. *)
Lemma lift_unroll r : lift (runroll r) = unroll (lift r).
Proof. apply lift_su. intros k [i|x]; simpl; auto. beq; auto. Qed.
(** The lift commutes with a read of a variable, with a field and with the
    length. *)
Lemma read_lift x ρ : read x (lift_env ρ) = option_map lift (rread x ρ).
Proof.
  revert ρ. fix IH 1. intros [|y w ρ]; simpl; auto.
  destruct (String.eqb x y); [|apply IH]. destruct w; simpl; auto. rewrite lift_unroll.
  auto.
Qed.
Lemma nth_lift i rs : vnth i (lift_vls rs) = option_map lift (rnth i rs).
Proof. revert i. induction rs; intros [|i]; simpl; auto. Qed.
Lemma len_lift rs : vlen (lift_vls rs) = rlen rs.
Proof. induction rs; simpl; auto. Qed.
(** 2 recursive values have the same lift when they have the same lift after
    open. *)
Lemma lift_open_inj N ℓ v v' : Nat.max N (Nat.max (rsup v) (rsup v')) < ℓ → rwf anyl 1 v →
  rwf anyl 1 v' →
  lift (rsu (rop ℓ) 0 v) = lift (rsu (rop ℓ) 0 v') → lift v = lift v'.
Proof.
  intros L H1 H2 E. apply (f_equal (su_vl (cl ℓ) 0)) in E.
  rewrite !lift_open, !cl_op in E; auto; apply wf_lift.
  - eapply rwf_mono; [apply (rwf_lt anyl 1 v' ℓ H2); lia|]. simpl. intros x []. lia.
  - eapply rwf_mono; [apply (rwf_lt anyl 1 v ℓ H1); lia|]. simpl. intros x []. lia.
Qed.

(** 2 values that 1 value stands for have the same lift. A computation that has a value
    does not stop. *)
Lemma R_det_all J W (HW : wfw W) (HE : W = None ∨ EvL J) :
  (∀ c r μ, Rc J W c r μ → (∀ r' μ', Rc J W c r' μ' → lift r = lift r' ∧ meq μ μ') ∧
    ∀ μ', Rz J W c μ' → False) ∧
    (∀ s r, Rs J W s r → ∀ r', Rs J W s r' → lift r = lift r') ∧
  (∀ σ ρ, Re J W σ ρ → ∀ ρ', Re J W σ ρ' → lift_env ρ = lift_env ρ') ∧
    (∀ w r, Rw J W w r → ∀ r', Rw J W w r' → lift_w r = lift_w r') ∧
  (∀ v r, Rv J W v r → ∀ r', Rv J W v r' → lift r = lift r') ∧
    (∀ vs r, Rl J W vs r → ∀ r', Rl J W vs r' → lift_vls r = lift_vls r') ∧
  (∀ m μ, Rm J W m μ → ∀ μ', Rm J W m μ' → meq μ μ') ∧
    (∀ c μ, Rz J W c μ → (∀ μ', Rz J W c μ' → meq μ μ') ∧
      ∀ r' μ', Rc J W c r' μ' → False).
Proof.
  assert (∀ s v m x e ρ a μ o, Rs J W s (r_clos x e ρ) →
    (∀ r', Rs J W s r' → lift (r_clos x e ρ) = lift r') → Rv J W v a →
    (∀ r', Rv J W v r' → lift a = lift r') → Rm J W m μ →
    (∀ μ', Rm J W m μ' → meq μ μ') → ev J e (rcons x (rw_v a) ρ) μ = Some o →
    ∀ x' e' ρ' a' μ' o', Rs J W s (r_clos x' e' ρ') → Rv J W v a' → Rm J W m μ' →
      ev J e' (rcons x' (rw_v a') ρ') μ' = Some o' → oeq o o') as K.
  { intros s v m x e ρ a μ o Hs IHs Hv IHv Hm IHm E x' e' ρ' a' μ2 o' Hs' Hv' Hm' E'.
    destruct HE as [->|HE]; [exfalso; eapply (proj1 (proj2 (R_empty J))); eauto|].
    specialize (IHs _ Hs'). specialize (IHv _ Hv'). specialize (IHm _ Hm'). simpl in IHs.
    injection IHs as -> Ed Eρ.
    apply (Rs_wf J W HW) in Hs as [_ Hs], Hs' as [_ Hs'].
    apply (Rv_wf J W HW) in Hv as [_ Hv], Hv' as [_ Hv'].
    apply (Rm_wf J W HW) in Hm as [_ Hm], Hm' as [_ Hm'].
    apply (HE e e' (rcons x' (rw_v a) ρ) (rcons x' (rw_v a') ρ') μ μ2 o o' Ed); auto;
      simpl; auto. congruence. }
  assert (∀ m μ, (∀ μ', Rm J W m μ' → meq μ μ') → ∀ μ', Rm J W m μ' →
    match nx μ, nx μ' with Some μ1, Some μ1' => meq μ1 μ1' | None, None => True
      | _, _ => False end) as Kn.
  { intros m μ IH μ' Hm. apply IH in Hm as (_ & _ & _ & _ & Hm)%meq_parts.
    destruct (nx μ), (nx μ'); try discriminate; auto. injection Hm as Hm. exact Hm. }
  apply R_mutind.
  - intros ρ0 μ0 E. split; [intros r' μ' H|intros μ' H; inversion H].
    inversion H as [ρ1 μ1 E'| | | |]. rewrite E in E'.
    injection E' as <- <-. unfold meq. auto.
  - intros s v m x e ρ a μ r μ1 Hs IHs Hv IHv Hm IHm E. split.
    + intros r' μ' H.
      inversion H as [|? ? ? x' e' ρ' a' μ2 ? ? Hs' Hv' Hm' E'| | |]; subst.
      exact (K _ _ _ _ _ _ _ _ _ Hs IHs Hv IHv Hm IHm E _ _ _ _ _ _ Hs' Hv' Hm' E').
    + intros μ' H. inversion H as [? ? ? x' e' ρ' a' μ2 ? Hs' Hv' Hm' E'|]; subst.
      exact (K _ _ _ _ _ _ _ _ _ Hs IHs Hv IHv Hm IHm E _ _ _ _ _ _ Hs' Hv' Hm' E').
  - intros m μ μ1 _ _ IH E. split.
    + intros r' μ' H. inversion H as [| |? μ2 ? _ Hm E'| |]; subst.
      pose proof (Kn _ _ IH _ Hm) as X. rewrite E, E' in X. auto.
    + intros μ' H. inversion H as [|? ? Hm E']; subst.
      pose proof (Kn _ _ IH _ Hm) as X. rewrite E, E' in X. exact X.
  - intros c r μ _ [_ IH]. split; [|intros μ' H; inversion H].
    intros r' μ' H. inversion H as [| | |? ? ? Hc|? ? _ Hz]; subst; [|destruct (IH _ Hz)].
    split; reflexivity.
  - intros c μ _ _ [IH IH']. split; [|intros μ' H; inversion H].
    intros r' μ' H. inversion H as [| | |? ? ? Hc|? ? _ Hz]; subst;
      [destruct (IH' _ _ Hc)|]. split; auto.
  - intros c r μ _ [IH _] r' H. inversion H; subst. eapply IH; eauto.
  - intros s x ρ r _ IH E r' H. inversion H as [|? ? ρ' ? Hs' E'| | | |]; subst.
    specialize (IH _ Hs'). simpl in IH. injection IH as IH.
    pose proof (read_lift x ρ) as A. rewrite IH, read_lift, E, E' in A. simpl in A.
    congruence.
  - intros s c i vs r _ IH E r' H. inversion H as [| |? ? ? vs' ? Hs' E'| | |]; subst.
    specialize (IH _ Hs'). simpl in IH. injection IH as IH.
    pose proof (nth_lift i vs) as A. rewrite IH, nth_lift, E, E' in A. simpl in A.
    congruence.
  - intros m a μ k r _ _ IHm _ IHa E r' H.
    inversion H as [| | |? ? μ' k' ? _ Hm' Ha' E'| |]; subst.
    specialize (IHa _ Ha'). specialize (IHm _ Hm') as (A & _)%meq_parts. simpl in IHa.
    injection IHa as ->.
    apply (f_equal (fun l => nth_error l k')) in A. rewrite !nth_error_map, E, E' in A.
    simpl in A. congruence.
  - intros c k r μ _ [IH _] r' H. inversion H; subst. apply IH in H3 as [_ H3].
    rewrite (meq_len _ _ H3). auto.
  - intros c k r μ _ [IH _] r' H. inversion H; subst.
    apply IH in H3 as [_ (_ & -> & -> & _)%meq_parts].
    auto.
  - intros ρ' H. inversion H; auto.
  - intros s ρ _ IH ρ' H. inversion H; subst. specialize (IH _ H1). simpl in IH.
    congruence.
  - intros x w w' σ ρ _ IHw _ IHσ ρ' H. inversion H; subst. simpl. f_equal; auto.
  - intros v r _ IH r' H. inversion H; subst. simpl. f_equal. auto.
  - intros N v r Ho IH r' H. inversion H as [|N' ? r1 Ho'|]; subst. simpl. f_equal.
    assert (rwf anyl 1 r) as F1 by (eapply rwf_open_inv, (Rv_wf J W HW), (Ho N); auto).
    assert (rwf anyl 1 r1) as F2 by (eapply rwf_open_inv, (Rv_wf J W HW), (Ho' N'); auto).
    set (ℓ := S (Nat.max (Nat.max N N') (Nat.max (rsup r) (rsup r1)))).
    apply (lift_open_inj (Nat.max N N') ℓ); auto. apply IH; [unfold ℓ; lia|]. apply Ho'.
    unfold ℓ. lia.
  - intros ℓ r' H. inversion H; auto.
  - intros σ ρ _ IH r' H. inversion H; subst. simpl. f_equal. auto.
  - intros s r _ IH r' H. inversion H; subst. auto.
  - intros x e σ ρ _ IH r' H. inversion H; subst. simpl. f_equal; auto.
  - intros c vs rs _ IH r' H. inversion H; subst. simpl. f_equal. auto.
  - intros k r' H. inversion H; auto.
  - intros r' H. inversion H; auto.
  - intros v vs r rs _ IHv _ IHvs r' H. inversion H; subst. simpl. f_equal; auto.
  - intros ω μ' H. inversion H; subst. unfold meq. auto.
  - intros c r μ _ [IH _] μ' H. inversion H; subst. eapply IH; eauto.
  - intros m v μ r _ IHm _ IHv μ' H. inversion H; subst.
    apply IHm, meq_parts in H2 as (E1 & E2 & E3 & E4 & E5). apply meq_parts. simpl.
    rewrite !map_app, E1. simpl. rewrite (IHv _ H4). auto.
  - intros m a v μ k r _ IHm _ IHa _ _ IHv μ' H.
    inversion H as [| | |? ? ? μ1 k1 r1 Hm Ha Hk Hv| | |]; subst.
    apply IHm, meq_parts in Hm as (E1 & E2 & E3 & E4 & E5).
    specialize (IHa _ Ha). simpl in IHa. injection IHa as ->. apply meq_parts. simpl.
    rewrite !upd_map, E1, (IHv _ Hv). auto.
  - intros m μ _ IH μ' H. inversion H; subst.
    apply IH, meq_parts in H1 as (E1 & E2 & E3 & E4 & E5). apply meq_parts. simpl. auto.
  - intros m v μ r _ IHm _ IHv μ' H. inversion H; subst.
    apply IHm, meq_parts in H2 as (E1 & E2 & E3 & E4 & E5). apply meq_parts. simpl.
    rewrite !map_app, E4. simpl. rewrite (IHv _ H4). auto.
  - intros m m1 μ μ1 _ IHm _ IHm1 μ' H. inversion H; subst.
    apply IHm, meq_parts in H2 as (E1 & E2 & E3 & E4 & E5). apply meq_parts. simpl.
    rewrite (IHm1 _ H4). auto.
  - intros s v m x e ρ a μ μ1 Hs IHs Hv IHv Hm IHm E. split.
    + intros μ' H. inversion H as [? ? ? x' e' ρ' a' μ2 ? Hs' Hv' Hm' E'|]; subst.
      exact (K _ _ _ _ _ _ _ _ _ Hs IHs Hv IHv Hm IHm E _ _ _ _ _ _ Hs' Hv' Hm' E').
    + intros r' μ' H.
      inversion H as [|? ? ? x' e' ρ' a' μ2 ? ? Hs' Hv' Hm' E'| | |]; subst.
      exact (K _ _ _ _ _ _ _ _ _ Hs IHs Hv IHv Hm IHm E _ _ _ _ _ _ Hs' Hv' Hm' E').
  - intros m μ _ IH E. split.
    + intros μ' H. inversion H as [|? ? Hm E']; subst. auto.
    + intros r' μ' H. inversion H as [| |? μ2 ? _ Hm E'| |]; subst.
      pose proof (Kn _ _ IH _ Hm) as X. rewrite E, E' in X. exact X.
Qed.
Lemma R_det J W (HW : wfw W) (HE : W = None ∨ EvL J) :
  (∀ c r μ, Rc J W c r μ → ∀ r' μ', Rc J W c r' μ' → lift r = lift r' ∧ meq μ μ') ∧
    (∀ s r, Rs J W s r → ∀ r', Rs J W s r' → lift r = lift r') ∧
  (∀ σ ρ, Re J W σ ρ → ∀ ρ', Re J W σ ρ' → lift_env ρ = lift_env ρ') ∧
    (∀ w r, Rw J W w r → ∀ r', Rw J W w r' → lift_w r = lift_w r') ∧
  (∀ v r, Rv J W v r → ∀ r', Rv J W v r' → lift r = lift r') ∧
    (∀ vs r, Rl J W vs r → ∀ r', Rl J W vs r' → lift_vls r = lift_vls r') ∧
  (∀ m μ, Rm J W m μ → ∀ μ', Rm J W m μ' → meq μ μ') ∧
    (∀ c μ, Rz J W c μ → ∀ μ', Rz J W c μ' → meq μ μ').
Proof.
  destruct (R_det_all J W HW HE) as (Dc & Ds & De & Dw & Dv & Dl & Dm & Dz).
  repeat split; auto; try (eapply Dc; eauto). intros c μ H. apply Dz, H.
Qed.

(** ** Reads of a state *)

(** Equality of the syntax is correct when its answer is [true]. *)
Lemma same_sound : (∀ X Y, same_comp X Y = true → X = Y) ∧
  (∀ X Y, same_shdw X Y = true → X = Y) ∧ (∀ X Y, same_nv X Y = true → X = Y) ∧
  (∀ X : wvl, True) ∧
  (∀ X Y, same_vl X Y = true → X = Y) ∧ (∀ X Y, same_vls X Y = true → X = Y) ∧
    (∀ X Y, same_st X Y = true → X = Y).
Proof.
  apply dom_mutind; auto; intros; destruct Y; simpl in *; try discriminate; auto;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H
      | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H end;
    subst; f_equal; auto.
Qed.
Section look.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J).
  Notation Rs := (Rs J W). Notation Rv := (Rv J W). Notation Rm := (Rm J W).

  (** The comparison of 2 addresses is correct when its answer is known. In the
      empty world the answer is always known. *)
  Lemma acmp_R a b i j : Rv a (r_ad i) → Rv b (r_ad j) → match acmp a b with Some t =>
    t = Nat.eqb i j | None => W ≠ None end.
  Proof.
    intros Ha Hb. destruct (R_det J W HW HE) as (Dc & Ds & _).
    assert (∀ s r, Rs s r → W ≠ None)
      as Sh by (intros s r H ->; eapply (proj1 (proj2 (R_empty J))); eauto).
    assert (∀ s s', Rs s (r_ad i) → Rs s' (r_ad j) →
      match (if same_shdw s s' then Some true else None) with Some t => t = Nat.eqb i j
      | None => W ≠ None end) as K.
    { intros s s' Hs Hs'. destruct (same_shdw s s') eqn:E; [|eauto].
    apply same_sound in E as ->. specialize (Ds _ _ Hs _ Hs'). simpl in Ds.
    injection Ds as ->. rewrite Nat.eqb_refl. auto. }
    inversion Ha as [|s ? Hs| | |]; subst; inversion Hb as [|s' ? Hs'| | |]; subst; simpl;
      eauto.
    - destruct s; try (apply K; auto; fail).
      destruct s'; try (apply (K (New c k)); auto; fail).
      destruct (same_comp c c0) eqn:E; [|eauto]. apply same_sound in E as ->.
      inversion Hs; subst. inversion Hs'; subst.
      match goal with H1 : Rc J W c0 _ _, H2 : Rc J W c0 _ _ |- _ =>
        destruct (Dc _ _ _ H1 _ _ H2) as [_ D] end. rewrite (meq_len _ _ D).
      beq; auto; lia.
    - destruct s; eauto.
  Qed.

  (** The answer of [look] is the value of the cell, a shadow that waits for
      the same cell of an earlier state, or an error. *)
  Lemma R_look m a μ k : Rm m μ → Rv a (r_ad k) →
    match look m a with
    | Known v => ∃ r, nth_error (cells μ) k = Some r ∧ Rv v r
    | Wait s =>
      W ≠ None ∧ ∃ m' μ', s = Deref m' a ∧ Rm m' μ' ∧
        nth_error (cells μ') k = nth_error (cells μ) k
    | Wrong => nth_error (cells μ) k = None
    end.
  Proof.
    intros Hm Ha.
    assert (look m a = walk m a) as -> by (inversion Ha; subst; reflexivity).
    revert μ Hm. induction m using st_ind1; intros μ Hm; simpl.
    - inversion Hm; subst. simpl. destruct k; auto.
    - inversion Hm; subst. split; [|eauto]. intros ->. eapply (proj1 (R_empty J)); eauto.
    - inversion Hm as [| |? ? μ1 r H1 H2| | | |]; subst.
      pose proof (R_new_at J W m μ1 0 H1) as Hn. pose proof (acmp_R _ _ _ _ Ha Hn) as A.
      rewrite Nat.add_0_r in A. destruct (acmp a (new_at m 0)) as [[]|]; [| |eauto 6].
      + symmetry in A. apply Nat.eqb_eq in A as ->. simpl. exists r. split; auto.
        rewrite nth_error_app2, Nat.sub_diag; auto.
      + symmetry in A. apply Nat.eqb_neq in A. specialize (IHm _ H1).
        assert (nth_error (cells (ralloc μ1 r)) k = nth_error (cells μ1) k) as E.
        { simpl.
        destruct (Nat.lt_ge_cases k (List.length (cells μ1)));
          [rewrite nth_error_app1; auto|].
        rewrite (proj2 (nth_error_None (cells μ1) k)) by auto. apply nth_error_None.
        rewrite length_app. simpl. lia. }
        rewrite E. exact IHm.
    - inversion Hm as [| | |? ? ? μ1 j r H1 H2 H3 H4| | |]; subst.
      pose proof (acmp_R _ _ _ _ Ha H2) as A. destruct (acmp a a0) as [[]|]; [| |eauto 6].
      + symmetry in A. apply Nat.eqb_eq in A as ->. exists r. split; auto. simpl.
        clear -H3. revert j H3. induction (cells μ1); intros [|j]; simpl; auto; try lia.
        intros. apply IHl. lia.
      + symmetry in A. apply Nat.eqb_neq in A. specialize (IHm _ H1).
        assert (nth_error (cells (rupd μ1 j r)) k = nth_error (cells μ1) k) as E.
        { simpl. clear -A. revert j k A.
        induction (cells μ1); intros [|j] [|k]; simpl; auto; try lia. }
        rewrite E. exact IHm.
    - inversion Hm; subst. exact (IHm _ H0).
    - inversion Hm; subst. exact (IHm _ H1).
    - inversion Hm; subst. exact (IHm1 _ H1).
  Qed.

  (** When the value is not an address, [look] waits or gives an error. *)
  Lemma R_look_bad m a μ r : Rm m μ → Rv a r → (∀ k, r ≠ r_ad k) → match look m a
    with Known _ => False | Wait s => W ≠ None ∧ ∃ m' μ', s = Deref m' a ∧ Rm m' μ'
    | Wrong => True end.
  Proof.
    intros Hm Ha N. destruct (R_det J W HW HE) as (Dc & Ds & _).
    assert (∀ b j, Rv b (r_ad j) → acmp a b = None) as K.
    { intros b j Hb.
    inversion Ha as [|s ? Hs| | |k]; subst; simpl; auto; [|destruct (N k); auto].
      inversion Hb as [|s' ? Hs'| | |]; subst; [|destruct s; auto].
      assert (same_shdw s s' = false) as E.
      { destruct (same_shdw s s') eqn:E; auto. apply same_sound in E as ->.
      specialize (Ds _ _ Hs _ Hs'). destruct r; try discriminate. simpl in Ds.
      destruct (N k); auto. }
      destruct s; rewrite ?E; auto. inversion Hs; subst. edestruct N; eauto. }
    unfold look.
    destruct a as [|s| | |]; auto; [|inversion Ha; subst; edestruct N; eauto].
    assert (W ≠ None)
      as Sh by (inversion Ha; subst; intros ->; eapply (proj1 (proj2 (R_empty J)));
      eauto).
    revert μ Hm. induction m using st_ind1; intros μ Hm; cbn [walk]; auto.
    - eauto 6.
    - inversion Hm as [| |? ? μ1 r1 H1 H2| | | |]; subst.
      rewrite (K _ _ (R_new_at J W m μ1 0 H1)). eauto 6.
    - inversion Hm as [| | |? ? ? μ1 j r1 H1 H2 H3 H4| | |]; subst. rewrite (K _ _ H2).
      eauto 6.
    - inversion Hm; subst. apply (IHm _ H0).
    - inversion Hm; subst. apply (IHm _ H1).
    - inversion Hm; subst. apply (IHm1 _ H1).
  Qed.
End look.
