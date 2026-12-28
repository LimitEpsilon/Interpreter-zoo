(** * The translation simulates each term

    This file proves that the run of [pre K e] simulates the run of [e].

    ** Main definitions

    - [Sim n]: the statement for all terms at the fuel [n].

    ** Main results

    - [bind_sim]: the simulation of a binding.
    - [pre_sim]: the simulation of each term, at each fuel. The fuel of the translated run
      is 6 times the fuel of the original run.

    ** Notes

    - The proof is 1 induction on the fuel.
    - A read of [x] in the right side of its own binding has no value, so the original run
      fails. Then the simulation says nothing. When the original run reads [x] and gets a
      value, the cell of [x] is full. So the loop of [wait] has 1 turn. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Resume Schedule.
From State Require Import Preempt PreemptRel PreemptRun.
Import ListNotations.
Local Open Scope string_scope.

(** ** The statement *)

(** The 2 runs give related values and related states. [Q] has the anchors that can
    occur in the translated run. *)
Definition RV (Φ : loc → loc + nat → Prop) (Q : loc →
  Prop) : rel rvl rvl := fun W v μ v' μ' =>
  Vr W Φ [] v v' ∧ St W Φ μ μ' ∧ rwf Q 0 v' ∧ rwf_st Q μ'.

(** The same for lists of values. *)
Definition RL (Φ : loc → loc + nat → Prop) (Q : loc → Prop) : rel rvls rvls :=
  fun W v μ v' μ' => Lr W Φ [] v v' ∧ St W Φ μ μ' ∧ rwf_vls Q 0 v' ∧ rwf_st Q μ'.

(** The translation simulates each term at the fuel [n]. When the term is not quiet,
    the translated run has no live anchor. *)
Definition Sim (n : nat) : Prop := ∀ e K W Φ Q O ρ ρ' μ μ' m, 6 * n ≤ m → longer K e →
  ER W Φ K e ρ ρ' → St W Φ μ μ' → rwf_env Q 0 ρ' → rwf_st Q μ' → Q 0 →
  (quiet K e = true ∨ ∀ ℓ, Q ℓ → dead ℓ) → pend O W →
  sim Φ (RV Φ Q) O (rv n e ρ μ) (rv m (pre K e) ρ' μ') O W.

(** The last step of a binding: add the variable to the module. *)
Definition fin (x : var) (u : rwvl) (v : rvl) (μ : rst) : res rvl :=
  match v with r_exp ρ => Ok (r_exp (rcons x u ρ)) μ | _ => Fail end.

(** ** States and values without an anchor *)

(** A state or a value without a live anchor, for each set of anchors that has the dead
    anchor. *)
Lemma dead_st Q μ : (∀ ℓ, Q ℓ → dead ℓ) → rwf_st Q μ → rwf_st dead μ.
Proof. intros H D. eapply rwf_st_mono; eauto. Qed.
Lemma dead_v Q k v : (∀ ℓ, Q ℓ → dead ℓ) → rwf Q k v → rwf dead k v.
Proof. intros H D. eapply rwf_mono; eauto. Qed.
Lemma live_v (Q : loc → Prop) k v : Q 0 → rwf dead k v → rwf Q k v.
Proof. intros H D. eapply rwf_mono; eauto. intros ℓ ->. auto. Qed.
Lemma live_st (Q : loc → Prop) μ : Q 0 → rwf_st dead μ → rwf_st Q μ.
Proof. intros H D. eapply rwf_st_mono; eauto. intros ℓ ->. auto. Qed.

(** A value without a live anchor does not change when an anchor closes. *)
Lemma dead_rcl ℓ v : ℓ ≠ 0 → rwf dead 0 v → rsu (rcl ℓ) 0 v = v.
Proof.
  intros N H. apply (rsu_id dead _ 0 0 v H). intros k [i|x] Hx; cbn -[Nat.eqb] in *; auto.
  rewrite Hx. destruct (Nat.eqb_spec 0 ℓ); congruence.
Qed.

(** The same for the replacement by a weak value. *)
Lemma dead_sub ℓ u v : ℓ ≠ 0 → rwf dead 0 v → rsu (rnm (rsub ℓ u)) 0 v = v.
Proof.
  intros N H. apply (rsu_id dead _ 0 0 v H). intros k [i|x] Hx; cbn -[Nat.eqb] in *; auto.
  rewrite Hx. unfold rsub. destruct (Nat.eqb_spec 0 ℓ); congruence.
Qed.

(** The replacement keeps the dead anchor. *)
Lemma rsub0 ℓ u : ℓ ≠ 0 → rsub ℓ u 0 = rw_an (F 0).
Proof. intros N. unfold rsub. destruct (Nat.eqb_spec 0 ℓ); congruence. Qed.

(** ** A binding *)

(** The second part of a binding, after the 2 runs have the value of the variable. *)
Lemma bind_rest n (IH : Sim n) K W Φ Q O x e2 u u' ρ ρ' μ μ' m : 6 * n ≤ m →
  longer K e2 → ER W Φ K e2 (rcons x u ρ) ρ' → St W Φ μ μ' → rwf_env Q 0 ρ' →
    rwf_st Q μ' →
  Q 0 → (quiet K e2 = true ∨ ∀ ℓ, Q ℓ → dead ℓ) → pend O W →
  Wr W Φ [] u (Tw u') → rwf_w Q 0 u' →
  sim Φ (RV Φ Q) O (rbind (rv n e2 (rcons x u ρ) μ) (fin x u))
    (rbind (rv m (pre K e2) ρ' μ') (fin x u')) O W.
Proof.
  intros Hm HL HE HS Hρ Hμ Q0 HQ P Ru Du. eapply sim_bind; [apply incl_refl|eapply IH;
    eauto|].
  intros W' v μ1 v' μ1' L P' (Rv & S1 & D1 & D2).
  inversion Rv; subst; simpl; auto. apply sim_ok; auto. simpl in D1.
  split; [|simpl; auto]. constructor. constructor; auto.
  eapply Wr_up; eauto using gle_refl.
Qed.

(** The binding [x = c; e2] of the translation takes the value of [c]. *)
Lemma late_eq m x c E v ρ μ : 1 ≤ m → c ≠ x → rwf dead 0 v → rwf_st dead μ →
  rv (S m) (Bind x (Var c) E) (rcons c (rw_v v) ρ) μ =
  rbind (rv m E (rcons x (rw_mu v) (rcons c (rw_v v) ρ)) μ) (fin x (rw_mu v)).
Proof.
  intros H N D Dμ. destruct m as [|m]; [lia|]. rewrite rv_bind. cbv zeta. rewrite rv_var.
  cbn [rread]. rewrite (proj2 (String.eqb_neq c x) N), String.eqb_refl.
  cbn [rforce opt rhide rbind].
  rewrite dead_rcl; [|discriminate|auto]. rewrite clean_su; auto.
Qed.

(** The work of [fill] after the run of its term. *)
Definition fill_ctx (m a : nat) (ρ : renv) (t : res rvl) : res rvl :=
  rbind (rbind (rbind (rbind t (fun v μ => Ok (rvcons v rvnil) μ))
    (fun vs μ => Ok (r_cstr "some" vs) μ)) (fun v μ => match nth_error (cells μ) a with
      | Some _ => Ok v (rupd μ a v) | None => Fail end))
    (fun v μ => match v with
      | r_cstr c vs => match rsel c (rlen vs) (brcons "some" ["v"] (Var "v") brnil) with
        | Some (xs, e') => rv (S (S m)) e' (rbindV xs vs ρ) μ | None => Fail end
      | _ => Fail end).

(** The run of [fill]. *)
Lemma fill_eq m c a E ρ μ : rread c ρ = Some (r_ad a) →
  rv (S (S (S m))) (fill c E) ρ μ = fill_ctx m a ρ (rv m E ρ μ).
Proof.
  intros R. unfold fill. rewrite rv_case, rv_put, rv_var, R. cbn [opt rbind].
  rewrite rv_cstr. reflexivity.
Qed.

(** [fill] writes the value to the cell and gives the value. *)
Lemma fill_ok m a ρ v μ s : nth_error (cells μ) a = Some s →
  fill_ctx m a ρ (Ok v μ) = Ok v (rupd μ a (content (Some v))).
Proof. intros N. unfold fill_ctx. cbn [rbind]. rewrite N. reflexivity. Qed.

(** The original run hides its anchor in a state. *)
Lemma kill_st W Φ ℓ ℓ' T μ μ' : ℓ ≠ 0 → St W (on ℓ ℓ' T Φ) μ μ' → rwf_st dead μ' →
  St W Φ (rsu_st (rnm (rrn (kap ℓ))) μ) μ'.
Proof.
  intros N S1 D. rewrite <- (rsu_st_id dead (fun _ a => rw_an a) μ') by auto.
  eapply St_su; [| |exact S1].
  - intros v v' R. rewrite (proj1 rsu_an_all). eapply kill_rel; eauto.
  - intros. apply (proj1 rsu_an_all).
Qed.

(** The translation simulates a binding. The proof has the 3 cases of [pre]: a quiet
    right side, a variable in a cell, and a right side without the variable. *)
Lemma bind_sim n (IH : Sim n) x e1 e2 K W Φ Q O ρ ρ' μ μ' m : 6 * S n ≤ m →
  longer K (Bind x e1 e2) → ER W Φ K (Bind x e1 e2) ρ ρ' → St W Φ μ μ' → rwf_env Q 0 ρ' →
  rwf_st Q μ' → Q 0 → (quiet K (Bind x e1 e2) = true ∨ ∀ ℓ, Q ℓ → dead ℓ) → pend O W →
  sim Φ (RV Φ Q) O (rv (S n) (Bind x e1 e2) ρ μ) (rv m (pre K (Bind x e1 e2)) ρ' μ') O W.
Proof.
  intros Hm HL HE HS Hρ Hμ Q0 HQ P. rewrite rv_bind. cbv zeta. cbn [pre quiet] in *.
  set (K1 := drops [x] K) in *. set (ℓ := rfresh ρ μ).
  assert (rsup_env ρ < ℓ ∧ rsup_st μ < ℓ) as [Lρ Lμ] by (unfold ℓ, rfresh; lia).
  assert (ℓ ≠ 0) as Lℓ by discriminate.
  assert (longer K1 (Bind x e1 e2)) as HL1 by (eapply longer_drops; eauto).
  assert (longer K1 e1) as Le1 by (eapply longer_sub; [exact HL1|simpl; lia]).
  assert (longer K1 e2) as Le2 by (eapply longer_sub; [exact HL1|simpl; lia]).
  assert (∀ y, occurs y e1 = true → y ≠ x → occurs y (Bind x e1 e2) = true) as O1.
  { intros y H N. simpl. rewrite (proj2 (String.eqb_neq y x) N), H. auto. }
  assert (∀ y, occurs y e2 = true → y ≠ x → occurs y (Bind x e1 e2) = true) as O2.
  { intros y H N. simpl. rewrite (proj2 (String.eqb_neq y x) N), H. apply orb_true_r. }
  destruct (quiet K1 e1) eqn:Qe1.
  - (* the run of e1 is quiet *)
    destruct m as [|m]; [lia|]. rewrite rv_bind. cbv zeta. set (ℓ' := rfresh ρ' μ').
    assert (rsup_env ρ' < ℓ' ∧ rsup_st μ' < ℓ') as [Lρ' Lμ'] by (unfold ℓ', rfresh; lia).
    assert (ℓ' ≠ 0) as Lℓ' by discriminate.
    rewrite (np_hide ℓ') by (apply quiet_np; auto).
    set (T := Some (inl ℓ') : option (loc + nat)).
    assert (∀ z, T = Some (inl z) → z = ℓ') as HT by (intros z [= <-]; auto).
    eapply sim_bind; [apply incl_refl| |].
    + eapply sim_hide with (Φ2 := on ℓ ℓ' T Φ).
      { intros W1 m1 m1' S1 D1. eapply kill_st; eauto. }
      apply (IH e1 K1 W _ (fun z => Q z ∨ z = ℓ')); auto; try lia.
      * intros y w Oy Ey. rewrite look_cons in Ey.
        destruct (String.eqb_spec y x) as [->|N].
        -- injection Ey as <-. exists (Tw (rw_an (F ℓ'))). split.
           ++ unfold tgt, K1. rewrite cell_drops. simpl. rewrite String.eqb_refl. auto.
           ++ apply w_fl. left. auto.
        -- unfold K1. rewrite tgt_drop1, tgt_cons; auto.
           ++ eapply ER_on; eauto.
           ++ intros c Ec ->. apply HL in Ec. simpl in Ec. lia.
      * apply St_on; auto.
      * simpl. split; auto. eapply rwf_mono_env; eauto.
      * eapply rwf_st_mono; eauto.
    + intros W' v1 μ1 v1' μ1' L P' (Rv & S1 & D1 & D2).
      set (u := rw_mu (rsu (rcl ℓ) 0 v1)). set (u' := rw_mu (rsu (rcl ℓ') 0 v1')).
      assert (∀ δ, Wr W' Φ δ u (Tw u')) as Ru.
      { intros δ. apply w_mu. eapply Vr_weak; [apply gle_one|].
        apply (close_rel W' Φ ℓ ℓ' T Lℓ Lℓ' HT _ _ Rv). }
      assert (rwf_w Q 0 u') as Du by (apply rwf_close; auto).
      apply (bind_rest n IH K1); auto; try lia.
      * eapply ER_cons; eauto; [simpl; lia|]. eapply ER_up; eauto.
      * eapply St_su; [|intros; apply dead_sub; auto|exact S1].
        intros v v' R. eapply sub_rel; eauto. intros δ a [=].
      * simpl. auto.
      * apply rwf_sub_st; auto.
  - (* the run of e1 is before the binding *)
    destruct HQ as [HQ|HQ]; [discriminate|]. set (c := fresh K1 (Bind x e1 e2)).
    destruct (longer_fresh K1 (Bind x e1 e2) x (or_intror I)) as [Lc Lc2].
    fold c in Lc, Lc2. simpl in Lc.
    assert (c ≠ x) as Nc by (intros ->; lia).
    assert (∀ y d, occurs y (Bind x e1 e2) = true → cell_of K y = Some d →
      String.length d < String.length c) as Lc3.
    { intros y d Oy Ed. apply (Lc2 y). unfold K1. rewrite cell_drops. simpl in Oy |- *.
      destruct (String.eqb y x); [discriminate|auto]. }
    assert (rwf_st dead μ') as Dμ by (eapply dead_st; eauto).
    set (ℓ' := rfresh ρ' μ').
    assert (rsup_env ρ' < ℓ' ∧ rsup_st μ' < ℓ') as [Lρ' Lμ'] by (unfold ℓ', rfresh; lia).
    assert (ℓ' ≠ 0) as Lℓ' by discriminate.
    (* the bind_rest after the value of e1 *)
    assert (∀ T m W' v1 μ1 v1' μ1' ρc, 6 * n ≤ m → (∀ z, T = Some (inl z) → z = ℓ') →
      wle W W' → pend O W' → Vr W' (on ℓ ℓ' T Φ) [] v1 v1' → St W' (on ℓ ℓ' T Φ) μ1 μ1' →
      rwf dead 0 v1' → rwf_st dead μ1' → (∀ z, T ≠ Some (inl z)) →
      (∀ a, T = Some (inr a) → kn W' a = Some (Some v1')) →
      ER W Φ K (Bind x e1 e2) ρ ρc → rwf_env Q 0 ρc →
      let u := rw_mu (rsu (rcl ℓ) 0 v1) in
      sim Φ (RV Φ Q) O (rbind (rv n e2 (rcons x u ρ) (rsu_st (rnm (rsub ℓ u)) μ1)) (fin x
        u))
        (rv (S (S m)) (Bind x (Var c) (pre K1 e2)) (rcons c (rw_v v1') ρc) μ1') O W') as
          R.
    { clear m Hm. intros T m W' v1 μ1 v1' μ1' ρc Hm HT L P' Rv S1 D1 D2 Nl Ha Hρc Dρc u.
      rewrite late_eq; auto; [|lia]. set (u' := rw_mu v1').
      assert (Vr W' Φ [kof T] (rsu (rcl ℓ) 0 v1) v1') as Rc.
      { rewrite <- (dead_rcl ℓ' v1') by auto. apply close_rel; auto. }
      assert (rwf_w Q 0 u') as Du.
      { simpl. apply (live_v Q 1); auto.
        exact ((proj1 (rwf_mono_all dead dead (fun _ h => h))) v1' 0 1 D1 (Nat.le_0_l
          1)). }
      assert (Wr W' Φ [] u (Tw u')) as Ru.
      { destruct T as [[z|a]|]; [destruct (Nl z eq_refl)| |].
        - apply w_mk with a; auto. - apply w_mn; auto. }
      apply (bind_rest n IH K1); auto; try lia.
      - eapply ER_cons; eauto; [simpl; lia|]. apply ER_new; auto; try (simpl; lia).
        eapply ER_up; eauto.
      - rewrite <- (clean_su (rsub ℓ' u') μ1') by (auto; apply rsub0; auto).
        eapply St_su; [|intros; apply dead_sub; auto|exact S1].
        intros v v' Rvv. eapply sub_rel; eauto.
        + intros δ z ->. destruct (Nl z eq_refl).
        + intros δ a ->. apply w_mc with v1'; auto. eapply Vr_weak; [apply gle_one|].
          exact Rc.
      - simpl. split; auto. split; auto. apply live_v; auto.
      - apply live_st; auto. }
    destruct (occurs x e1) eqn:Ox.
    + (* x is in a cell *)
      set (a := List.length (cells μ')). set (T := Some (inr a) : option (loc + nat)).
      set (W1 := hold W a None). set (ρc := rcons c (rw_v (r_ad a)) ρ').
      set (μc := ralloc μ' (content None)).
      do 5 (destruct m as [|m]; [lia|]). unfold late. rewrite let_eq, none_eq by lia.
      cbn [rbind]. rewrite let_eq by lia. fold a ρc μc.
      rewrite (fill_eq m c a) by (unfold ρc; cbn [rread]; rewrite String.eqb_refl; auto).
      pose proof (kn_new _ _ _ _ HS) as Ka. fold a in Ka.
      assert (ER W Φ K (Bind x e1 e2) ρ ρc) as HEc by (apply ER_new; auto; try (simpl;
        lia)).
      assert (wle W W1) as LW by (apply ext_wle, hold_ext; auto).
      apply (sim_move _ _ _ _ _ _ _ (a :: O) W1).
      { constructor; auto.
        - intros b _ E. simpl. destruct (Nat.eqb_spec b a); congruence.
        - intros b E. simpl in E. destruct (Nat.eqb b a); [discriminate|auto].
        - intros b [<-|E]; auto. }
      eapply (sim_bind Φ (fun W v μ v' μ' => Vr W (on ℓ ℓ' T Φ) [] v v' ∧
        St W (on ℓ ℓ' T Φ) μ μ' ∧ rwf dead 0 v' ∧ rwf_st dead μ' ∧
          kn W a = Some (Some v'))).
      * intros b; simpl; auto.
      * eapply sim_hide with (Φ2 := on ℓ ℓ' T Φ); [intros; eapply kill_st; eauto|].
        eapply (sim_more _ (RV (on ℓ ℓ' T Φ) Q) _ (a :: O) O (fill_ctx m a ρc)).
        -- reflexivity.
        -- intros b; simpl; auto.
        -- apply IH; auto; try lia.
           ++ intros y d Ed. simpl in Ed. destruct (String.eqb y x).
              ** injection Ed as <-. lia. ** apply Le1 in Ed. auto.
           ++ intros y w Oy Ey. rewrite look_cons in Ey. unfold tgt. cbn [cell_of].
              destruct (String.eqb_spec y x) as [->|N].
              ** injection Ey as <-. exists (Ta a). unfold ρc.
                 rewrite look_cons, String.eqb_refl.
                 split; auto. apply w_fc. left. auto.
              ** change (∃ t, tgt K1 ρc y = Some t ∧ Wr W1 (on ℓ ℓ' T Φ) [] w t).
                 unfold K1. rewrite tgt_drop1 by auto. eapply ER_up;
                   [exact LW| |auto|exact Ey].
                 eapply ER_on; [exact Lρ| |exact HEc]. unfold ρc. simpl. lia.
           ++ apply St_cell. apply St_on; auto.
           ++ simpl. auto.
           ++ apply rwf_alloc; simpl; auto.
           ++ intros b [<-|I']; simpl.
              ** rewrite Nat.eqb_refl. auto.
              ** destruct (Nat.eqb_spec b a); [auto|apply P; auto].
        -- intros W' v1 μ1 v1' μ1' L P' (Rv & S1 & D1 & D2).
           assert (kn W' a = Some None) as Kp by (apply P'; simpl; auto).
           assert (rwf dead 0 v1') as D1' by (eapply dead_v; eauto).
           rewrite (fill_ok _ _ _ _ _ _ (st_kn _ _ _ _ S1 _ _ Kp)).
           pose proof (hold_wle W' a v1' (or_introl Kp)) as L2.
           exists (hold W' a (Some v1')), v1', (rupd μ1' a (content (Some v1'))).
           split; [constructor|]. split; [|split; [|split; [|split; [|split; [|split]]]]].
           ++ constructor; auto.
              ** intros b Nb E. simpl. destruct (Nat.eqb_spec b a); auto.
                 subst. destruct Nb. simpl. auto.
              ** intros b E. simpl in E. destruct (Nat.eqb b a); [discriminate|auto].
              ** intros b E. left. simpl. auto.
           ++ intros b I'. simpl. destruct (Nat.eqb_spec b a) as [->|].
              ** apply P in I'. congruence. ** apply P'. simpl. auto.
           ++ eapply Vr_up; eauto.
           ++ apply St_fill; auto.
           ++ auto.
           ++ apply rwf_upd; [eapply dead_st; eauto|]. simpl. auto.
           ++ simpl. rewrite Nat.eqb_refl. auto.
      * intros W' v1 μ1 v1' μ1' L P' (Rv & S1 & D1 & D2 & Kv).
        apply (R T); auto; try lia.
        -- intros z [=]. -- eapply wle_trans; eauto. -- intros z [=].
        -- intros b [= <-]. auto. -- unfold ρc. simpl. auto.
    + (* x does not occur in e1 *)
      do 3 (destruct m as [|m]; [lia|]). unfold late. rewrite let_eq by lia.
      eapply (sim_bind Φ (RV (on ℓ ℓ' None Φ) Q)); [apply incl_refl| |].
      * eapply sim_hide with (Φ2 := on ℓ ℓ' None Φ); [intros; eapply kill_st; eauto|].
        apply IH; auto; try lia.
        -- intros y w Oy Ey. rewrite look_cons in Ey.
           destruct (String.eqb_spec y x) as [->|N]; [congruence|].
           unfold K1. rewrite tgt_drop1 by auto. eapply ER_on; eauto.
        -- apply St_on; auto.
      * intros W' v1 μ1 v1' μ1' L P' (Rv & S1 & D1 & D2). apply (R None); auto; try lia.
        -- intros z [=]. -- eapply dead_v; eauto. -- eapply dead_st; eauto.
        -- intros z [=]. -- intros z [=].
Qed.

(** ** All terms *)

(** The variables of a part of a term. *)
Ltac occ := let y := fresh "y" in let O := fresh "Oy" in intros y O; simpl in O |- *;
  rewrite ?O, ?orb_true_r; auto.

(** Split a conjunction of 4 parts. *)
Ltac ok4 := split; [|split; [|split]].

(** The translation simulates a list of terms. *)
Lemma rvs_sim n (IH : Sim n) K W0 Φ Q ρ ρ' m : 6 * n ≤ m → rwf_env Q 0 ρ' → Q 0 →
  ∀ es W O μ μ', longer K (Cstr "" es) → ER W0 Φ K (Cstr "" es) ρ ρ' → wle W0 W →
  St W Φ μ μ' → rwf_st Q μ' → (quiet K (Cstr "" es) = true ∨ ∀ ℓ, Q ℓ → dead ℓ) →
    pend O W →
  sim Φ (RL Φ Q) O (rvs (fun e μ => rv n e ρ μ) es μ)
    (rvs (fun e μ => rv m e ρ' μ) (pre_list K es) μ') O W.
Proof.
  intros Hm Hρ Q0. induction es as [|e es IHs]; intros W O μ μ' HL HE L0 HS Hμ HQ P;
    cbn [rvs pre_list].
  - apply sim_ok; auto. ok4; simpl; auto. constructor.
  - assert (quiet K e = true ∨ ∀ ℓ, Q ℓ → dead ℓ) as HQ1.
    { destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. tauto. }
    assert (quiet K (Cstr "" es) = true ∨ ∀ ℓ, Q ℓ → dead ℓ) as HQ2.
    { destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. simpl.
    tauto. }
    eapply sim_bind; [apply incl_refl| |].
    + apply IH; eauto.
      * eapply longer_sub; [exact HL|simpl; lia].
      * eapply ER_sub; [|eapply ER_up; eauto]. occ.
    + intros W1 v μ1 v' μ1' L P' (Rv & S1 & D1 & D2). eapply sim_bind;
        [apply incl_refl| |].
      * apply IHs; auto.
        -- eapply longer_sub; [exact HL|simpl; lia].
        -- eapply ER_sub; [|exact HE]. occ.
        -- eapply wle_trans; eauto.
      * intros W2 vs μ2 vs' μ2' L2 P2 (Rvs & S2 & D3 & D4). apply sim_ok; auto.
        ok4; simpl; auto. constructor; auto. eapply Vr_up; eauto.
Qed.

(** The translation simulates each term at each fuel. *)
Lemma pre_sim n : Sim n.
Proof.
  induction n as [|n IH]; [intros ?; intros; exact I|].
  intros e K W Φ Q O ρ ρ' μ μ' m Hm HL HE HS Hρ Hμ Q0 HQ P.
  destruct e as [x|x e|e1 e2|e1 e2| |x e1 e2|c es|e bs|e|e|e1 e2| |e|];
    [| | | | |apply bind_sim; auto| | | | | | | |]; destruct m as [|m]; try lia.
  - (* variable *)
    rewrite rv_var, rread_look. destruct (look x ρ) as [w|] eqn:Ew; [|exact I].
    destruct (rforce w) as [v|] eqn:Ev; [|exact I]. cbn [opt].
    destruct (HE x w) as (t & Et & Rt); auto; [apply String.eqb_refl|].
    cbn [pre quiet] in *. unfold tgt in Et. destruct (cell_of K x) as [c|] eqn:Ec.
    + destruct HQ as [HQ|HQ]; [discriminate|].
      destruct (look c ρ') as [[[| | |a]| |]|] eqn:Lc; try discriminate.
      injection Et as <-.
      destruct (force_cell _ _ _ _ _ Rt Ev) as (v' & Kv & Rv).
      destruct (wait_run (S m) c a v' ρ' μ') as (k & E1 & E2); try lia.
      * rewrite rread_look, Lc. auto. * eapply dead_st; eauto.
      * apply (st_kn _ _ _ _ HS _ _ Kv).
      * rewrite E1. eapply sim_reach; [apply reach_1; rewrite E2; apply reach_0|].
        apply sim_ok; auto. ok4; auto. apply live_v; auto.
        eapply st_wf; eauto.
    + destruct (look x ρ') as [w'|] eqn:Lw; [|discriminate]. injection Et as <-.
      destruct (force_rel _ _ _ _ _ Rt Ev) as (v' & Ev' & Rv).
      rewrite rv_var, rread_look, Lw, Ev'. cbn [opt]. apply sim_ok; auto.
      ok4; auto. apply (rwf_read Q x ρ'); auto. rewrite rread_look, Lw. auto.
  - (* function *)
    cbn [pre]. rewrite !rv_fn. apply sim_ok; auto. ok4; auto. constructor; auto.
    + intros y w Oy Ey. destruct (HE y w Oy Ey) as (t & Et & _). congruence.
    + intros y w t Oy Ey Et. destruct (HE y w Oy Ey) as (t' & Et' & R). congruence.
  - (* application *)
    destruct HQ as [HQ|HQ]; [discriminate|]. cbn [pre]. rewrite !rv_app.
    eapply sim_bind; [apply incl_refl|apply IH; eauto; try lia|].
    + eapply longer_sub; [exact HL|simpl; lia]. + eapply ER_sub; [|exact HE]. occ.
    + intros W1 f μ1 f' μ1' L P1 (Rf & S1 & D1 & D2).
      eapply sim_bind; [apply incl_refl|apply IH; eauto; try lia|].
      * eapply longer_sub; [exact HL|simpl; lia].
      * eapply ER_sub; [|eapply ER_up; eauto]. occ.
      * intros W2 a μ2 a' μ2' L2 P2 (Ra & S2 & D3 & D4).
        inversion Rf as [|? K1 x e ρ1 ρ1' HL1 Hs Hr| |]; subst; try exact I.
        apply IH; auto; try lia.
        -- eapply longer_drops; [exact HL1|simpl; lia].
        -- eapply ER_cons with (e := Fn x e); auto.
           ++ constructor. exact Ra.
           ++ intros y Oy N. simpl. rewrite (proj2 (String.eqb_neq y x) N). auto.
           ++ simpl. lia.
           ++ eapply ER_up; eauto. intros y w Oy Ey.
              destruct (tgt K1 ρ1' y) as [t|] eqn:T; [eauto|]. destruct (Hs y w Oy Ey T).
        -- simpl in *. auto.
  - (* link *)
    cbn [pre]. rewrite !rv_link.
    assert (quiet K e1 = true ∨ ∀ ℓ, Q ℓ → dead ℓ) as HQ1.
    { destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. tauto. }
    assert (quiet [] e2 = true ∨ ∀ ℓ, Q ℓ → dead ℓ) as HQ2.
    { destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. tauto. }
    eapply sim_bind; [apply incl_refl|apply IH; eauto; try lia|].
    + eapply longer_sub; [exact HL|simpl; lia].
    + intros W1 f μ1 f' μ1' L P1 (Rf & S1 & D1 & D2). inversion Rf; subst; try exact I.
      apply IH; auto; try lia; [apply longer_nil|apply ER_exp; auto].
  - (* empty module *)
    cbn [pre]. rewrite !rv_mt. apply sim_ok; auto. ok4; simpl; auto.
    constructor. constructor.
  - (* constructor *)
    cbn [pre]. rewrite !rv_cstr. eapply sim_bind; [apply incl_refl| |].
    + eapply rvs_sim; eauto using wle_refl. lia.
    + intros W1 vs μ1 vs' μ1' L P1 (Rf & S1 & D1 & D2). apply sim_ok; auto.
      ok4; simpl; auto. constructor. auto.
  - (* case *)
    cbn [pre]. rewrite !rv_case.
    assert (quiet K e = true ∨ ∀ ℓ, Q ℓ → dead ℓ) as HQ1.
    { destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. tauto. }
    eapply sim_bind; [apply incl_refl|apply IH; eauto; try lia|].
    + eapply longer_sub; [exact HL|simpl; lia]. + eapply ER_sub; [|exact HE]. occ.
    + intros W1 f μ1 f' μ1' L P1 (Rf & S1 & D1 & D2).
      inversion Rf as [| |? c vs vs' Rvs|]; subst; try exact I.
      destruct (rsel c (rlen vs) bs) as [[xs e']|] eqn:Es; [|exact I].
      destruct (rsel_pre K _ _ _ _ _ Es) as (E1 & E2 & E3 & E4 & E5 & E6).
      assert (rlen vs' = rlen vs) as El.
      { clear - Rvs. induction Rvs; simpl; auto. }
      rewrite El, E1. apply IH; auto; try lia.
      * eapply longer_drops; [exact HL|simpl; lia].
      * eapply ER_bindV with (e := Case e bs); eauto.
        -- intros y Oy B. simpl. rewrite (E5 y Oy B). apply orb_true_r.
        -- simpl. lia. -- eapply ER_up; eauto.
      * apply rwf_bindV; auto.
      * destruct HQ as [HQ|HQ]; auto. simpl in HQ. apply andb_true_iff in HQ. tauto.
  - (* allocation *)
    cbn [pre]. rewrite !rv_ref. eapply sim_bind; [apply incl_refl|apply IH; eauto; lia|].
    intros W1 v μ1 v' μ1' L P1 (Rv & S1 & D1 & D2).
    destruct (St_alloc _ _ _ _ S1 _ _ Rv) as [S2 N2]. pose proof (more_ext W1 μ1') as X.
    exists (more W1 μ1'), (r_ad (List.length (cells μ1'))), (ralloc μ1' v').
    split; [constructor|]. split; [|split; [|split; [|split; [|split]]]]; auto.
    + constructor; auto. apply ext_wle; auto.
    + constructor. auto. + simpl. auto. + apply rwf_alloc; auto.
  - (* read *)
    destruct HQ as [HQ|HQ]; [discriminate|]. cbn [pre]. rewrite rv_get, get_eq by lia.
    eapply sim_bind; [apply incl_refl|apply IH; eauto; lia|].
    intros W1 v μ1 v' μ1' L P1 (Rv & S1 & D1 & D2). rewrite get_run by lia.
    inversion Rv as [| | |? k k' Ek]; subst; try exact I.
    destruct (nth_error (cells μ1) k) as [v|] eqn:Ev; [|exact I].
    destruct (st_cell _ _ _ _ S1 _ _ Ev) as (k2 & v' & N1 & N2 & R).
    rewrite Ek in N1. injection N1 as <-.
    eapply sim_reach; [apply reach_1; rewrite N2; apply reach_0|]. apply sim_ok; auto.
    ok4; auto. eapply rwf_cell; eauto.
  - (* write *)
    destruct HQ as [HQ|HQ]; [discriminate|]. cbn [pre]. destruct m as [|m]; [lia|].
    rewrite rv_put, put_eq by lia.
    eapply (sim_bind Φ (fun W a μ f μ' => ∃ a', RV Φ Q W a μ a' μ' ∧ f = r_clos "v"
      (Seq Yield (Put (Var "a") (Var "v"))) (rcons "a" (rw_v a') ρ')));
        [apply incl_refl| |].
    + eapply (sim_more Φ (RV Φ Q) _ O O (fun t => rbind t _));
        [reflexivity|apply incl_refl| |].
      * apply IH; eauto; try lia.
        -- eapply longer_sub; [exact HL|simpl; lia]. -- eapply ER_sub; [|exact HE]. occ.
      * intros W1 a μ1 a' μ1' L P1 R. eexists W1, _, μ1'.
        split; [destruct m as [|m]; [lia|]; cbn [rbind]; rewrite rv_fn; constructor|].
        split; [apply move_refl|]. eauto.
    + intros W1 a μ1 f μ1' L P1 (a' & (Ra & S1 & D1 & D2) & ->).
      eapply sim_bind; [apply incl_refl|apply IH; eauto; try lia|].
      * eapply longer_sub; [exact HL|simpl; lia].
      * eapply ER_sub; [|eapply ER_up; eauto]. occ.
      * intros W2 v μ2 v' μ2' L2 P2 (Rv & S2 & D3 & D4). rewrite put_run by lia.
        inversion Ra as [| | |? k k' Ek]; subst; try exact I.
        destruct (nth_error (cells μ2) k) as [v0|] eqn:Ev; [|exact I].
        destruct (st_cell _ _ _ _ S2 _ _ Ev) as (k2 & v0' & N1 & N2 & R).
        apply (proj1 L2) in Ek. rewrite Ek in N1. injection N1 as <-.
        eapply sim_reach; [apply reach_1; rewrite N2; apply reach_0|]. apply sim_ok; auto.
        split; [auto|]. split; [apply St_upd; auto|]. split; auto. apply rwf_upd; auto.
  - (* choice *)
    cbn [pre]. rewrite !rv_flip. apply sim_ok; auto.
    rewrite (st_orc _ _ _ _ HS), (st_cnt _ _ _ _ HS). split; [constructor; constructor|].
    split; [apply St_flip; auto|]. split; [simpl; auto|]. apply rwf_flip. auto.
  - (* fork *)
    cbn [pre]. rewrite !rv_fork. eapply sim_bind; [apply incl_refl|apply IH; eauto; lia|].
    intros W1 v μ1 v' μ1' L P1 (Rv & S1 & D1 & D2). apply sim_ok; auto.
    split; [constructor; constructor|]. split; [apply St_fork; auto|].
    split; [simpl; auto|]. apply rwf_fork; auto.
  - (* yield *)
    destruct HQ as [HQ|HQ]; [discriminate|]. cbn [pre]. rewrite !rv_yield.
    exists W, O, μ', (fun μ => Ok runit μ). split; [constructor|]. split;
      [apply move_refl|].
    split; auto. split; [apply incl_refl|]. split; auto. split; [eapply dead_st; eauto|].
    intros W2 μ2 μ2' L P2 S2 D2. apply sim_ok; auto. split; [constructor; constructor|].
    split; [apply St_bot; auto|]. split; [simpl; auto|]. apply live_st; auto.
Qed.
