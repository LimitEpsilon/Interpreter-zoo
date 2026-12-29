(** * Laws of the interpreter

    This file proves that the interpreter does not depend on the names of the
    anchors. It also proves that more fuel keeps an outcome.

    ** Main results

    - [ev_mono]: more fuel keeps an outcome.
    - [ev_wfo], [ev_wf]: the names of an outcome are names of the inputs. The
      state of a stopped thread can also have the dead anchor.
    - [ev_stop]: a stopped thread has no state for its next yield.
    - [ev_su]: replace names in the inputs, and the outcome changes in the same
      way. A renaming also keeps a run without an outcome. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names.
Import ListNotations.

(** A larger set of names keeps an anchor correct. *)
Lemma ok_mono Q Q' k a : ok Q k a → (∀ ℓ, Q ℓ → Q' ℓ) → ok Q' k a.
Proof. destruct a; simpl; auto. Qed.

(** ** States *)

(** The induction on states of the interpreter. *)
Lemma rst_ind1 (P : rst → Prop) (H0 : ∀ cs n ω fs, P (mk cs n ω fs None))
  (H1 : ∀ cs n ω fs μ, P μ → P (mk cs n ω fs (Some μ))) : ∀ μ, P μ.
Proof. fix IH 1. intros [cs n ω fs [μ|]]; [apply H1, IH|apply H0]. Qed.

(** 2 replacements in a state are 1 replacement. *)
Lemma rsu_st_su g1 g2 μ : rsu_st g2 (rsu_st g1 μ) = rsu_st
  (fun k a => rsu_w g2 k (g1 k a)) μ.
Proof.
  induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl; rewrite ?IH, !map_map;
    f_equal; apply map_ext; intros; apply rsu_su.
Qed.

(** 2 functions that agree on the anchors of a list give the same list. *)
Lemma map_rsu_ext Q g g' vs : Forall (rwf Q 0) vs → (∀ k a, ok Q k a → g k a = g' k a) →
  map (rsu g 0) vs = map (rsu g' 0) vs.
Proof.
  intros H E. induction H; simpl; f_equal; auto.
  eapply (rsu_ext Q g g' 0 0 0); [eassumption|]. intros k a. rewrite Nat.add_0_r. auto.
Qed.

(** 2 functions that agree on the anchors of a state give the same state. *)
Lemma rsu_st_ext Q g g' μ : rwf_st Q μ → (∀ k a, ok Q k a → g k a = g' k a) →
  rsu_st g μ = rsu_st g' μ.
Proof.
  intros H E. induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl in *; sp;
    rewrite ?IH, (map_rsu_ext Q g g' cs), (map_rsu_ext Q g g' fs) by auto; auto.
Qed.

(** A function that keeps the anchors of a list keeps the list. *)
Lemma map_rsu_id Q g vs : Forall (rwf Q 0) vs → (∀ k a, ok Q k a → g k a = rw_an a) →
  map (rsu g 0) vs = vs.
Proof.
  intros H E. induction H; simpl; f_equal; auto.
  eapply (rsu_id Q g 0 0); [eassumption|]. intros k a. rewrite Nat.add_0_r. auto.
Qed.

(** A function that keeps the anchors of a state keeps the state. *)
Lemma rsu_st_id Q g μ : rwf_st Q μ → (∀ k a, ok Q k a → g k a = rw_an a) → rsu_st g μ = μ.
Proof.
  intros H E. induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl in *; sp;
    rewrite ?IH, (map_rsu_id Q g cs), (map_rsu_id Q g fs) by auto; auto.
Qed.

(** A replacement keeps a list well formed. *)
Lemma map_rwf_su Q Q' g vs : Forall (rwf Q 0) vs →
  (∀ k a, ok Q k a → rwf_w Q' k (g k a)) →
  Forall (rwf Q' 0) (map (rsu g 0) vs).
Proof.
  intros H E. induction H; simpl; constructor; auto.
  eapply (rwf_su Q Q' g 0 0 0); [eassumption|]. intros k a. rewrite !Nat.add_0_r. auto.
Qed.

(** A replacement keeps a state well formed. *)
Lemma rwf_st_su Q Q' g μ : rwf_st Q μ → (∀ k a, ok Q k a → rwf_w Q' k (g k a)) →
  rwf_st Q' (rsu_st g μ).
Proof.
  intros H E. induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl in *; sp;
    eauto using map_rwf_su.
Qed.

(** A list is well formed when its replacement is well formed. *)
Lemma map_rwf_su_inv Q Q' g vs : Forall (rwf Q' 0) (map (rsu g 0) vs) →
  (∀ k a, rwf_w Q' k (g k a) → ok Q k a) → Forall (rwf Q 0) vs.
Proof.
  rewrite Forall_map. intros H E. eapply Forall_impl; [|exact H]. simpl.
  intros v Hv. eapply (rwf_su_inv Q Q' g 0 0 0); [eassumption|]. intros k a.
  rewrite !Nat.add_0_r. auto.
Qed.

(** A state is well formed when its replacement is well formed. *)
Lemma rwf_st_su_inv Q Q' g μ : rwf_st Q' (rsu_st g μ) →
  (∀ k a, rwf_w Q' k (g k a) → ok Q k a) → rwf_st Q μ.
Proof.
  intros H E. induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl in *; sp;
    eauto using map_rwf_su_inv.
Qed.

(** A larger set of names keeps a state well formed. *)
Lemma rwf_st_mono Q Q' μ : rwf_st Q μ → (∀ ℓ, Q ℓ → Q' ℓ) → rwf_st Q' μ.
Proof.
  intros H E. assert (∀ vs, Forall (rwf Q 0) vs → Forall (rwf Q' 0) vs) as L.
  { intros vs Hv. eapply Forall_impl; [|exact Hv]. intros v ?. eapply rwf_mono; eauto. }
  induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; simpl in *; sp; auto.
Qed.

(** Each name of a list is at most the largest name of the list. *)
Lemma rwf_l_sup Q vs n : Forall (rwf Q 0) vs → rsup_l vs ≤ n →
  Forall (rwf (fun ℓ => Q ℓ ∧ ℓ ≤ n) 0) vs.
Proof.
  unfold rsup_l. induction 1; simpl; intros; constructor; [|apply IHForall; lia].
  apply rwf_sup; auto. lia.
Qed.

(** Each name of a state is at most the largest name of the state. *)
Lemma rwf_st_sup Q μ n : rwf_st Q μ → rsup_st μ ≤ n → rwf_st (fun ℓ => Q ℓ ∧ ℓ ≤ n) μ.
Proof.
  intros H E. induction μ as [cs k ω fs|cs k ω fs μ IH] using rst_ind1; simpl in *; sp;
    try apply rwf_l_sup; try apply IH; auto; lia.
Qed.

(** The parts of a state after a replacement. *)
Lemma rsu_cells g μ : cells (rsu_st g μ) = map (rsu g 0) (cells μ).
Proof. destruct μ. reflexivity. Qed.
Lemma rsu_cnt g μ : cnt (rsu_st g μ) = cnt μ. Proof. destruct μ. reflexivity. Qed.
Lemma rsu_orc g μ : orc (rsu_st g μ) = orc μ. Proof. destruct μ. reflexivity. Qed.
Lemma rsu_forks g μ : forks (rsu_st g μ) = map (rsu g 0) (forks μ).
Proof. destruct μ. reflexivity. Qed.
Lemma rsu_nx g μ : nx (rsu_st g μ) = option_map (rsu_st g) (nx μ).
Proof. destruct μ. reflexivity. Qed.

(** A replacement commutes with each operation on states. *)
Lemma rsu_next g μ μ1 : rsu_st g (rnext μ μ1) = rnext (rsu_st g μ) (rsu_st g μ1).
Proof. destruct μ. reflexivity. Qed.
Lemma rsu_alloc g μ v : rsu_st g (ralloc μ v) = ralloc (rsu_st g μ) (rsu g 0 v).
Proof. destruct μ. unfold ralloc. simpl. rewrite map_app. reflexivity. Qed.
Lemma rsu_flip g μ : rsu_st g (rflip μ) = rflip (rsu_st g μ).
Proof. destruct μ. reflexivity. Qed.
Lemma rsu_fork g μ v : rsu_st g (rfork μ v) = rfork (rsu_st g μ) (rsu g 0 v).
Proof. destruct μ. unfold rfork. simpl. rewrite map_app. reflexivity. Qed.

(** ** Reads *)

(** The unrolling of a well-formed value is well formed. *)
Lemma rwf_unroll Q v : rwf Q 1 v → rwf Q 0 (runroll v).
Proof.
  intros H. eapply (rwf_su Q Q (run_ v) 1 0 0); eauto.
  intros k [i|ℓ] Ha; simpl in *; auto.
  rewrite !Nat.add_0_r. beq; simpl; [|lia].
  eapply (proj1 (rwf_mono_all Q Q (fun _ x => x))); eauto. lia.
Qed.

(** The value of a variable is well formed. *)
Lemma rwf_read Q x ρ v : rwf_env Q 0 ρ → rread x ρ = Some v → rwf Q 0 v.
Proof.
  induction ρ as [|y w ρ IH]; simpl; [discriminate|]. intros [Hw Hρ].
  destruct (String.eqb x y); auto.
  destruct w; simpl in *; intros [= <-]; auto. apply rwf_unroll; auto.
Qed.

(** A field is well formed. *)
Lemma rwf_nth Q i vs v : rwf_vls Q 0 vs → rnth i vs = Some v → rwf Q 0 v.
Proof.
  revert i. induction vs; intros [|i]; simpl; try discriminate; intros []; auto.
  - intros [= <-]; auto. - eauto.
Qed.

(** An environment with pattern variables is well formed. *)
Lemma rwf_bindV Q xs vs ρ : rwf_vls Q 0 vs → rwf_env Q 0 ρ → rwf_env Q 0 (rbindV xs vs ρ).
Proof. revert vs. induction xs; intros [|v vs]; simpl; auto. intros [] ?. auto. Qed.
(** The value of a cell is well formed. *)
Lemma rwf_cell Q μ k v : rwf_st Q μ → nth_error (cells μ) k = Some v → rwf Q 0 v.
Proof.
  destruct μ. simpl. intros [H _] E. eapply Forall_forall in H; [exact H|].
  eapply nth_error_In; eauto.
Qed.
(** An allocation keeps a state well formed. *)
Lemma rwf_alloc Q μ v : rwf_st Q μ → rwf Q 0 v → rwf_st Q (ralloc μ v).
Proof. destruct μ. simpl. intros [] ?. split; auto. apply Forall_app. auto. Qed.
(** The start of a thread keeps a state well formed. *)
Lemma rwf_fork Q μ v : rwf_st Q μ → rwf Q 0 v → rwf_st Q (rfork μ v).
Proof. destruct μ. simpl. intros (? & ? & ?) ?. rewrite Forall_app. auto. Qed.
(** An answer for the next yield keeps a state well formed. *)
Lemma rwf_next Q μ μ1 : rwf_st Q μ → rwf_st Q μ1 → rwf_st Q (rnext μ μ1).
Proof. destruct μ. simpl. tauto. Qed.
(** A choice keeps a state well formed. *)
Lemma rwf_flip Q μ : rwf_st Q μ → rwf_st Q (rflip μ).
Proof. destruct μ. auto. Qed.
(** The state at the end of the next yield is well formed. *)
Lemma rwf_nx Q μ μ1 : rwf_st Q μ → nx μ = Some μ1 → rwf_st Q μ1.
Proof. destruct μ. simpl. intros (_ & _ & H) ->. exact H. Qed.
(** A write keeps a state well formed. *)
Lemma rwf_upd Q μ k v : rwf_st Q μ → rwf Q 0 v → rwf_st Q (rupd μ k v).
Proof.
  destruct μ. simpl. intros [H ?] Hv. split; auto. clear -H Hv. revert k.
  induction H; intros [|k]; simpl; constructor; auto.
Qed.

(** ** Fuel *)

(** A stronger evaluator keeps the result of a list of terms. *)
Lemma evs_mono (f g : tm → rst → option (out rvl)) (H : ∀ e μ o, f e μ = Some o →
  g e μ = Some o) es :
  ∀ μ o, evs f es μ = Some o → evs g es μ = Some o.
Proof.
  induction es as [|e es IH]; simpl; auto. intros μ o.
  destruct (f e μ) as [[v μ1|μ1]|] eqn:E; [| |discriminate]; rewrite (H _ _ _ E); auto.
  destruct (evs f es μ1) as [[vs μ2|μ2]|] eqn:E2; [| |discriminate]; rewrite (IH _ _ E2);
    auto.
Qed.

(** Do a case analysis on each subterm that [ev] evaluates. *)
Ltac evd := repeat match goal with
  | H : context [match ev ?n ?e ?ρ ?μ with _ => _ end] |- _ => let E := fresh "E" in
      destruct (ev n e ρ μ) as [[? ?|?]|] eqn:E; [| |discriminate]
  | H : context [match hide ?ℓ (ev ?n ?e ?ρ ?μ) with _ => _ end] |- _ =>
      let E := fresh "E" in
      destruct (ev n e ρ μ) as [[? ?|?]|] eqn:E; cbn [hide] in H; [| |discriminate]
  end.

(** 1 more unit of fuel keeps a result. *)
Lemma ev_S n : ∀ e ρ μ o, ev n e ρ μ = Some o → ev (S n) e ρ μ = Some o.
Proof.
  induction n as [|n IH]; [discriminate|]. intros e ρ μ o H. remember (S n) as m.
  rewrite Heqm in H. simpl in H |- *. subst m.
  destruct e; auto; evd; repeat match goal with E : ev n _ _ _ = _ |- _ =>
    rewrite (IH _ _ _ _ E); clear E; cbn [hide] end; auto.
  - destruct a; auto; discriminate.
  - destruct a; auto; discriminate.
  - destruct (evs _ es μ) as [p|] eqn:E; [|discriminate].
    erewrite evs_mono; [|intros ? ? ? Hx; apply IH, Hx|exact E]. auto.
  - destruct a; auto; try discriminate.
    destruct (rsel c (rlen vs) bs) as [[xs e']|]; auto.
Qed.

(** More fuel keeps a result. *)
Lemma ev_mono n m e ρ μ o : n ≤ m → ev n e ρ μ = Some o → ev m e ρ μ = Some o.
Proof. induction 1; auto. intros. apply ev_S. auto. Qed.

(** 2 runs of the same term have the same outcome. *)
Lemma ev_det n m e ρ μ o o' : ev n e ρ μ = Some o → ev m e ρ μ = Some o' → o = o'.
Proof.
  intros H H'. apply (ev_mono n (Nat.max n m)) in H; [|lia].
  apply (ev_mono m (Nat.max n m)) in H'; [|lia]. congruence.
Qed.

(** The same fact for a list of terms. *)
Lemma evs_stop (f : tm → rst → option (out rvl)) (H : ∀ e μ μ', f e μ = Some (Stop μ') →
  nx μ' = None) es : ∀ μ μ', evs f es μ = Some (Stop μ') → nx μ' = None.
Proof.
  induction es as [|e es IH]; simpl; [discriminate|]. intros μ μ'.
  destruct (f e μ) as [[v μ1|μ1]|] eqn:E; [|intros [= <-]; eauto|discriminate].
  destruct (evs f es μ1) as [[vs μ2|μ2]|] eqn:E2; try discriminate. intros [= <-]. eauto.
Qed.

(** A thread stops only when no other thread gave an answer. *)
Lemma ev_stop n : ∀ e ρ μ μ', ev n e ρ μ = Some (Stop μ') → nx μ' = None.
Proof.
  induction n as [|n IH]; [discriminate|]. intros e ρ μ μ' H. simpl in H.
  destruct e; try discriminate; evd; eauto; try (injection H as <-; eauto; fail);
    try (destruct a; try discriminate; eauto; fail).
  - destruct (rread x ρ); discriminate.
  - destruct a0; discriminate.
  - injection H as <-. rewrite rsu_nx, (IH _ _ _ _ E). auto.
  - destruct (evs _ es μ) as [[vs μ1|μ1]|] eqn:E; try discriminate. injection H as <-.
    eapply evs_stop; [|exact E]. intros ? ? ? Hx. eapply IH, Hx.
  - destruct a; try discriminate. destruct (rsel _ _ _) as [[? ?]|]; [eauto|discriminate].
  - destruct a; try discriminate. destruct (nth_error _ _); discriminate.
  - destruct a; try discriminate. destruct (nth_error _ _); discriminate.
  - destruct (nx μ) eqn:E; [discriminate|]. injection H as <-. auto.
Qed.

(** ** The names of a result are names of the inputs *)

(** The names of an outcome are in [Q]. The state of a stopped thread can also
    have the dead anchor. *)
Definition rwfo {A} (P : A → Prop) (Q : loc → Prop) (o : out A) : Prop :=
  match o with
  | Done r μ => P r ∧ rwf_st Q μ | Stop μ => rwf_st (fun ℓ => Q ℓ ∨ ℓ = 0) μ
  end.

(** The results of a list of terms are well formed. *)
Lemma evs_wf Q f (Hf : ∀ e μ o, rwf_st Q μ → f e μ = Some o → rwfo (rwf Q 0) Q o) es :
  ∀ μ o, rwf_st Q μ → evs f es μ = Some o → rwfo (rwf_vls Q 0) Q o.
Proof.
  induction es as [|e es IH]; simpl; intros μ o Hμ.
  - intros [= <-]. simpl. auto.
  - destruct (f e μ) as [[v μ1|μ1]|] eqn:E; [| |discriminate]; apply Hf in E; auto;
      [|intros [= <-]; exact E]. destruct E as [? ?].
    destruct (evs f es μ1) as [[vs1 μ2|μ2]|] eqn:E2; [| |discriminate];
      apply IH in E2; auto; intros [= <-]; simpl in *; tauto.
Qed.

(** A closed value is well formed under 1 recursive value. *)
Lemma rwf_close Q ℓ v : rwf (fun x => Q x ∨ x = ℓ) 0 v → rwf Q 1 (rsu (rcl ℓ) 0 v).
Proof.
  intros H. eapply (rwf_su _ _ _ 0 1 0); eauto. intros k [i|x] Ha; simpl in *; [lia|].
  beq; simpl; [lia|]. destruct Ha; auto; contradiction.
Qed.

(** A weak value without open indices is well formed at each depth. *)
Lemma rwf_w_lift Q w k : rwf_w Q 0 w → rwf_w Q k w.
Proof.
  intros H. eapply (proj1 (proj2 (proj2 (rwf_mono_all Q Q (fun _ x => x))))); eauto. lia.
Qed.

(** The replacement of a name keeps a state well formed. *)
Lemma rwf_sub_st Q ℓ w μ : rwf_st (fun x => Q x ∨ x = ℓ) μ → rwf_w Q 0 w →
  rwf_st Q (rsu_st (rnm (rsub ℓ w)) μ).
Proof.
  intros H Hw. eapply rwf_st_su; eauto. intros k [i|x] Ha; simpl in *; auto. unfold rsub.
  beq; simpl; [apply rwf_w_lift; auto|].
  destruct Ha; auto; contradiction.
Qed.

(** The dead anchor takes the place of a name. *)
Lemma rwf_hide Q ℓ μ : rwf_st (fun x => (Q x ∨ x = ℓ) ∨ x = 0) μ →
  rwf_st (fun x => Q x ∨ x = 0) (rsu_st (rnm (rrn (kap ℓ))) μ).
Proof.
  intros H. eapply rwf_st_su; eauto. intros k [i|x] Ha; simpl in *; auto.
  unfold kap. beq; tauto.
Qed.

(** The names of a result are names of the inputs. *)
Lemma ev_wfo n : ∀ Q e ρ μ o, rwf_env Q 0 ρ → rwf_st Q μ → ev n e ρ μ = Some o →
  rwfo (rwf Q 0) Q o.
Proof.
  induction n as [|n IH]; [discriminate|]. intros Q e ρ μ o Hρ Hμ H. simpl in H.
  (** Use the induction hypothesis for each subterm. *)
  Ltac wfs IH Q := repeat match goal with X : ev _ _ _ _ = Some _ |- _ =>
    apply IH with (Q := Q) in X; [simpl in X; sp|simpl; auto; fail|simpl; auto; fail] end.
  destruct e; try (injection H as <-; simpl; auto; fail).
  - destruct (rread x ρ) eqn:E; [|discriminate]. injection H as <-. split; auto.
    eapply rwf_read; eauto.
  - evd; try injection H as <-; wfs IH Q; auto.
    destruct a; try discriminate. eapply IH in H; simpl in *; eauto.
  - evd; try injection H as <-; wfs IH Q; auto. destruct a; try discriminate.
    eapply IH in H; simpl in *; eauto.
  - set (ℓ := rfresh ρ μ) in *.
    assert (rwf_env (fun x => Q x ∨ x = ℓ) 0 (rcons x (rw_an (F ℓ)) ρ)) as W1
      by (split; simpl; auto; eapply rwf_mono_env; eauto).
    assert (rwf_st (fun x => Q x ∨ x = ℓ) μ) as W2 by (eapply rwf_st_mono; eauto).
    destruct (ev n e1 _ _) as [[v1 μ1|μ1]|] eqn:E; [| |discriminate]; cbn [hide] in H;
      apply (IH _ _ _ _ _ W1 W2) in E; [|injection H as <-; apply rwf_hide, E].
    destruct E as [E1 E2]. pose proof (rwf_close _ _ _ E1) as E3.
    destruct (ev n e2 _ _) as [[v2 μ2|μ2]|] eqn:E4; [| |discriminate];
      (apply IH with (Q := Q) in E4; [|simpl; auto|apply rwf_sub_st; auto]);
      [|injection H as <-; exact E4].
    destruct E4 as [? ?]. destruct v2; try discriminate. injection H as <-. simpl in *.
    auto.
  - destruct (evs _ es μ) as [o1|] eqn:E; [|discriminate].
    apply (evs_wf Q) in E;
      [|intros ? ? ? ? Hx; eapply IH; [exact Hρ| |exact Hx]; auto|auto].
    destruct o1; injection H as <-; exact E.
  - evd; try injection H as <-; wfs IH Q; auto. destruct a; try discriminate.
    destruct (rsel _ _ _) as [[xs e']|]; [|discriminate].
    eapply IH in H; eauto. apply rwf_bindV; auto.
  - evd; injection H as <-; wfs IH Q; auto. split; simpl; auto. apply rwf_alloc; auto.
  - evd; try injection H as <-; wfs IH Q; auto. destruct a; try discriminate.
    destruct (nth_error _ _) eqn:E; [|discriminate].
    injection H as <-. split; auto. eapply rwf_cell; eauto.
  - evd; try injection H as <-; wfs IH Q; auto.
    destruct a; try discriminate.
    destruct (nth_error _ _); [|discriminate]. injection H as <-. split; auto.
    apply rwf_upd; auto.
  - injection H as <-. split; simpl; auto. apply rwf_flip; auto.
  - evd; injection H as <-; wfs IH Q; auto. split; simpl; auto. apply rwf_fork; auto.
  - destruct (nx μ) eqn:E; injection H as <-; simpl.
    + split; auto. eapply rwf_nx; eauto. + eapply rwf_st_mono; eauto.
Qed.

(** The same fact for a thread that is done. *)
Lemma ev_wf n Q e ρ μ r μ' : rwf_env Q 0 ρ → rwf_st Q μ → ev n e ρ μ = Some (Done r μ') →
  rwf Q 0 r ∧ rwf_st Q μ'.
Proof. intros H1 H2 H. exact (ev_wfo n Q e ρ μ _ H1 H2 H). Qed.

(** ** Renaming and replacement *)
Section su.
  (** [h] gives a weak value for each name. *)
  Context (h : loc → rwvl) (Hh : ∀ ℓ, rwf_w anyl 0 (h ℓ)).
  (** A function on names keeps a weak value when it keeps the names of this
      weak value. *)
  Lemma rsu_nm_closed Q w k j : rwf_w Q 0 w → (∀ ℓ, Q ℓ → h ℓ = rw_an (F ℓ)) →
    rsu_w (rnm h) j w = w ∧ rsu_w (rnm h) k w = w.
  Proof.
    intros H E.
    split; eapply (rsu_id_w Q _ 0); eauto; intros k' [i|ℓ] Ha; simpl in *; auto.
  Qed.
End su.

(** Each weak value that [h] gives has no open index. *)
Definition rlc (h : loc → rwvl) : Prop := ∀ ℓ, rwf_w anyl 0 (h ℓ).

(** A replacement of names does not depend on the depth. *)
Lemma rnm_depth h j k v : rsu (rnm h) j v = rsu (rnm h) k v.
Proof.
  revert v j k.
  apply (rvl_ind' (fun X => ∀ j k, rsu (rnm h) j X = rsu (rnm h) k X)
    (fun X => ∀ j k, rsu_env (rnm h) j X = rsu_env (rnm h) k X)
           (fun X => ∀ j k, rsu_w (rnm h) j X = rsu_w (rnm h) k X)
             (fun X => ∀ j k, rsu_vls (rnm h) j X = rsu_vls (rnm h) k X));
    simpl; intros; try (f_equal; auto; fail). auto.
Qed.

(** A replacement of names commutes with an unrolling. *)
Lemma rsu_unroll h v : rlc h → rwf anyl 1 v →
  rsu (rnm h) 0 (runroll v) = runroll (rsu (rnm h) 1 v).
Proof.
  intros Hh H. unfold runroll. rewrite rsu_su, (rnm_depth h 1 0), rsu_su.
  eapply (rsu_ext anyl _ _ 1 0 0); eauto.
  intros k [i|ℓ] Ha; simpl in *; rewrite ?Nat.add_0_r.
  - beq; simpl; auto. f_equal. apply rnm_depth.
  - symmetry. eapply (rsu_id_w anyl _ 0); [apply Hh|].
    intros k' [i|ℓ'] Hi; simpl in *; auto. beq; auto. lia.
Qed.

(** A read after a replacement of names. A renaming also keeps a read without a
    value. *)
Lemma rread_su h x ρ : rlc h → rwf_env anyl 0 ρ →
  match rread x ρ with
  | Some v => rread x (rsu_env (rnm h) 0 ρ) = Some (rsu (rnm h) 0 v)
  | None => (∀ ℓ, ∃ ℓ', h ℓ = rw_an (F ℓ')) → rread x (rsu_env (rnm h) 0 ρ) = None
  end.
Proof.
  intros Hh. induction ρ as [|y w ρ IH]; simpl; auto. intros [Hw Hρ].
  destruct (String.eqb x y); [|apply IH; auto].
  destruct w as [v|v|[i|ℓ]]; simpl in *; auto.
  - rewrite rsu_unroll; auto.
  - intros E. destruct (E ℓ) as [ℓ' ->]. auto.
Qed.

(** A field after a replacement. *)
Lemma rnth_su h i vs : rnth i (rsu_vls (rnm h) 0 vs) = option_map (rsu (rnm h) 0)
  (rnth i vs).
Proof. revert i. induction vs; intros [|i]; simpl; auto. Qed.
(** A replacement keeps the number of fields. *)
Lemma rlen_su g vs : rlen (rsu_vls g 0 vs) = rlen vs.
Proof. induction vs; simpl; auto. Qed.
(** Pattern variables after a replacement. *)
Lemma rbindV_su h xs vs ρ : rsu_env (rnm h) 0 (rbindV xs vs ρ) = rbindV xs
  (rsu_vls (rnm h) 0 vs) (rsu_env (rnm h) 0 ρ).
Proof. revert vs. induction xs; intros [|v vs]; simpl; auto. f_equal; auto. Qed.
(** A map commutes with a write. *)
Lemma upd_map {A B} (f : A → B) l i a : map f (upd l i a) = upd (map f l) i (f a).
Proof. revert i. induction l; intros [|i]; simpl; auto. f_equal; auto. Qed.
(** A write after a replacement. *)
Lemma rsu_upd g μ k v : rsu_st g (rupd μ k v) = rupd (rsu_st g μ) k (rsu g 0 v).
Proof. destruct μ. unfold rupd. simpl. rewrite upd_map. reflexivity. Qed.
(** A write of the value that the cell already has does not change the state. *)
Lemma rupd_same μ k v : nth_error (cells μ) k = Some v → rupd μ k v = μ.
Proof.
  destruct μ as [vs n ω fs m]. unfold rupd. simpl. intros E. f_equal. revert k E.
  induction vs as [|w vs IH]; intros [|k] E; simpl in *; try discriminate; [congruence|].
  now rewrite IH.
Qed.

(** The outcome [o'] of a run after the replacement [h] of names. A renaming
    keeps a run without a result. The state of a stopped thread can have the
    dead anchor, so its rule needs a replacement that keeps this anchor. *)
Definition sus {A} (h : loc → rwvl) (f : A → A) (o o' : option (out A)) : Prop :=
  match o with
  | Some (Done r μ) => o' = Some (Done (f r) (rsu_st (rnm h) μ))
  | Some (Stop μ) => h 0 = rw_an (F 0) → o' = Some (Stop (rsu_st (rnm h) μ))
  | None => (∀ ℓ, ∃ ℓ', h ℓ = rw_an (F ℓ')) → o' = None
  end.

(** The results of a list of terms after a replacement. *)
Lemma evs_su h (f f' : tm → rst → option (out rvl))
  (Hw : ∀ e μ r μ', rwf_st anyl μ → f e μ = Some (Done r μ') → rwf_st anyl μ')
  (H : ∀ e μ, rwf_st anyl μ → sus h (rsu (rnm h) 0) (f e μ) (f' e (rsu_st (rnm h) μ)))
    es :
  ∀ μ, rwf_st anyl μ →
    sus h (rsu_vls (rnm h) 0) (evs f es μ) (evs f' es (rsu_st (rnm h) μ)).
Proof.
  induction es as [|e es IH]; simpl; auto. intros μ Hμ. specialize (H e μ Hμ).
  destruct (f e μ) as [[r μ1|μ1]|] eqn:E; simpl in H; [|intros Hr; rewrite H; auto..].
  rewrite H. specialize (IH μ1 (Hw _ _ _ _ Hμ E)).
  destruct (evs f es μ1) as [[vs μ2|μ2]|]; simpl in *; [rewrite IH; auto|intros Hr..];
    rewrite IH; auto.
Qed.

(** The function [h], with the fresh anchor [ℓ2] for the fresh anchor [ℓ1]. *)
Definition ext_h (h : loc → rwvl) (ℓ1 ℓ2 : loc) (ℓ : loc) : rwvl := if Nat.eqb ℓ ℓ1 then
  rw_an (F ℓ2) else h ℓ.
Section step.
  Context (h : loc → rwvl) (Hh : rlc h) (ρ : renv) (μ : rst) (Hρ : rwf_env anyl 0 ρ)
    (Hμ : rwf_st anyl μ).
  Let ℓ1 := rfresh ρ μ.
  Let ℓ2 := rfresh (rsu_env (rnm h) 0 ρ) (rsu_st (rnm h) μ).

  (** A name of the inputs. It is below [ℓ1], and [ℓ2] is fresh for its image. *)
  Definition Qs (ℓ : loc) : Prop := rwf_w (fun x => x < ℓ2) 0 (h ℓ) ∧ ℓ < ℓ1.
  Let anl Q w k : rwf_w Q 0 w → rwf_w Q k w := rwf_w_lift Q w k.

  (** The names of the inputs satisfy [Qs]. *)
  Lemma Qs_ρ : rwf_env Qs 0 ρ.
  Proof.
    apply rwf_lt_env; [|unfold ℓ1, rfresh; lia].
    apply (rwf_su_inv_env _ (fun x => x < ℓ2) (rnm h) 0 0 0).
    - eapply rwf_mono_env; [apply (rwf_lt_env anyl 0 _ ℓ2)|simpl; intros ℓ []; auto];
        [|unfold ℓ2, rfresh; lia].
      apply (rwf_su_env anyl anyl _ 0 0 0); auto.
      intros k [i|ℓ] ?; simpl in *; try apply anl, Hh; auto.
    - intros k [i|ℓ]; simpl; auto. intros H. eapply rwf_drop_w; [exact H|apply Hh].
  Qed.
  Lemma Qs_μ : rwf_st Qs μ.
  Proof.
    assert (rwf_st (fun ℓ => rwf_w (fun x => x < ℓ2) 0 (h ℓ)) μ) as H.
    - apply (rwf_st_su_inv _ (fun x => x < ℓ2) (rnm h)).
      + eapply rwf_st_mono; [apply (rwf_st_sup anyl)|];
          [|apply le_n|cbv beta; unfold ℓ2, rfresh; intros ℓ [_ L]; lia].
        apply (rwf_st_su anyl anyl); auto.
        intros k [i|ℓ] ?; simpl in *; try apply anl, Hh; auto.
      + intros k [i|ℓ]; simpl; auto. intros H. eapply rwf_drop_w; [exact H|apply Hh].
    - eapply rwf_st_mono; [apply (rwf_st_sup _ _ _ H (le_n _))|]. cbv beta.
      unfold Qs, ℓ1, rfresh. intros ℓ [? L]; split; auto; lia.
  Qed.
  Let h' := ext_h h ℓ1 ℓ2.

  (** [ext_h] gives weak values without open indices, and it agrees with [h] on
      the inputs. *)
  Lemma ext_lc : rlc h'.
  Proof. intros ℓ. unfold h', ext_h. beq; simpl; auto. Qed.
  Lemma ext_old ℓ : Qs ℓ → h' ℓ = h ℓ.
  Proof. intros [_ L]. unfold h', ext_h. beq; auto. lia. Qed.
  Lemma ext_ρ : rsu_env (rnm h') 0 ρ = rsu_env (rnm h) 0 ρ.
  Proof.
    apply (rsu_ext_env Qs _ _ 0 0 0); [apply Qs_ρ|]. intros k [i|ℓ] H; simpl in *; auto.
    apply ext_old, H.
  Qed.
  Lemma ext_μ : rsu_st (rnm h') μ = rsu_st (rnm h) μ.
  Proof.
    apply (rsu_st_ext Qs); [apply Qs_μ|]. intros k [i|ℓ] H; simpl in *; auto.
    apply ext_old, H.
  Qed.

  (** Close the anchor before or after the replacement. *)
  Lemma ext_close v : rwf (fun x => Qs x ∨ x = ℓ1) 0 v →
    rsu (rcl ℓ2) 0 (rsu (rnm h') 0 v) = rsu (rnm h) 1 (rsu (rcl ℓ1) 0 v).
  Proof.
    intros H. rewrite (rnm_depth h 1 0), !rsu_su.
    eapply (rsu_ext _ _ _ 0 0 0); [exact H|]. intros k [i|ℓ] Ha; simpl in *; [auto|].
    rewrite Nat.add_0_r. unfold h', ext_h.
    destruct (Nat.eqb_spec ℓ ℓ1) as [->|N]; simpl; [rewrite Nat.eqb_refl; auto|].
    destruct Ha as [[Ha _]|]; [|contradiction].
    eapply (rsu_id_w _ _ 0); [exact Ha|]. intros k' [i|x] Hx; simpl in *; auto. beq; auto.
    lia.
  Qed.

  (** Replace the anchor in the state before or after the replacement. *)
  Lemma ext_sub v m : rwf (fun x => Qs x ∨ x = ℓ1) 0 v →
    rwf_st (fun x => Qs x ∨ x = ℓ1) m →
    rsu_st (rnm (rsub ℓ2 (rw_mu (rsu (rcl ℓ2) 0 (rsu (rnm h') 0 v)))))
      (rsu_st (rnm h') m) =
    rsu_st (rnm h) (rsu_st (rnm (rsub ℓ1 (rw_mu (rsu (rcl ℓ1) 0 v)))) m).
  Proof.
    intros Hv Hm. rewrite ext_close, !rsu_st_su; auto. eapply rsu_st_ext; [exact Hm|].
    intros k [i|ℓ] Ha; simpl in *; auto.
    unfold h', ext_h, rsub.
    destruct (Nat.eqb_spec ℓ ℓ1) as [->|N]; simpl;
      [rewrite Nat.eqb_refl; f_equal; apply rnm_depth|].
    destruct Ha as [[Ha _]|]; [|contradiction].
    eapply (rsu_id_w _ _ 0); [exact Ha|]. intros k' [i|x] Hx; simpl in *; auto. beq; auto.
    lia.
  Qed.
End step.

(** Replace the names of the inputs with [h]. The outcome changes in the same
    way. *)
Lemma ev_su n : ∀ h e ρ μ, rlc h → rwf_env anyl 0 ρ → rwf_st anyl μ →
  sus h (rsu (rnm h) 0) (ev n e ρ μ) (ev n e (rsu_env (rnm h) 0 ρ) (rsu_st (rnm h) μ)).
Proof.
  induction n as [|n IH]; [simpl; auto|]. intros h e ρ μ Hh Hρ Hμ.

  (** Use the induction hypothesis for 1 subterm. *)
  Ltac one IH h e ρ μ := let E := fresh "E" in let H := fresh "I" in
    pose proof (IH h e ρ μ ltac:(auto) ltac:(auto) ltac:(auto)) as H;
      destruct (ev _ e ρ μ) as [[? ?|?]|] eqn:E; simpl in H;
    [rewrite H; clear H; apply (ev_wf _ anyl) in E as [? ?]; [|auto|auto]
    |simpl; intros; rewrite H; auto; fail..].
  destruct e; cbn [ev]; try (simpl; auto; fail).
  - pose proof (rread_su h x ρ Hh Hρ) as H.
    destruct (rread x ρ); [rewrite H; simpl; auto|].
    intros Hr. rewrite H; auto.
  - one IH h e1 ρ μ. one IH h e2 ρ μ0. destruct a; simpl; auto.
    apply (IH h e (rcons x (rw_v a0) ρ0) μ1); simpl in *; auto.
  - one IH h e1 ρ μ. destruct a; simpl; auto.
  - (* Bind *)
    pose proof (Qs_ρ h Hh ρ μ Hρ) as Qρ. pose proof (Qs_μ h Hh ρ μ Hμ) as Qμ.
    cbv zeta. set (ℓ1 := rfresh ρ μ) in *.
    set (ℓ2 := rfresh (rsu_env (rnm h) 0 ρ) (rsu_st (rnm h) μ)) in *.
    set (h' := ext_h h ℓ1 ℓ2).
    assert (rlc h') as Hh' by (apply ext_lc; auto).
    assert (rsu_env (rnm h') 0 (rcons x (rw_an (F ℓ1)) ρ) = rcons x (rw_an (F ℓ2))
      (rsu_env (rnm h) 0 ρ)) as E1.
    { simpl. unfold h' at 1, ext_h. rewrite Nat.eqb_refl. f_equal. apply ext_ρ; auto. }
    assert (rsu_st (rnm h') μ = rsu_st (rnm h) μ) as E2 by (apply ext_μ; auto).
    pose proof (IH h' e1 (rcons x (rw_an (F ℓ1)) ρ) μ Hh' ltac:(simpl; auto) Hμ) as I1.
    rewrite E1, E2 in I1.
    destruct (ev n e1 (rcons x (rw_an (F ℓ1)) ρ) μ) as [[v1 μ1|μ1]|] eqn:Ev1; simpl in I1.
    3:{ intros Hr. rewrite I1; auto. intros ℓ. unfold h', ext_h.
    destruct (Nat.eqb ℓ ℓ1); eauto. }
    2:{ intros Hr. rewrite I1; [|unfold h', ext_h; simpl; exact Hr].
      apply (ev_wfo _ (fun x => Qs h ρ μ x ∨ x = ℓ1)) in Ev1;
        [|split; simpl; auto; eapply rwf_mono_env; eauto|eapply rwf_st_mono; eauto].
      cbn [hide]. do 2 f_equal. rewrite !rsu_st_su. eapply rsu_st_ext; [exact Ev1|].
      intros k [i|y] Hy; simpl in *; auto. unfold h', ext_h, rrn, kap.
      destruct (Nat.eqb_spec y ℓ1) as [->|N]; simpl; [rewrite Nat.eqb_refl; auto|].
      destruct Hy as [[[Hy _]|]| ->]; [|contradiction|rewrite Hr; simpl; auto].
      eapply (rsu_id_w _ _ 0); [exact Hy|]. intros k' [i|z] Hz; simpl in *; auto.
      beq; auto.
      lia. }
    rewrite I1. clear I1. cbn [hide].
    apply (ev_wf _ (fun x => Qs h ρ μ x ∨ x = ℓ1)) in Ev1 as [W1 W2];
      [|split; simpl; auto; eapply rwf_mono_env; eauto|eapply rwf_st_mono; eauto].
    pose proof (ext_sub h ρ μ v1 μ1 W1 W2) as X1.
    pose proof (ext_close h ρ μ v1 W1) as X2.
    fold ℓ1 in X1, X2. fold ℓ2 in X1, X2. fold h' in X1, X2. rewrite X1, X2.
    set (u := rsu (rcl ℓ1) 0 v1).
    assert (rwf anyl 1 u) as Wu. { eapply rwf_mono; [apply rwf_close, W1|]. intros ? _.
    exact I. }
    pose proof (IH h e2 (rcons x (rw_mu u) ρ) (rsu_st (rnm (rsub ℓ1 (rw_mu u))) μ1) Hh
      ltac:(simpl; auto)) as I2.
    lapply I2; clear I2; [intros I2|apply rwf_sub_st; simpl; auto; eapply rwf_st_mono;
      [exact W2|]; intros ? _; left; exact I].
    simpl in I2.
    destruct (ev n e2 _ _) as [[v2 μ2|μ2]|]; simpl in *;
      [rewrite I2|intros Hr; rewrite I2; auto..].
    destruct v2; simpl; auto.
  - pose proof (evs_su h (fun e μ => ev n e ρ μ) (fun e μ =>
      ev n e (rsu_env (rnm h) 0 ρ) μ)) as H.
    specialize (H ltac:(intros ? ? ? ? ? Hx; eapply ev_wf; [| |exact Hx]; auto)
      ltac:(intros; apply IH; auto) es μ Hμ).
    destruct (evs _ es μ) as [[vs μ1|μ1]|]; simpl in *; [rewrite H; auto|intros Hr..];
      rewrite H; auto.
  - one IH h e ρ μ. destruct a; simpl; auto. rewrite rlen_su.
    destruct (rsel c (rlen vs) bs) as [[xs e']|]; simpl; auto.
    rewrite <- rbindV_su. apply IH; auto. apply rwf_bindV; auto.
  - one IH h e ρ μ. cbn [sus]. rewrite rsu_cells, length_map, rsu_alloc. auto.
  - one IH h e ρ μ. destruct a; simpl; auto. rewrite rsu_cells, nth_error_map.
    destruct (nth_error (cells μ0) k); simpl; auto.
  - one IH h e1 ρ μ. one IH h e2 ρ μ0. destruct a; simpl; auto.
    rewrite rsu_cells, nth_error_map.
    destruct (nth_error (cells μ1) k); cbn [sus option_map]; auto. rewrite rsu_upd. auto.
  - cbn [sus]. rewrite rsu_orc, rsu_cnt, rsu_flip. auto.
  - one IH h e ρ μ. cbn [sus]. rewrite rsu_fork. auto.
  - rewrite rsu_nx. destruct (nx μ); simpl; auto.
Qed.
