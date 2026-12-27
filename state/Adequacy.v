(** * Adequacy

    This file gives the theorems about the semantics. The denotation of a term
    says exactly what the term does in each environment and each state.

    ** Main definitions

    - [replay]: the view of a state without unknowns.
    - [Ro J p o]: the outcome [p] of a trace stands for the outcome [o] of the
      interpreter.
    - [link2]: link a term into an environment and a state with unknowns, and
      then link the result.

    ** Main results

    - [adequacy], [adequacy_program]: linking a concrete environment and a
      concrete state gives the outcome of the interpreter, and no other outcome.
    - [denote_adequate]: a term has an outcome in a world exactly when its
      denotation has a result for the observer of this world.
    - [denote_done]: the same fact for a term that is done.
    - [adequacy_fwd], [adequacy_bwd]: the same facts for an environment and a
      state with unknowns.
    - [link_link]: 2 linkings have the outcome of the interpreter, as 1 linking
      has.

    ** Notes

    - In [link_link] the outer world [W] gives a value to each unknown. The
      theorem does not compare 2 traces that still have unknowns. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward.
Import ListNotations.

(** ** The general theorem *)

(** When the interpreter gives an outcome, linking gives it from some fuel. The
    trace has a leaf that stands for the result, or it ends at a guard for a
    computation that stops in the same state. *)
Theorem adequacy_fwd W J σ m ρ μ k e o : wfw W → Re J W σ ρ → Rm J W m μ →
  ev k e ρ μ = Some o →
  ∃ J' n0, ∀ n, n0 ≤ n → wp (world J' W (ends o)) (leafo J' W o) (linkb n σ m (den e)).
Proof.
  intros HW Hσ Hm E. exists (Nat.max J k).
  apply (proj1 (forward k) (Nat.max J k) W σ m ρ μ e o HW (or_intror (ev_lift _))
    (Nat.le_max_r _ _)); auto;
    [eapply Re_up; [|exact Hσ]|eapply Rm_up; [|exact Hm]]; lia.
Qed.

(** When linking has a result in a world, the interpreter gives an outcome, and
    the 2 agree. *)
Theorem adequacy_bwd W J J1 Z n σ m ρ μ e P : wfw W → Re J W σ ρ → Rm J W m μ →
  wp (world J1 W Z) P (linkb n σ m (den e)) →
  ∃ k o J', ev k e ρ μ = Some o ∧
    wp (both (world J' W (ends o)) (world J1 W Z)) (fun p => leafo J' W o p ∧ P p)
      (linkb n σ m (den e)).
Proof.
  intros HW Hσ Hm H. pose proof (sound_world J1 W Z HW) as HO.
  destruct (backward n _ W J σ m ρ μ e HW HO Hσ Hm (wp_true _ _ _ H)) as (k & o & E).
  destruct (adequacy_fwd W J σ m ρ μ k e o HW Hσ Hm E) as (J' & F).
  exists k, o, J'. split; auto.
  eapply (up _ J' W _ HO (fun n => linkb n σ m (den e))); [|exact F|exact H].
  apply chain_linkb; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)|exists e;
    reflexivity].
Qed.

(** ** The denotation describes the evaluation in every world *)

(** Each state. An observer with this set accepts each stop. *)
Definition each (_ : rst) : Prop := True.

(** A term has an outcome in the interpreter exactly when its denotation has a
    result for the observer of this world. *)
Theorem denote_adequate ρ μ e : rwf_env anyl 0 ρ → rwf_st anyl μ →
  (∃ k o, ev k e ρ μ = Some o) ↔
    (∃ J n, wp (world J (Some (ρ, μ)) each) (fun _ => True) (denote n e)).
Proof.
  intros H1 H2. assert (wfw (Some (ρ, μ))) as HW by (split; auto). split.
  - intros (k & o & E).
    destruct (proj2 (forward k) k ρ μ e o HW (ev_lift k) (Nat.le_succ_diag_r k) E)
      as (n & F). exists k, n. eapply wp_ole; [|auto|exact (F n (le_n _))].
    apply ole_world. unfold each. auto.
  - intros (J & n & H).
    exact (den_bwd n (backward n) _ ρ μ HW (sound_world J _ _ HW) e H).
Qed.

(** A term is done exactly when its denotation has a leaf for the observer that
    accepts no stop. *)
Theorem denote_done ρ μ e : rwf_env anyl 0 ρ → rwf_st anyl μ →
  (∃ k r μ', ev k e ρ μ = Some (Done r μ')) ↔
    (∃ J n, wp (world J (Some (ρ, μ)) none) (fun _ => True) (denote n e)).
Proof.
  intros H1 H2. assert (wfw (Some (ρ, μ))) as HW by (split; auto). split.
  - intros (k & r & μ' & E).
    destruct (proj2 (forward k) k ρ μ e _ HW (ev_lift k) (Nat.le_succ_diag_r k) E)
      as (n & F). exists k, n. exact (wp_true _ _ _ (F n (le_n _))).
  - intros (J & n & H). pose proof (sound_world J _ none HW) as HO.
    destruct (den_bwd n (backward n) _ ρ μ HW HO e H) as (k & [r μ'|μ'] & E); [eauto|].
    exfalso.
    pose proof (proj2 (forward k) k ρ μ e _ HW (ev_lift k) (Nat.le_succ_diag_r k) E) as F.
    pose proof (up _ k _ _ HO (fun n => denote n e) _ _ n (chain_denote e) F H) as X.
    apply wp_some in X as [(p & [] & _)|[(u & _ & (c & μ1 & _ & _ & []))|(s & [] & _)]].
Qed.

(** ** Whole programs *)

(** More fuel keeps the outcome of a trace. *)
Lemma outcome_le t t' p : tle t t' → outcome t = Some p → outcome t' = Some p.
Proof.
  destruct t as [|a|u t|]; simpl; try discriminate; [intros ->; auto|].
  intros (t1 & -> & _). auto.
Qed.

(** The view of a state without unknowns. *)
Fixpoint replay (m : st) : option view :=
  match m with
  | st_mt ω => Some (vw [] 0 ω [] None)
  | st_ans _ => None
  | st_ref m v => let? (vw cs n ω fs s1) := replay m in Some (vw (cs ++ [v]) n ω fs s1)
  | st_put m a v =>
    let? (vw cs n ω fs s1) := replay m in
      match a with
      | vl_ad k => Some (vw (upd cs k v) n ω fs s1) | _ => None
      end
  | st_flip m => let? (vw cs n ω fs s1) := replay m in Some (vw cs (S n) ω fs s1)
  | st_fork m v => let? (vw cs n ω fs s1) := replay m in Some (vw cs n ω (fs ++ [v]) s1)
  | st_next m m1 =>
    let? (vw cs n ω fs _) := replay m in
      match replay m1 with Some s1 => Some (vw cs n ω fs (Some s1)) | None => None end
  end.

(** In the empty world, a state stands for the state that [replay] gives. *)
Lemma R_replay J m μ : Rm J None m μ → replay m = Some (view_of μ).
Proof.
  revert μ. pose proof (R_empty J) as (Nc & _ & _ & _ & Lv & _).
  induction m using st_ind1; intros μ H; simpl.
  - inversion H; auto.
  - inversion H; subst. exfalso. eauto.
  - inversion H as [| |? ? [cs n ω fs μ1] r Hm Hv| | | |]; subst.
    rewrite (IHm _ Hm), (Lv _ _ Hv). simpl. rewrite map_app. auto.
  - inversion H as [| | |? ? ? [cs n ω fs μ1] k r Hm Ha Hk Hv| | |]; subst.
    rewrite (IHm _ Hm), (Lv _ _ Ha), (Lv _ _ Hv). simpl. rewrite upd_map. auto.
  - inversion H as [| | | |? [cs n ω fs μ1] Hm| |]; subst. rewrite (IHm _ Hm). auto.
  - inversion H as [| | | | |? ? [cs n ω fs μ1] r Hm Hv|]; subst.
    rewrite (IHm _ Hm), (Lv _ _ Hv). simpl. rewrite map_app. auto.
  - inversion H as [| | | | | |? ? [cs n ω fs μ1] μ2 Hm Hm1]; subst.
    rewrite (IHm1 _ Hm), (IHm2 _ Hm1). auto.
Qed.

(** The view of an outcome. *)
Definition seen (p : option vl * st) : option (option vl * view) :=
  let? s := replay (snd p) in Some (fst p, s).

(** The view of an outcome of the interpreter. *)
Definition view_out (o : out rvl) : option vl * view :=
  match o with
  | Done r μ => (Some (lift r), view_of μ) | Stop μ => (None, view_of μ)
  end.

(** An observer accepts what it accepts twice. *)
Lemma ole_both O : ole O (both O O).
Proof. split; [auto|split; [auto|split; simpl; tauto]]. Qed.

(** In the empty world, the outcome of a trace with a result. *)
Lemma outcome_empty J o Z (P : vl * st → Prop) t :
  wp (both (world J None (ends o)) (world J None Z)) (fun p => leafo J None o p ∧ P p) t →
  ∃ p, outcome t = Some p ∧ match o, p with
    | Done r μ, (Some v, m) => Rv J None v r ∧ Rm J None m μ
    | Stop μ, (None, m) => Rm J None m μ | _, _ => False end.
Proof.
  intros H. apply (wp_ole _ (world J None (ends o)) _ (leafo J None o)) in H;
    [|split; [auto|split; [auto|split; simpl; tauto]]|tauto].
  apply wp_empty in H as [([v m] & -> & H)|(m & μ & t' & -> & H & _ & E)].
  - exists (Some v, m). destruct o; [auto|contradiction].
  - exists (None, m). destruct o; simpl in E; [contradiction|subst; auto].
Qed.

(** The outcome [p] of a trace stands for the outcome [o] of the interpreter. *)
Definition Ro (J : nat) (p : option vl * st) (o : out rvl) : Prop :=
  match o, p with
  | Done r μ, (Some v, m) => Rv J None v r ∧ Rm J None m μ
  | Stop μ, (None, m) => Rm J None m μ | _, _ => False
  end.

(** More fuel keeps the outcome of linking in the empty world. *)
Lemma outcome_up J σ m ρ μ n n' e p : Re J None σ ρ → Rm J None m μ → n ≤ n' →
  outcome (linkb n σ m (den e)) = Some p → outcome (linkb n' σ m (den e)) = Some p.
Proof.
  intros Hσ Hm L. apply outcome_le. apply tle_linkb; [exact L|
    apply (Re_wf J None I _ _ Hσ)|apply (Rm_wf J None I _ _ Hm)|exists e; reflexivity].
Qed.

(** When the interpreter gives an outcome, linking in the empty world gives an
    outcome that stands for it. *)
Lemma outcome_fwd J σ m ρ μ k e o : Re J None σ ρ → Rm J None m μ → ev k e ρ μ = Some o →
  ∃ J' n0 p, Ro J' p o ∧ ∀ n, n0 ≤ n → outcome (linkb n σ m (den e)) = Some p.
Proof.
  intros Hσ Hm E.
  destruct (adequacy_fwd None J _ _ ρ μ k e o I Hσ Hm E) as (J' & n0 & F).
  destruct (outcome_empty J' o (ends o) (fun _ => True) (linkb n0 σ m (den e)))
    as (p & Ep & Hp).
  { eapply wp_ole; [| |exact (F n0 (le_n _))]; [apply ole_both|auto]. }
  exists J', n0, p. split; [exact Hp|]. intros n L. eapply outcome_up; eauto.
Qed.

(** When linking in the empty world gives an outcome, the interpreter gives the
    outcome that it stands for. *)
Lemma outcome_bwd J σ m ρ μ n e p : Re J None σ ρ → Rm J None m μ →
  outcome (linkb n σ m (den e)) = Some p → ∃ k o J', ev k e ρ μ = Some o ∧ Ro J' p o.
Proof.
  intros Hσ Hm E. set (t := linkb n σ m (den e)) in *.
  assert (∃ k o, ev k e ρ μ = Some o) as (k & o & Ev).
  { destruct t as [|[v m']|u t'|] eqn:Et; try discriminate.
    - eapply (backward n (world 0 None none) None J); eauto; [exact I|apply sound_empty|].
      fold t. rewrite Et. exact I.
    - destruct u as [|[c| | | | |]| | |]; try discriminate.
      destruct c as [| |m']; try discriminate.
      eapply (backward n {| Og := fun _ => False; Om := fun _ _ _ => False;
        Sg := fun u => ∃ c, u = vl_sh (Ans c); Sm := fun _ => False |} None J); eauto;
        [exact I| |fold t; rewrite Et; left; exists (Others m'); reflexivity].
      pose proof (fun J => proj1 (proj2 (R_empty J))) as N.
      constructor; intros J'; try (simpl; intros; exfalso; eauto; fail).
      + intros ? ? ? ? _ _ [[]|(? & ?)]. discriminate.
      + intros ? ? (? & ->) H. inversion H; subst. eauto. }
  destruct (outcome_fwd J σ m ρ μ k e o Hσ Hm Ev) as (J' & n' & p' & Hp & F).
  exists k, o, J'. split; auto. specialize (F (Nat.max n n') ltac:(lia)).
  eapply (outcome_up J σ m ρ μ n (Nat.max n n')) in E; eauto; [|lia]. congruence.
Qed.

(** An outcome shows the outcome that it stands for. *)
Lemma seen_R J p o : Ro J p o → seen p = Some (view_out o).
Proof.
  destruct o as [r μ|μ], p as [[v|] m]; try contradiction; unfold seen; simpl.
  - intros [A B]. rewrite (R_replay _ _ _ B). apply (R_empty J) in A. rewrite A. auto.
  - intros B. rewrite (R_replay _ _ _ B). auto.
Qed.

(** Linking a concrete environment and a concrete state gives the outcome of the
    interpreter, and no other outcome. *)
Theorem adequacy ρ μ e x : rwf_env anyl 0 ρ → rwf_st anyl μ →
  (∃ k o, ev k e ρ μ = Some o ∧ view_out o = x) ↔
  (∃ n p, outcome (linkb n (lift_env ρ) (lift_st μ) (den e)) = Some p ∧ seen p = Some x).
Proof.
  intros H1 H2. pose proof (R_lift_env 0 None ρ H1) as Hσ.
  pose proof (R_lift_st 0 None μ H2) as Hm. split.
  - intros (k & o & E & <-).
    destruct (outcome_fwd _ _ _ _ _ _ _ _ Hσ Hm E) as (J & n & p & Hp & F).
    exists n, p. split; [apply F; auto|].
    eapply seen_R; eauto.
  - intros (n & p & E & Ep).
    destruct (outcome_bwd _ _ _ _ _ _ _ _ Hσ Hm E) as (k & o & J & Ev & Hp).
    exists k, o. split; auto. rewrite (seen_R _ _ _ Hp) in Ep. congruence.
Qed.

(** The same theorem for a closed term in the empty store. *)
Corollary adequacy_program e ω x :
  (∃ k o, ev k e rnil (mk [] 0 ω [] None) = Some o ∧ view_out o = x) ↔
  (∃ n p, outcome (linkb n nv_mt (st_mt ω) (den e)) = Some p ∧ seen p = Some x).
Proof. apply (adequacy rnil (mk [] 0 ω [] None) e); simpl; auto. Qed.

(** ** 2 linkings are 1 linking *)

(** Link the term [e] into [(σ, m)], and then link the result into [(σ1, m1)]. *)
Definition link2 (n : nat) (σ1 : nv) (m1 : st) (σ : nv) (m : st) (e : tm) :
  trace (vl * st) :=
  link_tr (linkb n) (linkv n) σ1 m1 (linkb n σ m (den e)).

(** 2 linkings have the outcome of the interpreter. The world [W] is outside the
    2 linkings. *)
Theorem link_link W J K σ1 m1 ρ1 μ1 σ m ρ μ e : wfw W → Re J W σ1 ρ1 → Rm J W m1 μ1 →
  Re K (Some (ρ1, μ1)) σ ρ → Rm K (Some (ρ1, μ1)) m μ →
  (∀ k o, ev k e ρ μ = Some o → ∃ J' n0, ∀ n, n0 ≤ n →
    wp (world J' W (ends o)) (leafo J' W o) (link2 n σ1 m1 σ m e)) ∧
  (∀ J' Z n, wp (world J' W Z) (fun _ => True) (link2 n σ1 m1 σ m e) →
    ∃ k o, ev k e ρ μ = Some o).
Proof.
  intros HW H1 H2 Hσ Hm. pose proof (wf_inner W HW J σ1 m1 ρ1 μ1 H1 H2) as Wi. split.
  - intros k o E.
    destruct (adequacy_fwd _ K σ m ρ μ k e o Wi Hσ Hm E) as (K' & n0 & F).
    specialize (F n0 (le_n _)). set (J' := Nat.max J K').
    destruct (proj1 (transfer_tr K' J' W HW (or_intror (ev_lift J')) (Nat.le_max_r _ _)
      (proj1 (forward K')) σ1 m1 ρ1 μ1 (Re_up _ _ _ _ _ (Nat.le_max_l _ _) H1)
      (Rm_up _ _ _ _ _ (Nat.le_max_l _ _) H2) o) _ F) as (n1 & F1).
    exists J', (Nat.max n0 n1). intros n Ln. unfold link2.
    eapply wp_le; [|apply (F1 n); lia].
    assert (good (den e)) as G by (exists e; reflexivity).
    pose proof (proj1 (Re_wf K _ Wi _ _ Hσ)) as A1.
    pose proof (proj1 (Rm_wf K _ Wi _ _ Hm)) as A2.
    refine (chain_link_tr σ1 m1 n n _ _ (proj1 (Re_wf J W HW _ _ H1))
      (proj1 (Rm_wf J W HW _ _ H2)) (le_n _) (tle_linkb n0 n σ m _ _ A1 A2 G)
      (wf_linkb n0 anyl σ m _ I A1 A2 G)). lia.
  - intros J' Z n H.
    eapply (backward n (below n (world J' W Z) σ1 m1) (Some (ρ1, μ1)) K σ m ρ μ e Wi);
      auto.
    + eapply (sound_below n (backward n) _ W HW (sound_world J' W Z HW) J); eauto.
    + apply (wp_below n (world J' W Z) σ1 m1). exact H.
Qed.
