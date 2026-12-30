(** * The local level is the linking of a denotation

    The translation of a statement is an open term. Its denotation is linked 2 times. The
    first linking gives it a list of symbolic states, 1 state for each step. The second
    linking gives the symbolic variables their values. The result agrees with the local
    level of LAGC in the symbolic states, and with its concretisation.

    ** Main definitions

    - [rep Y e v]: the value [v] of the semantics represents the term [e] on the symbolic
      variables [Y].
    - [bind xs es]: the symbolic state that gives the terms [es] to the variables [xs].
    - [frame xs]: the environment of the statement. It has the addresses of the variables,
      and the end of the thread as the rest of the program. The methods are unknown.
    - [states ω vs0 vss]: the state at the start of a thread, with the states for its
      yields.
    - [values Y ρ vM]: the environment of the second linking. It has the values of the
      symbolic variables, and the module of the methods.
    - [shows xs ρ τ k x]: the outcome [x] shows the last state and the calls of the trace
      [τ], and it says if a rest [k] exists.

    ** Main results

    - [rep_var], [rep_num], [rep_suc]: the values that represent terms.
    - [local_link]: the main theorem.

    ** Notes

    - The denotation of the statement does not depend on the states. So 1 denotation gives
      the steps of the statement and of all its rests. In its place, a marker of LAGC has
      the code of the rest.
    - The statement has no parallel composition, because the 2 branches are 2 threads. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf StandsFor Ops
  Unique Observer Forward Backward Adequacy Resume Schedule.
From State Require PreemptAdequacy.
From Lagc Require Import Source Rules Translate Run Expr Methods Relate Step Start Compare
  Symbolic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation len := List.length.

(** ** Symbolic states in the semantics *)

(** The values [ρ] of the symbolic variables [Y], and the module [vM] of the methods, as
    an environment of the interpreter. *)
Fixpoint numbers (Y : list var) (ρ : state) : renv :=
  match Y with
  | [] => rnil | y :: Y => rcons (pv y) (rw_v (rnum (look ρ y))) (numbers Y ρ)
  end.
Definition values (Y : list var) (ρ : state) (vM : rvl) : renv :=
  rcons "M" (rw_v vM) (numbers Y ρ).
(** The value [v] stands for the value of [e], for all values of the symbolic variables.
    *)
Definition rep (Y : list var) (e : aexp) (v : vl) : Prop :=
  ∀ J ρ vM μ, Rv J (Some (values Y ρ vM, μ)) v (rnum (aval ρ e)).
(** The symbolic state with the terms [es] for the variables [xs]. *)
Definition bind (xs : list var) (es : list aexp) : sstate :=
  fun x => match index xs x with Some a => nth_error es a | None => None end.
(** A store with the values [vs], and a list of stores for the yields of a thread. *)
Definition store (ω : nat → bool) (vs : list vl) : st := fold_left st_ref vs (st_mt ω).
Fixpoint states (ω : nat → bool) (vs0 : list vl) (vss : list (list vl)) : st :=
  match vss with
  | [] => store ω vs0 | vs :: vss => st_next (store ω vs0) (states ω vs vss)
  end.
(** The environment of a statement. The rest ["k"] does nothing, and the methods ["M"] are
    unknown. *)
Fixpoint addresses (xs : list var) (a : nat) : nv :=
  match xs with
  | [] => nv_mt | x :: xs => nv_bd (pv x) (wvl_v (vl_ad a)) (addresses xs (S a))
  end.
Definition frame (xs : list var) : nv :=
  nv_bd "k" (wvl_v (vl_clos "_" (den unit_) nv_mt))
    (nv_bd "M" (wvl_v (vl_sh (Read (Ans Init) "M"))) (addresses xs 0)).

(** A shadow represents a symbolic variable. *)
Lemma rep_var Y y : In y Y → rep Y (AVar y) (vl_sh (Read (Ans Init) (pv y))).
Proof.
  intros H J ρ vM μ. constructor. econstructor; [do 2 econstructor; reflexivity|].
  unfold values. cbn [rread]. change (String.eqb (pv y) "M") with false. cbv iota.
  induction Y as [|z Y IH]; [contradiction|]. cbn [numbers rread].
  change (String.eqb (pv y) (pv z)) with (String.eqb y z).
  destruct (String.eqb_spec y z) as [->|N]; [reflexivity|].
  destruct H as [H|H]; [congruence|auto].
Qed.
(** A number represents itself. *)
Lemma rep_num Y n : rep Y (ANum n) (vnum n).
Proof. intros J ρ vM μ. simpl. induction n; simpl; repeat constructor. exact IHn. Qed.
(** A successor. *)
Lemma rep_suc Y e v : rep Y e v → rep Y (AAdd (ANum 1) e) (vl_cstr "S" (vcons v vnil)).
Proof. intros H J ρ vM μ. simpl. repeat constructor. apply H. Qed.

(** ** What an outcome shows *)

(** The thread of the call [p]. It waits to run the method [fst p] with the value
    [snd p]. *)
Definition waiting (p : mname * nat) (f : vl) : Prop :=
  ∃ σ, f = vl_clos "_" (den (App (Link (Var "M") (Var (mv (fst p)))) (Var "v"))) σ ∧
    read "v" σ = Some (vnum (snd p)).
(** The outcome [x] agrees with the concretisation of a trace [τ] and with its rest [k].
    The thread is done exactly when no rest exists. *)
Record shows (xs : list var) (ρ : state) (τ : list sitem) (k : option stmt)
  (x : option vl * view) : Prop := {
  sh_rest : fst x = match k with Some _ => None | None => Some vunit end;
  sh_vals : ∀ y a, index xs y = Some a → nth_error (vcells (snd x)) a =
    option_map vnum (conc ρ (slast (fun _ => None) τ) y);
  sh_calls : Forall2 waiting (scalls ρ τ) (vforks (snd x)) }.

(** ** The run of the thread *)

Section thread.
  Context (M : table) (xs Y : list var) (ρ : state) (vM : rvl) (HM : clv vM)
    (ω : nat → bool).
  Notation θ := (index xs).
  (** The interpreter state for the terms [es]. *)
  Definition cells_of (es : list aexp) : rst :=
    mk (map (fun e => rnum (aval ρ e)) es) 0 ω [] None.
  Definition fin_ : cd := (unit_, rnil).

  Lemma cells_clean es : clean (cells_of es).
  Proof.
    split; [|reflexivity]. split; [|split; [constructor|exact I]]. simpl.
    apply Forall_forall. intros v Hv. apply in_map_iff in Hv as (e & <- & _).
    apply rnum_cl.
  Qed.
  Lemma cells_agree es : len es = len xs →
    agree θ (conc ρ (bind xs es)) (cells_of es).
  Proof.
    intros L. assert (∀ x a, θ x = Some a → ∃ e, nth_error es a = Some e) as E.
    { intros x a Ex. destruct (nth_error es a) eqn:E; [eauto|]. apply nth_error_None in E.
      apply index_nth in Ex.
      assert (a < len xs) by (apply nth_error_Some; congruence). lia. }
    unfold conc, bind. split.
    - intros x v. destruct (θ x) as [a|] eqn:Ex; [|discriminate]. intros H. exists a.
      split; auto. simpl. rewrite nth_error_map.
      destruct (nth_error es a); [|discriminate].
      injection H as <-. reflexivity.
    - intros x a Ex. rewrite Ex. destruct (E x a Ex) as [e ->]. simpl. eauto.
    - intros x y a Hx Hy. apply index_nth in Hx, Hy. congruence.
  Qed.

  (** The state [μ] shows the trace [τ]. It has the last state of the trace, and a thread
      for each call. *)
  Definition after (τ : list sitem) (μ : rst) : Prop :=
    clean μ ∧ agree θ (conc ρ (slast (fun _ => None) τ)) μ ∧
    ∃ L, forks μ = map clo L ∧ Forall2 (pend M vM) (scalls ρ τ) L.
  (** The relation needs only the values of the source state. *)
  Lemma agree_ext σ σ' μ : (∀ x, σ x = σ' x) → agree θ σ μ → agree θ σ' μ.
  Proof.
    intros E [V D I]. split; [|intros x a Hx; rewrite <- E; eauto|exact I].
    intros x v Hx. rewrite <- E in Hx. auto.
  Qed.

  (** 1 turn of the thread does 1 step. *)
  Lemma turn es s pc τ k cs c i : slocal (bind xs es) s pc τ k → true_in ρ pc →
    okS M xs s → nopar s → len es = len xs → R M vM θ cs s fin_ [(i, c)] [] →
    ∃ μ, after τ μ ∧ match k with
      | None => val (fst c) (up (snd c)) (cells_of es) runit μ
      | Some s' => okS M xs s' ∧ nopar s' ∧ ∃ c' cs', R M vM θ cs' s' fin_ [(i, c')] [] ∧
          waits (fst c) (up (snd c)) (cells_of es) μ (fst c') (up (snd c'))
      end.
  Proof.
    intros L T K N Le HR. set (σ := conc ρ (bind xs es)).
    destruct (slocal_conc ρ _ _ _ _ _ L T σ (fun _ => eq_refl)) as (τ' & L' & S').
    pose proof (seq_lval _ _ _ _ _ _ K N L') as E.
    destruct (step_R M vM θ σ (cells_of es) i c (cells_agree es Le) (cells_clean es) s
      fin_ [(i, c)] []) with (I1 := @nil (nat * cd)) (I2 := @nil (nat * cd))
      as (τ1 & k1 & μ1 & Lc & E1 & Ef & G); [|intros ? ? []|constructor|reflexivity|].
    { eapply R_frame; [exact HR|auto|intros ? []]. }
    cbn [List.length] in E1. rewrite E in E1. injection E1 as <- <-.
    assert (∀ x, last_st σ τ' x = conc ρ (slast (fun _ => None) τ) x) as Last.
    { intros x. rewrite (slocal_hd _ _ _ _ _ L). cbn [slast fold_left].
      rewrite (slocal_hd _ _ _ _ _ L) in S'.
      exact (slast_ok ρ _ _ S' (bind xs es) σ (fun _ => eq_refl) x). }
    pose proof (agree_ext _ _ _ Last (ef_ag _ _ _ _ _ _ _ _ Ef)) as A1.
    pose proof (ef_fk _ _ _ _ _ _ _ _ Ef) as Fk. simpl in Fk.
    pose proof (ef_ev _ _ _ _ _ _ _ _ Ef) as Ev. rewrite <- (scalls_ok _ _ _ S') in Ev.
    destruct k as [s'|].
    - destruct (seq_step M xs σ s K N) as (? & ? & E2 & Kn). rewrite E in E2.
      injection E2 as <- <-. destruct Kn as [K' N'].
      destruct G as (w & L1 & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & Np & G9).
      rewrite (Np eq_refl N') in G9. simpl in G9. rewrite app_nil_r in G9.
      pose proof (R_leaves _ _ _ _ _ _ _ _ G9) as W. rewrite (nopar_leaves _ N') in W.
      rewrite length_app, ids_len in W.
      destruct w as [c'|]; [|rewrite (G2 eq_refl) in W; discriminate].
      destruct L1 as [|? L1]; [|simpl in W; lia].
      exists μ'. split; [split; [exact G3|split; [|exists Lc; split; [|exact Ev]]]|].
      { eapply agree_eq; [exact A1|]. intros x a Hx. apply G6; [|auto].
        eapply agree_lt; eauto. }
      { rewrite G4, Fk. simpl. apply app_nil_r. }
      split; [exact K'|]. split; [exact N'|]. exists c', (cells μ'). split; [exact G9|].
      exact G1.
    - destruct G as (_ & _ & G). exists μ1. split; [split; [apply Ef|eauto]|].
      eapply red_val; [exact G|apply val_c0].
  Qed.

  (** The thread does each step in the next state of the list. *)
  Lemma turns s σs pc τ k : srun s σs pc τ k → true_in ρ pc → okS M xs s → nopar s →
    ∀ ess, σs = map (bind xs) ess → Forall (fun es => len es = len xs) ess →
    ∀ cs c i, R M vM θ cs s fin_ [(i, c)] [] →
    ∃ μ d, after τ μ ∧ ∀ n, d ≤ n →
      feeds (fun μ => rv n (fst c) (up (snd c)) μ) (map cells_of ess) =
      Some (match k with Some _ => FStop μ | None => FDone runit μ [] end).
  Proof.
    unfold true_in.
    induction 1 as [s σ pc τ k L|s σ pc τ s' σs pc' τ' k L H IH]; intros T K N ess E Le
      cs c i HR; destruct ess as [|es ess]; try discriminate; injection E as -> E;
      inversion Le as [|? ? Le1 Le2]; subst.
    - destruct ess; [|discriminate].
      destruct (turn es s pc τ k cs c i L T K N Le1 HR) as (μ & A & G).
      destruct k as [s'|].
      + destruct G as (_ & _ & c' & cs' & _ & d & G). exists μ, d. split; [exact A|].
        intros n Ln. destruct (G n Ln) as (n' & k & _ & E1 & _). simpl. rewrite E1. auto.
      + destruct G as (d & G). exists μ, d. split; [exact A|]. intros n Ln. simpl.
        rewrite (G n Ln). reflexivity.
    - apply Forall_app in T as [T1 T2].
      destruct (turn es s pc τ (Some s') cs c i L T1 K N Le1 HR)
        as (μ & _ & K' & N' & c' & cs' & HR' & d & G).
      destruct (IH T2 K' N' ess eq_refl Le2 cs' c' i HR') as (μ' & d' & A & F).
      exists μ', (d + d'). split; [exact A|]. intros n Ln.
      destruct (G n ltac:(lia)) as (n' & k' & L' & E1 & E2). cbn [map feeds]. rewrite E1.
      rewrite <- (F n') by lia.
      destruct (map cells_of ess) eqn:Em; [|simpl; rewrite E2; auto].
      destruct ess; [inversion H|discriminate].
  Qed.

  (** ** The world of the second linking *)
  (** The environment and the states of the thread, for the interpreter. *)
  Fixpoint raddresses (xs : list var) (a : nat) : renv :=
    match xs with
    | [] => rnil | x :: xs => rcons (pv x) (rw_v (r_ad a)) (raddresses xs (S a))
    end.
  Definition rframe : renv :=
    rcons "k" (rw_v (clo fin_)) (rcons "M" (rw_v vM) (raddresses xs 0)).
  Lemma raddresses_cl ys : ∀ a, cl (raddresses ys a).
  Proof. induction ys; intros a'; [exact I|]. split; [exact I|apply IHys]. Qed.
  Lemma raddresses_read ys x : ∀ a, rread (pv x) (raddresses ys a) =
    option_map (fun i => r_ad (a + i)) (index ys x).
  Proof.
    induction ys as [|y ys IH]; intros a; [reflexivity|]. cbn [raddresses rread index].
    change (String.eqb (pv x) (pv y)) with (String.eqb x y). rewrite (String.eqb_sym x y).
    destruct (String.eqb y x); [simpl; rewrite Nat.add_0_r; reflexivity|]. rewrite IH.
    destruct (index ys x); simpl; [|reflexivity]. rewrite Nat.add_succ_r. reflexivity.
  Qed.
  Lemma rframe_env : env vM θ xs (fun x => x) rframe.
  Proof.
    split.
    - split; [exact I|]. split; [exact HM|apply raddresses_cl].
    - reflexivity.
    - intros x Hx. destruct (index_in _ _ Hx) as (a & E & _). exists a. split; [|exact E].
      unfold rframe. cbn [rread]. change (String.eqb (pv x) "k") with false.
      change (String.eqb (pv x) "M") with false. cbv iota. rewrite raddresses_read, E.
      reflexivity.
  Qed.

  (** The thread and its states stand for their values. *)
  Definition world_ : option (renv * rst) := Some (values Y ρ vM, mk [] 0 ω [] None).
  Lemma frame_ok J : Re J world_ (frame xs) rframe.
  Proof.
    constructor; [repeat constructor|]. constructor.
    - constructor. constructor. econstructor; [do 2 econstructor; reflexivity|].
      reflexivity.
    - generalize 0. induction xs as [|x ys IH]; intros a; [constructor|].
      constructor; [repeat constructor|apply IH].
  Qed.
  Lemma store_ok J es vs : Forall2 (rep Y) es vs → Rm J world_ (store ω vs) (cells_of es).
  Proof.
    intros H. unfold store, cells_of.
    assert (∀ m cs, Rm J world_ m (mk cs 0 ω [] None) →
      Rm J world_ (fold_left st_ref vs m)
        (mk (cs ++ map (fun e => rnum (aval ρ e)) es) 0 ω [] None)) as G.
    { induction H as [|e v es vs He _ IH]; intros m cs Hm; simpl;
        [rewrite app_nil_r; exact Hm|].
      specialize (IH (st_ref m v) (cs ++ [rnum (aval ρ e)])). rewrite <- app_assoc in IH.
      apply IH. refine (Rm_ref _ _ _ _ _ _ Hm _). apply He. }
    apply (G _ []). constructor.
  Qed.
  Lemma states_ok J ess vss : Forall2 (Forall2 (rep Y)) ess vss → ∀ es vs,
    Forall2 (rep Y) es vs → Rm J world_ (states ω vs vss) (ahead (cells_of es)
      (map cells_of ess)).
  Proof.
    induction 1 as [|es1 vs1 ess vss H1 _ IH]; intros es vs H; simpl;
      [apply store_ok, H|]. constructor; [apply store_ok, H|apply IH, H1].
  Qed.

  (** What the last state shows. *)
  Lemma after_shows τ k μ : after τ μ → shows xs ρ τ k
    (view_out (match k with Some _ => Stop μ | None => Done runit μ end)).
  Proof.
    intros (_ & [V D _] & L & F & P). split.
    - destruct k; reflexivity.
    - intros y a E. destruct (D y a E) as [v Ev]. destruct (V y v Ev) as (a' & E' & N).
      replace a' with a in N by congruence. rewrite Ev.
      assert (nth_error (vcells (view_of μ)) a = Some (vnum v)) as G.
      { rewrite PreemptAdequacy.cells_view, nth_error_map, N. simpl.
        rewrite lift_num. reflexivity. }
      destruct k; exact G.
    - assert (Forall2 waiting (scalls ρ τ) (vforks (view_of μ))) as G.
      { rewrite forks_view, F. clear - P.
        induction P as [|p c l L (E & _ & _ & R & _) _ IH]; simpl; constructor;
          [|exact IH].
        exists (lift_env (snd c)). rewrite E. split; [reflexivity|].
        rewrite read_lift, R. simpl. rewrite lift_num. reflexivity. }
      destruct k; exact G.
  Qed.
End thread.

(** ** The theorem *)

(** Take a statement [s] without a parallel composition, a list of symbolic states [ess]
    and values [vss] that represent them. The thread starts in 1 more state, [es0]. The
    denotation of the statement is linked with these states, and then with the values [ρ]
    of the symbolic variables. Take a run of the local level in the symbolic states, with
    a path condition that is true in [ρ]. Then the outcome shows the concretisation of the
    last trace of this run. *)
Theorem local_link M xs Y s : okS M xs s → nopar s →
  ∀ es0 ess vs0 vss, Forall (fun es => len es = len xs) (es0 :: ess) →
  Forall2 (rep Y) es0 vs0 → Forall2 (Forall2 (rep Y)) ess vss →
  ∀ pc τ k, srun s (map (bind xs) ess) pc τ k →
  ∀ ρ vM ω, true_in ρ pc → clv vM →
  ∃ x n0, shows xs ρ τ k x ∧ ∀ n, n0 ≤ n → ∃ p,
    outcome (link2 n (lift_env (values Y ρ vM)) (st_mt ω) (frame xs) (states ω vs0 vss)
      (tr true s)) = Some p ∧ seen p = Some x.
Proof.
  intros K N es0 ess vs0 vss Le H0 H pc τ k Hr ρ vM ω T HM.
  inversion Le as [|? ? L0 L1]; subst.
  destruct (launch M vM s true xs (fun x => x) (index xs) (rframe xs vM) fin_
    (cells_of ρ ω es0) 0 K (rframe_env xs vM HM) eq_refl (cells_clean ρ ω es0))
    as (w & L & J & μ0 & cs & F & W & _ & _ & _ & _ & _ & Np & HR).
  { intros x a E. eapply agree_lt; [apply (cells_agree xs ρ ω es0 L0)|exact E]. }
  rewrite (Np N), ren_id in HR. pose proof (R_leaves _ _ _ _ _ _ _ _ HR) as Lv.
  rewrite (nopar_leaves _ N), length_app, ids_len in Lv.
  destruct w as [c|]; [|contradiction]. destruct L as [|? L]; [|simpl in Lv; lia].
  destruct (turns M xs ρ vM ω s _ pc τ k Hr T K N ess eq_refl L1 _ c 0 HR)
    as (μ & d & A & G). destruct F as (d' & F).
  set (o := match k with Some _ => Stop μ | None => Done runit μ end).
  assert (ev (d + d') (tr true s) (rframe xs vM)
    (ahead (cells_of ρ ω es0) (map (cells_of ρ ω) ess)) = Some o) as E.
  { destruct (F (d + d') ltac:(lia)) as (n' & k' & L' & E1 & E2).
    pose proof (feed_rv (d + d') (tr true s) (rframe xs vM) (cells_of ρ ω es0)
      (map (cells_of ρ ω) ess) eq_refl) as X.
    specialize (G n' ltac:(lia)).
    assert (Forall clean (map (cells_of ρ ω) ess)) as C.
    { apply Forall_forall. intros μ1 Hμ. apply in_map_iff in Hμ as (es & <- & _).
      apply cells_clean. }
    specialize (X C). rewrite E1 in X. destruct ess as [|es ess]; [inversion Hr|].
    cbn [map feed feeds] in X, G. rewrite E2, G in X. unfold o.
    destruct k; simpl in X; [exact X|apply X]. }
  exists (view_out o).
  destruct (link_link None 0 0 (lift_env (values Y ρ vM)) (st_mt ω) (values Y ρ vM)
    (mk [] 0 ω [] None) (frame xs) (states ω vs0 vss) (rframe xs vM)
    (ahead (cells_of ρ ω es0) (map (cells_of ρ ω) ess)) (tr true s) I) as [Fw _].
  { apply R_lift_env, cl_any. split; [exact HM|]. clear.
    induction Y; [exact I|]. split; [apply rnum_cl|exact IHY]. }
  { constructor. }
  { apply frame_ok. } { apply states_ok; auto. }
  destruct (Fw _ _ E) as (J' & n0 & Fw'). exists n0.
  split; [apply (after_shows M xs ρ vM), A|]. intros n Ln.
  destruct (outcome_empty J' o (ends o) (fun _ => True) _
    ltac:(eapply wp_ole; [| |exact (Fw' n Ln)]; [apply ole_both|auto])) as (p & Ep & Hp).
  exists p. split; [exact Ep|]. eapply seen_R. exact Hp.
Qed.
