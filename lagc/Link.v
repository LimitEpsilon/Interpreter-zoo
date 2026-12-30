(** * The local level is the linking of a denotation

    The translation of a statement is an open term. A first linking gives its denotation a
    list of symbolic states, 1 state for each step. A second linking gives the symbolic
    variables their values. The result agrees with the local level of LAGC in the symbolic
    states, and with its concretisation. The statement can have parallel compositions.
    Then it is a group of threads.

    ** Main definitions

    - [rep Y e v]: the value [v] of the semantics represents the term [e] on the symbolic
      variables [Y].
    - [frame xs]: the environment of the statement. It has the addresses of the variables,
      and the end of the thread as the rest of the program. The methods are unknown.
    - [group xs s ω vs0]: the group of the statement [s] at its start, in the state [vs0].
    - [moves π]: the turns [π] as moves. A turn has a thread, and the state at its start.
    - [values Y ρ vM]: the environment of the second linking. It has the values of the
      symbolic variables, and the module of the methods.
    - [shows xs ρ τ k c x]: the group [c] shows the last state and the calls of the trace
      [τ], and the number of active parts of the rest [k].

    ** Main results

    - [rep_var], [rep_num], [rep_suc]: the values that represent terms.
    - [local_link]: the main theorem. It is an instance of [group_closed] of [state/].

    ** Notes

    - The denotation of the statement does not depend on the states. So 1 denotation gives
      the steps of the statement and of all its rests. In its place, a marker of LAGC has
      the code of the rest.
    - The schedule in [local_link] does not depend on the values of the symbolic variables
      and does not depend on the methods.
    - The first linking does each turn whose end is known. The theorem does not say that
      it does all turns. The examples compute this for 2 statements. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia Permutation.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order
  StandsFor Ops Unique Observer Forward Adequacy Resume Exec Schedule Group.
From State Require PreemptAdequacy PreemptRel.
From Lagc Require Import Source Rules Translate Run Expr Methods Relate Step Pool Turns
  Start Compare Symbolic LocalRun.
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
(** The value [v] stands for the value of [e], for all values of the symbolic
    variables. *)
Definition rep (Y : list var) (e : aexp) (v : vl) : Prop :=
  ∀ J ρ vM μ, Rv J (Some (values Y ρ vM, μ)) v (rnum (aval ρ e)).
(** A store with the values [vs]. *)
Definition store (ω : nat → bool) (vs : list vl) : st := fold_left st_ref vs (st_mt ω).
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
  intros H J ρ vM μ. constructor.
  econstructor; [do 2 econstructor; reflexivity|].
  unfold values. cbn [rread]. change (String.eqb (pv y) "M") with false. cbv iota.
  induction Y as [|z Y IH]; [contradiction|]. cbn [numbers rread].
  change (String.eqb (pv y) (pv z)) with (String.eqb y z).
  destruct (String.eqb_spec y z) as [->|N]; [reflexivity|].
  destruct H as [H|H]; [congruence|auto].
Qed.
(** A number represents itself. *)
Lemma vnum_ok J W n : Rv J W (vnum n) (rnum n).
Proof. induction n; simpl; repeat constructor. exact IHn. Qed.
Lemma rep_num Y n : rep Y (ANum n) (vnum n).
Proof. intros J ρ vM μ. apply vnum_ok. Qed.
(** A successor. *)
Lemma rep_suc Y e v : rep Y e v → rep Y (AAdd (ANum 1) e) (vl_cstr "S" (vcons v vnil)).
Proof.
  intros H J ρ vM μ. simpl. repeat constructor.
  apply H.
Qed.

(** ** The run of the group *)
Definition group (xs : list var) (s : stmt) (ω : nat → bool) (vs0 : list vl) :
  Exec.config :=
  (st_fork (store ω vs0) (vl_clos "_" (den (tr true s)) (frame xs)), []).
(** Before a turn, the other threads write the values [vs] to the first cells. *)
Fixpoint puts (a : nat) (vs : list vl) : list move :=
  match vs with [] => [] | v :: vs => mv_put (vl_ad a) v :: puts (S a) vs end.
Definition moves (π : list (nat * list vl)) : list move :=
  flat_map (fun t => puts 0 (snd t) ++ [mv_go (fst t)]) π.
Lemma moves_R J W π π' : Forall2 (fun t t' => fst t = fst t' ∧
  Forall2 (Rv J W) (snd t) (snd t')) π π' → Forall2 (Rmv J W) (moves π) (rmoves π').
Proof.
  induction 1 as [|[i vs] [i' rs] π π' [E H] _ IH]; [constructor|]. cbn [fst snd] in *.
  subst i'. cbn [moves rmoves flat_map fst snd]. apply Forall2_app; [|exact IH].
  apply Forall2_app; [|constructor; [reflexivity|constructor]].
  generalize 0. induction H; intros a; constructor; auto. split; [constructor|assumption].
Qed.

(** ** What a group shows *)

(** The thread of the call [p]. It waits to run the method [fst p] with the value
    [snd p]. *)
Definition waiting (p : mname * nat) (f : vl) : Prop :=
  ∃ σ, f = vl_clos "_" (den (App (Link (Var "M") (Var (mv (fst p)))) (Var "v"))) σ ∧
    read "v" σ = Some (vnum (snd p)).
(** The threads that are not done. *)
Definition is_done (t : thread) : bool := match t with done _ => true | _ => false end.
Definition active (c : Exec.config) : nat :=
  len (filter (fun i => negb (is_done (nth i (snd c) start)))
    (seq 0 (len (thr (fst c))))).
(** The group [c] agrees with the concretisation of a trace [τ] and with its rest [k]. The
    view [x] shows its state. Each call has its own thread. The other threads that are not
    done are the active parts of the rest. *)
Record shows (xs : list var) (ρ : state) (τ : list sitem) (k : option stmt)
  (c : Exec.config) (x : view) : Prop := {
  sh_view : replay (fst c) = Some x;
  sh_rest : active c = parts k + len (scalls ρ τ);
  sh_vals : ∀ y a, index xs y = Some a → nth_error (vcells x) a =
    option_map vnum (conc ρ (slast (fun _ => None) τ) y);
  sh_calls : ∃ is, NoDup is ∧ Forall2 (fun p i => ∃ f, waiting p f ∧
    nth_error (vforks x) i = Some f) (scalls ρ τ) is }.

(** The number of threads with a code. *)
Lemma exact_count cds P : exact cds P →
  len (filter (fun i => match nth_error cds i with Some (Some _) => true | _ => false end)
    (seq 0 (len cds))) = len P.
Proof.
  intros [N E]. rewrite <- (length_map fst P). apply Permutation_length.
  apply NoDup_Permutation; [apply NoDup_filter, seq_NoDup|exact N|]. intros i.
  rewrite filter_In, in_seq, in_map_iff. split.
  - intros [_ H]. destruct (nth_error cds i) as [[c|]|] eqn:Ei; try discriminate.
    exists (i, c). split; [reflexivity|]. apply E, Ei.
  - intros ([i' c] & <- & H). apply E in H. simpl. rewrite H. split; [|reflexivity].
    split; [lia|]. apply nth_error_Some. congruence.
Qed.
Lemma active_ok J N b c μ p q cds P : Rg J None c (μ, q) → Forall2 (Rt N) p q →
  fits b N μ cds p → exact cds P → active c = len P.
Proof.
  destruct c as [m p']. intros [Rm_ Rp] Ht [_ Hl Hc] X. cbn [fst snd] in *.
  rewrite <- (exact_count _ _ X). unfold active. cbn [fst snd].
  rewrite (Forall2_length (R_thr J None m μ Rm_ (R_known _ _ _ Rm_))), <- Hl.
  f_equal. apply filter_ext_in. intros i Hi. apply in_seq in Hi as [_ Hi]. simpl in Hi.
  specialize (Hc i). pose proof (F2_nth _ _ _ start mstart Rp Logic.I i) as R1.
  pose proof (F2_nth _ _ _ rstart mstart Ht Logic.I i) as R2.
  destruct (nth_error cds i) as [[c|]|] eqn:Ei.
  - unfold ready in Hc. destruct (nth i p rstart), (nth i q mstart), (nth i p' start);
      simpl in *; try contradiction; reflexivity.
  - destruct Hc as [v E]. rewrite E in R2.
    destruct (nth i q mstart), (nth i p' start); simpl in *; try contradiction;
      reflexivity.
  - apply nth_error_None in Ei. lia.
Qed.

(** The last configuration shows the trace. The threads that are not done are the active
    parts of the rest and the calls. *)
Lemma sim_shows J N b c p q M vM xs ρ τ k sh g μ cds : Rg J None c (μ, q) →
  Forall2 (Rt N) p q → fits b N μ cds p →
  sim M vM (index xs) (index xs) (sh, olist k) g μ cds →
  map fst (gc g) = scalls ρ τ →
  (∀ x, cur sh x = conc ρ (slast (fun _ => None) τ) x) →
  shows xs ρ τ k c (view_of μ).
Proof.
  intros R Ht Hf [(I & J' & C & A & HQ & _ & _ & _ & HC & X & _ & Gc & _) _ _ _] Ec V.
  cbn [fst snd] in *. split.
  - apply (R_replay J), R.
  - rewrite (active_ok _ _ _ _ _ _ _ _ _ R Ht Hf X), length_app, length_map.
    rewrite (RQ_width _ _ _ _ _ _ _ HQ), <- Ec, Gc, !length_map. f_equal.
    destruct k; simpl; lia.
  - intros y a E. rewrite <- V. rewrite PreemptAdequacy.cells_view, nth_error_map.
    destruct (ag_dom _ _ _ A y a E) as [v Ev]. rewrite Ev.
    destruct (ag_val _ _ _ A y v Ev) as (a' & E' & Nv).
    replace a' with a in Nv by congruence. rewrite Nv. simpl. rewrite lift_num.
    reflexivity.
  - exists (map (fun p => fst (snd p)) C). split.
    + pose proof (ex_nd _ _ X) as Nd. rewrite map_app, map_map in Nd.
      eapply NoDup_app_remove_l; exact Nd.
    + rewrite <- Ec, Gc, map_map. rewrite forks_view. clear - HC.
      induction HC as [|p C [(E & _ & _ & R & _) F] _ IH]; cbn [map]; constructor;
        [|exact IH].
      exists (lift (clo (snd (snd p)))). split; [|rewrite nth_error_map, F; reflexivity].
      exists (lift_env (snd (snd (snd p)))). cbn [fst]. split.
      * unfold clo. rewrite E. reflexivity.
      * rewrite read_lift, R. simpl. rewrite lift_num. reflexivity.
Qed.

(** ** The world of the second linking *)

Section world.
  Context (xs Y : list var) (ρ : state) (ω : nat → bool).
  Definition world_ (vM : rvl) : option (renv * rst) :=
    Some (values Y ρ vM, mk [] 0 ω [] None).
  (** The environment and the state of the statement, for the interpreter. *)
  Fixpoint raddresses (xs : list var) (a : nat) : renv :=
    match xs with
    | [] => rnil | x :: xs => rcons (pv x) (rw_v (r_ad a)) (raddresses xs (S a))
    end.
  Definition rframe (vM : rvl) : renv :=
    rcons "k" (rw_v (clo (unit_, rnil))) (rcons "M" (rw_v vM) (raddresses xs 0)).
  Definition cells_of (es : list aexp) : rst := mk (rvals ρ es) 0 ω [] None.

  Lemma values_cl vM : clv vM → cl (values Y ρ vM).
  Proof.
    intros H. split; [exact H|].
    induction Y; [exact I|]. split; [apply rnum_cl|exact IHl].
  Qed.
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
  Lemma rframe_env vM : clv vM → env vM (index xs) xs (fun x => x) (rframe vM).
  Proof.
    intros HM. split.
    - split; [exact I|]. split; [exact HM|apply raddresses_cl].
    - reflexivity.
    - intros x Hx. destruct (index_in _ _ Hx) as (a & E & _). exists a. split; [|exact E].
      unfold rframe. cbn [rread]. change (String.eqb (pv x) "k") with false.
      change (String.eqb (pv x) "M") with false. cbv iota. rewrite raddresses_read, E.
      reflexivity.
  Qed.
  Lemma cells_clean es : clean (cells_of es).
  Proof.
    split; [|reflexivity]. split; [apply rvals_cl|]. split; [constructor|exact I].
  Qed.

  (** The state at the start stands for its values. *)
  Lemma frame_ok J vM : Re J (world_ vM) (frame xs) (rframe vM).
  Proof.
    constructor; [repeat constructor|]. constructor.
    - constructor. constructor. econstructor; [do 2 econstructor; reflexivity|].
      reflexivity.
    - generalize 0. induction xs as [|x ys IH]; intros a; [constructor|].
      constructor; [repeat constructor|apply IH].
  Qed.
  Lemma store_ok J vM es vs : Forall2 (rep Y) es vs →
    Rm J (world_ vM) (store ω vs) (cells_of es).
  Proof.
    intros H. unfold store, cells_of.
    assert (∀ m cs, Rm J (world_ vM) m (mk cs 0 ω [] None) →
      Rm J (world_ vM) (fold_left st_ref vs m) (mk (cs ++ rvals ρ es) 0 ω [] None)) as G.
    { induction H as [|e v es vs He _ IH]; intros m cs Hm; simpl;
        [rewrite app_nil_r; exact Hm|].
      specialize (IH (st_ref m v) (cs ++ [rnum (aval ρ e)])). rewrite <- app_assoc in IH.
      apply IH. refine (Rm_ref _ _ _ _ _ _ Hm _). apply He. }
    apply (G _ []). constructor.
  Qed.
End world.

(** ** The theorem *)

(** Take a statement [s], a list of symbolic states [ess] and values [vss] that represent
    them. The group starts in 1 more state, [es0]. Take a run of the local level in the
    symbolic states. Then a schedule [π] with 1 turn for each state exists. The group runs
    this schedule in these states, and then the linking gives the symbolic variables their
    values [ρ]. When the path condition of the run is true in [ρ], the result is 1 group
    without moves that remain. It shows the concretisation of the run. *)
Theorem local_link M xs Y s : okS M xs s → NoDup xs →
  ∀ es0 ess vs0 vss, Forall (fun es => len es = len xs) (es0 :: ess) →
  Forall2 (rep Y) es0 vs0 → Forall2 (Forall2 (rep Y)) ess vss →
  ∀ pc τ k, srun s (map (bind xs) ess) pc τ k →
  ∃ π, len π = len ess ∧ ∀ ρ vM ω, true_in ρ pc → clv vM →
  ∃ c x n0, shows xs ρ τ k c x ∧ ∀ n, n0 ≤ n →
    link_run n (lift_env (values Y ρ vM)) (st_mt ω)
      (Exec.run n (mv_go 0 :: moves (combine π vss)) (group xs s ω vs0)) = Ret ([], c).
Proof.
  intros K Nd es0 ess vs0 vss Le H0 H pc τ k Hr. inversion Le as [|? ? L0 L1]; subst.
  destruct (local_codes xs s _ pc τ k Nd Hr (okS_okA _ _ _ K) ess eq_refl L1
    (0 :: rev (seq 1 (pred (leaves s)))) (leaves s)) as (π & Lπ & P).
  exists π. split; [exact Lπ|]. intros ρ vM ω T HM.
  set (code := (tr true s, rframe xs vM)).
  set (μs := rfork (cells_of ρ ω es0) (clo code)).
  set (πr := (0, []) :: combine π (map (rvals ρ) ess)).
  (* the interpreter *)
  pose proof (rframe_env xs vM HM) as Env.
  assert (clean μs) as Cs
    by (apply clean_fork; [apply cells_clean|apply (en_cl _ _ _ _ _ Env)]).
  destruct (start_turn M vM xs (index xs) (up (rframe xs vM)) rnil μs code s
    (conc ρ (bind xs es0)) K) as (b & L & μ' & F & Fk & S);
    [apply env_add; [exact Env|loc|exact I]|reflexivity|exact Cs| |reflexivity|].
  { apply bind_agree; [exact L0|reflexivity]. }
  destruct (P M vM ρ T _ _ _ _ S eq_refl eq_refl eq_refl)
    as (sh & g & μ & cds & Rc & S' & C1 & C2 & C3).
  assert (codes [Some code] μs πr cds μ) as Rc'
    by (econstructor; [simpl; lia|constructor|reflexivity|exact F|exact Fk|exact Rc]).
  destruct (codes_run _ _ _ _ _ Rc' 0) as (N & X).
  destruct (X N [] []) as (p & q & R1 & Ft & Hp); [|exact Cs|constructor|].
  { split; [auto|reflexivity|]. intros [|[|i]]; reflexivity. }
  (* the 2 linkings *)
  assert (∀ es vs, Forall2 (rep Y) es vs →
    Forall2 (Rv 0 (world_ Y ρ ω vM)) vs (rvals ρ es)) as V.
  { clear. induction 1 as [|e v es vs R _ IH]; constructor; [apply R|exact IH]. }
  destruct (group_closed 0 0 (lift_env (values Y ρ vM)) (st_mt ω) (values Y ρ vM)
    (mk [] 0 ω [] None) ltac:(apply R_lift_env, cl_any, values_cl, HM)
    ltac:(constructor) (mv_go 0 :: moves (combine π vss)) (rmoves πr) (group xs s ω vs0)
    (μs, [])) with (N := N) (d' := (μ, q)) as (J' & n0 & c & Hc & G); [|exact R1|].
  { split; cbn [fst snd].
    - apply (moves_R 0 _ ((0, []) :: combine π vss)). constructor; [auto|].
      clear -H V. revert π. induction H as [|es vs ess vss H _ IH]; intros [|i π]; simpl;
        try constructor; [|apply IH]. split; [reflexivity|apply V, H].
    - split; [|constructor]. refine (Rm_fork _ _ _ _ _ _ (store_ok Y ρ ω 0 vM _ _ H0) _).
      constructor. apply frame_ok. }
  exists c, (view_of μ), n0. split; [|exact G].
  eapply sim_shows; [exact Hc|exact Hp|exact Ft|exact S'| |exact C3].
  rewrite C2, C1. reflexivity.
Qed.
