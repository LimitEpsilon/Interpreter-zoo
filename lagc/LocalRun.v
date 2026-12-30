(** * A run of the local level is a schedule of a group of threads

    A statement starts a group of threads, 1 thread for each active part. This file takes
    a run of the local level in symbolic states. It gives a schedule for the group. Each
    turn of this schedule does 1 step of the run, for all values of the symbolic
    variables whose path condition is true.

    ** Main definitions

    - [bind xs es]: the symbolic state that gives the terms [es] to the variables [xs].
    - [rvals ρ es]: the values of the terms [es].
    - [codes cds μ π cds' μ']: the threads with the codes [cds] do the turns [π] from the
      state [μ]. Before each turn the first cells get the values of this turn.
    - [parts k]: the number of active parts of the rest [k].

    ** Main results

    - [codes_run]: the interpreter does these turns, with sufficient fuel.
    - [sim_over]: a change of the global variables keeps the relation between a
      configuration and the threads.
    - [local_codes]: the schedule of a run. It does not depend on the values of the
      symbolic variables, and it does not depend on the methods. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel.
From Lagc Require Import Source Rules Translate Run Expr Methods Relate Step Pool Turns
  Start Symbolic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation len := List.length.

Definition bind (xs : list var) (es : list aexp) : sstate :=
  fun x => match index xs x with Some a => nth_error es a | None => None end.
Definition rvals (ρ : state) (es : list aexp) : list rvl :=
  map (fun e => rnum (aval ρ e)) es.
Definition parts (k : option stmt) : nat :=
  match k with Some s => leaves s | None => 0 end.

(** ** The turns of a group *)

(** Write the values [rs] to the cells from number [a]. *)
Fixpoint rover (a : nat) (rs : list rvl) (μ : rst) : rst :=
  match rs with [] => μ | r :: rs => rover (S a) rs (rupd μ a r) end.
Lemma rover_forks rs : ∀ a μ, forks (rover a rs μ) = forks μ.
Proof. induction rs; intros b μ; simpl; [auto|]. rewrite IHrs. reflexivity. Qed.
Lemma rover_out rs : ∀ a μ k, k < a ∨ a + len rs ≤ k →
  nth_error (cells (rover a rs μ)) k = nth_error (cells μ) k.
Proof.
  induction rs; intros b μ k H; simpl in *; [auto|]. rewrite IHrs by lia. simpl.
  apply upd_ne. lia.
Qed.
Lemma rover_in rs : ∀ a μ k, k < len rs → a + len rs ≤ len (cells μ) →
  nth_error (cells (rover a rs μ)) (a + k) = nth_error rs k.
Proof.
  induction rs as [|r rs IH]; intros a μ k H L; simpl in *; [lia|]. destruct k as [|k].
  - rewrite rover_out by lia. simpl. rewrite Nat.add_0_r. apply upd_eq. lia.
  - replace (a + S k) with (S a + k) by lia. apply IH; [lia|]. simpl.
    rewrite upd_len. lia.
Qed.
Lemma rover_clean rs : ∀ a μ, Forall clv rs → clean μ → clean (rover a rs μ).
Proof.
  induction rs as [|r rs IH]; intros a μ H C; [exact C|]. inversion H; subst.
  apply IH; [auto|]. apply clean_upd; auto.
Qed.

(** A turn has a thread, and the values of the first cells at its start. As moves, it is
    the writes of these values and then the turn of the thread. *)
Fixpoint rputs (a : nat) (rs : list rvl) : list rmove :=
  match rs with [] => [] | r :: rs => rmv_put a r :: rputs (S a) rs end.
Definition rmoves (π : list (nat * list rvl)) : list rmove :=
  flat_map (fun t => rputs 0 (snd t) ++ [rmv_go (fst t)]) π.
Lemma rputs_run N π q rs : ∀ a μ, a + len rs ≤ len (cells μ) →
  mrun N (rputs a rs ++ π) (μ, q) = mrun N π (rover a rs μ, q).
Proof.
  induction rs as [|r rs IH]; intros a μ L; [reflexivity|]. cbn [rputs app mrun fst snd].
  simpl in L. destruct (nth_error (cells μ) a) eqn:E;
    [|apply nth_error_None in E; lia]. apply IH. simpl. rewrite upd_len. lia.
Qed.

Inductive codes : list (option cd) → rst → list (nat * list rvl) → list (option cd) →
  rst → Prop :=
  | cr_nil cds μ : codes cds μ [] cds μ
  | cr_cons cds μ i rs π c w L μ1 cds' μ' : len rs ≤ len (cells μ) → Forall clv rs →
      nth_error cds i = Some (Some c) →
      fin (fst c) (up (snd c)) (rover 0 rs μ) μ1 w → forks μ1 = forks μ ++ map clo L →
      codes (upd cds i w ++ map Some L) μ1 π cds' μ' →
      codes cds μ ((i, rs) :: π) cds' μ'.
(** The interpreter does the turns. *)
Lemma codes_run cds μ π cds' μ' : codes cds μ π cds' μ' → ∀ b, ∃ b0, ∀ N p q,
  fits b0 N μ cds p → clean μ → Forall2 (Rt N) p q →
  ∃ p' q', mrun N (rmoves π) (μ, q) = Some (μ', q') ∧ fits b N μ' cds' p' ∧
    Forall2 (Rt N) p' q'.
Proof.
  induction 1 as [cds μ|cds μ i rs π c w L μ1 cds' μ' Lr Cr Ei F Fk _ IH]; intros b.
  - exists b. intros N p q Hf _ Hp. exists p, q. split; [reflexivity|auto].
  - destruct (IH b) as (b1 & IH1).
    assert (forks (rover 0 rs μ) = forks μ) as Fo by apply rover_forks.
    rewrite <- Fo in Fk.
    destruct (turn_ok cds i c w L (rover 0 rs μ) μ1 Ei F Fk b1) as (b0 & T).
    exists b0. intros N p q [H1 H2 H3] C Hp.
    assert (fits b0 N (rover 0 rs μ) cds p) as Hf.
    { split; [exact H1|congruence|]. intros j. specialize (H3 j).
      unfold ready in *. rewrite Fo. exact H3. }
    destruct (T N p Hf) as (p1 & E1 & Hf1).
    pose proof (step_mid N i _ p q (rover_clean rs 0 μ Cr C) Hp) as X.
    rewrite E1 in X. destruct (mstep N i (rover 0 rs μ, q)) as [[μ2 q1]|] eqn:E2;
      [|contradiction]. destruct X as (<- & C1 & Hp1).
    destruct (IH1 N p1 q1 Hf1 C1 Hp1) as (p' & q' & R & Hf' & Hp').
    exists p', q'. split; [|auto]. cbn [rmoves flat_map fst snd]. rewrite <- app_assoc.
    rewrite rputs_run by exact Lr. cbn [app mrun]. rewrite E2. exact R.
Qed.

(** ** The change of the state between 2 turns *)

(** The globals are the first cells. *)
Lemma index_pos xs : NoDup xs → ∀ a x, nth_error xs a = Some x → index xs x = Some a.
Proof.
  induction 1 as [|y xs N _ IH]; intros [|a] x E; simpl in *; try discriminate.
  - injection E as ->. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb_spec y x) as [->|].
    + destruct N. eapply nth_error_In; eauto.
    + rewrite (IH _ _ E). reflexivity.
Qed.
Lemma agree_len xs σ μ : NoDup xs → agree (index xs) σ μ → len xs ≤ len (cells μ).
Proof.
  intros N A. destruct (le_lt_dec (len xs) (len (cells μ))) as [|L]; [auto|].
  destruct (nth_error xs (len (cells μ))) as [x|] eqn:E.
  - pose proof (agree_lt _ _ _ _ _ A (index_pos _ N _ _ E)). lia.
  - apply nth_error_None in E. lia.
Qed.
(** The cells agree with the symbolic state for the terms [es]. *)
Lemma bind_agree xs ρ es μ : len es = len xs →
  (∀ a, a < len xs → nth_error (cells μ) a = nth_error (rvals ρ es) a) →
  agree (index xs) (conc ρ (bind xs es)) μ.
Proof.
  intros L H. assert (∀ x a, index xs x = Some a → a < len xs) as La.
  { intros x a E. apply index_nth in E. apply nth_error_Some. congruence. }
  assert (∀ x a, index xs x = Some a → ∃ e, nth_error es a = Some e) as E.
  { intros x a Ex. destruct (nth_error es a) eqn:E; [eauto|]. apply nth_error_None in E.
    apply La in Ex. lia. }
  unfold conc, bind. split.
  - intros x v. destruct (index xs x) as [a|] eqn:Ex; [|discriminate]. intros Hv.
    exists a. split; auto. rewrite (H _ (La _ _ Ex)). unfold rvals.
    rewrite nth_error_map. destruct (nth_error es a); [|discriminate].
    injection Hv as <-. reflexivity.
  - intros x a Ex. rewrite Ex. destruct (E x a Ex) as [e ->]. simpl. eauto.
  - intros x y a Hx Hy. apply index_nth in Hx, Hy. congruence.
Qed.
Lemma rvals_cl ρ es : Forall clv (rvals ρ es).
Proof.
  apply Forall_forall. intros v Hv. apply in_map_iff in Hv as (e & <- & _).
  apply rnum_cl.
Qed.
Lemma cur_snoc sh σ : cur (sh ++ [St σ]) = σ.
Proof. unfold cur. rewrite last_app. reflexivity. Qed.
Lemma sim_over M vM xs sh q g μ cds ρ es : NoDup xs → len es = len xs →
  sim M vM (index xs) (index xs) (sh, q) g μ cds →
  sim M vM (index xs) (index xs) (sh ++ [St (conc ρ (bind xs es))], q) g
    (rover 0 (rvals ρ es) μ) cds.
Proof.
  intros N L [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn Ln].
  cbn [fst snd] in *. pose proof (agree_len _ _ _ N A) as Lx.
  assert (len (rvals ρ es) = len xs) as Lr
    by (unfold rvals; rewrite length_map; exact L).
  split; [|apply rover_clean; [apply rvals_cl|exact Cl]|exact Gn|
    rewrite rover_forks; exact Ln].
  exists I, J, C. cbn [fst snd]. rewrite cur_snoc.
  split.
  { apply bind_agree; [exact L|]. intros a La.
    apply (rover_in (rvals ρ es) 0 μ a); lia. }
  split.
  { eapply RQ_frame; [exact HQ|auto|]. intros j Hj. apply rover_out. right.
    destruct (le_lt_dec (0 + len (rvals ρ es)) j) as [|Lj]; [auto|]. exfalso.
    destruct (nth_error xs j) as [x|] eqn:E.
    - apply (Dj j x Hj). apply index_pos; auto.
    - apply nth_error_None in E. lia. }
  split; [exact Nd|]. split; [exact Dj|]. split; [exact Hθ|]. split.
  { eapply unstarted_ext; [|exact HC]. rewrite rover_forks, app_nil_r. reflexivity. }
  split; [exact X|]. split; [exact Gi|]. split; [exact Gc|]. intros p.
  unfold calls, acts. rewrite !flat_map_app. simpl. rewrite !app_nil_r. apply Nu.
Qed.

(** ** The schedule *)

(** The number of calls of a symbolic trace. *)
Definition ncalls (τ : list sitem) : nat := len (scalls none τ).
Lemma ncalls_ok ρ τ : len (scalls ρ τ) = ncalls τ.
Proof.
  unfold ncalls, scalls. induction τ as [|i τ IH]; [reflexivity|]. simpl.
  rewrite !length_app, IH. destruct i; reflexivity.
Qed.
(** The last state of 2 traces. *)
Lemma slast_app σ0 σ σ' τ τ' : τ' = SSt σ' :: tl τ' →
  slast σ0 (τ ++ τ') = slast σ τ'.
Proof. intros ->. unfold slast. rewrite fold_left_app. reflexivity. Qed.
Lemma scalls_app ρ τ τ' : scalls ρ (τ ++ τ') = scalls ρ τ ++ scalls ρ τ'.
Proof. apply flat_map_app. Qed.
Lemma srun_hd s σs pc τ k : srun s σs pc τ k → ∃ σ, τ = SSt σ :: tl τ.
Proof.
  destruct 1 as [s σ j pc τ k L|s σ j pc τ s' σs pc' τ' k L _]; exists σ;
    pose proof (slocal_hd _ _ _ _ _ _ L) as E; [exact E|]. rewrite E. reflexivity.
Qed.

(** 1 step of the run is 1 turn. *)
Lemma local_turn M vM xs ρ es s j pc τ k : NoDup xs → len es = len xs → okA s →
  slocal (bind xs es) j s pc τ k → true_in ρ pc → ∀ sh g μ cds,
  sim M vM (index xs) (index xs) (sh, [s]) g μ cds → map fst (gc g) = calls sh →
  ∃ i sh' b w L μ' g', nth_error (gi g) j = Some i ∧
    nth_error cds i = Some (Some b) ∧
    fin (fst b) (up (snd b)) (rover 0 (rvals ρ es) μ) μ' w ∧
    forks μ' = forks μ ++ map clo L ∧
    sim M vM (index xs) (index xs) (sh', olist k) g' μ'
      (upd cds i w ++ map Some L) ∧
    calls sh' = calls sh ++ scalls ρ τ ∧ map fst (gc g') = calls sh' ∧
    (∀ x, cur sh' x = conc ρ (slast (fun _ => None) τ) x) ∧
    (let new := match S (width (olist k)) - width [s] with
      | 0 => [] | S r => i :: rev (seq (gn g + ncalls τ) r) end in
     gi g' = firstn j (gi g) ++ new ++ skipn (S j) (gi g) ∧
     gn g' = gn g + ncalls τ + pred (len new)).
Proof.
  intros N L K H T sh g μ cds S Hc. set (σ := conc ρ (bind xs es)).
  destruct (proj1 (slocal_lval ρ s K (bind xs es) σ j (fun _ => eq_refl)) _ _ _ H T)
    as (τ' & E & Sm).
  pose proof (slocal_lt _ _ _ _ _ _ H) as Lj.
  assert (j < len (gi g)) as Lg.
  { destruct S as [(I & J & C & _ & HQ & _ & _ & _ & _ & _ & Gi & _) _ _ _].
    rewrite Gi, length_map, (RQ_width _ _ _ _ _ _ _ HQ). simpl. lia. }
  destruct (nth_error (gi g) j) as [i|] eqn:Ei; [|apply nth_error_None in Ei; lia].
  pose proof (sim_over M vM xs sh [s] g μ cds ρ es N L S) as S1. fold σ in S1.
  destruct (sim_run M vM _ _ _ g _ cds j i S1 Ei)
    as (c' & b & w & μ' & L1 & E1 & E2 & F & Fk & S').
  cbn [gstep pick] in E1. rewrite cur_snoc, (proj2 (Nat.ltb_lt _ _) Lj), E in E1.
  cbn [option_map fst snd] in E1. injection E1 as <-. rewrite app_nil_r in S'.
  set (sh1 := sh ++ [St σ]) in *.
  assert (τ' = St σ :: tl τ') as Hd.
  { pose proof (slocal_hd _ _ _ _ _ _ H) as Hs. rewrite Hs in Sm.
    inversion Sm as [|? y ? ? Hy]; subst.
    assert (local_ σ s (y :: l') k) as Lo by (apply lval_local; eauto).
    exact (proj1 (local_trace _ _ _ _ Lo)). }
  assert (calls (chop sh1 τ') = calls sh ++ scalls ρ τ) as Cs.
  { rewrite (calls_chop _ _ _ Hd), (scalls_ok _ _ _ Sm). f_equal. unfold sh1, calls.
    rewrite flat_map_app. apply app_nil_r. }
  assert (calls sh1 = calls sh) as Cs1
    by (unfold sh1, calls; rewrite flat_map_app; apply app_nil_r).
  assert (skipn (len (calls sh1)) (calls (chop sh1 τ')) = scalls ρ τ) as Ev.
  { rewrite Cs, Cs1, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  exists i, (chop sh1 τ'), b, w, L1, μ', (gnext i (Run j) (sh1, [s])
    (chop sh1 τ', olist k) g).
  split; [reflexivity|]. split; [exact E2|]. split; [exact F|].
  split; [rewrite Fk, rover_forks; reflexivity|]. split; [exact S'|].
  split; [exact Cs|]. cbn [gnext fst snd gc gi gn]. rewrite Ev, ncalls_ok. split.
  { rewrite map_app, Hc, Cs. f_equal. generalize (gn g). rewrite <- (ncalls_ok ρ).
    clear. induction (scalls ρ τ) as [|p l IH]; intros n; [reflexivity|]. simpl.
    f_equal. apply IH. }
  split; [|split; reflexivity].
  intros x. rewrite cur_chop; [|unfold sh1; rewrite cur_snoc; exact Hd].
  unfold sh1. rewrite cur_snoc. rewrite (slocal_hd _ _ _ _ _ _ H) in Sm |- *.
  exact (slast_ok ρ _ _ Sm (bind xs es) σ (fun _ => eq_refl) x).
Qed.

(** A run of the local level gives a schedule. For all values of the symbolic variables,
    the group does the turns of this schedule, and the last configuration agrees with the
    run. *)
Lemma local_codes xs s σs pc τ k : NoDup xs → srun s σs pc τ k → okA s →
  ∀ ess, σs = map (bind xs) ess → Forall (fun es => len es = len xs) ess →
  ∀ l n, ∃ π, len π = len ess ∧ ∀ M vM ρ, true_in ρ pc → ∀ sh g μ cds,
    sim M vM (index xs) (index xs) (sh, [s]) g μ cds → map fst (gc g) = calls sh →
    gi g = l → gn g = n →
    ∃ sh' g' μ' cds', codes cds μ (combine π (map (rvals ρ) ess)) cds' μ' ∧
      sim M vM (index xs) (index xs) (sh', olist k) g' μ' cds' ∧
      calls sh' = calls sh ++ scalls ρ τ ∧ map fst (gc g') = calls sh' ∧
      ∀ x, cur sh' x = conc ρ (slast (fun _ => None) τ) x.
Proof.
  intros N. unfold true_in.
  induction 1 as [s σ j pc τ k H|s σ j pc τ s' σs pc' τ' k H R IH]; intros K ess E Le l n;
    destruct ess as [|es ess]; try discriminate; injection E as -> E;
    inversion Le as [|? ? Le1 Le2]; subst.
  - destruct ess; [|discriminate]. exists [nth j l 0]. split; [reflexivity|].
    intros M vM ρ T sh g μ cds S Hc Gl Gn.
    destruct (local_turn M vM xs ρ es s j pc τ k N Le1 K H T sh g μ cds S Hc)
      as (i & sh' & b & w & L & μ' & g' & E1 & E2 & F & Fk & S' & C1 & C2 & C3 & _).
    rewrite Gl in E1. rewrite (nth_error_nth _ _ 0 E1).
    exists sh', g', μ', (upd cds i w ++ map Some L). split; [|auto].
    econstructor; eauto using cr_nil, rvals_cl.
    destruct S as [(I & J & C & A & _) _ _ _]. unfold rvals. rewrite length_map, Le1.
    eapply agree_len; eauto.
  - set (i0 := nth j l 0).
    set (new := match S (width [s']) - width [s] with
      | 0 => [] | S r => i0 :: rev (seq (n + ncalls τ) r) end).
    pose proof (slocal_okA _ _ _ _ _ _ H K) as K'.
    destruct (IH K' ess eq_refl Le2 (firstn j l ++ new ++ skipn (S j) l)
      (n + ncalls τ + pred (len new))) as (π & Lπ & P).
    exists (i0 :: π). split; [simpl; congruence|].
    intros M vM ρ T sh g μ cds S Hc Gl Gn. apply Forall_app in T as [T1 T2].
    destruct (local_turn M vM xs ρ es s j pc τ _ N Le1 K H T1 sh g μ cds S Hc)
      as (i & sh1 & b & w & L & μ1 & g1 & E1 & E2 & F & Fk & S1 & C1 & C2 & C3 & G1 & G2).
    rewrite Gl in E1. assert (i0 = i) as Ei by (apply nth_error_nth, E1).
    destruct (P M vM ρ T2 sh1 g1 μ1 _ S1 C2)
      as (sh' & g' & μ' & cds' & R' & S' & D1 & D2 & D3).
    { rewrite G1, Gl, Gn. unfold new. rewrite Ei. reflexivity. }
    { rewrite G2, Gn. unfold new. rewrite Ei. reflexivity. }
    exists sh', g', μ', cds'. split.
    { cbn [map combine]. rewrite Ei. econstructor; eauto using rvals_cl.
      destruct S as [(I & J & C & A & _) _ _ _]. unfold rvals. rewrite length_map, Le1.
      eapply agree_len; eauto. }
    split; [exact S'|]. split.
    { rewrite D1, C1, scalls_app, app_assoc. reflexivity. }
    split; [exact D2|]. intros x. rewrite D3.
    destruct (srun_hd _ _ _ _ _ R) as [σ1 Hd].
    rewrite (slast_app _ (fun _ => None) σ1 _ _ Hd). reflexivity.
Qed.
