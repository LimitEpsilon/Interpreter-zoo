(** * The closure analysis of a program with threads

    This file is about each thread of a program, for each schedule. The table of a program
    has the call of each thread function with the unit value. So it covers each subterm
    that a turn of a thread enters. The file also has the theorems about source programs.

    ** Main definitions

    - [parts u r0 e]: the table [u] describes [e], with a separate table for each part.
    - [safe u e ρ μ]: the table [u] describes a run of [e].
    - [is_prog e r0 u]: the table [u] is a table of the program [e].
    - [turn]: the function and the states that the next turn of a thread uses.
    - [chain e ω θ n c]: the program [e] has the state and the threads [c] after the first
      [n] turns of the infinite schedule [θ].
    - [cfa_prog e]: the table of the program [e].
    - [cfa_modules e1 e2]: the table of 2 source modules. It uses their stored tables.

    ** Main results

    - [stop_reach]: a run that stops gets to a yield that has no state.
    - [thread_points]: the table covers each subterm that a turn of a thread enters.
    - [thread_cells]: the table covers each cell after a schedule.
    - [chain_S], [chain_rexec]: 1 turn gives the next element of the chain. The chain has
      the states of the interpreter.
    - [chain_points], [chain_cells]: the same facts as [thread_points] and [thread_cells],
      for each turn of an infinite schedule.
    - [source_cells], [source_result]: the analysis of a source program is sound for its
      cells and for its result.
    - [modules_cells], [modules_no_loss]: the separate analysis of 2 source modules is
      sound. It is at least as precise as the analysis of the linked program.

    ** Notes

    - The interpreter runs a thread again from its start at each turn. A list of states
      gives the results of its yields. So a turn is a run of 1 term, and the theorems
      about 1 run apply to it.
    - The proof has an invariant for the turns of a schedule. The table describes the
      store, each thread function and each state of a thread.
    - An infinite schedule has no run as 1 object. It has the chain of the runs of its
      finite prefixes. A subterm or a cell value of the run is in an element of the chain.
      So the chain is sufficient for these theorems. It says nothing about fairness.
    - The function of thread 0 has the label 0. Its description needs no atom at [p_thr].
      So the linking does not enter the program again. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy Resume Exec Schedule.
From Analysis Require Import Signature Framework Leaves Label Table Closure Shift Points
  Program Import Number.
Import ListNotations.

(** ** A run that stops *)

Section stop.
  Context (code : nat → option ltm) (Cl : closed code).
  Local Notation reach := (reach code). Local Notation sees := (sees code).
  (** A step before a number of steps. *)
  Lemma reach_step e ρ μ e1 ρ1 μ1 e2 ρ2 μ2 : sees e ρ μ e1 ρ1 μ1 →
    reach e1 ρ1 μ1 e2 ρ2 μ2 → reach e ρ μ e2 ρ2 μ2.
  Proof.
    intros H. induction 1 as [|e3 ρ3 μ3 e4 ρ4 μ4 _ IH S].
    - eapply r_step; [apply r_here|exact H].
    - eapply r_step; [exact IH|exact S].
  Qed.
  (** The state [μ'] is the state [μ] after the bindings above the yield replaced their
      anchors by the dead anchor. *)
  Inductive killed (μ : rst) : rst → Prop :=
    | k_here : killed μ μ
    | k_next ℓ μ' : killed μ μ' → killed μ (rsu_st (rnm (rrn (kap ℓ))) μ').
  (** The run of a list that stops, stops in an element. *)
  Lemma evs_stop k ρ es : ∀ μ μ', evs (fun e μ => ev k e ρ μ) (ers es) μ = Some
    (Stop μ') →
    ∃ e μ1, elem ρ es μ e μ1 ∧ ev k (er e) ρ μ1 = Some (Stop μ').
  Proof.
    induction es as [|e es IH]; intros μ μ'; simpl; [discriminate|].
    destruct (ev k (er e) ρ μ) as [[r μ1|μ1]|] eqn:E; [| |discriminate].
    - destruct (evs _ (ers es) μ1) as [[rs μ2|μ2]|] eqn:E1; try discriminate.
      intros [= <-]. destruct (IH _ _ E1) as (e1 & μ3 & H1 & H2). exists e1, μ3.
      split; auto. eapply el_next; eauto.
    - intros [= <-]. exists e, μ. split; auto. constructor.
  Qed.
  (** A run that stops gets to a yield that has no state. *)
  Theorem stop_reach k : ∀ e ρ μ μ', ours code e ρ μ → ev k (er e) ρ μ = Some (Stop μ') →
    ∃ ℓ ρ1 μ1, reach e ρ μ (LYield ℓ) ρ1 μ1 ∧ killed μ1 μ'.
  Proof.
    induction k as [|k IH]; [discriminate|]. intros e ρ μ μ' O E.
    (** The run stops in the subterm [e1]. *)
    assert (∀ e1 ρ1 μ1, sees e ρ μ e1 ρ1 μ1 → ev k (er e1) ρ1 μ1 = Some (Stop μ') →
      ∃ ℓ ρ1 μ1, reach e ρ μ (LYield ℓ) ρ1 μ1 ∧ killed μ1 μ') as K.
    { intros e1 ρ1 μ1 H E1. destruct (IH _ _ _ _ (sees_ours code Cl _ _ _ _ _ _ O H) E1)
        as (ℓ & ρ2 & μ2 & H1 & H2). exists ℓ, ρ2, μ2. split; auto.
      eapply reach_step; eauto. }
    (** The run of the first subterm [e]. *)
    Ltac first_part E e ρ μ K := let E1 := fresh "E1" in
      destruct (ev _ (er e) ρ μ) as [[? ?|?]|] eqn:E1; cbn [Reference.hide] in E;
      [|injection E as <-; eapply K; [|exact E1]; econstructor; eauto|discriminate].
    destruct e; cbn [er ev] in E.
    - destruct (rread _ _); discriminate.
    - discriminate.
    - first_part E e1 ρ μ K. first_part E e2 ρ μ0 K. destruct a; try discriminate.
      destruct O as (U & Hρ & Hm). cbn [fns] in U. apply uses_app in U as [U1 U2].
      destruct (ev_code code Cl k e1 ρ μ _ U1 Hρ Hm E1) as [[(i & b & [-> ->] & X) _] _].
      eapply K; [|exact E]. eapply s_call; eauto.
    - first_part E e1 ρ μ K. destruct a; try discriminate.
      eapply K; [|exact E]. econstructor; eauto.
    - discriminate.
    - cbv zeta in E.
      destruct (ev k (er e1) _ μ) as [[v μ1|μ1]|] eqn:E1; cbn [Reference.hide] in E;
        [| |discriminate].
      + destruct (ev k (er e2) _ _) as [[v2 μ2|μ2]|] eqn:E2; [| |discriminate].
        * destruct v2; discriminate.
        * injection E as <-. eapply K; [|exact E2]. eapply s_bind2; eauto.
      + injection E as <-.
        destruct (IH _ _ _ _ (sees_ours code Cl _ _ _ _ _ _ O (s_bind1 _ _ _ _ _ _ _)) E1)
          as (ℓ1 & ρ2 & μ2 & H1 & H2). exists ℓ1, ρ2, μ2.
        split; [eapply reach_step; [apply s_bind1|exact H1]|apply k_next, H2].
    - destruct (evs _ _ _) as [[rs μ1|μ1]|] eqn:E1; try discriminate. injection E as <-.
      destruct (evs_stop _ _ _ _ _ E1) as (e1 & μ2 & H1 & H2).
      eapply K; [|exact H2]. constructor. exact H1.
    - first_part E e ρ μ K. destruct a; try discriminate. rewrite sel_er in E.
      destruct (lsel c (rlen vs) bs) as [[xs b]|] eqn:E2; [|discriminate]. simpl in E.
      eapply K; [|exact E]. eapply s_case2; eauto.
    - first_part E e ρ μ K. discriminate.
    - first_part E e ρ μ K. destruct a; try discriminate.
      destruct (nth_error _ _); discriminate.
    - first_part E e1 ρ μ K. first_part E e2 ρ μ0 K. destruct a; try discriminate.
      destruct (nth_error _ _); discriminate.
    - discriminate.
    - first_part E e ρ μ K. discriminate.
    - destruct (nx μ) as [μ1|] eqn:N; [discriminate|]. injection E as <-.
      exists ℓ, ρ, μ. split; constructor.
  Qed.
End stop.

(** ** The description of values and states of the interpreter *)

Section shown.
  Context (u : tab).
  (** Each name can be at each place. *)
  Definition yes (ℓ : nat) (p : place) : Prop := True.
  (** The table describes a value, an environment or a state of the interpreter. *)
  Definition shown_v (p : place) (r : rvl) : Prop :=
    ∃ J v, Rv J None v r ∧ dv u yes [] v (at_ u p).
  Definition shown_e (p : place) (ρ : renv) : Prop :=
    ∃ J σ, Re J None σ ρ ∧ de u yes [] σ (at_ u p).
  Definition shown_m (μ : rst) : Prop := ∃ J m, Rm J None m μ ∧ dm u yes [] m.
  (** The names of a description can be at more places. *)
  Lemma to_yes Φ n : nle Φ yes n. Proof. intros ℓ p _ _. exact I. Qed.
  Lemma dv_yes Φ v S : dv u Φ [] v S → dv u yes [] v S.
  Proof.
    apply dv_mono; [apply incl_refl|apply to_yes|apply dle_refl|apply sub_refl].
  Qed.
  Lemma dm_yes Φ m : dm u Φ [] m → dm u yes [] m.
  Proof. apply dm_mono; [apply incl_refl|apply to_yes|apply dle_refl]. Qed.
  Lemma de_yes Φ σ S : de u Φ [] σ S → de u yes [] σ S.
  Proof.
    apply de_mono; [apply incl_refl|apply to_yes|apply dle_refl|apply sub_refl].
  Qed.
  (** The dead anchor keeps the description. *)
  Lemma shown_killed μ μ' : killed μ μ' → shown_m μ → shown_m μ'.
  Proof.
    induction 1 as [|ℓ μ' _ IH]; auto. intros H. destruct (IH H) as (J & m & R & D).
    exists J, (su_st (nm (rn (kap ℓ))) 0 m). split.
    - apply (R_kap J None I ℓ I), R.
    - apply (d_su u yes yes (nm (rn (kap ℓ))) [] []) with (E := []); auto.
      intros E [i|x] p; simpl; auto. unfold yes. auto.
  Qed.
  (** The parts of a described state. *)
  Lemma shown_forks μ : shown_m μ → ∀ f, In f (forks μ) →
    shown_v p_thr f ∨ ∃ e, f = r_clos (par 0) e rnil.
  Proof.
    intros (J & m & R & D) f Hf. pose proof (R_thr J m μ R) as F.
    assert (∀ v, In v (thr m) → dv u yes [] v (at_ u p_thr) ∨ main_fn v) as K.
    { clear -D. induction m using st_ind1; simpl in *; try tauto; try (apply IHm; tauto);
        try (apply IHm1; tauto).
      intros v' H. apply in_app_or in H as [H|[<-|[]]]; [apply IHm; tauto|tauto]. }
    revert K Hf. generalize (thr m) (forks μ) F. clear -u.
    induction 1 as [|v r vs rs R F IH];
      simpl; [tauto|]. intros K [<-|H]; [|apply IH; auto].
    destruct (K v (or_introl eq_refl)) as [D|D]; [left; exists J, v; auto|right].
    destruct v as [| |x b []| |]; try contradiction. simpl in D. subst x.
    inversion R as [| |x e σ ρ Hσ| |]; subst. inversion Hσ; subst. eauto.
  Qed.
  (** The cells of a described state. *)
  Lemma shown_cells μ : shown_m μ → ∀ v, In v (cells μ) → shown_v p_cell v.
  Proof.
    intros (J & m & R & D).
    assert (Forall (fun r => ∃ v, Rv J None v r ∧ dv u yes [] v (at_ u p_cell)) (cells μ))
      as K.
    { revert μ R D.
    induction m using st_ind1; intros μ R D; inversion R; subst; simpl in D;
        try match goal with X : Rm J None ?m ?μ0, Y : ∀ μ, Rm J None ?m μ → _ |- _ =>
          specialize (Y μ0 X ltac:(tauto)) end;
        try match goal with X : Rc J None _ _ _ |- _ =>
          destruct (proj1 (R_empty J) _ _ _ X) end;
        try match goal with μ0 : rst |- _ => destruct μ0; simpl in *; auto; fail end.
      - constructor.
      - destruct μ0. simpl in *. apply Forall_app. split; [exact IHm|].
        constructor; [|constructor]. exists v. tauto.
      - destruct μ0. simpl in *.
        assert (∃ v, Rv J None v r ∧ dv u yes [] v (at_ u p_cell))
          as Y by (exists v; tauto).
        clear -IHm Y. revert k. induction IHm; intros [|k]; simpl; constructor; auto.
      - destruct μ0. apply (IHm1 _ H1). tauto. }
    intros v Hv. rewrite Forall_forall in K. destruct (K v Hv) as (w & R1 & D1).
    exists J, w. auto.
  Qed.
  (** The state that a turn starts with. *)
  Lemma shown_script s : Forall shown_m s → ∀ μ, shown_m μ → shown_m (rscript s μ).
  Proof.
    induction 1 as [|μ1 s (J1 & m1 & R1 & D1) _ IH]; intros μ H; simpl; auto.
    destruct (IH μ H) as (J2 & m2 & R2 & D2).
    exists (Nat.max J1 J2), (st_next m1 m2). split; [|simpl; auto].
    constructor; [apply (Rm_up J1)|apply (Rm_up J2)]; auto; lia.
  Qed.
  (** A described value has its kind in the table. *)
  Lemma shown_covers p r : shown_v p r → covers u p r.
  Proof.
    intros (J & v & R & D). destruct (dv_covers J None u yes v r p R D) as [K|[_ K]];
      [exact K|congruence].
  Qed.
  (** A read of a described environment. *)
  Lemma shown_read p ρ : shown_e p ρ → ∀ x v, rread x ρ = Some v →
    ∃ q, at_ u p (a_bd x q) ∧ covers u q v.
  Proof.
    intros (J & σ & R & D). generalize dependent (at_ u p).
    induction R as [|s ρ Hs|y w w' σ ρ Hw Hσ IH]; intros S D x v; simpl.
    - discriminate.
    - destruct (proj1 (proj2 (R_empty J)) _ _ Hs).
    - destruct D as [(q & D1 & A) D2]. destruct (String.eqb_spec x y) as [->|N].
      + intros E. destruct (R_force J None I w w' v Hw E) as (v' & E1 & E2). exists q.
        split; auto. apply shown_covers. exists J, v'. split; auto.
        destruct w; simpl in E1; try discriminate; injection E1 as <-; [exact D1|].
        apply d_unroll, D1.
      + intros E. destruct (IH _ D2 x v E) as (q' & A' & K). exists q'. split; auto.
        apply A'. simpl. intros [|[]]. auto.
  Qed.
End shown.

(** ** Infinite schedules *)

(** The first [n] turns of the infinite schedule [θ]. *)
Definition turns (θ : nat → nat) (n : nat) : list nat := map θ (List.seq 0 n).
(** The chain of the finite prefixes of [θ]. The program [e] has the state and the threads
    [c] after the first [n] turns. Each prefix can need its own fuel. *)
Definition chain (e : tm) (ω : nat → bool) (θ : nat → nat) (n : nat)
  (c : rst * list mthread) : Prop :=
  ∃ N, mexec N (turns θ n) (fst (rinit e ω), []) = Some c.
(** More fuel keeps the result of a turn and of a schedule. *)
Lemma mstep_mono N M i c c' : N ≤ M → mstep N i c = Some c' → mstep M i c = Some c'.
Proof.
  intros L. destruct c as [μ p]. unfold mstep.
  destruct (match nth i p mstart with mstart => _ | mlive f s => _ | mdone _ => _ end)
    as [[f s]|]; [|auto].
  destruct f as [|x e ρ| |]; simpl; try discriminate.
  destruct (ev N e _ _) as [o|] eqn:E; [|discriminate].
  rewrite (ev_mono N M _ _ _ _ L E). auto.
Qed.
Lemma mexec_mono N M π : N ≤ M → ∀ c c', mexec N π c = Some c' → mexec M π c = Some c'.
Proof.
  intros L. induction π as [|i π IH]; intros c c'; cbn [mexec]; auto.
  destruct (mstep N i c) as [c1|] eqn:E; [|discriminate].
  rewrite (mstep_mono _ _ _ _ _ L E). apply IH.
Qed.
(** 1 more turn at the end of a schedule. *)
Lemma mexec_snoc N π i : ∀ c, mexec N (π ++ [i]) c =
  match mexec N π c with Some c1 => mstep N i c1 | None => None end.
Proof.
  induction π as [|j π IH]; intros c; cbn [mexec List.app].
  - destruct (mstep N i c); reflexivity.
  - destruct (mstep N j c); auto.
Qed.
(** The chain starts with the start of the program, and each element comes from the
    element before it by 1 turn. *)
Lemma chain_0 e ω θ c : chain e ω θ 0 c ↔ c = (fst (rinit e ω), []).
Proof.
  split; [intros [N E]; injection E as <-; reflexivity|intros ->; exists 0; reflexivity].
Qed.
Theorem chain_S e ω θ n c' : chain e ω θ (S n) c' ↔
  ∃ c, chain e ω θ n c ∧ ∃ N, mstep N (θ n) c = Some c'.
Proof.
  unfold chain, turns. rewrite List.seq_S, map_app. cbn [map Nat.add]. split.
  - intros [N E]. rewrite mexec_snoc in E.
    destruct (mexec N _ _) as [c|] eqn:E1; [|discriminate]. eauto.
  - intros (c & [N E] & M & E1). exists (Nat.max N M).
    rewrite mexec_snoc, (mexec_mono N (Nat.max N M) _ ltac:(lia) _ _ E).
    apply (mstep_mono M); [lia|exact E1].
Qed.
(** The chain has 1 element or no element for each number of turns. *)
Lemma chain_fun e ω θ n c c' : chain e ω θ n c → chain e ω θ n c' → c = c'.
Proof.
  intros [N E] [M E']. apply (mexec_mono N (Nat.max N M)) in E; [|lia].
  apply (mexec_mono M (Nat.max N M)) in E'; [|lia]. congruence.
Qed.
(** The chain has the states of the interpreter [rexec] for the finite prefixes. *)
Theorem chain_rexec e ω θ n μ : (∃ q, chain e ω θ n (μ, q)) ↔
  ∃ N p, rexec N (turns θ n) (rinit e ω) = Some (μ, p).
Proof.
  assert (∀ N, match rexec N (turns θ n) (rinit e ω),
      mexec N (turns θ n) (fst (rinit e ω), []) with
    | Some (μ1, _), Some (μ2, _) => μ1 = μ2 | None, None => True | _, _ => False end)
      as K.
  { intros N. pose proof (exec_mid N (turns θ n) (fst (rinit e ω)) [] []
      ltac:(repeat constructor) (Forall2_nil _)) as X.
    unfold rinit in *. cbn [fst] in *.
    destruct (rexec N _ _) as [[? ?]|], (mexec N _ _) as [[? ?]|]; tauto. }
  split.
  - intros (q & N & E). specialize (K N). rewrite E in K.
    destruct (rexec N _ _) as [[μ1 p]|] eqn:E1; [|destruct K]. subst. eauto.
  - intros (N & p & E). specialize (K N). rewrite E in K.
    destruct (mexec N _ _) as [[μ1 q]|] eqn:E1; [|destruct K]. subst. exists q, N.
    exact E1.
Qed.

(** ** The table of a program *)

Section program.
  Context (code : nat → option ltm) (Cl : closed code).
  Local Notation reach := (reach code). Local Notation owns := (owns code).

  (** The table [u] describes the runs of [e] in the environments at [r0]. The analysis
      enters [e], or [u] resolves a separate table of [e]. A link can have a separate
      table for each of its 2 parts. *)
  Inductive parts (u : tab) : place → ltm → Prop :=
    | pt_go r0 e : go u e → flows u r0 (p_env (lab e)) → parts u r0 e
    | pt_den r0 e t : is_den e t → resolves t u r0 → owns t → parts u r0 e
    | pt_link r0 ℓ e1 e2 : parts u r0 e1 → parts u (p_out (lab e1)) e2 →
        flows u r0 (p_env ℓ) → flows u (p_out (lab e2)) (p_out ℓ) →
        parts u r0 (LLink ℓ e1 e2).
  (** The table describes a run of [e]. It covers each subterm that the run enters, and it
      describes the result and the final state. *)
  Definition safe (u : tab) (e : ltm) (ρ : renv) (μ : rst) : Prop :=
    (∀ e' ρ' μ', reach e ρ μ e' ρ' μ' → covers_at u e' ρ' μ') ∧
    (∀ k r μ', ev k (er e) ρ μ = Some (Done r μ') →
      shown_v u (p_out (lab e)) r ∧ shown_m u μ') ∧
    (∀ k μ', ev k (er e) ρ μ = Some (Stop μ') → shown_m u μ').

  Section table.
    Context (u : tab) (C : steps u) (O : owns u).
    (** The state, the outcome and the environment of a known subterm. *)
    Lemma known_state e ρ μ : known u None e ρ μ → shown_m u μ.
    Proof. intros (J & Φ & σ & m & _ & R & _ & D). exists J, m. eauto using dm_yes. Qed.
    Lemma known_out e ρ μ k r μ' : go u e → known u None e ρ μ →
      ev k (er e) ρ μ = Some (Done r μ') → shown_v u (p_out (lab e)) r ∧ shown_m u μ'.
    Proof.
      intros G (J & Φ & σ & m & R1 & R2 & D1 & D2) E. set (K := Nat.max J k).
      destruct (pick K None (leaf K None r μ') (good u Φ (at_ u (p_out (lab e))))
        (fun n => linkb n σ m (den (er e)))) as ([v m'] & [H3 H4] & [H5 H6]).
      - exact (proj1 (forward k) K None σ m ρ μ (er e) (Done r μ') I
          (or_intror (ev_lift K)) (Nat.le_max_r _ _)
          (Re_up _ _ _ _ _ (Nat.le_max_l _ _) R1)
          (Rm_up _ _ _ _ _ (Nat.le_max_l _ _) R2) E).
      - intros n. apply (run_ok_all n u C); auto.
      - split; [exists K, v|exists K, m']; eauto using dv_yes, dm_yes.
    Qed.
    Lemma known_covers e ρ μ : go u e → known u None e ρ μ → covers_at u e ρ μ.
    Proof.
      intros G H. split; [exact (known_env _ _ _ _ H)|]. intros k v μ1 E.
      apply shown_covers, (known_out e ρ μ k v μ1 G H E).
    Qed.

    (** A separate table of the term describes its runs. *)
    Lemma safe_den t r0 e ρ μ : ours code e ρ μ → is_den e t → resolves t u r0 → owns t →
      shown_e u r0 ρ → shown_m u μ → safe u e ρ μ.
    Proof.
      intros Ou D L Ot (J1 & σ & R1 & D1) (J2 & m & R2 & D2). set (J := Nat.max J1 J2).
      apply (Re_up J1 J) in R1; [|unfold J; lia].
      apply (Rm_up J2 J) in R2; [|unfold J; lia].
      assert (wfw (Some (ρ, μ))) as Wi by exact (wf_inner None I J σ m ρ μ R1 R2).
      pose proof D as (G & S & B & Ct & _).
      (** A subterm in the 2 worlds. *)
      assert (∀ e' ρ' μ', reach e ρ μ e' ρ' μ' → covers_at u e' ρ' μ' ∧ shown_m u μ')
        as K.
      { intros e' ρ' μ' H.
        destruct (reach_ok code t u r0 yes σ m ρ μ e e' ρ' μ' D L C Ot O
          (ex_intro _ J (conj R1 R2)) D1 D2 H) as [[G' K]|[G' K]];
          [|split; [apply known_covers; auto|exact (known_state _ _ _ K)]].
        pose proof (known_link t u r0 L C None I J yes σ m ρ μ R1 R2 D1 D2 _ _ _ K) as K'.
        split; [|exact (known_state _ _ _ K')]. split; [exact (known_env _ _ _ _ K')|].
        intros k v μ2 E.
        destruct (known_result t _ _ _ _ _ _ _ Ct Wi G' K E) as (K0 & Φ & v1 & R & Dv).
        destruct (link_keeps t u r0 L C None I J yes σ m ρ μ R1 R2 D1 D2 K0 Φ)
          as (_ & _ & Tv & _).
        destruct (Tv _ _ _ R Dv) as (v2 & R' & D'). apply shown_covers.
        eexists _, v2. split; [exact R'|]. eapply dv_yes, D'. }
      split; [|split].
      - intros e' ρ' μ' H. apply (K _ _ _ H).
      - intros k r μ' E.
        destruct (leaf_den t Ct B ρ μ Wi k e r μ' (conj G S) E)
          as (v & m1 & [H1 H2] & H3 & H4).
        destruct (link_keeps t u r0 L C None I J yes σ m ρ μ R1 R2 D1 D2 k no)
          as (_ & _ & Tv & Tm).
        destruct (Tv _ _ _ H1 H3) as (v' & K1 & K2).
        destruct (Tm _ _ H2 H4) as (m1' & K3 & K4).
        split; [eexists _, v'|eexists _, m1']; eauto using dv_yes, dm_yes.
      - intros k μ' E. destruct (stop_reach code Cl k e ρ μ μ' Ou E)
          as (ℓ & ρ1 & μ1 & H1 & H2).
        eapply shown_killed; [exact H2|]. apply (K _ _ _ H1).
    Qed.
    (** The analysis of the term describes its runs. *)
    Lemma safe_go e ρ μ : ours code e ρ μ → go u e → shown_e u (p_env (lab e)) ρ →
      shown_m u μ → safe u e ρ μ.
    Proof.
      intros Ou G (J1 & σ & R1 & D1) (J2 & m & R2 & D2).
      assert (known u None e ρ μ) as K0.
      { exists (Nat.max J1 J2), yes, σ, m. split; [|split; [|auto]].
        - eapply Re_up; [|exact R1]. lia.
        - eapply Rm_up; [|exact R2]. lia. }
      assert (∀ e' ρ' μ', reach e ρ μ e' ρ' μ' → go u e' ∧ known u None e' ρ' μ') as K.
      { induction 1 as [|e1 ρ1 μ1 e2 ρ2 μ2 _ [G1 K1] H]; auto.
        destruct (sees_ok code u None _ _ _ _ _ _ C O I G1 K1 H) as [K2|K2]; auto.
        destruct (late_empty _ _ _ _ _ K2). }
      split; [|split].
      - intros e' ρ' μ' H. destruct (K _ _ _ H). apply known_covers; auto.
      - intros k r μ' E. exact (known_out e ρ μ k r μ' G K0 E).
      - intros k μ' E. destruct (stop_reach code Cl k e ρ μ μ' Ou E)
          as (ℓ & ρ1 & μ1 & H1 & H2).
        eapply shown_killed; [exact H2|]. destruct (K _ _ _ H1) as [_ K1].
        exact (known_state _ _ _ K1).
    Qed.
    (** A place with more atoms keeps a description. *)
    Lemma shown_e_flows p q ρ : flows u p q → shown_e u p ρ → shown_e u q ρ.
    Proof.
      intros F (J & σ & R & D). exists J, σ. split; auto.
      eapply de_sub; [exact F|exact D].
    Qed.
    Lemma covers_flows p q r : flows u p q → covers u p r → covers u q r.
    Proof.
      intros F. destruct r as [[|x w ρ]|x e ρ|c vs|k]; simpl; auto.
      - intros [q0 H]. eauto.
      - intros (ℓ & e' & E & H). eauto 6.
      - intros [ps H]. eauto.
    Qed.
    (** The table describes a run of a term with separate tables. *)
    Theorem parts_safe r0 e : parts u r0 e → ∀ ρ μ, ours code e ρ μ → shown_e u r0 ρ →
      shown_m u μ → safe u e ρ μ.
    Proof.
      induction 1 as [r0 e G F|r0 e t D L Ot|r0 ℓ e1 e2 _ IH1 _ IH2 F1 F2];
        intros ρ μ Ou He Hm.
      - apply safe_go; auto. eapply shown_e_flows; eauto.
      - eapply safe_den; eauto.
      - pose proof Ou as (U & Hρ & Hμ). cbn [fns] in U. apply uses_app in U as [U1 U2].
        destruct (IH1 ρ μ (conj U1 (conj Hρ Hμ)) He Hm) as (S1 & S2 & S3).
        (** The second part starts in the environment that the first part gives. *)
        assert (∀ k ρ1 μ1, ev k (er e1) ρ μ = Some (Done (r_exp ρ1) μ1) →
          safe u e2 ρ1 μ1) as K.
        { intros k ρ1 μ1 E. destruct (S2 _ _ _ E) as [(J & v & R & D) Hm1].
          destruct (ev_code code Cl k e1 ρ μ _ U1 Hρ Hμ E) as [H1 H2].
          apply IH2; [split; [exact U2|split; [exact H1|exact H2]]| |exact Hm1].
          inversion R as [σ ? Rσ|s0 ? Rs| | |]; subst;
            [exists J, σ; auto|destruct (proj1 (proj2 (R_empty J)) _ _ Rs)]. }
        (** The runs of the link. *)
        assert (∀ k o, ev k (er (LLink ℓ e1 e2)) ρ μ = Some o →
          match o with
          | Done r μ' => shown_v u (p_out ℓ) r ∧ shown_m u μ' | Stop μ' =>
            shown_m u μ' end)
          as Q.
        { intros [|k] o E; [discriminate|]. cbn [er ev] in E.
          destruct (ev k (er e1) ρ μ) as [[r μ1|μ1]|] eqn:E1; [| |discriminate].
          - destruct r as [ρ1| | |]; try discriminate.
            destruct (K _ _ _ E1) as (_ & T2 & T3). destruct o as [r μ'|μ'].
            + destruct (T2 _ _ _ E) as [(J & v & R & D) Hm']. split; [|exact Hm'].
              exists J, v. split; auto. eapply dv_sub; [exact F2|exact D].
            + exact (T3 _ _ E).
          - injection E as <-. exact (S3 _ _ E1). }
        split; [|split].
        + intros e' ρ' μ' H. apply reach_link in H as [(-> & -> & ->)|[H|H]].
          * split.
            -- apply shown_read. eapply shown_e_flows; [exact F1|exact He].
            -- intros k v μ1 E. apply shown_covers, (Q _ _ E).
          * apply S1, H.
          * destruct H as (k & ρ1 & μ1 & E & H). apply (K _ _ _ E), H.
        + intros k r μ' E. exact (Q _ _ E).
        + intros k μ' E. exact (Q _ _ E).
    Qed.
  End table.

  (** ** The runs of a schedule *)

  (** The table [u] is a table of the program [e]. Thread 0 has the function with the
      label 0 and the body [e]. The place [r0] has its environment. *)
  Definition is_prog (e : ltm) (r0 : place) (u : tab) : Prop :=
    obeys u ∧ parts u r0 e ∧ at_ u r0 (a_bd (par 0) p_unit) ∧ at_ u r0 a_mt.
  Context (e0 : ltm) (H0 : code 0 = Some e0) (r0 : place) (u : tab).
  Context (Hu : is_prog e0 r0 u) (O : owns u).
  (** The invariant. The table describes the function and the states of a thread, and
      the program has their closures. *)
  Definition ok_fn (f : rvl) : Prop :=
    (shown_v u p_thr f ∨ ∃ e, f = r_clos (par 0) e rnil) ∧ cv code f.
  Definition ok_st (μ : rst) : Prop := shown_m u μ ∧ cm code μ.
  Definition ok_th (t : mthread) : Prop :=
    match t with mlive f s => ok_fn f ∧ Forall ok_st s | _ => True end.
  (** The function and the states that the next turn of the thread [i] uses. *)
  Definition turn (c : rst * list mthread) (i : nat) : option (rvl * list rst) :=
    match nth i (snd c) mstart with
    | mstart => option_map (fun f => (f, [])) (nth_error (forks (fst c)) i)
    | mlive f s => Some (f, s) | mdone _ => None
    end.
  (** The program has the closures of the parts of a state. *)
  Lemma cm_script s : Forall ok_st s → ∀ μ, cm code μ → cm code (rscript s μ).
  Proof.
    induction 1 as [|μ1 s [_ H1] _ IH]; intros μ H; simpl; auto. specialize (IH μ H).
    destruct μ1. simpl in *. tauto.
  Qed.
  Lemma cm_forks μ f : cm code μ → In f (forks μ) → cv code f.
  Proof. destruct μ. simpl. intros (_ & H & _) K. rewrite Forall_forall in H. auto. Qed.
  (** The invariant holds for the parts of a turn. *)
  Lemma turn_ok μ p i f s : ok_st μ → Forall ok_th p → turn (μ, p) i = Some (f, s) →
    ok_fn f ∧ Forall ok_st s.
  Proof.
    intros [H1 H2] Hp. unfold turn. simpl.
    assert (ok_th (nth i p mstart)) as X.
    { destruct (nth_in_or_default i p mstart) as [K| ->]; [|exact I].
      rewrite Forall_forall in Hp. apply Hp, K. }
    destruct (nth i p mstart); simpl in X; [|intros [= <- <-]; exact X|discriminate].
    destruct (nth_error (forks μ) i) as [g|] eqn:E; [|discriminate]. intros [= <- <-].
    apply nth_error_In in E. split; auto. split; [apply (shown_forks u μ H1 g E)|].
    eapply cm_forks; eauto.
  Qed.
  (** The table describes each turn. *)
  Theorem turn_safe μ p i x a ρ s : ok_st μ → Forall ok_th p →
    turn (μ, p) i = Some (r_clos x a ρ, s) →
    ∃ ℓ b, (x = par ℓ ∧ a = er b) ∧ code ℓ = Some b ∧
      safe u b (rcons x (rw_v runit) ρ) (rscript s μ).
  Proof.
    intros Hμ Hp T. destruct (turn_ok _ _ _ _ _ Hμ Hp T) as [[F V] Hs].
    destruct Hu as ((C & U1 & U2) & Sp & A1 & A2). destruct V as [(i0 & b & E & X) Hρ].
    exists i0, b. split; [exact E|split; [exact X|]]. destruct E as [-> ->].
    assert (ours code b (rcons (par i0) (rw_v runit) ρ) (rscript s μ)) as Ou.
    { split; [exact (Cl _ _ X)|]. split; [simpl; auto|]. apply cm_script; auto. apply Hμ.
    }
    assert (shown_m u (rscript s μ)) as Hm.
    { apply shown_script; [|apply Hμ]. eapply Forall_impl; [|exact Hs]. intros ? []; auto.
    }
    assert (∀ J, Rv J None vunit runit) as Un by (intros J; repeat constructor).
    destruct F as [(J & v & R & D)|(e & E)].
    - inversion R as [|? ? Rs|? ? σ ? Rσ| |]; subst;
        [destruct (proj1 (proj2 (R_empty J)) _ _ Rs)|].
      destruct D as (j & b' & [X1 X2] & A & D). apply par_inj in X1 as <-.
      pose proof (O _ _ _ A) as X3. rewrite X in X3. injection X3 as <-.
      destruct (proj1 U2 _ _ A) as (G & M & B). apply safe_go; auto.
      exists J, (nv_bd (par i0) (wvl_v vunit) σ).
      split; [constructor; [constructor; apply Un|exact Rσ]|].
      split; [exists p_unit; split; [exists []; simpl; auto|exact B]|].
      eapply de_sub; [exact M|exact D].
    - assert (i0 = 0) as -> by (apply par_inj; congruence).
      assert (ρ = rnil) as -> by congruence. rewrite H0 in X.
      injection X as <-. eapply (parts_safe u C O r0); eauto.
      exists 0, (nv_bd (par 0) (wvl_v vunit) nv_mt).
      split; [constructor; [constructor; apply Un|constructor]|].
      split; [exists p_unit; split; [exists []; simpl; auto|exact A1]|exact A2].
  Qed.
  (** The invariant holds after each turn, and at the start. *)
  Lemma mstep_ok N i μ p μ' p' : ok_st μ → Forall ok_th p →
    mstep N i (μ, p) = Some (μ', p') → ok_st μ' ∧ Forall ok_th p'.
  Proof.
    intros Hμ Hp E. unfold mstep in E.
    change (match nth i p mstart with
      | mstart => option_map (fun f => (f, [])) (nth_error (forks μ) i)
      | mlive f s => Some (f, s) | mdone _ => None end) with (turn (μ, p) i) in E.
    destruct (turn (μ, p) i) as [[f s]|] eqn:T; [|discriminate].
    destruct f as [|x a ρ| |]; try discriminate.
    pose proof (turn_ok _ _ _ _ _ Hμ Hp T) as [Hf Hs].
    destruct (turn_safe _ _ _ _ _ _ _ Hμ Hp T) as (ℓ & b & [-> ->] & X & _ & S2 & S3).
    simpl in E. destruct (ev N (er b) _ _) as [o|] eqn:E1; [|discriminate].
    pose proof (ev_code code Cl N b _ _ _ (Cl _ _ X)
      (conj I (proj2 (proj2 Hf)) : ce code (rcons (par ℓ) (rw_v runit) ρ))
      (cm_script s Hs μ (proj2 Hμ)) E1) as Co.
    assert (∀ t i p, ok_th t → Forall ok_th p → Forall ok_th (put_th mstart p i t)) as P.
    { clear. intros t i. induction i; intros p Ht Hp; destruct Hp; simpl;
        repeat constructor; auto. }
    destruct o as [r μ1|μ1]; injection E as <- <-; simpl in Co.
    - split; [split; [apply (S2 _ _ _ E1)|apply Co]|]. apply P; simpl; auto.
    - split; [split; [apply (S3 _ _ E1)|exact Co]|]. apply P; auto. split; auto.
      apply Forall_app. auto.
  Qed.
  Lemma mexec_ok N π : ∀ μ p μ' p', ok_st μ → Forall ok_th p →
    mexec N π (μ, p) = Some (μ', p') → ok_st μ' ∧ Forall ok_th p'.
  Proof.
    induction π as [|i π IH]; intros μ p μ' p' Hμ Hp; cbn [mexec];
      [intros [= <- <-]; auto|].
    destruct (mstep N i (μ, p)) as [[μ1 p1]|] eqn:E; [|discriminate].
    destruct (mstep_ok _ _ _ _ _ _ Hμ Hp E). apply IH; auto.
  Qed.
  Lemma init_ok ω : ok_st (fst (rinit (er e0) ω)).
  Proof.
    split.
    - exists 0, (st_fork (st_mt ω) (vl_clos (par 0) (den (er e0)) nv_mt)). split.
      + apply (Rm_fork 0 None (st_mt ω) _ (mk [] 0 ω [] None)
          (r_clos (par 0) (er e0) rnil));
          repeat constructor.
      + simpl. auto.
    - simpl. split; [constructor|split; [|exact I]]. constructor; [|constructor].
      split; [|exact I]. exists 0, e0. auto.
  Qed.

  (** The main theorem for threads. The table covers each subterm that a turn of a thread
      enters, for each schedule. *)
  Theorem thread_points N π ω μ p i x a ρ s :
    mexec N π (fst (rinit (er e0) ω), []) = Some (μ, p) →
    turn (μ, p) i = Some (r_clos x a ρ, s) →
    ∃ ℓ b, (x = par ℓ ∧ a = er b) ∧ code ℓ = Some b ∧
      ∀ e' ρ' μ', reach b (rcons x (rw_v runit) ρ) (rscript s μ) e' ρ' μ' →
        covers_at u e' ρ' μ'.
  Proof.
    intros E T. destruct (mexec_ok _ _ _ _ _ _ (init_ok ω) (Forall_nil _) E) as [H1 H2].
    destruct (turn_safe _ _ _ _ _ _ _ H1 H2 T) as (ℓ & b & E1 & X & S & _). eauto.
  Qed.
  (** The table covers each cell in the final state of a schedule. *)
  Theorem thread_cells N π ω μ p v : rexec N π (rinit (er e0) ω) = Some (μ, p) →
    In v (cells μ) → covers u p_cell v.
  Proof.
    intros E Hv.
    pose proof (exec_mid N π (fst (rinit (er e0) ω)) [] []
      ltac:(repeat constructor) (Forall2_nil _)) as X.
    unfold rinit in E, X. cbn [fst] in X. rewrite E in X.
    destruct (mexec N π _) as [[μ1 q]|] eqn:E1; [|destruct X]. destruct X as [<- _].
    destruct (mexec_ok _ _ _ _ _ _ (init_ok ω) (Forall_nil _) E1) as [[H1 _] _].
    apply shown_covers, (shown_cells u μ H1 v Hv).
  Qed.
  (** The table covers each turn of an infinite schedule, and the cells before this turn.
      The turn number [n] can have no end. *)
  Theorem chain_points ω θ n c x a ρ s : chain (er e0) ω θ n c →
    turn c (θ n) = Some (r_clos x a ρ, s) →
    ∃ ℓ b, (x = par ℓ ∧ a = er b) ∧ code ℓ = Some b ∧
      ∀ e' ρ' μ', reach b (rcons x (rw_v runit) ρ) (rscript s (fst c)) e' ρ' μ' →
        covers_at u e' ρ' μ'.
  Proof.
    destruct c as [μ p]. intros [N E]. exact (thread_points N _ ω μ p _ x a ρ s E).
  Qed.
  Theorem chain_cells ω θ n c v : chain (er e0) ω θ n c → In v (cells (fst c)) →
    covers u p_cell v.
  Proof.
    destruct c as [μ p]. intros H Hv.
    destruct (proj1 (chain_rexec _ _ _ _ _) (ex_intro _ p H)) as (N & q & E).
    exact (thread_cells N _ ω μ q v E Hv).
  Qed.
End program.

(** ** The smallest tables of a program *)

(** The environment of the program [e] at the place [r0]. *)
Definition top (u : tab) (r0 : place) : Prop :=
  at_ u r0 (a_bd (par 0) p_unit) ∧ at_ u r0 a_mt.
(** The tables for the program [e], without separate tables. *)
Definition whole (e : ltm) (u : tab) : Prop :=
  go u e ∧ top u (p_env (lab e)) ∧ obeys u.
(** The tables for the link of 2 modules. The tables [t1] and [t2] are the separate tables
    of the 2 modules. *)
Definition linked (ℓ : nat) (e1 : ltm) (t1 : tab) (e2 : ltm) (t2 : tab) (u : tab) :
  Prop :=
  top u (p_env ℓ) ∧ resolves t1 u (p_env ℓ) ∧ resolves t2 u (p_out (lab e1)) ∧
  flows u (p_out (lab e2)) (p_out ℓ) ∧ obeys u.
(** The table of a program, and the table of 2 linked modules. *)
Definition cfa_prog (e : ltm) : tab := lfp (whole e).
Definition cfa_link2 ℓ e1 t1 e2 t2 : tab := lfp (linked ℓ e1 t1 e2 t2).
(** The smallest tables have the 2 properties. *)
Lemma least_prog e : whole e (cfa_prog e).
Proof.
  split; [intros u Hu; apply Hu|split; [split; intros u (_ & [T1 T2] & _); auto|]].
  apply h_obeys. intros u Hu. apply Hu.
Qed.
Lemma least_link2 ℓ e1 t1 e2 t2 : linked ℓ e1 t1 e2 t2 (cfa_link2 ℓ e1 t1 e2 t2).
Proof.
  split; [split; intros u ([T1 T2] & _); auto|].
  split; [apply h_resolves; intros u Hu; apply Hu|].
  split; [apply h_resolves; intros u Hu; apply Hu|].
  split; [apply h_flows|apply h_obeys]; intros u Hu; apply Hu.
Qed.

Section programs.
  Context (code : nat → option ltm) (Cl : closed code).
  (** The 2 properties give a table of the program. *)
  Lemma whole_prog e u : whole e u → is_prog code e (p_env (lab e)) u.
  Proof.
    intros (G & [T1 T2] & C). split; [exact C|split; [|auto]].
    apply pt_go; [exact G|intros a; auto].
  Qed.
  Lemma linked_prog ℓ e1 t1 e2 t2 u : is_den e1 t1 → is_den e2 t2 → owns code t1 →
    owns code t2 → linked ℓ e1 t1 e2 t2 u → is_prog code (LLink ℓ e1 e2) (p_env ℓ) u.
  Proof.
    intros D1 D2 O1 O2 ([T1 T2] & L1 & L2 & F & C). split; [exact C|split; [|auto]].
    apply pt_link; [eapply pt_den; eauto|eapply pt_den; eauto|intros a; auto|exact F].
  Qed.
  (** The smallest tables have only functions of the program. *)
  Lemma owns_prog e : uses code (fns e) → owns code (cfa_prog e).
  Proof.
    intros U. apply owns_incl, lfp_incl.
    split; [exact U|split; [split; exact I|exact (full_obeys code Cl)]].
  Qed.
  Lemma owns_link2 ℓ e1 t1 e2 t2 : owns code t1 → owns code t2 →
    owns code (cfa_link2 ℓ e1 t1 e2 t2).
  Proof.
    intros O1 O2. apply owns_incl, lfp_incl.
    split; [split; exact I|split; [apply (full_resolves code Cl), O1|]].
    split; [apply (full_resolves code Cl), O2|split; [|exact (full_obeys code Cl)]].
    apply full_flows.
  Qed.
End programs.

(** The separate analysis of 2 modules is at least as precise as the analysis of the
    program. *)
Theorem link2_no_loss ℓ e1 e2 :
  incl (cfa_link2 ℓ e1 (fst (cfa_den e1)) e2 (fst (cfa_den e2)))
    (cfa_prog (LLink ℓ e1 e2)).
Proof.
  apply h_incl. intros w (G & T & C). destruct (proj1 C _ G) as (H1 & H2 & H3 & H4).
  assert (∀ e r, go w e → flows w r (p_env (lab e)) → resolves (fst (cfa_den e)) w r)
    as K.
  { intros e r Ge F. apply (resolves_down _ _ (p_env (lab e))); auto.
    apply (resolves_incl _ (largest w (p_env (lab e)))); [|apply resolves_largest].
    apply lfp_incl. split; [|split; [|split]]; simpl; auto using obeys_largest.
    intros a A. apply under_nil, A. }
  apply lfp_incl. split; [exact T|]. split.
  - apply K; [apply H1|]. intros a A. apply under_nil. exact (proj2 H1 a A).
  - split; [apply K; auto|auto].
Qed.

(** ** Programs of the source language *)

(** The functions of the program [E]. Thread 0 has the function with the label 0. *)
Definition code_of (E : ltm) : nat → option ltm := assoc (fns (LFn 0 E)).
(** The program has the functions of the term and of each function. *)
Lemma code_of_ok e : closed (code_of (number e)) ∧
  uses (code_of (number e)) (fns (number e)).
Proof.
  assert (NoDup (map fst (flat_map fns [LFn 0 (number e)]))) as N.
  { simpl. rewrite app_nil_r. destruct (proj1 num_labels e [] 1) as [N1 N2].
    constructor; auto. intros H. specialize (N2 0 H). lia. }
  destruct (closed_assoc _ N) as [H1 H2]. unfold code_of. simpl in H1, H2 |- *.
  rewrite app_nil_r in H1, H2. split; [exact H1|].
  specialize (H2 _ (or_introl eq_refl)). apply uses_cons in H2. apply H2.
Qed.
(** A table of a labelled program is also a table of the source program. It has the
    constructor of each cell after a schedule. *)
Lemma source_table e r0 u : src e → is_prog (code_of (number e)) (number e) r0 u →
  owns (code_of (number e)) u → ∀ N π ω μ p c vs,
    rexec N π (rinit e ω) = Some (μ, p) → In (r_cstr c vs) (cells μ) →
    ∃ ps, at_ u p_cell (a_con c ps).
Proof.
  intros He Hu O N π ω μ p c vs E Hv. pose proof (number_runs N π e ω He) as X.
  rewrite E in X.
  destruct (rexec N π (rinit (er (number e)) ω)) as [[μ' p']|] eqn:E'; [|destruct X].
  destruct (sm_parts _ _ X) as (Y & _). apply In_nth_error in Hv as [k Hk].
  pose proof (F2_err _ _ _ Y k) as Z. rewrite Hk in Z.
  destruct (nth_error (cells μ') k) as [v'|] eqn:Hk'; [|destruct Z].
  destruct v' as [|? ? ?|c' vs'|]; try destruct Z. subst c'.
  exact (thread_cells (code_of (number e)) (proj1 (code_of_ok e)) (number e) eq_refl _ _
    Hu O N π ω μ' p' _ E' (nth_error_In _ _ Hk')).
Qed.
(** The analysis of a source program is sound for its cells after each schedule. *)
Theorem source_cells e N π ω μ p c vs : src e → rexec N π (rinit e ω) = Some (μ, p) →
  In (r_cstr c vs) (cells μ) → ∃ ps, at_ (cfa_prog (number e)) p_cell (a_con c ps).
Proof.
  intros He. destruct (code_of_ok e) as [Cl U].
  apply (source_table e (p_env (lab (number e)))); auto.
  - apply whole_prog, least_prog.
  - apply owns_prog; auto.
Qed.
(** The analysis of a source program is sound for its result. *)
Theorem source_result e j ω μ c vs : src e →
  ev j e rnil (mk [] 0 ω [] None) = Some (Done (r_cstr c vs) μ) →
  ∃ ps, at_ (cfa_prog (number e)) (p_out (lab (number e))) (a_con c ps).
Proof.
  intros He E. destruct (code_of_ok e) as [Cl U].
  pose proof (ev_num j e [] 1 rnil rnil (mk [] 0 ω [] None) (mk [] 0 ω [] None)
    He (scope_nil 1) I ltac:(simpl; auto)) as X.
  fold (number e) in X. rewrite E in X.
  destruct (ev j (er (number e)) _ _) as [[v' μ'|μ']|] eqn:E'; simpl in X; try tauto.
  destruct X as [X _]. destruct v' as [|? ? ?|c' vs'|]; try destruct X. subst c'.
  pose proof (whole_prog (code_of (number e)) _ _ (least_prog (number e)))
    as ((C & _) & Sp & _ & A).
  destruct (parts_safe _ Cl _ C (owns_prog _ Cl _ U) _ _ Sp rnil (mk [] 0 ω [] None))
    as (_ & S2 & _).
  - split; [exact U|split; [exact I|repeat constructor]].
  - exists 0, nv_mt. split; [constructor|exact A].
  - exists 0, (st_mt ω). split; [constructor|exact I].
  - exact (shown_covers _ _ _ (proj1 (S2 _ _ _ E'))).
Qed.

(** ** 2 source modules with stored tables *)

(** The number of labels of a source term, plus 1. *)
Definition next (e : tm) : nat := snd (num [] 1 e).
(** The labels of the link of 2 modules are the labels of the modules after a shift. *)
Theorem number_link e1 e2 : src e1 → src e2 → number (Link e1 e2) =
  LLink 1 (rl (shift 1) (number e1)) (rl (shift (next e1)) (number e2)).
Proof.
  intros H1 H2. unfold number. cbn [num].
  pose proof (proj1 (num_shift 1) e1 [] 1 H1) as X.
  pose proof (proj1 (num_shift (next e1)) e2 [] 1 H2) as Y.
  change (num [] 2 e1 = (rl (shift 1) (fst (num [] 1 e1)), S (next e1))) in X.
  change (num [] (next e1 + 1) e2 = (rl (shift (next e1)) (fst (num [] 1 e2)),
    shift (next e1) (snd (num [] 1 e2)))) in Y.
  rewrite Nat.add_1_r in Y. rewrite X, Y. reflexivity.
Qed.
(** The stored table of a module. The labels of the module start at 1. *)
Definition stored (e : tm) : tab := fst (cfa_den (number e)).
(** The linked table of 2 source modules. The analyst uses only the 2 stored tables, the
    2 shifts and the labels of the 2 modules. *)
Definition cfa_modules (e1 e2 : tm) : tab :=
  cfa_link2 1 (rl (shift 1) (number e1)) (rt (shift 1) (stored e1))
    (rl (shift (next e1)) (number e2)) (rt (shift (next e1)) (stored e2)).
(** A shift of a stored table has only functions of the program. *)
Lemma owns_stored code (Cl : closed code) k e : uses code
  (fns (rl (shift k) (number e))) →
  owns code (rt (shift k) (stored e)).
Proof.
  intros U. apply owns_incl.
  eapply incl_trans; [apply (den_relabel_in (shift k) (shift_inj k) (number e))|].
  apply (full_incl code), owns_den; auto.
Qed.
(** The separate analysis of 2 source modules is sound for the linked program, for each
    schedule. *)
Theorem modules_cells e1 e2 N π ω μ p c vs : src e1 → src e2 →
  rexec N π (rinit (Link e1 e2) ω) = Some (μ, p) → In (r_cstr c vs) (cells μ) →
  ∃ ps, at_ (cfa_modules e1 e2) p_cell (a_con c ps).
Proof.
  intros H1 H2. pose proof (number_link e1 e2 H1 H2) as E.
  destruct (code_of_ok (Link e1 e2)) as [Cl U]. rewrite E in U at 2.
  cbn [fns] in U. apply uses_app in U as [U1 U2].
  pose proof (owns_stored _ Cl _ _ U1) as O1. pose proof (owns_stored _ Cl _ _ U2) as O2.
  apply (source_table (Link e1 e2) (p_env 1)); [split; auto| |apply owns_link2; auto].
  rewrite E at 2. eapply linked_prog; [| |exact O1|exact O2|apply least_link2].
  - apply is_den_relabel, least_den. apply shift_inj.
  - apply is_den_relabel, least_den. apply shift_inj.
Qed.
(** It is at least as precise as the analysis of the linked program. *)
Theorem modules_no_loss e1 e2 : src e1 → src e2 →
  incl (cfa_modules e1 e2) (cfa_prog (number (Link e1 e2))).
Proof.
  intros H1 H2. rewrite (number_link e1 e2 H1 H2).
  eapply incl_trans; [|apply link2_no_loss]. apply h_incl. intros w (T & L1 & L2 & F & C).
  apply lfp_incl. split; [exact T|split; [|split; [|split; [exact F|exact C]]]];
    (eapply resolves_incl; [apply den_relabel_in, shift_inj|assumption]).
Qed.
