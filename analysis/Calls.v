(** * Call strings and summaries in 1 table

    A label has a call string, so a table can have a function body 1 time for each
    context. This file proves that longer call strings lose no precision. Then it defines
    an abstract linking that does not enter the bodies of functions. A call resolves a
    copy of the stored summary of the body.

    ** Main definitions

    - [trunc k]: keep the last [k] calls of each call string.
    - [cfa_sum e]: the stored summary of the body [e]. It does not know a call.
    - [copy γ]: put the call string [γ] after each call string of a summary.
    - [copied e]: the copy of the stored summary for the context of [e].
    - [sums u]: the table [u] resolves the copy for each body that a call enters.
    - [sum_link]: the abstract linking that uses only the stored summaries.

    ** Main results

    - [deeper_den], [deeper_link], [deeper_prog]: a larger depth is at least as precise.
    - [d_copy], [cgt_copy]: the copy of a sound table is sound.
    - [summed_ok]: a table that resolves a sound summary for each body is sound.
    - [sum_link_ok]: [sum_link] is a sound abstract linking.
    - [sum_no_loss]: [sum_link] is at least as precise as [cfa_link], which enters the
      bodies. The depth must not be 0.
    - [sum_result]: [sum_link] covers the result of the interpreter.

    ** Notes

    - The last call is the first number of a call string. A summary has the calls that
      come after the call of its body. So the call string of this call goes after the call
      strings of the summary.
    - A copy changes only the call strings. So it describes the same closures, and
      [d_copy] needs no condition about the change.
    - [summed_ok] is about each sound summary, and not only about [cfa_sum].
    - A summary has no rule for the threads. The table that uses the summary has this
      rule, because a thread starts in the empty context.
    - With the depth 0, the call string [γ] of a copy can be too long for the depth. So
      [sum_no_loss] has a condition about the depth.
    - The theorems about [sum_link] are about the result of a term. [Points.v] and
      [Threads.v] are about tables that enter the bodies. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table Closure Shift
  Program Import Number Threads Solve Summary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The depth *)

(** Keep the last [k] calls of each call string. *)
Definition trunc (k : nat) : change := strings (firstn k).
(** A change of the call strings keeps the numbers. *)
Lemma strings_injp g : injp (strings g). Proof. intros i j H. exact H. Qed.
(** This change goes from the depth [k'] to a smaller depth [k]. *)
Lemma trunc_fits (k k' : depth) : k ≤ k' → fits (trunc k) (d1 := k') (d2 := k).
Proof.
  intros H [n δ]. unfold call, dep, rb, trunc, strings. cbn [pt cs onp ons].
  rewrite firstn_firstn, Nat.min_l by exact H.
  destruct k as [|k]; [reflexivity|].
  rewrite !firstn_cons, firstn_firstn, Nat.min_l by lia. reflexivity.
Qed.
Lemma trunc_keeps k : keeps (trunc k). Proof. apply firstn_nil. Qed.
(** The table with the depth [k'] has only facts of the table with the depth [k]. *)
Theorem deeper_den (k k' : depth) e : k ≤ k' →
  incl (rt (trunc k) (fst (cfa_den (dp := k') e)))
    (fst (cfa_den (dp := k) (rl (trunc k) e))).
Proof.
  intros H. exact (den_relabel_in (trunc k) (strings_injp _) (trunc_fits k k' H)
    (trunc_keeps k) e).
Qed.
(** The same fact for the abstract linking. *)
Theorem deeper_link (k k' : depth) σ m t p : k ≤ k' →
  incl (rt (trunc k) (fst (cfa_link (dp := k') σ m (t, p))))
    (fst (cfa_link (dp := k) (rt (trunc k) (fst σ), rp (trunc k) (snd σ))
      (rt (trunc k) m) (rt (trunc k) t, rp (trunc k) p))).
Proof.
  intros H. exact (link_relabel_in (trunc k) (strings_injp _) (trunc_fits k k' H)
    (trunc_keeps k) σ m t p).
Qed.
(** The labels of a labelled program have the empty call string. *)
Lemma number_trunc k e : rl (trunc k) (number e) = number e.
Proof.
  unfold number. rewrite <- (proj1 num_clean). unfold inn.
  rewrite (proj1 (rl_after _ _)). apply rl_ext; [reflexivity|]. intros ℓ.
  apply firstn_nil.
Qed.
(** The same fact for a program with threads. *)
Theorem deeper_prog (k k' : depth) e : k ≤ k' →
  incl (rt (trunc k) (cfa_prog (dp := k') (number e))) (cfa_prog (dp := k) (number e)).
Proof.
  intros H. pose proof (trunc_keeps k) as Nil.
  apply (u_incl (trunc k)), lfp_incl.
  destruct (least_prog (dp := k) (number e)) as (G & [T1 T2] & C).
  assert (rp (trunc k) (p_env (lab (number e))) = p_env (lab (number e))) as Ep.
  { simpl. rewrite <- lab_rl, number_trunc. reflexivity. }
  split; [|split; [split|]].
  - simpl. rewrite number_trunc. exact G.
  - unfold ur. cbn [at_ ra]. rewrite Ep. unfold trunc at 1. rewrite rv_strings. exact T1.
  - unfold ur. cbn [at_]. rewrite Ep. exact T2.
  - exact (u_obeys (trunc k) (strings_injp _) (trunc_fits k k' H) _ Nil C).
Qed.

(** ** A copy of a table for a context *)
Section copy.
  Context (g : list nat → list nat).
  Local Notation sg := (strings g).
  (** The atoms of [S] after the change. *)
  Definition img (S : atom → Prop) (a : atom) : Prop := ∃ a0, a = ra sg a0 ∧ S a0.
  (** The change commutes with bindings above the atoms. *)
  Lemma img_under X S : sub (img (under X S)) (under X (img S)).
  Proof.
    assert (∀ Y, map (rv sg) Y = Y) as E.
    { intros Y. rewrite <- map_id. apply map_ext, rv_strings. }
    intros a (a0 & -> & H).
    destruct a0 as [ℓ b|c ps|x p| | |c Y]; try (eexists; split; [reflexivity|exact H]).
    - cbn [ra under]. rewrite rv_strings. intros N. exists (a_bd x p). split; [|auto].
      simpl. rewrite rv_strings. reflexivity.
    - exists (a_sh c (add X Y)). split; [|exact H]. simpl. rewrite !E. reflexivity.
  Qed.
  Context (t : tab) (Φ : nat → place → Prop).
  Local Notation T := (rt sg t).
  (** The places of the names after the change. *)
  Local Notation Ψ := (fun i p => ∃ p0, p = rp sg p0 ∧ Φ i p0).
  (** The atoms of a place are at the changed place. *)
  Lemma img_at p : sub (img (at_ t p)) (at_ T (rp sg p)).
  Proof. intros a (a0 & -> & H). exists p, a0. auto. Qed.
  (** The copy has the unknown computations and the writes. *)
  Lemma copy_opn : opn t → opn T.
  Proof.
    intros [[c H]|(q & a & H1 & H2 & H3)]; [left; exists (rc sg c), c; auto|].
    right. exists (rp sg q), (ra sg a). split; [exists q; auto|split; [apply t_in, H2|]].
    destruct a; simpl; congruence.
  Qed.
  (** The copy describes each object that the table describes. *)
  Lemma d_copy :
    (∀ c Δ a, mc t Φ Δ c a → mc T Ψ (map (rp sg) Δ) c (rc sg a)) ∧
    (∀ x Δ S, ds t Φ Δ x S → ds T Ψ (map (rp sg) Δ) x (img S)) ∧
    (∀ σ Δ X S, dx t Φ Δ σ X S → dx T Ψ (map (rp sg) Δ) σ X (img S)) ∧
    (∀ w Δ p, dw t Φ Δ w p → dw T Ψ (map (rp sg) Δ) w (rp sg p)) ∧
    (∀ v Δ S, dv t Φ Δ v S → dv T Ψ (map (rp sg) Δ) v (img S)) ∧
    (∀ vs Δ ps, dl t Φ Δ vs ps → dl T Ψ (map (rp sg) Δ) vs (map (rp sg) ps)) ∧
    (∀ m Δ, dm t Φ Δ m → dm T Ψ (map (rp sg) Δ) m).
  Proof.
    pose proof copy_opn as Io.
    assert (∀ v Δ p, dv T Ψ Δ v (img (at_ t p)) → dv T Ψ Δ v (at_ T (rp sg p))) as V.
    { intros v Δ p. apply dv_sub, img_at. }
    assert (∀ x Δ p, ds T Ψ Δ x (img (at_ t p)) → ds T Ψ Δ x (at_ T (rp sg p))) as W.
    { intros x Δ p. apply ds_sub, img_at. }
    assert (∀ c, base t c → base T (rc sg c)) as B by (intros c H; exists c; auto).
    assert (∀ S c, S (a_sh c []) → img S (a_sh (rs sg c) [])) as A.
    { intros S c H. exists (a_sh c []). auto. }
    assert (∀ p, pad t p → pad T (rp sg p)) as P by (intros p H; exists p; auto).
    apply dom_mutind; simpl; intros;
      repeat match goal with a : acomp |- _ => destruct a end; repeat dcase; simpl; auto.
    - split; [exact (W _ _ p (H _ _ H2))|split; [exact (V _ _ q (H0 _ _ H3))|auto]].
    - exists (rc sg x). split; [auto|split; [apply B; auto|exact (A S (s_ans x) H2)]].
    - exists (rp sg x0), x1. split; [auto|split; [|]].
      2:{ pose proof (A S (s_read x0 x) H2) as K. simpl in K. rewrite rv_strings in K.
        exact K. }
      eapply ds_sub; [|exact (H _ _ H1)]. intros a K. apply img_under in K.
      eapply under_mono; [apply img_at|exact K].
    - exists (rp sg x). split; [exact (W _ _ x (H _ _ H0))|exact (A S (s_fld x c i) H1)].
    - exists (rp sg x). split; [exact (V _ _ x (H0 _ _ H2))|exact (A S (s_deref x) H4)].
    - exists (rc sg x). split; [auto|apply B; auto].
    - exact (A S s_new H1).
    - exists (rc sg x). split; [auto|apply B; auto].
    - exact (A S s_pick H1).
    - exists a_mt. auto.
    - exact (ds_sub _ _ _ s _ _ (img_under X S) (H _ _ H0)).
    - exists (rp sg x0). split; [auto|]. exists (a_bd x x0). simpl.
      rewrite rv_strings. auto.
    - exact (V _ _ p (H _ _ H0)).
    - exact (V _ (rp sg p :: _) p (H _ _ H0)).
    - destruct a as [i|i]; [rewrite nth_error_map, H; reflexivity|].
      destruct H; eauto.
    - exists (rb sg x0), (rl sg x1). split; [|split].
      + rewrite (proj1 (er_strings g)). auto.
      + exists (a_clos x0 x1). auto.
      + eapply de_sub; [exact (img_at (p_env x0))|]. unfold de. auto.
    - exists (map (rp sg) x). split; [exists (a_con c x); auto|auto].
    - exists a_ad. auto.
    - destruct ps; [exact I|destruct H].
    - destruct ps as [|p ps]; [destruct H1|]. destruct H1.
      split; [exact (V _ _ p (H _ _ H1))|auto].
    - exists (rc sg x). split; [auto|apply B; auto].
    - exact (V _ _ p_cell (H0 _ _ H2)).
    - exists (rp sg x). split; [exact (V _ _ x (H0 _ _ H3))|apply P; auto].
    - exact (V _ _ p_cell (H1 _ _ H4)).
    - left. exact (V _ _ p_thr (H0 _ _ H2)).
  Qed.
End copy.

(** The copy of a sound table is sound. *)
Lemma cgt_copy g T t p : cgt T (t, p) → cgt T (rt (strings g) t, rp (strings g) p).
Proof.
  apply leaves_imp. intros [v m] [H1 H2]. simpl in H1, H2.
  destruct (d_copy g t no) as (_ & _ & _ & _ & Cv & _ & Cm).
  assert (∀ n, nle (fun i q => ∃ p0, q = rp (strings g) p0 ∧ no i p0) no n) as N.
  { intros n i q _ (? & _ & []). }
  split.
  - eapply dv_mono; [apply incl_refl|apply N|apply dle_refl|apply (img_at g)|].
    exact (Cv v [] _ H1).
  - eapply dm_mono; [apply incl_refl|apply N|apply dle_refl|]. exact (Cm m [] H2).
Qed.

(** ** Tables that use summaries *)
Section summaries.
  Context `{dp : depth}.
  (** Let the table [u] resolve a sound summary for each body that a call enters. Then
      [u] describes the linking into each of these bodies. *)
  Theorem summed_ok u :
    (∀ e, go u e → ∃ t, (∀ n, cgt (denote n (er e)) (t, p_out (lab e))) ∧
      resolves t u (p_env (lab e))) → ∀ n, runs_at n u.
  Proof.
    intros H n. induction n as [n IH] using lt_wf_ind. intros Φ σ m e G Hσ Hm.
    destruct n as [|n]; [rewrite linkb_0; exact I|]. rewrite linkb_S.
    destruct (H e G) as (t & S & L).
    apply (d_link_tr (linkb n) (linkv n) t u (p_env (lab e)) L); auto.
    - exact (IH n (Nat.lt_succ_diag_r n)).
    - apply lk_ok; auto.
    - eapply leaves_imp; [|exact (S n)]. intros x [H1 H2]. simpl in H1, H2. split.
      + eapply dv_mono; [apply incl_refl| |apply dle_refl|apply sub_refl|exact H1].
        intros ? ? _ [].
      + eapply dm_mono; [apply incl_refl| |apply dle_refl|exact H2]. intros ? ? _ [].
  Qed.

  (** The tables for a body in the unknown environment. *)
  Definition is_sum (e : ltm) (u : tab) : Prop :=
    go u e ∧ at_ u (p_env (lab e)) (a_sh (s_ans c_init) []) ∧ base u c_init ∧ steps u.
  (** The stored summary of a body. *)
  Definition cfa_sum (e : ltm) : tab := lfp (is_sum e).
  (** The smallest table has the property, and it is a sound summary. *)
  Lemma least_sum e : is_sum e (cfa_sum e).
  Proof.
    split; [|split; [|split]]; [intros u Hu; apply Hu..|]. intros E G. apply h_step.
    intros u Hu. apply Hu, (G u Hu).
  Qed.
  Theorem cfa_sum_ok e : summary cgt (er e) (cfa_sum e, p_out (lab e)).
  Proof.
    intros n. destruct (least_sum e) as (G & S & B & C).
    exact (proj1 (d_denote n (run_ok_all n) _ C B) e (conj G S)).
  Qed.

  (** The copy for the context [γ]. A label of the body itself has the empty call string,
      and it gets the call string [γ]. A call in the body adds its numbers before [γ]. *)
  Definition copy (γ : list nat) : change :=
    strings (fun δ => match δ with [] => γ | _ => firstn dep (δ ++ γ) end).
  (** The copy of the stored summary for the body [e]. *)
  Definition copied (e : ltm) : tab := rt (copy (cs (lab e))) (cfa_sum (inn [] e)).
  (** The parts of a label give the label. *)
  Lemma lab_eta (ℓ : lbl) : Lb (pt ℓ) (cs ℓ) = ℓ. Proof. destruct ℓ. reflexivity. Qed.
  (** The copy is a sound summary of the body [e]. *)
  Lemma copied_ok e n : cgt (denote n (er e)) (copied e, p_out (lab e)).
  Proof.
    pose proof (cgt_copy (ons (copy (cs (lab e)))) _ _ _ (cfa_sum_ok (inn [] e) n)) as H.
    rewrite er_inn, lab_inn in H. cbn [rp] in H.
    change (rb _ (Lb ?n [])) with (Lb n (cs (lab e))) in H. rewrite lab_eta in H. exact H.
  Qed.
  (** The table resolves the copy for each body that a call enters. *)
  Definition sums (u : tab) : Prop :=
    ∀ e, go u e → resolves (copied e) u (p_env (lab e)).
  (** The tables for a linking that uses the summaries. *)
  Definition is_slink (σ : aenv) (m : tab) (t : tab) (u : tab) : Prop :=
    incl (fst σ) u ∧ incl m u ∧ resolves t u (snd σ) ∧ sums u ∧ spawns u.
  (** The abstract linking. *)
  Definition sum_link (σ : aenv) (m : tab) (t : ares) : ares :=
    (lfp (is_slink σ m (fst t)), snd t).
  (** The smallest table has the property. *)
  Lemma least_slink σ m t : is_slink σ m t (lfp (is_slink σ m t)).
  Proof.
    split; [|split; [|split; [|split]]];
      [apply h_incl|apply h_incl|apply h_resolves| |split]; try (intros u Hu; apply Hu).
    - intros e G. apply h_resolves. intros u Hu. apply Hu, (G u Hu).
    - apply h_enters. intros u Hu. apply Hu.
  Qed.
  (** The abstract linking is sound. *)
  Theorem sum_link_ok : link_sound cge cgm cgt sum_link.
  Proof.
    intros n σ m T σ' m' t' Hσ Hm Ht.
    destruct (least_slink σ' m' (fst t')) as (I1 & I2 & L & C & _).
    assert (∀ n, runs_at n (lfp (is_slink σ' m' (fst t')))) as R.
    { apply summed_ok. intros e G. exists (copied e).
      split; [apply copied_ok|apply C, G]. }
    apply (d_link_tr (linkb n) (linkv n) (fst t') _ (snd σ') L); auto.
    - apply R.
    - apply lk_ok; auto.
    - eapply de_mono; [exact I1|apply nle_refl|apply dle_refl| |exact Hσ].
      intros a. apply I1.
    - eapply dm_mono; [exact I2|apply nle_refl|apply dle_refl|exact Hm].
  Qed.

  (** ** Precision *)
  (** A copy of a call string that is too long loses only its last numbers. *)
  Lemma firstn_app2 {A} k (l l' : list A) :
    firstn k (firstn k l ++ l') = firstn k (l ++ l').
  Proof.
    rewrite !firstn_app, firstn_firstn, Nat.min_id, length_firstn. do 2 f_equal. lia.
  Qed.
  (** The copy commutes with the call string of each call. *)
  Lemma copy_fits γ : 0 < dep → fits (copy γ) (d1 := dp) (d2 := dp).
  Proof.
    intros D [n δ]. unfold call, rb, copy, strings, dep in *. cbn [pt cs onp ons].
    destruct dp as [|k]; [lia|]. rewrite !firstn_cons.
    change ((n :: firstn k δ) ++ γ) with (n :: (firstn k δ ++ γ)). rewrite firstn_cons.
    f_equal. rewrite firstn_app2. destruct δ as [|i δ]; [reflexivity|].
    rewrite firstn_firstn, Nat.min_l by lia. reflexivity.
  Qed.
  (** The table with only the terms that have 1 call string for all their labels. Each
      body that a call enters has this property. *)
  Definition only (u : tab) : tab :=
    {| at_ := at_ u; base := base u; go e := go u e ∧ inn (cs (lab e)) e = e;
       pad := pad u |}.
  (** This table has the calls, and it resolves the same tables. *)
  Lemma only_enters u γ p q : enters u γ p q → enters (only u) γ p q.
  Proof.
    intros [H1 H2]. split; [|exact H2]. intros ℓ b A e.
    destruct (H1 _ _ A) as (G & M & B).
    split; [split; [exact G|]|split; [exact M|exact B]].
    unfold e. rewrite lab_inn. apply inn_inn.
  Qed.
  Lemma only_resolves t u r0 : resolves t u r0 → resolves t (only u) r0.
  Proof.
    intros (H1 & H2 & H3). split; [exact H1|split; [|exact H3]].
    intros [|γ p q|] B; [exact I|exact (only_enters _ _ _ _ (H2 _ B))|exact (H2 _ B)].
  Qed.
  (** A table that enters the body [e] resolves the copy for [e]. *)
  Lemma copied_resolves u e : 0 < dep → steps u → go u e → inn (cs (lab e)) e = e →
    resolves (copied e) u (p_env (lab e)).
  Proof.
    intros D C G U. set (r := p_env (lab e)). set (s := copy (cs (lab e))).
    apply (resolves_incl _ (largest u r)); [|apply resolves_largest].
    apply (u_incl s), lfp_incl.
    assert (rl s (inn [] e) = e) as E.
    { rewrite rl_inn. unfold inn. rewrite (proj1 (rl_after _ _)). exact U. }
    split; [|split; [|split]].
    - simpl. rewrite E. exact G.
    - unfold ur. cbn [at_ rp ra]. rewrite <- lab_rl, E. intros a K. apply under_nil, K.
    - exact I.
    - apply (u_steps s (strings_injp _) (copy_fits _ D)), steps_largest, C.
  Qed.
  (** The linking with summaries is at least as precise as the linking that enters the
      bodies. *)
  Theorem sum_no_loss σ m t : 0 < dep →
    incl (fst (sum_link σ m t)) (fst (cfa_link σ m t)).
  Proof.
    intros D. apply h_incl. intros w (I1 & I2 & L & C & T1 & T2).
    enough (incl (lfp (is_slink σ m (fst t))) (only w)) as K by exact K.
    apply lfp_incl. split; [exact I1|split; [exact I2|]].
    split; [apply only_resolves, L|split; [|split; [exact T1|apply only_enters, T2]]].
    intros e [G U]. apply only_resolves, copied_resolves; auto.
  Qed.

  (** ** The result of the interpreter *)
  (** The linking into the stored summary of a term is a sound evaluation of the term. *)
  Theorem sum_eval_ok : eval_sound er cge cgm cgt
    (fun e σ' m' => sum_link σ' m' (cfa_sum e, p_out (lab e))).
  Proof.
    apply (link_key er cge cgm cgt (fun e => (cfa_sum e, p_out (lab e))) sum_link);
      [intros a; exact I|intros n e; apply cfa_sum_ok|exact sum_link_ok].
  Qed.
  (** The table has the function, the constructor or the kind of the result. *)
  Theorem sum_result σ m ρ μ σ' m' k e r μ' : means None σ m ρ μ → cge σ σ' →
    cgm m m' → ev k (er e) ρ μ = Some (Done r μ') →
    covers (fst (sum_link σ' m' (cfa_sum e, p_out (lab e)))) (p_out (lab e)) r.
  Proof.
    intros M H1 H2 E.
    pose proof (eval_shows er cge cgm cgt _ sum_eval_ok None σ m ρ μ σ' m' k e
      (Done r μ')) as K.
    destruct (shows_covers None _ r μ' (K ltac:(exact I) M H1 H2 E)) as [X|[_ X]];
      [exact X|congruence].
  Qed.
End summaries.
