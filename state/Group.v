(** * Linking commutes with the run of a group

    The run of a group can have unknown parts, and it can leave moves. This file links
    the unknown parts and then continues the run. The result is the run of the
    interpreter.

    ** Main definitions

    - [link_residual]: link an environment and a state into a residual.
    - [link_run]: link into the run of a group, and then run each residual.

    ** Main results

    - [group_link]: the linking of a run has the outcome of the interpreter. It is true
      for each group, for each schedule and for each world.
    - [group_closed]: the same fact when the linking leaves no unknown.
    - [group_commutes]: the run before the linking and the run after the linking show the
      same states.

    ** Notes

    - The theorem has no condition on the code. A thread can call an unknown function, and
      this function can yield. *)
From Stdlib Require Import Utf8 Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order.
From State Require Import StandsFor Ops Unique Observer Forward Backward Adequacy.
From State Require Import Resume Exec Schedule.
Import ListNotations.

(** ** The linking of a residual *)

Section link.
  Context (n : nat) (σ : nv) (m0 : st).
  Local Notation LV := (link_vl (linkb n) (linkv n) σ m0).
  Local Notation LM := (link_st (linkb n) (linkv n) σ m0).
  Fixpoint link_list {A} (f : A → trace A) (l : list A) : trace (list A) :=
    match l with
    | [] => Ret [] | a :: l => let* a := f a in let* l := link_list f l in Ret (a :: l)
    end.
  Definition link_th (t : thread) : trace thread :=
    match t with
    | start => Ret start | done v => let* v := LV v in Ret (done v)
    | live f s => let* f := LV f in let* s := link_list LM s in Ret (live f s)
    end.
  Definition link_mv (a : move) : trace move :=
    match a with
    | mv_go i => Ret (mv_go i)
    | mv_put a v => let* a := LV a in let* v := LV v in Ret (mv_put a v)
    end.
  Definition link_residual (r : residual) : trace residual :=
    let* π := link_list link_mv (fst r) in let* m := LM (fst (snd r)) in
    let* p := link_list link_th (snd (snd r)) in Ret (π, (m, p)).

  (** Link into a run. A residual continues after its linking. *)
  Definition link_run : trace residual → trace residual :=
    link_tree (linkb n) (linkv n) σ m0
      (fun r => let* r := link_residual r in run n (fst r) (snd r)).
End link.

(** ** The order and the names *)

Section wf.
  Context (σ : nv) (m : st) (Hσ : wf_nv anyl 0 σ) (Hm : wf_st anyl 0 m).
  Let C := chain_link σ m Hσ Hm.
  Let Wn n := wf_link_all (linkb n) (linkv n) anyl Logic.I σ m (wf_linkb n) (wf_linkv n)
    Hσ Hm.

  (** The lists. *)
  Lemma wf_list {A} (P : A → Prop) f l : (∀ a, P a → wft anyl P (f a)) → Forall P l →
    wft anyl (Forall P) (link_list f l).
  Proof.
    intros H. induction 1 as [|a l Ha _ IH]; simpl; [auto|].
    eapply wft_bind; [apply H, Ha|]. intros a' Ha'. eapply wft_bind; [exact IH|].
    intros l' Hl'. simpl. auto.
  Qed.
  Lemma chain_list {A} (P : A → Prop) (f : nat → A → trace A) l :
    (∀ n a, P a → wft anyl P (f n a)) → (∀ a, P a → chain (fun n => f n a)) → Forall P l →
    chain (fun n => link_list (f n) l).
  Proof.
    intros H Hc Hl n n' L. induction Hl as [|a l Ha Hl IH]; [apply tle_refl|]. simpl.
    eapply tle_bind; [apply Hc; auto|apply H, Ha|]. intros a' _.
    eapply tle_bind; [exact IH|apply wf_list; [apply H|exact Hl]|]. intros l' _.
    apply tle_refl.
  Qed.

  (** The parts of a residual. *)
  Lemma wf_link_mv n a : wf_mv a → wft anyl wf_mv (link_mv n σ m a).
  Proof.
    destruct a as [i|a v]; [intros _; exact Logic.I|]. intros [Ha Hv].
    eapply wft_bind; [apply (Wn n), Ha|]. intros a' Ha'.
    eapply wft_bind; [apply (Wn n), Hv|]. intros v' Hv'. split; auto.
  Qed.
  Lemma chain_mv a : wf_mv a → chain (fun n => link_mv n σ m a).
  Proof.
    destruct a as [i|a v]; [intros _ n n' _; apply tle_refl|]. intros [Ha Hv] n n' L.
    eapply tle_bind; [apply C; auto|apply (Wn n), Ha|]. intros a' _.
    eapply tle_bind; [apply C; auto|apply (Wn n), Hv|]. intros v' _. apply tle_refl.
  Qed.
  Lemma wf_link_th n t : wf_th t → wft anyl wf_th (link_th n σ m t).
  Proof.
    destruct t as [|f s|v]; [intros _; exact Logic.I|intros [Hf Hs]|intros Hv].
    - eapply wft_bind; [apply (Wn n), Hf|]. intros f' Hf'.
      eapply wft_bind; [apply (wf_list (wf_st anyl 0)); [apply (Wn n)|exact Hs]|].
      intros s' Hs'. split; auto.
    - eapply wft_bind; [apply (Wn n), Hv|]. intros v' Hv'. exact Hv'.
  Qed.
  Lemma chain_th t : wf_th t → chain (fun n => link_th n σ m t).
  Proof.
    destruct t as [|f s|v]; [intros _ n n' _; apply tle_refl|intros [Hf Hs]|intros Hv];
      intros n n' L.
    - eapply tle_bind; [apply C; auto|apply (Wn n), Hf|]. intros f' _.
      eapply tle_bind; [apply (chain_list (wf_st anyl 0)
          (fun n => link_st (linkb n) (linkv n) σ m)); auto; [intros k; apply (Wn k)|
          apply C]|
        apply (wf_list (wf_st anyl 0)); [apply (Wn n)|exact Hs]|].
      intros s' _. apply tle_refl.
    - eapply tle_bind; [apply C; auto|apply (Wn n), Hv|]. intros v' _. apply tle_refl.
  Qed.
  Lemma wf_link_residual n r : wf_residual r →
    wft anyl wf_residual (link_residual n σ m r).
  Proof.
    intros (Hπ & Hm' & Hp).
    eapply wft_bind; [apply (wf_list wf_mv); [apply wf_link_mv|exact Hπ]|]. intros π' ?.
    eapply wft_bind; [apply (Wn n), Hm'|]. intros m1 ?.
    eapply wft_bind; [apply (wf_list wf_th); [apply wf_link_th|exact Hp]|]. intros p' ?.
    split; [|split]; auto.
  Qed.
  Lemma chain_residual r : wf_residual r → chain (fun n => link_residual n σ m r).
  Proof.
    intros (Hπ & Hm' & Hp) n n' L. eapply tle_bind;
      [apply (chain_list wf_mv (fun n => link_mv n σ m)); auto;
        [intros; apply wf_link_mv|apply chain_mv]; auto|
       apply (wf_list wf_mv); [apply wf_link_mv|exact Hπ]|].
    intros π' _. eapply tle_bind; [apply C; auto|apply (Wn n), Hm'|]. intros m1 _.
    eapply tle_bind;
      [apply (chain_list wf_th (fun n => link_th n σ m)); auto;
        [intros; apply wf_link_th|apply chain_th]; auto|
       apply (wf_list wf_th); [apply wf_link_th|exact Hp]|].
    intros p' _. apply tle_refl.
  Qed.
End wf.

(** The linking of a run. *)
Lemma chain_link_run σ m t : wf_nv anyl 0 σ → wf_st anyl 0 m → chain t →
  (∀ n, wft anyl wf_residual (t n)) → chain (fun n => link_run n σ m (t n)).
Proof.
  intros Hσ Hm Ct Wt n n' L. apply (chain_link_tree wf_residual); auto. intros r Hr.
  eapply tle_bind; [apply chain_residual; auto|apply wf_link_residual; auto|].
  intros r' [H1 H2]. apply chain_run; auto.
Qed.

(** ** The theorem *)

Section link.
  Context (W : option (renv * rst)) (HW : wfw W) (J : nat) (σ : nv) (m : st) (ρ : renv)
    (μ : rst) (Hσ : Re J W σ ρ) (Hm : Rm J W m μ).
  Notation Wi := (Some (ρ, μ)).
  Let Wσ : wf_nv anyl 0 σ. Proof. apply (Re_wf J W HW _ _ Hσ). Qed.
  Let Wm : wf_st anyl 0 m. Proof. apply (Rm_wf J W HW _ _ Hm). Qed.
  Let WWi : wfw Wi := wf_inner W HW J σ m ρ μ Hσ Hm.

  Section fuel.
    Context (K J' : nat) (L1 : J ≤ J') (L2 : K ≤ J').
    Notation O := (world J' W none).
    Let T := transfer K J' W HW (or_intror (ev_lift J')) L2 (proj1 (forward K)) σ m ρ μ
      (Re_up _ _ _ _ _ L1 Hσ) (Rm_up _ _ _ _ _ L1 Hm).
    Let C := chain_link σ m Wσ Wm.
    Let Fi := R_wf K Wi WWi.

    (** Linking carries the relation from the inner world to the outer world. *)
    Lemma list_fwd {A B} (R R' : A → B → Prop) (P : A → Prop) (f : nat → A → trace A)
      l l' : (∀ a b, R a b → P a) → (∀ n a, P a → wft anyl P (f n a)) →
      (∀ a, P a → chain (fun n => f n a)) →
      (∀ a b, R a b → from O (fun a' => R' a' b) (fun n => f n a)) → Forall2 R l l' →
      from O (fun x => Forall2 R' x l') (fun n => link_list (f n) l).
    Proof.
      intros HP Hw Hc Hf. induction 1 as [|a b l l' Ha Hl IH]; [apply from_ret; auto|].
      eapply from_bind; [apply Hc, (HP _ _ Ha)|apply Hf, Ha|]. intros a' Ha'.
      eapply from_bind; [apply (chain_list P f); auto|exact IH|].
      { clear -HP Hl. induction Hl; constructor; eauto. }
      intros l1 Hl1. apply from_ret. auto.
    Qed.
    Lemma mv_fwd a b : Rmv K Wi a b →
      from O (fun a' => Rmv J' W a' b) (fun n => link_mv n σ m a).
    Proof.
      destruct a as [i|a v], b as [j|k r]; try contradiction;
        [intros H; apply from_ret; exact H|].
      intros [Ha Hv]. eapply from_bind; [apply C; eapply Fi, Ha|apply T, Ha|].
      intros a' Ha'. eapply from_bind; [apply C; eapply Fi, Hv|apply T, Hv|].
      intros v' Hv'. apply from_ret. split; auto.
    Qed.
    Lemma th_fwd t t' : Rh K Wi t t' →
      from O (fun x => Rh J' W x t') (fun n => link_th n σ m t).
    Proof.
      destruct t as [|f s|v], t' as [|f' s'|v']; try contradiction;
        [intros H; apply from_ret; exact H| |].
      - intros [Hf Hs]. eapply from_bind; [apply C; eapply Fi, Hf|apply T, Hf|].
        intros f1 Hf1. eapply from_bind; [| |].
        + apply (chain_list (wf_st anyl 0) (fun n => link_st (linkb n) (linkv n) σ m)).
          * intros n. apply wf_link_all; auto; try apply wf_linkb; apply wf_linkv.
          * apply C.
          * clear -Hs WWi. induction Hs; constructor; auto.
            eapply (Rm_wf K Wi WWi); eauto.
        + apply (list_fwd (Rm K Wi) (Rm J' W) (wf_st anyl 0)
            (fun n => link_st (linkb n) (linkv n) σ m) s s').
          * intros a b H. apply (Rm_wf K Wi WWi _ _ H).
          * intros n. apply wf_link_all; auto; try apply wf_linkb; apply wf_linkv.
          * apply C.
          * apply T.
          * exact Hs.
        + intros s1 Hs1. apply from_ret. split; auto.
      - intros Hv. eapply from_bind; [apply C; eapply Fi, Hv|apply T, Hv|].
        intros v1 Hv1. apply from_ret. exact Hv1.
    Qed.
    Lemma residual_fwd r r' : Rr K Wi r r' →
      from O (fun x => Rr J' W x r') (fun n => link_residual n σ m r).
    Proof.
      intros [Hπ [Hm' Hp]]. destruct r as [π [m1 p]], r' as [π' [μ1 q]].
      cbn [fst snd] in *.
      assert (∀ t t', Rh K Wi t t' → wf_th t) as Wt.
      { intros t t' H. destruct (Rg_wf K Wi (m1, [t]) (μ1, [t']) WWi) as [_ X].
        - split; [exact Hm'|constructor; [exact H|constructor]].
        - inversion X; auto. }
      assert (∀ a b, Rmv K Wi a b → wf_mv a) as Wa.
      { intros a b H. pose proof (Rmv_wf K Wi [a] [b] WWi) as X.
        specialize (X ltac:(repeat constructor; exact H)). inversion X; auto. }
      eapply from_bind; [apply (chain_list wf_mv (fun n => link_mv n σ m))|
        apply (list_fwd (Rmv K Wi) (Rmv J' W) wf_mv (fun n => link_mv n σ m) π π')|];
        try (exact Hπ || exact Wa || (intros n a; apply wf_link_mv; auto) ||
          (intros a; apply chain_mv; auto) || exact mv_fwd ||
          (eapply Rmv_wf; [exact WWi|exact Hπ])).
      intros π1 Hπ1. eapply from_bind; [apply C; eapply Fi, Hm'|apply T, Hm'|].
      intros m2 Hm2.
      eapply from_bind; [apply (chain_list wf_th (fun n => link_th n σ m))|
        apply (list_fwd (Rh K Wi) (Rh J' W) wf_th (fun n => link_th n σ m) p q)|];
        try (exact Hp || exact Wt || (intros n a; apply wf_link_th; auto) ||
          (intros a; apply chain_th; auto) || exact th_fwd ||
          (clear -Hp Wt; induction Hp; constructor; eauto)).
      intros p1 Hp1. apply from_ret. repeat split; auto.
    Qed.
  End fuel.

  (** A chain of residuals that have the outcome [d'] in the inner world. After linking,
      they have the outcome [d'] in the outer world. *)
  Lemma link_fwd K N d' (t : nat → trace residual) : N ≤ K → chain t →
    (∀ n, wft anyl wf_residual (t n)) → from (world K Wi none) (ends_at K Wi N d') t →
    from (world (Nat.max J K) W none) (ends_at (Nat.max J K) W N d')
      (fun n => link_run n σ m (t n)).
  Proof.
    intros L Ct Wt F. pose proof (Nat.le_max_l J K) as L1.
    pose proof (Nat.le_max_r J K) as L2.
    apply (transfer_chain K (Nat.max J K) W HW (or_intror (ev_lift _)) L2
      (proj1 (forward K)) σ m ρ μ (Re_up _ _ _ _ _ L1 Hσ) (Rm_up _ _ _ _ _ L1 Hm) none
      wf_residual (ends_at K Wi N d') _
      (fun n r => let* r := link_residual n σ m r in run n (fst r) (snd r)) t); auto.
    intros r (_ & [π' d] & Hr & E). eapply from_bind; [apply chain_residual; auto| |].
    - destruct r as [π c], Hr as [Hπ Hc]. cbn [fst snd] in *. split.
      + eapply Rmv_wf; [exact WWi|exact Hπ].
      + eapply Rg_wf; [exact WWi|exact Hc].
    - apply (residual_fwd K _ L1 L2 _ _ Hr).
    - intros [π1 c1] H1.
      apply (run_fwd _ W N HW (Nat.le_trans _ _ _ L L2) π1 π' c1 d d' H1 E).
  Qed.
  (** The converse, for each sound observer of the outer world. *)
  Lemma link_bwd O K n r r' : sound O W → Rr K Wi r r' →
    wp O (fun r => fst r = [])
      (let* r := link_residual n σ m r in run n (fst r) (snd r)) →
    ∃ N d', mrun N (fst r') (snd r') = Some d'.
  Proof.
    intros HO Hr E. apply wp_bind in E. pose proof (Nat.le_max_l J K) as L1.
    pose proof (Nat.le_max_r J K) as L2. destruct r as [π c], r' as [π' d].
    destruct (up1 O _ W HO (fun n => link_residual n σ m (π, c)) _ _ n
      ltac:(apply chain_residual; auto; destruct Hr as [Hπ Hc]; split;
        [eapply Rmv_wf; [exact WWi|exact Hπ]|eapply Rg_wf; [exact WWi|exact Hc]])
      (residual_fwd K _ L1 L2 _ _ Hr) E) as ([π1 c1] & H1 & E1).
    refine (run_bwd O _ W n _ HW HO _ π1 π' c1 d H1 E1).
    intros J1 [π2 c2] [π3 d3] [R _] X. cbn [fst snd] in *. subst. inversion R; subst.
    exists 0, d3. reflexivity.
  Qed.

  (** Linking into the run of a group gives the outcome of the interpreter, and no other
      outcome. *)
  Theorem group_link K π π' c d : Rr K Wi (π, c) (π', d) →
    (∀ N d', mrun N π' d = Some d' → ∃ J', from (world J' W none) (ends_at J' W N d')
      (fun n => link_run n σ m (run n π c))) ∧
    (∀ O n, sound O W → wp O (fun r => fst r = []) (link_run n σ m (run n π c)) →
      ∃ N d', mrun N π' d = Some d').
  Proof.
    intros H. pose proof H as [Hπ Hc]. cbn [fst snd] in *.
    pose proof (Rmv_wf K Wi _ _ WWi Hπ) as Wπ. pose proof (Rg_wf K Wi _ _ WWi Hc) as Wc.
    split.
    - intros N d' E. exists (Nat.max J (Nat.max K N)).
      apply link_fwd; [lia|apply chain_run; auto|intros n; apply wf_run; auto|].
      apply (run_fwd _ Wi N WWi (Nat.le_max_r K N) π π' c d d'); [|exact E]. split.
      + eapply F2_mono; [|exact Hπ]. intros ? ?. apply Rmv_up, Nat.le_max_l.
      + exact (Rg_up _ _ _ _ _ (Nat.le_max_l K N) Hc).
    - intros O n HO E.
      apply (proj1 (wp_below_tree n O σ m _ (fun r => fst r = []))) in E.
      eapply (run_bwd (below n O σ m) K Wi n _ WWi
        (sound_below n (backward n) O W HW HO J σ m ρ μ Hσ Hm)); [|exact H|exact E].
      intros J1 r r' Hr X. exact (link_bwd O J1 n r r' HO Hr X).
  Qed.
End link.

(** ** Closed programs *)

(** 2 configurations for the same configuration of the interpreter show the same. *)
Lemma see_same J J' c c' d : Rg J None c d → Rg J' None c' d → see c = see c'.
Proof.
  destruct c as [m p], c' as [m' p'], d as [μ q]. intros [Hm Hp] [Hm' Hp']. unfold see.
  cbn [fst snd] in *. rewrite (R_replay _ _ _ Hm), (R_replay _ _ _ Hm'). do 2 f_equal.
  clear Hm Hm'. revert p' Hp'.
  induction Hp as [|t t2 p q Ht _ IH]; intros p' Hp'; inversion Hp' as [|t1 ? p1 ? Ht1];
    subst; simpl; [reflexivity|]. f_equal; [|auto].
  destruct t, t1, t2; try contradiction; auto. simpl in Ht, Ht1. f_equal.
  apply (R_empty J) in Ht. apply (R_empty J') in Ht1. congruence.
Qed.

Section closed.
  Context (J K : nat) (σ : nv) (m : st) (ρ : renv) (μ : rst) (Hσ : Re J None σ ρ)
    (Hm : Rm J None m μ) (π : list move) (π' : list rmove) (c : config)
    (d : rst * list mthread) (H : Rr K (Some (ρ, μ)) (π, c) (π', d)).
  Let WWi : wfw (Some (ρ, μ)) := wf_inner None Logic.I J σ m ρ μ Hσ Hm.
  Let Wσ : wf_nv anyl 0 σ. Proof. apply (Re_wf J None Logic.I _ _ Hσ). Qed.
  Let Wm : wf_st anyl 0 m. Proof. apply (Rm_wf J None Logic.I _ _ Hm). Qed.
  Let Wr : wf_residual (π, c).
  Proof.
    destruct H as [Hπ Hc]. split; [eapply Rmv_wf; [exact WWi|exact Hπ]|].
    eapply Rg_wf; [exact WWi|exact Hc].
  Qed.
  Let C1 : chain (fun n => link_run n σ m (run n π c)).
  Proof.
    destruct Wr. apply chain_link_run; auto; [apply chain_run; auto|].
    intros n. apply wf_run; auto.
  Qed.

  (** When the linking leaves no unknown, the result is 1 leaf, and no move remains. *)
  Theorem group_closed N d' : mrun N π' d = Some d' → ∃ J' n0 c', Rg J' None c' d' ∧
    ∀ n, n0 ≤ n → link_run n σ m (run n π c) = Ret ([], c').
  Proof.
    intros E. destruct (group_link None Logic.I J σ m ρ μ Hσ Hm K π π' c d H) as [F _].
    destruct (F N d' E) as (J' & F1). exists J'. exact (leaf_closed J' N d' _ C1 F1).
  Qed.

  (** Linking commutes with the run. The run before the linking and the run after the
      linking show the same states and the same values. *)
  Theorem group_commutes x :
    (∃ n c', link_run n σ m (run n π c) = Ret ([], c') ∧ see c' = Some x) ↔
    (∃ n c', link_run n σ m (Ret (π, c)) = Ret ([], c') ∧ see c' = Some x).
  Proof.
    assert (chain (fun n => link_run n σ m (Ret (π, c)))) as C2.
    { apply chain_link_run; auto. intros n n' _. apply tle_refl. }
    assert (∀ N d', mrun N π' d = Some d' → ∃ J' n0 c', Rg J' None c' d' ∧
      ∀ n, n0 ≤ n → link_run n σ m (Ret (π, c)) = Ret ([], c')) as F2.
    { intros N d' E. exists (Nat.max J (Nat.max K N)).
      apply (leaf_closed _ N d' _ C2).
      apply (link_fwd None Logic.I J σ m ρ μ Hσ Hm (Nat.max K N) N d'
        (fun _ => Ret (π, c))); [lia|intros n n' _; apply tle_refl|auto|].
      apply from_ret. split; [discriminate|]. exists (π', d). split; [|exact E].
      destruct H as [Hπ Hc]. split; [|exact (Rg_up _ _ _ _ _ (Nat.le_max_l K N) Hc)].
      eapply F2_mono; [|exact Hπ]. intros ? ?. apply Rmv_up, Nat.le_max_l. }
    assert (∀ t t' : nat → trace residual, chain t →
      (∀ n, wp (world 0 None none) (fun r => fst r = []) (t n) →
        ∃ N d', mrun N π' d = Some d') →
      (∀ N d', mrun N π' d = Some d' → ∃ J' n0 c', Rg J' None c' d' ∧
        ∀ n, n0 ≤ n → t n = Ret ([], c')) →
      (∀ N d', mrun N π' d = Some d' → ∃ J' n0 c', Rg J' None c' d' ∧
        ∀ n, n0 ≤ n → t' n = Ret ([], c')) →
      (∃ n c', t n = Ret ([], c') ∧ see c' = Some x) →
      ∃ n c', t' n = Ret ([], c') ∧ see c' = Some x) as G.
    { intros t t' Ct B Ft Ft' (n & c' & E & Sx). destruct (B n) as (N & d' & E');
        [rewrite E; reflexivity|].
      destruct (Ft N d' E') as (J1 & n1 & c1 & R1 & E1).
      destruct (Ft' N d' E') as (J2 & n2 & c2 & R2 & E2).
      exists n2, c2. split; [apply E2; auto|]. rewrite (see_same J2 J1 c2 c1 d' R2 R1).
      pose proof (Ct n (Nat.max n n1) (Nat.le_max_l _ _)) as X.
      rewrite E, (E1 _ (Nat.le_max_r _ _)) in X. injection X as ->. exact Sx. }
    pose proof (sound_empty 0 none) as HO. split; apply G; auto.
    - intros n. apply (group_link None Logic.I J σ m ρ μ Hσ Hm K π π' c d H), HO.
    - apply group_closed.
    - intros n E. exact (link_bwd None Logic.I J σ m ρ μ Hσ Hm _ K n _ _ HO H E).
    - apply group_closed.
  Qed.
End closed.
