(** * More fuel extends a trace

    This file defines the order on traces. More fuel only puts traces in the
    place of some [Bot].

    ** Main definitions

    - [tle t t']: the trace [t'] extends [t].

    ** Main results

    - [tle_linkb], [tle_linkv]: more fuel extends the result of linking.
    - [tle_denote]: more fuel extends a denotation. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Wf.
Import ListNotations.

(** 2 lists of branches with the same names, and related traces. *)
Fixpoint all2 {T} (R : T → T → Prop) (bs bs' : list (cstr * nat * T)) : Prop :=
  match bs, bs' with
  | [], [] => True
  | b :: bs, b' :: bs' => fst b' = fst b ∧ R (snd b) (snd b') ∧ all2 R bs bs'
  | _, _ => False
  end.

(** [t'] is [t] with a trace in the place of some [Bot]. *)
Fixpoint tle {G S A} (t t' : tree G S A) : Prop :=
  match t with
  | Bot => True | Ret a => t' = Ret a | Guard u t1 => ∃ t1', t' = Guard u t1' ∧ tle t1 t1'
  | Match s bs => ∃ bs', t' = Match s bs' ∧ all2 tle bs bs'
  end.

(** The order is reflexive. *)
Lemma tle_refl_all {G S A} : (∀ t : tree G S A, tle t t) ∧
  (∀ bs : brs G S A, all2 tle bs bs).
Proof. apply tree_mutind; simpl; eauto. Qed.
(** The order is reflexive. *)
Lemma tle_refl {G S A} (t : tree G S A) : tle t t. Proof. apply tle_refl_all. Qed.
Global Hint Extern 1 (tle ?a ?b) => constr_eq a b; exact (tle_refl a) : core.

(** The order is transitive. *)
Lemma tle_trans_all {G S A} : (∀ t1 t2 t3 : tree G S A, tle t1 t2 → tle t2 t3 →
  tle t1 t3) ∧
  (∀ bs1 bs2 bs3 : brs G S A, all2 tle bs1 bs2 → all2 tle bs2 bs3 → all2 tle bs1 bs3).
Proof.
  apply tree_mutind; simpl; auto.
  - intros a t2 t3 -> H. exact H.
  - intros u t IH t2 t3 (t1' & -> & H1) (t2' & -> & H2). eauto.
  - intros s bs IH t2 t3 (b1 & -> & H1) (b2 & -> & H2). eauto.
  - intros [|b2 bs2] [|b3 bs3]; simpl; tauto.
  - intros c n t bs IH1 IH2 [|b2 bs2]; [contradiction|].
    intros [|b3 bs3]; simpl; [tauto|]. intros (E1 & ? & ?) (E2 & ? & ?). rewrite E2, E1.
    eauto.
Qed.

(** The order is transitive. *)
Lemma tle_trans {G S A} (t1 t2 t3 : tree G S A) : tle t1 t2 → tle t2 t3 → tle t1 t3.
Proof. apply tle_trans_all. Qed.

(** [bind] keeps the order. *)
Lemma tle_bind_all {G S A B} PG PS (PA : A → Prop) (k k' : A → tree G S B)
  (Hk : ∀ a, PA a → tle (k a) (k' a)) :
  (∀ t t', tle t t' → trall PG PS PA t → tle (bind t k) (bind t' k')) ∧
  (∀ bs bs', all2 tle bs bs' → trall_brs PG PS PA bs →
    all2 tle (map (fun b => (fst b, bind (snd b) k)) bs)
    (map (fun b => (fst b, bind (snd b) k')) bs')).
Proof.
  apply tree_mutind; simpl; auto.
  - intros a t' -> H. simpl. auto.
  - intros u t IH t' (t1 & -> & H) []. simpl. eauto.
  - intros s bs IH t' (b1 & -> & H) []. simpl. eauto.
  - intros [|b bs]; simpl; auto.
  - intros c n t bs IH1 IH2 [|b' bs']; simpl; [tauto|]. intros (E & ? & ?) []. rewrite E.
    auto.
Qed.

(** [bind] keeps the order, for a well-formed trace. *)
Lemma tle_bind {A B} Q (PA : A → Prop) (t t' : trace A) (k k' : A → trace B) :
  tle t t' → wft Q PA t → (∀ a, PA a → tle (k a) (k' a)) → tle (bind t k) (bind t' k').
Proof. intros H Ht Hk. eapply (proj1 (tle_bind_all _ _ PA k k' Hk)); eauto. Qed.
(** [tmap] keeps the order. *)
Lemma tle_tmap_all {G S A B} (g : G → G) (gs : S → S) (h : A → B) :
  (∀ t t', tle t t' → tle (tmap g gs h t) (tmap g gs h t')) ∧
  (∀ bs bs', all2 tle bs bs' → all2 tle (map (fun b => (fst b, tmap g gs h (snd b))) bs)
    (map (fun b => (fst b, tmap g gs h (snd b))) bs')).
Proof.
  apply tree_mutind; simpl; auto.
  - intros a t' ->. simpl. auto.
  - intros u t IH t' (t1 & -> & H). simpl. eauto.
  - intros s bs IH t' (b1 & -> & H). simpl. eauto.
  - intros [|b bs]; simpl; auto.
  - intros c n t bs IH1 IH2 [|b' bs']; simpl; [tauto|]. intros (E & ? & ?). rewrite E.
    auto.
Qed.

(** [cut] keeps the order. *)
Lemma tle_cut_all {B} (fd : vl * st → B) (fs : st → B) :
  (∀ t t', tle t t' → tle (cut fd fs t) (cut fd fs t')) ∧
  (∀ bs bs', all2 tle bs bs' → all2 tle (map (fun b => (fst b, cut fd fs (snd b))) bs)
    (map (fun b => (fst b, cut fd fs (snd b))) bs')).
Proof.
  apply tree_mutind.
  - simpl. auto.
  - intros a t' ->. reflexivity.
  - intros u t IH t' (t1 & -> & H). specialize (IH _ H). cbn [cut].
    destruct u as [|[c| | | | |]| | |]; try (eexists; eauto; fail).
    destruct (at_stop c); [reflexivity|]. eexists. split; [reflexivity|]. simpl. auto.
  - intros s bs IH t' (bs' & -> & H). eexists. split; [reflexivity|]. apply IH, H.
  - intros [|b' bs']; simpl; auto.
  - intros c n t bs IH1 IH2 [|b bs']; simpl; auto. intros (E & H1 & H2). auto.
Qed.
Lemma tle_cut {B} (fd : vl * st → B) (fs : st → B) t t' : tle t t' →
  tle (cut fd fs t) (cut fd fs t').
Proof. apply tle_cut_all. Qed.
(** [killg] keeps the order. *)
Lemma tle_killg {A} ℓ (t t' : trace A) : tle t t' → tle (killg ℓ t) (killg ℓ t').
Proof. apply tle_tmap_all. Qed.

(** [demand] keeps the order. *)
Lemma tle_demand {A} v (t t' : trace A) : tle t t' → tle (demand v t) (demand v t').
Proof. unfold demand. destruct (isopen v); simpl; eauto. Qed.

(** ** Linking *)
Section link.
  Context (en en' : nv → st → body → trace (vl * st)) (lk lk' : nv → st → vl → trace vl)
    (σ0 : nv) (m0 : st).
  Local Notation Q := anyl (only parsing).
  Context (Hen : ∀ σ m b, wf_nv Q 0 σ → wf_st Q 0 m → good b →
    tle (en σ m b) (en' σ m b)).
  Context (Hlk : ∀ σ m v, wf_nv Q 0 σ → wf_st Q 0 m → wf_vl Q 0 v →
    tle (lk σ m v) (lk' σ m v)).
  Context (Wen : ∀ Q σ m b, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → good b →
    wft Q (pw Q) (en σ m b)).
  Context (Wlk : ∀ Q σ m v, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → wf_vl Q 0 v →
    wft Q (wf_vl Q 0) (lk σ m v)).
  Context (Hσ : wf_nv Q 0 σ0) (Hm : wf_st Q 0 m0).
  Local Notation W := (wf_link_all en lk Q I σ0 m0 Wen Wlk Hσ Hm).

  (** The application of a function keeps the order. *)
  Lemma tle_ap f a m : wf_vl Q 0 f → wf_vl Q 0 a → wf_st Q 0 m →
    tle (ap en f a m) (ap en' f a m).
  Proof. destruct f; simpl; auto. intros [] ? ?. apply Hen; simpl; auto. Qed.
  (** Linking into a value of each type keeps the order. *)
  Lemma tle_link_all :
    all7 (fun X => wf_comp Q 0 X →
      tle (link_comp en lk σ0 m0 X) (link_comp en' lk' σ0 m0 X)) (fun X => wf_shdw Q 0 X →
      tle (link_shdw en lk σ0 m0 X) (link_shdw en' lk' σ0 m0 X))
      (fun X => wf_nv Q 0 X → tle (link_nv en lk σ0 m0 X) (link_nv en' lk' σ0 m0 X))
        (fun X => wf_wvl Q 0 X → tle (link_wvl en lk σ0 m0 X) (link_wvl en' lk' σ0 m0 X))
      (fun X => wf_vl Q 0 X → tle (link_vl en lk σ0 m0 X) (link_vl en' lk' σ0 m0 X))
        (fun X => wf_vls Q 0 X → tle (link_vls en lk σ0 m0 X) (link_vls en' lk' σ0 m0 X))
      (fun X => wf_st Q 0 X → tle (link_st en lk σ0 m0 X) (link_st en' lk' σ0 m0 X)).
  Proof.
    (** Use [tle_bind] for 1 part of a value. *)
    Ltac lb1 := eapply tle_bind;
      [match goal with IH : _ → tle _ _ |- _ => apply IH; assumption end|apply W;
      assumption|intros; cbv beta in *].

    (** Use [tle_bind] for each part of a value. *)
    Ltac lb := repeat lb1.
    apply dom_mutind; simpl; intros; sp; auto; try (lb; auto; fail).
    - lb. apply tle_ap; auto.
    - apply tle_cut. auto.
    - eapply tle_bind; [apply tle_killg, Hlk; auto| |auto].
      + eapply wf_mono_vl; [apply (wf_open anyl); eassumption|]. auto.
      + apply wft_killg with (Q := anyl); auto. apply Wlk; auto.
        * eapply wf_mono_nv; eauto. * eapply wf_mono_st; eauto. * apply wf_open. auto.
  Qed.

  (** A selected branch keeps the order. *)
  Lemma tle_sel {A} c n (bs bs' : brs vl shdw A) : all2 tle bs bs' →
    tle (sel c n bs) (sel c n bs').
  Proof.
    revert bs'.
    induction bs as [|[[c' n'] t] bs IH]; intros [|[[c1 n1] t1] bs']; simpl; try tauto.
    intros (E & ? & ?). simpl in E. injection E as -> ->.
    destruct (_ && _); auto.
  Qed.

  (** The selection of a branch keeps the order. *)
  Lemma tle_branch {A} v (bs bs' : brs vl shdw A) : all2 tle bs bs' →
    tle (branch v bs) (branch v bs').
  Proof. intros H. destruct v; simpl; eauto. apply tle_sel; auto. Qed.
  (** Linking into a trace keeps the order, when the function for the leaves does. *)
  Lemma tle_link_tree {A B} (PA : A → Prop) (lf lf' : A → trace B)
    (Hf : ∀ a, PA a → tle (lf a) (lf' a)) : (∀ t t', tle t t' → wft Q PA t →
      tle (link_tree en lk σ0 m0 lf t) (link_tree en' lk' σ0 m0 lf' t')) ∧
    (∀ bs bs', all2 tle bs bs' → trall_brs (wf_vl Q 0) (wf_shdw Q 0) PA bs →
       all2 tle (map (fun b => (fst b, link_tree en lk σ0 m0 lf (snd b))) bs)
         (map (fun b => (fst b, link_tree en' lk' σ0 m0 lf' (snd b))) bs')).
  Proof.
    apply tree_mutind; simpl; auto.
    - intros a t' ->. simpl. auto.
    - intros u t IH t' (t1 & -> & H) []. simpl.
      eapply tle_bind; [apply tle_link_all; auto|apply W; auto|]. intros.
      apply tle_demand; auto.
    - intros s bs IH t' (b1 & -> & H) []. simpl.
      eapply tle_bind; [apply tle_link_all; auto|apply W; auto|]. intros.
      apply tle_branch; auto.
    - intros [|b bs]; simpl; auto.
    - intros c n t bs IH1 IH2 [|b' bs']; simpl; [tauto|]. intros (E & ? & ?) [].
      rewrite E. auto.
  Qed.
  Lemma tle_link_tr t t' : tle t t' → wft Q (pw Q) t →
    tle (link_tr en lk σ0 m0 t) (link_tr en' lk' σ0 m0 t').
  Proof.
    apply tle_link_tree. intros [v m] [Hv Hm']. simpl in *.
    eapply tle_bind; [apply tle_link_all; auto|apply W; auto|]. intros v' ?.
    cbv beta in *.
    eapply tle_bind; [apply tle_link_all; auto|apply W; auto|]. intros.
    apply tle_refl.
  Qed.
End link.

(** ** The denotation *)
Section den.
  Context (n n' : nat).
  Local Notation Q := anyl (only parsing).
  Context (Hen : ∀ σ m b, wf_nv Q 0 σ → wf_st Q 0 m → good b →
    tle (linkb n σ m b) (linkb n' σ m b)).

  (** The application of a function in a denotation keeps the order. *)
  Lemma tle_app f a m : wf_vl Q 0 f → wf_vl Q 0 a → wf_st Q 0 m →
    tle (app n f a m) (app n' f a m).
  Proof.
    intros. unfold app.
    eapply tle_bind;
      [apply tle_ap with (en' := linkb n'); eauto|apply (wf_ap (linkb n) Q I); auto;
      apply wf_linkb|]. auto.
  Qed.

  (** The denotation keeps the order. *)
  Lemma tle_denote_all : (∀ e, tle (denote n e) (denote n' e)) ∧
    (∀ es m, wf_st Q 0 m → tle (denote_list n es m) (denote_list n' es m)) ∧
    (∀ bs, (∀ c vs m, wf_vls Q 0 vs → wf_st Q 0 m →
      tle (denote_sel n c vs m bs) (denote_sel n' c vs m bs)) ∧
           (∀ s m, wf_shdw Q 0 s → wf_st Q 0 m →
             all2 tle (denote_brs n s m bs) (denote_brs n' s m bs))).
  Proof.
    pose proof (fun e => wf_denote n e Q I) as WD. pose proof (wf_linkb n Q) as WL.
    apply tm_mutind; simpl; auto.
    - intros x. eexists. split; reflexivity.
    - intros e1 IH1 e2 IH2. eapply tle_bind; [exact IH1|apply WD|]. intros [f m1] [].
      eapply tle_bind; [apply Hen; simpl; auto|apply WL; simpl; auto|].
      intros [a m2] []. apply tle_app; auto.
    - intros e1 IH1 e2 IH2. eapply tle_bind; [exact IH1|apply WD|]. intros [v m1] [Hv Hm].
      simpl in *. eapply (tle_bind anyl); [auto| |].
      + apply wft_oret with (PA := wf_nv Q 0).
        destruct v; simpl in *; intros ? [= <-]; auto.
      + intros σ Hσ. apply tle_demand. apply Hen; auto.
    - intros x e1 IH1 e2 IH2. eapply tle_bind.
      + apply tle_killg, Hen; simpl; auto.
      + apply wft_killg with (Q := Q); [exact I|].
        apply (wf_linkb n (fun x => Q x ∨ x = 1)); simpl; auto.
      + intros [v1 m1] [Hv Hm]. simpl in *. pose proof (wf_close _ _ _ Hv) as Hu.
        pose proof (wf_sub Q 1 (wvl_mu (su_vl (cl 1) 0 v1)) m1 Hm Hu) as Hm'.
        eapply tle_bind; [apply Hen; simpl; auto|apply WL; simpl; auto|]. auto.
    - intros c es IH.
      eapply tle_bind; [apply IH; simpl; auto|apply (wf_denote_all n (wf_linkb n) Q I);
        simpl; auto|]. auto.
    - intros e IH bs [IH1 IH2]. eapply tle_bind; [exact IH|apply WD|].
      intros [v m] [Hv Hm]. simpl in *. destruct v; simpl; eauto.
    - intros e IH. eapply tle_bind; [exact IH|apply WD|]. auto.
    - intros e IH. eapply tle_bind; [exact IH|apply WD|]. auto.
    - intros e1 IH1 e2 IH2. eapply tle_bind; [exact IH1|apply WD|]. intros [a m1] [].
      eapply tle_bind; [apply Hen; simpl; auto|apply WL; simpl; auto|]. auto.
    - intros e IH. eapply tle_bind; [exact IH|apply WD|]. auto.
    - eexists. split; reflexivity.
    - intros e IH es IHs m Hm.
      eapply tle_bind; [apply Hen; simpl; auto|apply WL; simpl; auto|]. intros [v m1] [].
      eapply tle_bind; [apply IHs; auto|apply (wf_denote_all n (wf_linkb n) Q I); auto|].
      auto.
    - intros c xs e IH bs [IH1 IH2]. split.
      + intros c' vs m Hvs Hm. destruct (_ && _); auto. apply Hen; auto.
        apply wf_bindV; simpl; auto.
      + intros s m Hs Hm. split; auto. split; auto. apply Hen; auto.
        apply wf_bindD; simpl; auto.
  Qed.
End den.

(** ** Fuel *)

(** 1 more unit of fuel extends the result of linking. *)
Lemma tle_S n : (∀ σ m b, wf_nv anyl 0 σ → wf_st anyl 0 m → good b →
  tle (linkb n σ m b) (linkb (S n) σ m b)) ∧
  (∀ σ m v, wf_nv anyl 0 σ → wf_st anyl 0 m → wf_vl anyl 0 v →
    tle (linkv n σ m v) (linkv (S n) σ m v)).
Proof.
  induction n as [|n [IH1 IH2]]; [split; intros; rewrite ?linkb_0, ?linkv_0; exact I|].
  split.
  - intros σ m b Hσ Hm [e ->]. rewrite (linkb_S n), (linkb_S (S n)). unfold den.
    apply tle_link_tr; auto; try apply wf_linkb; try apply wf_linkv;
      [|apply wf_denote; exact I]. apply tle_denote_all; auto.
  - intros σ m v Hσ Hm Hv. rewrite (linkv_S n), (linkv_S (S n)).
    apply tle_link_all; auto; try apply wf_linkb; try apply wf_linkv.
Qed.

(** More fuel extends the result of linking into a body. *)
Lemma tle_linkb n n' σ m b : n ≤ n' → wf_nv anyl 0 σ → wf_st anyl 0 m → good b →
  tle (linkb n σ m b) (linkb n' σ m b).
Proof.
  induction 1; auto. intros. eapply tle_trans; [apply IHle; auto|]. apply tle_S; auto.
Qed.

(** More fuel extends the result of linking into a value. *)
Lemma tle_linkv n n' σ m v : n ≤ n' → wf_nv anyl 0 σ → wf_st anyl 0 m → wf_vl anyl 0 v →
  tle (linkv n σ m v) (linkv n' σ m v).
Proof.
  induction 1; auto. intros. eapply tle_trans; [apply IHle; auto|]. apply tle_S; auto.
Qed.

(** More fuel extends a denotation. *)
Lemma tle_denote n n' e : n ≤ n' → tle (denote n e) (denote n' e).
Proof. intros. apply tle_denote_all. intros. apply tle_linkb; auto. Qed.
