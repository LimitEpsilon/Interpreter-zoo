(** * An outcome of the interpreter is an outcome of linking

    This file proves the forward direction of adequacy. When the interpreter
    gives a result, linking gives a leaf that stands for this result. When the
    interpreter stops, linking stops at the same state.

    ** Main definitions

    - [leaf J W r μ]: a leaf that stands for the value [r] and the state [μ].
    - [leafo J W o]: a leaf that stands for the outcome [o].
    - [Fwd k], [Den k]: the statements for linking and for a denotation, at
      the fuel [k] of the interpreter.

    ** Main results

    - [transfer]: linking carries the relation from the inner world to the
      outer world.
    - [transfer_z]: linking carries a computation that stops.
    - [transfer_tree], [transfer_chain]: the same fact for a trace, and for a chain of
      traces. The leaves can have each type.
    - [forward]: the 2 statements hold at each fuel.
    - [ev_lift]: evaluation respects the lift.

    ** Notes

    - The proof is 1 induction on the fuel of the interpreter. A denotation
      has its result in the world of its inputs. Then [transfer] moves this
      result to the world of the environment and the state that linking uses.
    - The world can hold unknown values of a second linking. Thus the same
      theorem also gives the fact about 2 linkings. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer.
Import ListNotations.

(** A leaf that stands for the value [r] and the state [μ]. *)
Definition leaf (J : nat) (W : option (renv * rst)) (r : rvl) (μ : rst) (p : vl * st) :
  Prop := Rv J W (fst p) r ∧ Rm J W (snd p) μ.

(** A leaf that stands for the outcome [o]. A run that stops has no leaf. *)
Definition leafo (J : nat) (W : option (renv * rst)) (o : out rvl) (p : vl * st) : Prop :=
  match o with Done r μ => leaf J W r μ p | Stop _ => False end.

(** The statement for linking. The environment [σ] and the state [m] stand for
    the inputs of the interpreter. *)
Definition Fwd (k : nat) : Prop := ∀ J W σ m ρ μ e o, wfw W → W = None ∨ EvL J →
  k ≤ J → Re J W σ ρ → Rm J W m μ → ev k e ρ μ = Some o →
    from (world J W (ends o)) (leafo J W o) (fun n => linkb n σ m (den e)).

(** The statement for a denotation, in the world of the inputs of the
    interpreter. *)
Definition Den (k : nat) : Prop := ∀ J ρ μ e o, wfw (Some (ρ, μ)) → EvL J → k ≤ S J →
  ev k e ρ μ = Some o →
    from (world J (Some (ρ, μ)) (ends o)) (leafo J (Some (ρ, μ)) o) (fun n => denote n e).

(** No state. An observer with this set never stops. *)
Definition none (_ : rst) : Prop := False.

(** A run that is done also has its leaf for an observer with more stops. *)
Lemma from_none {A} J W Z (P : A → Prop) t : from (world J W none) P t →
  from (world J W Z) P t.
Proof. apply from_ole; auto. apply ole_world. unfold none. tauto. Qed.

(** The results of linking, for each fuel, are a chain. *)
Lemma chain_linkb σ m b : wf_nv anyl 0 σ → wf_st anyl 0 m → good b →
  chain (fun n => linkb n σ m b).
Proof. intros ? ? ? n n' L. apply tle_linkb; auto. Qed.
Lemma chain_denote e : chain (fun n => denote n e).
Proof. intros n n' L. apply tle_denote; auto. Qed.
Lemma chain_const {A} (t : trace A) : chain (fun _ => t).
Proof. intros n n' _. apply tle_refl. Qed.
Lemma chain_link σ m (Hσ : wf_nv anyl 0 σ) (Hm : wf_st anyl 0 m) :
  all7 (fun X => wf_comp anyl 0 X → chain (fun n => link_comp (linkb n) (linkv n) σ m X))
    (fun X => wf_shdw anyl 0 X → chain (fun n => link_shdw (linkb n) (linkv n) σ m X))
    (fun X => wf_nv anyl 0 X → chain (fun n => link_nv (linkb n) (linkv n) σ m X))
      (fun X => wf_wvl anyl 0 X → chain (fun n => link_wvl (linkb n) (linkv n) σ m X))
    (fun X => wf_vl anyl 0 X → chain (fun n => link_vl (linkb n) (linkv n) σ m X))
      (fun X => wf_vls anyl 0 X → chain (fun n => link_vls (linkb n) (linkv n) σ m X))
    (fun X => wf_st anyl 0 X → chain (fun n => link_st (linkb n) (linkv n) σ m X)).
Proof.
  repeat split; intros X HX n n' L; apply tle_link_all; auto; try apply wf_linkb;
    try apply wf_linkv; intros; (apply tle_linkb || apply tle_linkv); auto.
Qed.

(** More fuel and a larger trace extend the result of linking into a trace. *)
Lemma chain_link_tree {A B} (PA : A → Prop) (lf lf' : A → trace B) σ m n n' t t' :
  wf_nv anyl 0 σ → wf_st anyl 0 m → n ≤ n' → (∀ a, PA a → tle (lf a) (lf' a)) →
  tle t t' → wft anyl PA t →
  tle (link_tree (linkb n) (linkv n) σ m lf t)
    (link_tree (linkb n') (linkv n') σ m lf' t').
Proof.
  intros. apply (tle_link_tree _ _ _ _ σ m) with (PA := PA); auto; try apply wf_linkb;
    try apply wf_linkv; intros; (apply tle_linkb || apply tle_linkv); auto.
Qed.

(** The rule for [oret]. *)
Lemma from_oret {A} O (P : A → Prop) (o : option A) a : o = Some a → P a →
  from O P (fun _ => oret o).
Proof. intros -> H. apply from_ret. auto. Qed.
(** More fuel for the calls keeps the relation on values. *)
Lemma R_mono_v J J' W v r : J ≤ J' → Rv J W v r → Rv J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.

(** ** The operations on values *)
Section ops.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J).
  Context (Z : rst → Prop).
  Notation O := (world J W Z).

  (** The application of a function. *)
  Lemma ap_fwd k (IH : Fwd k) (L : k ≤ J) f a m x e ρ ra μ r μ' : Rv J W f
    (r_clos x e ρ) → Rv J W a ra → Rm J W m μ →
    ev k e (rcons x (rw_v ra) ρ) μ = Some (Done r μ') →
      from O (leaf J W r μ') (fun n => ap (linkb n) f a m).
  Proof.
    intros Hf Ha Hm E. inversion Hf; subst; simpl.
    - apply from_ret.
      assert (Rc J W (Call s a m) r μ') by (econstructor; eauto using ev_mono).
      split; simpl; eauto with real.
    - apply from_none. eapply (IH J W _ _ _ _ _ (Done r μ')); eauto with real.
  Qed.

  (** The application of a function that stops. When the function is a shadow,
      the result is the value of a computation that stops. *)
  Definition halts (μ : rst) (p : vl * st) : Prop :=
    ∃ c, fst p = vl_sh (Ans c) ∧ Rz J W c μ.
  Lemma ap_halt k (IH : Fwd k) (L : k ≤ J) f a m x e ρ ra μ μ' : Rv J W f
    (r_clos x e ρ) → Rv J W a ra → Rm J W m μ → Z μ' →
    ev k e (rcons x (rw_v ra) ρ) μ = Some (Stop μ') →
      from O (halts μ') (fun n => ap (linkb n) f a m).
  Proof.
    intros Hf Ha Hm HZ E. inversion Hf; subst; simpl.
    - apply from_ret. exists (Call s a m). split; auto.
      econstructor; eauto using ev_mono.
    - eapply from_ole; [apply (ole_world J W (ends (Stop (A := rvl) μ'))); simpl;
        congruence|
        |eapply (IH J W); eauto with real]. simpl. tauto.
  Qed.

  (** The applications, for each fuel, are a chain. *)
  Lemma chain_ap f a m : wf_vl anyl 0 f → wf_vl anyl 0 a → wf_st anyl 0 m →
    chain (fun n => ap (linkb n) f a m).
  Proof. intros ? ? ? n n' L. apply tle_ap; auto. intros. apply tle_linkb; auto. Qed.
  (** The read of a variable. *)
  Lemma rd_fwd x v ρ r : Rv J W v (r_exp ρ) → rread x ρ = Some r →
    from O (fun v => Rv J W v r) (fun _ => rd x v).
  Proof.
    intros H E. inversion H as [? ? H1| | | |]; subst; simpl.
    - destruct (R_read J W HW _ _ _ _ H1 E) as (v & E' & Hv). eapply from_oret; eauto.
    - apply from_ret. eauto with real.
  Qed.

  (** The field of a constructor value. *)
  Lemma ds_fwd c i v vs r : Rv J W v (r_cstr c vs) → rnth i vs = Some r →
    from O (fun v => Rv J W v r) (fun _ => ds c i v).
  Proof.
    intros H E. inversion H as [| | |? ? ? H1|]; subst; simpl.
    - apply from_ret. eauto with real.
    - rewrite String.eqb_refl. destruct (R_nth J W _ _ _ _ H1 E) as (v & E' & Hv).
      eapply from_oret; eauto.
  Qed.

  (** The read of a cell. *)
  Lemma dr_fwd m a μ k r : Rm J W m μ → Rv J W a (r_ad k) →
    nth_error (cells μ) k = Some r →
    match look m a with Known v => Rv J W v r | Wait s => Rs J W s r | Wrong => False end.
  Proof.
    intros Hm Ha E. pose proof (R_look J W HW HE m a μ k Hm Ha) as H. destruct (look m a).
    - destruct H as (r' & E' & H). rewrite E in E'. injection E' as ->. auto.
    - destruct H as (N & m' & μ' & -> & Hm' & E'). econstructor; eauto. congruence.
    - congruence.
  Qed.
End ops.

(** ** Linking carries "stands for" from the inner world to the outer world *)
Section transfer.
  Context (K J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J)
    (L : K ≤ J) (IH : Fwd K).
  Context (σ : nv) (m : st) (ρ : renv) (μ : rst) (Hσ : Re J W σ ρ) (Hm : Rm J W m μ).
  Notation Wi := (Some (ρ, μ)). Notation O := (world J W none).
  Let Wσ : wf_nv anyl 0 σ. Proof. apply (Re_wf J W HW _ _ Hσ). Qed.
  Let Wm : wf_st anyl 0 m. Proof. apply (Rm_wf J W HW _ _ Hm). Qed.
  Let WWi : wfw Wi.
  Proof. split; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)]. Qed.
  Let C := chain_link σ m Wσ Wm.
  Let Fi := R_wf K Wi WWi.

  (** Let [σ] and [m] stand for [ρ] and [μ] in the outer world. Then linking
      them into a value moves its relation from the world of [ρ] and [μ] to the
      outer world. *)
  Lemma transfer :
    (∀ c r μ', Rc K Wi c r μ' →
      from O (leaf J W r μ') (fun n => link_comp (linkb n) (linkv n) σ m c)) ∧
    (∀ s r, Rs K Wi s r →
      from O (fun v => Rv J W v r) (fun n => link_shdw (linkb n) (linkv n) σ m s)) ∧
    (∀ σ' ρ', Re K Wi σ' ρ' →
      from O (fun v => Re J W v ρ') (fun n => link_nv (linkb n) (linkv n) σ m σ')) ∧
    (∀ w r, Rw K Wi w r →
      from O (fun v => Rw J W v r) (fun n => link_wvl (linkb n) (linkv n) σ m w)) ∧
    (∀ v r, Rv K Wi v r →
      from O (fun v => Rv J W v r) (fun n => link_vl (linkb n) (linkv n) σ m v)) ∧
    (∀ vs r, Rl K Wi vs r →
      from O (fun v => Rl J W v r) (fun n => link_vls (linkb n) (linkv n) σ m vs)) ∧
    (∀ m' μ', Rm K Wi m' μ' →
      from O (fun v => Rm J W v μ') (fun n => link_st (linkb n) (linkv n) σ m m')).
  Proof.
    (** Use [from_bind] with the induction hypothesis for 1 part of a value. *)
    Ltac fb C Fi := eapply from_bind;
      [apply C; eapply Fi; eassumption|eassumption|cbv beta; intros].
    apply R_mutind; simpl; intros.
    - injection H as <- <-. apply from_ret. split; simpl; eauto with real.
    - fb C Fi. fb C Fi. fb C Fi. eapply ap_fwd; eauto.
    - fb C Fi. apply from_ret. eapply R_resume; eauto.
    - fb C Fi. destruct a as [v m']. destruct H1. apply from_ret. auto.
    - fb C Fi. eapply rd_fwd; eauto.
    - fb C Fi. eapply ds_fwd; eauto.
    - fb C Fi. fb C Fi. pose proof (dr_fwd J W HW HE _ _ _ _ _ H5 H6 H4) as D. unfold dr.
      destruct (look _ _); [| |contradiction]; apply from_ret; eauto with real.
    - fb C Fi. destruct a as [v m']. destruct H1. apply from_ret. apply R_new_at; auto.
    - fb C Fi. destruct a as [v m']. destruct H1. apply from_ret. apply R_pick_at; auto.
    - apply from_ret. eauto with real.
    - fb C Fi. inversion H1; subst; simpl; apply from_ret; eauto with real.
    - fb C Fi. fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. apply from_ret. eauto with real.
    - assert (Rw K Wi (wvl_mu v) (rw_mu r)) as Hv by (econstructor; eauto).
      apply Fi in Hv as [V1 V2]. simpl in V1, V2.
      set (ℓ := S (Nat.max N
        (Nat.max (Nat.max (fresh σ m v) (rsup r)) (match W with Some (ρ, μ) =>
        Nat.max (rsup_env ρ) (rsup_st μ) | None => 0 end)))).
      assert (frw ℓ W) as Hℓ.
      { subst ℓ. clear -HW. destruct W as [[ρ1 μ1]|]; simpl; auto. destruct HW as [A1 A2].
      split.
        - eapply rwf_mono_env; [apply (rwf_lt_env anyl 0 _ _ A1 (Nat.lt_succ_diag_r _))|].
          simpl. intros x []. lia.
        - eapply rwf_st_mono; [apply (rwf_st_sup anyl _ _ A2 (le_n _))|]. simpl.
          intros x []. lia. }
      specialize (H0 ℓ ltac:(unfold ℓ; lia)).
      assert (from O (fun v0 => Rv J W v0 (rsu (rop ℓ) 0 r))
        (fun n => linkv n σ m (su_vl (op ℓ) 0 v))) as F.
      { apply from_S. exact H0. }
      destruct F as (n0 & F). exists n0. intros n Ln. specialize (F n Ln).
      change (wp O (fun v0 => Rw J W v0 (rw_mu r))
        (link_wvl (linkb n) (linkv n) σ m (wvl_mu v))).
      rewrite (link_mu_any n ℓ); [|unfold ℓ; lia| | |].
      2: { eapply wf_mono_nv; [apply (wf_lt_nv _ 0 _ ℓ Wσ); unfold ℓ, fresh; lia|]. simpl.
      intros x []. lia. }
      2: { eapply wf_mono_st; [apply (wf_lt_st _ 0 _ ℓ Wm); unfold ℓ, fresh; lia|]. simpl.
      intros x []. lia. }
      2: { eapply wf_mono_vl; [apply (wf_lt_vl _ 1 _ ℓ V1); unfold ℓ, fresh; lia|]. simpl.
      intros x []. lia. }
      unfold muwith.
      eapply (wp_tmap O O);
        [| | | |eapply wp_imp; [|exact F]]; cbv beta; [| |intros u (? & ? & ? & ? & [])|
        intros ? []|].
      + intros u [H1 (r1 & H2)]. split; [rewrite isopen_su; auto|]. eexists.
        apply (R_kap J W HW ℓ Hℓ). eauto.
      + intros s c k (vs & H1 & H2). exists (rsu_vls (rnm (rrn (kap ℓ))) 0 vs).
        split; [|rewrite rlen_su; auto].
        apply (proj1 (proj2 (R_kap J W HW ℓ Hℓ)) _ _ H1).
      + intros v' H1. pose proof (R_close J W HW ℓ _ _ Hℓ H1) as H2.
        rewrite rcl_op in H2; auto.
        eapply rwf_mono; [apply (rwf_lt anyl 1 r ℓ V2); unfold ℓ; lia|]. simpl.
        intros x []. lia.
    - apply from_ret. eauto with real.
    - fb C Fi. apply from_ret. eauto with real.
    - auto.
    - fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. apply from_ret. eauto with real.
    - apply from_ret. eauto with real.
    - apply from_ret. eauto with real.
    - fb C Fi. fb C Fi. apply from_ret. eauto with real.
    - apply from_ret. eauto with real.
    - fb C Fi. destruct a as [v m']. destruct H1. apply from_ret. auto.
    - fb C Fi. fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. fb C Fi. fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. fb C Fi. apply from_ret. eauto with real.
    - fb C Fi. fb C Fi. apply from_ret. eauto with real.
  Qed.

  (** Linking into a computation that stops also stops, or it gives a
      computation that stops in the same state. *)
  Lemma transfer_z (Z : rst → Prop) c μ' : Rz K Wi c μ' → Z μ' →
    from (world J W Z) (halts J W μ') (fun n => link_comp (linkb n) (linkv n) σ m c).
  Proof.
    pose proof transfer as (_ & Ts & _ & _ & Tv & _ & Tm). intros H HZ.
    destruct H as [s v m1 x e ρ1 a μ1 μ' Hs Hv Hm1 E|m1 μ' Hm1 E]; simpl.
    - eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Ts;
        eassumption|cbv beta; intros f Hf].
      eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Tv;
        eassumption|cbv beta; intros a' Ha].
      eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Tm;
        eassumption|cbv beta; intros m' Hm']. eapply ap_halt; eauto.
    - eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Tm;
        eassumption|cbv beta; intros m' Hm']. apply from_ret.
      rewrite (R_resume_none J W m' μ') by auto. exists (Others m'). split; auto.
      constructor; auto.
  Qed.
End transfer.

(** ** Traces *)

(** The selection of a branch commutes with a function on traces. *)
Lemma sel_brs {A B} (f : trace A → trace B) (Hf : f Bot = Bot) c n (bs : brs vl shdw A) :
  sel c n (map (fun b => (fst b, f (snd b))) bs) = f (sel c n bs).
Proof. apply sel_map. auto. Qed.
Section trace.
  Context (K J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J)
    (L : K ≤ J) (IH : Fwd K).
  Context (σ : nv) (m : st) (ρ : renv) (μ : rst) (Hσ : Re J W σ ρ) (Hm : Rm J W m μ).
  Notation Wi := (Some (ρ, μ)).

  (** The same fact for a trace. The function [lf n] links into a leaf. *)
  Lemma transfer_tree {A B} (Z : rst → Prop) (P : A → Prop) (P' : B → Prop)
    (lf : nat → A → trace B) (Hf : ∀ a, P a → from (world J W Z) P' (fun n => lf n a)) :
    (∀ t, wp (world K Wi Z) P t →
      from (world J W Z) P' (fun n => link_tree (linkb n) (linkv n) σ m (lf n) t)) ∧
    (∀ bs c k, wp (world K Wi Z) P (sel c k bs) → from (world J W Z) P'
      (fun n => link_tree (linkb n) (linkv n) σ m (lf n) (sel c k bs))).
  Proof.
    pose proof (proj1 (Re_wf J W HW _ _ Hσ)) as Wσ.
    pose proof (proj1 (Rm_wf J W HW _ _ Hm)) as Wm.
    assert (wfw Wi)
      as WWi by (split; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)]).
    pose proof (chain_link σ m Wσ Wm) as C. pose proof (R_wf K Wi WWi) as Fi.
    pose proof (transfer K J W HW HE L IH σ m ρ μ Hσ Hm)
      as (_ & Ts & _ & _ & Tv & _ & Tm).
    pose proof (transfer_z K J W HW HE L IH σ m ρ μ Hσ Hm Z) as Tz.
    apply tree_mutind; simpl; auto; try tauto.
    - intros u t IHt [(c & μ1 & -> & H1 & H2)|[[Ho (r1 & H1)] H2]].
      + assert (wf_comp anyl 0 c) as Wc.
        { destruct H1 as [? ? ? ? ? ? ? ? ? A1 A2 A3|? ? A1]; simpl;
            repeat split; eapply Fi; eassumption. }
        eapply (from_bind _ (fun v => ∃ c', v = vl_sh (Ans c') ∧ Rz J W c' μ1));
          [apply (proj1 (proj2 C) (Ans c)); exact Wc| |].
        * eapply from_bind; [apply C; exact Wc|apply Tz; eauto|cbv beta].
          intros [v m'] Hv. apply from_ret. exact Hv.
        * intros v (c' & -> & Hc). apply from_halt; auto.
          exists c', μ1. auto.
      + eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Tv;
          eassumption|cbv beta; intros u' Hu'].
        apply from_demand; auto. simpl. eauto.
    - intros s bs IHb H. change (wp (world K Wi Z) P (Match s bs)) in H.
      apply wp_match in H as [[]|(c & k & (vs & H1 & H2) & H)].
      eapply from_bind; [apply C; eapply Fi; eassumption|apply from_none, Ts;
        eassumption|cbv beta; intros v Hv]. destruct (IHb _ _ H) as (n0 & E). exists n0.
          intros n Ln.
      specialize (E n Ln).
      inversion Hv as [|? ? Hs| |? vs' ? Hvs|]; subst; simpl branch.
      + apply wp_match. right. exists c, (rlen vs). split; [simpl; eauto|].
        rewrite (sel_brs (link_tree (linkb n) (linkv n) σ m (lf n))) by auto. auto.
      + rewrite (R_len J W _ _ Hvs),
          (sel_brs (link_tree (linkb n) (linkv n) σ m (lf n))) by auto. auto.
    - intros c' n' t bs IH1 IH2 c n. destruct (_ && _); auto.
  Qed.

  (** The same fact for a chain of traces. *)
  Lemma transfer_chain {A B} (Z : rst → Prop) (PA P : A → Prop) (P' : B → Prop)
    (lf : nat → A → trace B) (t : nat → trace A) :
    (∀ a, P a → from (world J W Z) P' (fun n => lf n a)) →
    chain t → (∀ n, wft anyl PA (t n)) → from (world K Wi Z) P t →
    from (world J W Z) P' (fun n => link_tree (linkb n) (linkv n) σ m (lf n) (t n)).
  Proof.
    intros Hf Ct Wt (n0 & F). specialize (F n0 (le_n _)).
    destruct (proj1 (transfer_tree Z P P' lf Hf) _ F) as (n1 & F1).
    exists (Nat.max n0 n1). intros n Ln. eapply wp_le; [|apply (F1 n); lia].
    apply (chain_link_tree PA); [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)|
      apply le_n|intros a _; apply tle_refl|apply Ct; lia|apply Wt].
  Qed.

  (** The same fact for a chain of traces with a value and a state in each leaf. *)
  Lemma transfer_tr (o : out rvl) (t : nat → trace (vl * st)) : chain t →
    (∀ n, wft anyl (pw anyl) (t n)) → from (world K Wi (ends o)) (leafo K Wi o) t →
    from (world J W (ends o)) (leafo J W o)
      (fun n => link_tr (linkb n) (linkv n) σ m (t n)).
  Proof.
    pose proof (proj1 (Re_wf J W HW _ _ Hσ)) as Wσ.
    pose proof (proj1 (Rm_wf J W HW _ _ Hm)) as Wm.
    assert (wfw Wi)
      as WWi by (split; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)]).
    pose proof (chain_link σ m Wσ Wm) as C. pose proof (R_wf K Wi WWi) as Fi.
    pose proof (transfer K J W HW HE L IH σ m ρ μ Hσ Hm)
      as (_ & _ & _ & _ & Tv & _ & Tm).
    apply (transfer_chain _ (pw anyl)). intros [v m'] H.
    destruct o as [r μ'|]; [|contradiction]. destruct H as [H1 H2]. simpl in *.
    eapply from_bind; [apply C; eapply Fi; eassumption|apply Tv; eassumption|cbv beta;
      intros v' Hv'].
    eapply from_bind; [apply C; eapply Fi; eassumption|apply Tm; eassumption|cbv beta;
      intros m'' Hm'']. apply from_ret. split; auto.
  Qed.
End trace.

(** ** The denotation *)

(** A map of the leaves before [bind]. *)
Lemma bind_tmap {A B D} g gs (h : A → B) (k : B → trace D) : ∀ t : trace A, bind
  (tmap g gs h t) k = bind (tmap g gs (fun a => a) t) (fun a => k (h a)).
Proof.
  apply (tree_mutind (fun t => bind (tmap g gs h t) k = bind (tmap g gs (fun a => a) t)
    (fun a => k (h a)))
    (fun bs => map (fun b => (fst b, bind (snd b) k))
      (map (fun b => (fst b, tmap g gs h (snd b))) bs) = map
      (fun b => (fst b, bind (snd b) (fun a => k (h a))))
      (map (fun b => (fst b, tmap g gs (fun a => a) (snd b))) bs)));
    simpl; intros; f_equal; auto. f_equal. auto.
Qed.

(** 2 equal continuations give the same trace. *)
Lemma bind_ext {A B} (k k' : A → trace B) (H : ∀ a, k a = k' a) : ∀ t : trace A, bind t
  k = bind t k'.
Proof.
  apply (tree_mutind (fun t => bind t k = bind t k')
    (fun bs => map (fun b => (fst b, bind (snd b) k)) bs = map
    (fun b => (fst b, bind (snd b) k')) bs));
    simpl; intros; f_equal; auto. f_equal. auto.
Qed.

(** The denotation of a binding, with [right_side]. *)
Lemma denote_bind n x e1 e2 : denote n (Bind x e1 e2) =
  let* (u, m1) := right_side n 1 x e1 in
    let* (v2, m2) := linkb n (nv_bd x u E0) m1 (den e2) in
  let* σ := oret (to_nv v2) in demand (vl_exp σ) (Ret (vl_exp (nv_bd x u σ), m2)).
Proof.
  unfold right_side. rewrite bind_tmap. apply (bind_ext (A := vl * st)). intros [v m].
  reflexivity.
Qed.

(** The anchor that the interpreter selects is fresh for the world. *)
Lemma frw_fresh ρ μ : wfw (Some (ρ, μ)) → frw (rfresh ρ μ) (Some (ρ, μ)).
Proof.
  intros [A1 A2]. split.
  - eapply rwf_mono_env; [apply (rwf_lt_env anyl 0 _ (rfresh ρ μ) A1); unfold rfresh;
      lia|]. simpl. intros x []. lia.
  - eapply rwf_st_mono; [apply (rwf_st_sup anyl _ _ A2 (le_n _))|]. simpl. unfold rfresh.
    intros x []. lia.
Qed.

(** The unknown environment and the unknown state are well formed. *)
Lemma wf_E0 : wf_nv anyl 0 E0. Proof. simpl. auto. Qed.
Lemma wf_M0 : wf_st anyl 0 M0. Proof. simpl. auto. Qed.
Global Hint Resolve wf_E0 wf_M0 : core.

Section den.
  Context (K J : nat) (IHd : Den K) (IHf : Fwd K) (ρ : renv) (μ : rst)
    (HW : wfw (Some (ρ, μ))) (HE : EvL J) (L : K ≤ J).
  Notation W := (Some (ρ, μ)).
  Let HE' : W = None ∨ EvL J. Proof. auto. Qed.
  Let RE : Re J W E0 ρ. Proof. repeat econstructor. Qed.
  Let RM : Rm J W M0 μ. Proof. repeat econstructor. Qed.

  (** The outcome of the right side of a binding. The interpreter replaces the
      anchor by the recursive value, or by the dead anchor. *)
  Definition right_out (o : out rvl) : out rvl :=
    match o with
    | Done r μ1 =>
      Done r (rsu_st (rnm (rsub (rfresh ρ μ) (rw_mu (rsu (rcl (rfresh ρ μ)) 0 r)))) μ1)
    | Stop μ1 => Stop (rsu_st (rnm (rrn (kap (rfresh ρ μ)))) μ1)
    end.

  (** The right side of a binding. *)
  Lemma right_fwd x e o : ev K e (rcons x (rw_an (F (rfresh ρ μ))) ρ) μ = Some o →
    from (world J W (ends (right_out o)))
      (fun p => match right_out o with
        | Done r μ1 => Rw J W (fst p) (rw_mu (rsu (rcl (rfresh ρ μ)) 0 r)) ∧
          Rm J W (snd p) μ1
        | Stop _ => False end) (fun n => right_side n 1 x e).
  Proof.
    intros E. set (ℓ := rfresh ρ μ) in *. pose proof (frw_fresh ρ μ HW) as Hℓ.
    destruct (IHf J W (nv_bd x (wvl_an (F ℓ)) E0) M0 _ _ e o HW HE' L
      ltac:(eauto with real) RM E) as (n0 & F). exists n0. intros n Ln.
    specialize (F n Ln).
    rewrite (right_side_any n ℓ) by (unfold ℓ, rfresh; lia). unfold right_side.
    eapply (wp_tmap (world J W (ends o)) (world J W (ends (right_out o))));
      [| | | |eapply wp_imp; [|exact F]]; cbv beta; [| | |intros ? []|].
    - intros u' [H1 (r1 & H2)]. split; [rewrite isopen_su; auto|]. eexists.
      apply (R_kap J W HW ℓ Hℓ). eauto.
    - intros s c k (vs & H1 & H2). exists (rsu_vls (rnm (rrn (kap ℓ))) 0 vs).
      split; [|rewrite rlen_su; auto].
      apply (proj1 (proj2 (R_kap J W HW ℓ Hℓ)) _ _ H1).
    - intros u (c & μ1 & -> & H1 & H2). exists (su_comp (Rn (kap ℓ)) 0 c),
        (rsu_st (rnm (rrn (kap ℓ))) μ1).
      split; [reflexivity|]. split; [apply (Rz_kap J W HW ℓ Hℓ); eauto; discriminate|].
      destruct o; simpl in *; [auto|]. subst. reflexivity.
    - destruct o as [r μ1|]; simpl; [|tauto].
      intros [v m] [H1 H2]. apply (R_tie J W HW ℓ v m r μ1 Hℓ H1 H2).
  Qed.
  Lemma chain_right x e : chain (fun n => right_side n 1 x e).
  Proof.
    intros n n' Ln. apply tle_tmap_all. apply tle_linkb; simpl; auto. exists e.
    reflexivity.
  Qed.

  (** A denotation is a good body. *)
  Lemma good_d e : good (den e). Proof. exists e. reflexivity. Qed.
  Local Hint Resolve good_d chain_linkb chain_denote chain_right : core.
  Let WV v r (H : Rv J W v r) : wf_vl anyl 0 v := proj1 (Rv_wf J W HW v r H).
  Let WM v r (H : Rm J W v r) : wf_st anyl 0 v := proj1 (Rm_wf J W HW v r H).
  Let WL v r (H : Rl J W v r) : wf_vls anyl 0 v := proj1 (Rl_wf J W HW v r H).
  Let WW v r (H : Rw J W v r) : wf_wvl anyl 0 v := proj1 (Rw_wf J W HW v r H).
  Let WE v r (H : Re J W v r) : wf_nv anyl 0 v := proj1 (Re_wf J W HW v r H).

  (** The statement for a denotation, for a term that is done and for a term
      that stops. *)
  Let D Z e r μ1 : ev K e ρ μ = Some (Done r μ1) →
    from (world J W Z) (leaf J W r μ1) (fun n => denote n e).
  Proof. intros E. apply from_none. eapply (IHd J ρ μ e (Done r μ1)); eauto. Qed.
  Let Dz e μ1 : ev K e ρ μ = Some (Stop μ1) →
    from (world J W (ends (Stop (A := rvl) μ1))) (fun _ => False) (fun n => denote n e).
  Proof. intros E. eapply (IHd J ρ μ e (Stop μ1)); eauto. Qed.

  (** The same statements for linking. *)
  Let Lk Z σ m ρ1 μ1 e r μ' : Re J W σ ρ1 → Rm J W m μ1 →
    ev K e ρ1 μ1 = Some (Done r μ') →
    from (world J W Z) (leaf J W r μ') (fun n => linkb n σ m (den e)).
  Proof.
    intros H1 H2 E. apply from_none. eapply (IHf J W _ _ _ _ e (Done r μ')); eauto.
  Qed.
  Let Lz σ m ρ1 μ1 e μ' : Re J W σ ρ1 → Rm J W m μ1 → ev K e ρ1 μ1 = Some (Stop μ') →
    from (world J W (ends (Stop (A := rvl) μ'))) (fun _ => False)
      (fun n => linkb n σ m (den e)).
  Proof. intros H1 H2 E. eapply (IHf J W _ _ _ _ e (Stop μ')); eauto. Qed.

  (** The fields of a constructor term. *)
  Lemma list_fwd es : ∀ m μ1 o, Rm J W m μ1 →
    evs (fun e μ => ev K e ρ μ) es μ1 = Some o →
    from (world J W (ends o)) (fun p => match o with
      | Done rs μ2 => Rl J W (fst p) rs ∧ Rm J W (snd p) μ2 | Stop _ => False end)
      (fun n => denote_list n es m).
  Proof.
    induction es as [|e es IH]; intros m μ1 o Hm; simpl.
    - intros [= <-]. apply from_ret. split; auto with real.
    - destruct (ev K e ρ μ1) as [[r1 μ3|μ3]|] eqn:E1; [| |discriminate].
      2:{ intros [= <-]. apply from_stop. eapply (Lz E0 m); eauto. }
      intros E2.
      eapply from_bind; [|eapply Lk; eauto|]; [apply (chain_linkb E0 m); eauto|].
      intros [v m1] [H1 H2]. simpl in *.
      destruct (evs _ es μ3) as [[rs' μ4|μ4]|] eqn:E3; [| |discriminate];
        injection E2 as <-; [|apply from_stop; eapply (IH m1 _ (Stop μ4)); eauto].
      eapply from_bind; [|eapply (IH m1 _ (Done rs' μ4)); eauto|].
      + intros n n' Ln. apply tle_denote_all; eauto. intros. apply tle_linkb; auto.
      + intros [vs m2] [H3 H4]. apply from_ret. split; simpl in *; auto with real.
  Qed.

  (** The branches of a match on a constructor value. *)
  Lemma sel_fwd c vs rs m μ1 o bs : Rl J W vs rs → Rm J W m μ1 →
    (let? (xs, e) := rsel c (rlen rs) bs in ev K e (rbindV xs rs ρ) μ1) = Some o →
    from (world J W (ends o)) (leafo J W o) (fun n => denote_sel n c vs m bs).
  Proof.
    intros Hv Hm. induction bs as [|c' xs e bs IH]; simpl; [discriminate|].
    rewrite (R_len J W _ _ Hv). destruct (_ && _); auto. intros E.
    eapply (IHf J W); eauto. apply R_bindV; auto.
  Qed.

  (** The branches of a match on a shadow. *)
  Lemma brs_fwd s c rs m μ1 o bs : Rs J W s (r_cstr c rs) → Rm J W m μ1 →
    (let? (xs, e) := rsel c (rlen rs) bs in ev K e (rbindV xs rs ρ) μ1) = Some o →
    from (world J W (ends o)) (leafo J W o)
      (fun n => sel c (rlen rs) (denote_brs n s m bs)).
  Proof.
    intros Hs Hm. induction bs as [|c' xs e bs IH]; simpl; [discriminate|].
    destruct (String.eqb c c' && Nat.eqb (rlen rs) (List.length xs)) eqn:B; auto.
    intros E.
    apply andb_prop in B as [B1 B]. apply Nat.eqb_eq in B.
    apply String.eqb_eq in B1 as <-. eapply (IHf J W); eauto. eapply R_bindD; eauto.
  Qed.

  (** The denotation of a term, for 1 more unit of fuel. *)
  Lemma den_step e o : ev (S K) e ρ μ = Some o →
    from (world J W (ends o)) (leafo J W o) (fun n => denote n e).
  Proof.
    (** Split a run of a subterm. When the subterm stops, the term stops. *)
    Ltac sub e ρ1 μ1 := let E := fresh "Ev" in
      destruct (ev _ e ρ1 μ1) as [[? ?|?]|] eqn:E; [| |discriminate];
      [|intros [= <-]; apply from_stop; first [eapply Dz; eauto|eapply (Lz E0); eauto]].
    destruct e; cbn [ev].
    - (* Var *) destruct (rread x ρ) as [v|] eqn:E; [|discriminate]. intros [= <-].
      cbn [denote]. assert (Rs J W (Read (Ans Init) x) v) by (repeat econstructor; auto).
      eapply (from_demand _ _ (vl_sh (Read (Ans Init) x))
        (fun _ => Ret (vl_sh (Read (Ans Init) x), M0)));
        [intros _; simpl; eauto with real|].
      apply from_ret. split; simpl; auto with real.
    - (* Fn *) intros [= <-]. apply from_ret. split; simpl; auto.
      apply (Rv_clos J W x e E0 ρ RE).
    - (* App *) cbn [denote]. sub e1 ρ μ.
      intros E2. eapply from_bind; [auto|eapply D; eauto|]. intros [f m1] [H1 H2].
      simpl in *. revert E2. sub e2 ρ μ0.
      destruct a as [|x e ρ'| |]; try discriminate. intros E3.
      eapply from_bind; [|eapply (Lk _ E0 m1); eauto|];
        [apply (chain_linkb E0 m1); eauto|].
      intros [a' m2] [H3 H4]. simpl in *. unfold app.
      inversion H1 as [|s ? Hs|? ? σ' ? Hσ| |]; subst; cbn [ap].
      + cbn [bind answer fst snd]. destruct o as [r μ'|μ'].
        * assert (Rc J W (Call s a' m2) r μ') by (econstructor; eauto using ev_mono).
          eapply (from_demand _ _ (vl_sh (Ans (Call s a' m2)))
            (fun _ => Ret (vl_sh (Ans (Call s a' m2)), st_ans (Call s a' m2))));
            [simpl; eauto with real|]. apply from_ret. split; simpl; eauto with real.
        * apply (from_halt _ _ (vl_sh (Ans (Call s a' m2)))
            (fun _ => Ret (vl_sh (Ans (Call s a' m2)), st_ans (Call s a' m2))));
            [reflexivity|]. exists (Call s a' m2), μ'. split; [|split]; simpl; auto.
          econstructor; eauto using ev_mono.
      + eapply from_bind; [apply (chain_linkb (nv_bd x (wvl_v a') σ') m2); simpl; eauto|
          eapply (IHf J W _ _ _ _ _ o); eauto with real|].
        intros [v m'] H5. destruct o; [|contradiction]. apply from_ret. exact H5.
    - (* Link *) cbn [denote]. sub e1 ρ μ.
      destruct a as [ρ1| | |]; try discriminate. intros E2.
      eapply from_bind; [auto|eapply D; eauto|]. intros [v m1] [H1 H2]. simpl in *.
      inversion H1 as [σ ? Hσ|s ? Hs| | |]; subst; simpl;
        (eapply from_demand; [simpl; eauto with real|]); eapply (IHf J W);
          eauto with real.
    - (* Mt *) intros [= <-]. apply from_ret. split; simpl; auto with real.
    - (* Bind *) cbv zeta.
      destruct (ev K e1 _ μ) as [o1|] eqn:E1; [|discriminate].
      pose proof (right_fwd _ _ _ E1) as FR.
      destruct o1 as [r1 μ1|μ1]; cbn [hide right_out] in *.
      2:{ intros [= <-]. destruct FR as (n0 & F). exists n0. intros n Ln.
        specialize (F n Ln). rewrite denote_bind, wp_bind. eapply wp_imp; [|exact F].
        simpl. tauto. }
      set (u := rw_mu (rsu (rcl (rfresh ρ μ)) 0 r1)) in *. intros E2.
      destruct (from_bind (world J W (ends o)) (fun p => Rw J W (fst p) u ∧
        Rm J W (snd p) (rsu_st (rnm (rsub (rfresh ρ μ) u)) μ1))
        (leafo J W o) (fun n => right_side n 1 x e1)
        (fun n p => let* (v2, m2) := linkb n (nv_bd x (fst p) E0) (snd p) (den e2) in
          let* σ := oret (to_nv v2) in demand (vl_exp σ)
          (Ret (vl_exp (nv_bd x (fst p) σ), m2)))) as (n0 & F).
      + auto.
      + apply from_none, FR.
      + intros [w m1] [H1 H2]. simpl in *.
        assert (Re J W (nv_bd x w E0) (rcons x u ρ)) as Hσ by eauto with real.
        destruct (ev K e2 _ _) as [[r2 μ2|μ2]|] eqn:E3; [| |discriminate].
        2:{ injection E2 as <-. apply from_stop. eapply Lz; eauto. }
        destruct r2 as [ρ2| | |]; try discriminate. injection E2 as <-.
        eapply from_bind; [apply chain_linkb; simpl; eauto|eapply Lk; eauto|].
        intros [v2 m2] [H3 H4]. simpl in *.
        inversion H3 as [σ ? Hσ'|s ? Hs| | |]; subst; simpl;
          (apply from_demand; [simpl; eauto with real|]); apply from_ret; split; simpl;
          auto with real.
      + exists n0. intros n Ln. specialize (F n Ln). rewrite denote_bind.
        rewrite wp_bind in F |- *. eapply wp_imp; [|exact F]. intros [w m1]. auto.
    - (* Cstr *) destruct (evs _ _ _) as [o1|] eqn:E; [|discriminate]. cbn [denote].
      pose proof (list_fwd _ _ _ _ RM E) as F.
      destruct o1 as [rs μ1|μ1]; intros [= <-]; [|apply from_stop, F].
      eapply from_bind; [|apply from_none, F|];
        [intros n n' Ln; apply tle_denote_all; auto; intros; apply tle_linkb; auto|].
      intros [vs m1] [H1 H2]. apply from_ret. split; simpl in *; auto with real.
    - (* Case *) cbn [denote]. sub e ρ μ.
      destruct a as [| |c rs|]; try discriminate. intros E2.
      eapply from_bind; [auto|eapply D; eauto|]. intros [v m1] [H1 H2]. simpl in *.
      inversion H1 as [|s ? Hs| |? vs ? Hvs|]; subst.
      + destruct (brs_fwd s c rs m1 μ0 o _ Hs H2 E2) as (n0 & F). exists n0.
        intros n Ln. apply wp_match. right. exists c, (rlen rs).
        split; [simpl; eauto|auto].
      + eapply sel_fwd; eauto.
    - (* Ref *) cbn [denote]. sub e ρ μ. intros [= <-].
      eapply from_bind; [auto|eapply D; eauto|]. intros [v' m1] [H1 H2]. simpl in *.
      apply from_ret. split; simpl; auto with real.
      rewrite <- (Nat.add_0_r (List.length (cells μ0))). apply R_new_at; auto.
    - (* Get *) cbn [denote]. sub e ρ μ.
      destruct a as [| | |k]; try discriminate.
      destruct (nth_error (cells μ0) k) as [v|] eqn:E2; [|discriminate]. intros [= <-].
      eapply from_bind; [auto|eapply D; eauto|]. intros [a m1] [H1 H2]. simpl in *.
      pose proof (dr_fwd J W HW HE' _ _ _ _ _ H2 H1 E2) as D'.
      unfold dr. destruct (look m1 a) as [v'|s|]; simpl; [| |contradiction].
      + apply from_ret. split; auto.
      + eapply (from_demand _ _ (vl_sh s) (fun _ => Ret (vl_sh s, m1)));
          [simpl; eauto with real|]. apply from_ret. split; simpl; auto with real.
    - (* Put *) cbn [denote]. sub e1 ρ μ.
      intros E2. eapply from_bind; [auto|eapply D; eauto|]. intros [a' m1] [H1 H2].
      simpl in *. revert E2. sub e2 ρ μ0. destruct a as [| | |k]; try discriminate.
      destruct (nth_error (cells μ1) k) as [v0|] eqn:E3; [|discriminate]. intros [= <-].
      eapply from_bind; [|eapply (Lk _ E0 m1); eauto|];
        [apply (chain_linkb E0 m1); eauto|].
      intros [v' m2] [H3 H4]. simpl in *.
      pose proof (dr_fwd J W HW HE' _ _ _ _ _ H4 H1 E3) as D'.
      assert (k < List.length (cells μ1)) by (apply nth_error_Some; congruence).
      assert (leaf J W a0 (rupd μ1 k a0) (v', st_put m2 a' v')) by (split; simpl;
        eauto with real).
      unfold dr. destruct (look m2 a') as [v1|s|]; simpl; [| |contradiction].
      + apply from_ret. auto.
      + eapply (from_demand _ _ (vl_sh s) (fun _ => Ret (v', st_put m2 a' v')));
          [simpl; eauto with real|]. apply from_ret. auto.
    - (* Flip *) intros [= <-]. apply from_ret. split; simpl; auto with real.
      rewrite <- (Nat.add_0_r (cnt μ)) at 1. constructor. econstructor. constructor.
      reflexivity.
    - (* Fork *) cbn [denote]. sub e ρ μ. intros [= <-].
      eapply from_bind; [auto|eapply D; eauto|]. intros [v' m1] [H1 H2]. simpl in *.
      apply from_ret. split; simpl; auto with real. constructor. constructor.
    - (* Yield *) cbn [denote]. destruct (nx μ) as [μ1|] eqn:E; intros [= <-].
      + assert (Rc J W (Others M0) runit μ1) by (econstructor; eauto; discriminate).
        eapply (from_demand _ _ (vl_sh (Ans (Others M0)))
          (fun _ => Ret (answer (Others M0)))); [simpl; eauto with real|].
        apply from_ret. split; simpl; eauto with real.
      + apply (from_halt _ _ (vl_sh (Ans (Others M0)))
          (fun _ => Ret (answer (Others M0)))); [reflexivity|].
        exists (Others M0), μ. split; [|split]; simpl; auto. constructor; auto.
  Qed.
End den.

(** ** A lift stands for its value in every world *)

(** The number of recursive values in a value. *)
Fixpoint rsize (v : rvl) : nat :=
  match v with
  | r_exp ρ => rsize_env ρ | r_clos _ _ ρ => rsize_env ρ | r_cstr _ vs => rsize_vls vs
  | r_ad _ => 0
  end
with rsize_env ρ := match ρ with rnil => 0 | rcons _ w ρ => rsize_w w + rsize_env ρ end
with rsize_w w :=
  match w with
  | rw_v v => rsize v | rw_mu v => S (rsize v) | rw_an _ => 0
  end
with rsize_vls vs := match vs with rvnil => 0 | rvcons v vs => rsize v + rsize_vls vs end.

(** Open keeps this number. *)
Lemma rsize_op ℓ : (∀ v k, rsize (rsu (rop ℓ) k v) = rsize v) ∧
  (∀ ρ k, rsize_env (rsu_env (rop ℓ) k ρ) = rsize_env ρ) ∧
  (∀ w k, rsize_w (rsu_w (rop ℓ) k w) = rsize_w w) ∧
    (∀ vs k, rsize_vls (rsu_vls (rop ℓ) k vs) = rsize_vls vs).
Proof.
  apply rvl_mutind; simpl; intros; auto. destruct a as [i|x]; simpl; auto.
  destruct (Nat.eqb i k); auto.
Qed.

(** A lift stands for its value in each world, for each type. *)
Lemma R_lift_n J W n : (∀ v, rsize v ≤ n → rwf anyl 0 v → Rv J W (lift v) v) ∧
  (∀ ρ, rsize_env ρ ≤ n → rwf_env anyl 0 ρ → Re J W (lift_env ρ) ρ) ∧
  (∀ w, rsize_w w ≤ n → rwf_w anyl 0 w → Rw J W (lift_w w) w) ∧
    (∀ vs, rsize_vls vs ≤ n → rwf_vls anyl 0 vs → Rl J W (lift_vls vs) vs).
Proof.
  induction n as [|n IH]; apply rvl_mutind; simpl; intros; sp; auto with real; try lia;
    try (constructor; match goal with H : _ → _ → ?G |- ?G => apply H; auto; lia end;
      fail);
    try (match goal with a : anc |- _ => destruct a; simpl in *; [lia|constructor] end).
  apply (Rw_mu J W 0). intros ℓ _. rewrite <- lift_open.
  match goal with H : ∀ v : rvl, _ ≤ n → _ |- _ => apply H end;
    [rewrite (proj1 (rsize_op ℓ)); lia|].
  eapply (rwf_su anyl anyl _ 1 0 0); [eassumption|]. intros k [i|x]; simpl; auto. intros.
  beq; simpl; auto. lia.
Qed.

(** A lift stands for its value in each world. *)
Lemma R_lift J W v : rwf anyl 0 v → Rv J W (lift v) v.
Proof. intros. eapply R_lift_n; eauto. Qed.
Lemma R_lift_env J W ρ : rwf_env anyl 0 ρ → Re J W (lift_env ρ) ρ.
Proof. intros. eapply R_lift_n; eauto. Qed.

(** The state after [n] choices. *)
Lemma R_flips J W ω n : Rm J W (flips n (st_mt ω)) (mk [] n ω [] None).
Proof. induction n; simpl; [constructor|]. apply (Rm_flip J W _ _ IHn). Qed.
(** The state with the cells [cs]. *)
Lemma R_cells J W n ω fs μ1 : ∀ cs cs0 m, Forall (rwf anyl 0) cs →
  Rm J W m (mk cs0 n ω fs μ1) →
  Rm J W (fold_left st_ref (map lift cs) m) (mk (cs0 ++ cs) n ω fs μ1).
Proof.
  induction cs as [|v cs IH]; intros cs0 m Hf H; simpl; [rewrite app_nil_r; auto|].
  inversion Hf; subst.
  change (v :: cs) with ([v] ++ cs). rewrite app_assoc. apply IH; auto.
  apply (Rm_ref J W _ _ _ _ H). apply R_lift; auto.
Qed.
(** The state with the threads [fs]. *)
Lemma R_forks J W n ω cs μ1 : ∀ fs fs0 m, Forall (rwf anyl 0) fs →
  Rm J W m (mk cs n ω fs0 μ1) →
  Rm J W (fold_left st_fork (map lift fs) m) (mk cs n ω (fs0 ++ fs) μ1).
Proof.
  induction fs as [|v fs IH]; intros fs0 m Hf H; simpl; [rewrite app_nil_r; auto|].
  inversion Hf; subst.
  change (v :: fs) with ([v] ++ fs). rewrite app_assoc. apply IH; auto.
  apply (Rm_fork J W _ _ _ _ H). apply R_lift; auto.
Qed.

(** The lift of a state stands for this state in each world. *)
Lemma R_lift_st J W μ : rwf_st anyl μ → Rm J W (lift_st μ) μ.
Proof.
  assert (∀ cs n ω fs, Forall (rwf anyl 0) cs → Forall (rwf anyl 0) fs →
    Rm J W (fold_left st_fork (map lift fs)
      (fold_left st_ref (map lift cs) (flips n (st_mt ω)))) (mk cs n ω fs None)) as H.
  { intros cs n ω fs H1 H2. apply (R_forks J W n ω cs None fs []); auto.
    apply (R_cells J W n ω [] None cs []); auto. apply R_flips. }
  induction μ as [cs n ω fs|cs n ω fs μ IH] using rst_ind1; intros (H1 & H2 & H3);
    [apply H; auto|]. apply (Rm_next J W _ _ (mk cs n ω fs None) μ); auto.
Qed.

(** ** The theorem *)

(** Evaluation respects the lift when the forward direction holds at the same
    fuel. The proof links the common lift in the empty world. *)
Lemma EvL_of K : Fwd K → EvL K.
Proof.
  intros H e e' ρ ρ' μ μ' o o' Ed Eρ Eμ W1 W2 W3 W4 E E'.
  destruct (H K None (lift_env ρ) (lift_st μ) ρ μ e o I (or_introl eq_refl) (le_n _)
    (R_lift_env _ _ _ W1) (R_lift_st _ _ _ W3) E) as (n & F).
  destruct (H K None (lift_env ρ') (lift_st μ') ρ' μ' e' o' I (or_introl eq_refl)
    (le_n _) (R_lift_env _ _ _ W2) (R_lift_st _ _ _ W4) E') as (n' & F').
  specialize (F (Nat.max n n') ltac:(lia)). specialize (F' (Nat.max n n') ltac:(lia)).
  rewrite <- Ed, <- Eρ, <- (meq_lift _ _ Eμ) in F'.
  destruct (R_empty K) as (_ & _ & _ & _ & Rve & _).
  destruct (R_det K None I (or_introl eq_refl)) as (_ & _ & _ & _ & _ & _ & Dm).
  apply wp_empty in F as [(p & E1 & A)|(m & μ1 & t & E1 & A1 & _ & A2)];
    apply wp_empty in F' as [(p' & E2 & B)|(m' & μ1' & t' & E2 & B1 & _ & B2)];
    rewrite E1 in E2; try discriminate.
  - injection E2 as <-. destruct o as [r μ1|], o' as [r' μ1'|]; try contradiction.
    destruct A as [A1 A2], B as [B1 B2].
    split; [rewrite <- (Rve _ _ A1), <- (Rve _ _ B1); auto|eapply Dm; eauto].
  - injection E2 as <- <-. destruct o, o'; simpl in A2, B2; try contradiction. subst.
    eapply Dm; eauto.
Qed.

(** The forward direction, for linking and for a denotation. *)
Theorem forward k : Fwd k ∧ Den k.
Proof.
  induction k as [|k [IHf IHd]]; [split; intros J; intros; discriminate|].
  assert (Den (S k)) as D by (intros J ρ μ e o HW HE L E; eapply den_step; eauto; lia).
  split; auto.
  intros J W σ m ρ μ e o HW HE L Hσ Hm E. apply from_S.
  assert (wfw (Some (ρ, μ)))
    as WWi by (split; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)]).
  apply (transfer_tr k J W HW HE ltac:(lia) IHf σ m ρ μ Hσ Hm o (fun n => denote n e));
    [apply chain_denote|intros n; apply wf_denote; exact I|].
  exact (D k ρ μ e o WWi (EvL_of k IHf) (le_n _) E).
Qed.

(** Evaluation respects the lift. *)
Lemma ev_lift k : EvL k. Proof. apply EvL_of, forward. Qed.
