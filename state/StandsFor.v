(** * What a value stands for in a world

    This file defines the relation between the semantics and the interpreter.
    A world is an environment and a state of the interpreter. In a world, each
    unknown value stands for at most 1 value of the interpreter.

    ** Main definitions

    - [Rv J W v r]: the value [v] stands for the value [r] in the world [W].
    - [Rm J W m μ]: the state [m] stands for the state [μ] in the world [W].
    - [Rc], [Rs], [Re], [Rw], [Rl]: the same relation for the other types of
      the domain.
    - [Rz J W c μ]: the computation [c] stops a thread at the state [μ].
    - [rdone], [rstop]: the 2 values of the computation [Turn c].
    - [view]: a state of the interpreter after the lift.
    - [lift]: put the denotation of a term in the place of the term of each
      closure.

    ** Main results

    - [R_mono]: more fuel for the calls keeps the relation.
    - [R_su]: a replacement of anchors on the 2 sides keeps the relation.
    - [R_empty]: in the empty world, a value stands for [r] only when it is
      [lift r].

    ** Notes

    - The relation has 1 rule for each shadow. The rule says how the
      interpreter computes the value. For a call, it runs the interpreter.
    - The rule for a yield needs a world that is not empty. In the empty world
      no shadow has a value, so a trace without unknowns has no guard that
      passes.
    - A term can demand a shadow that stands for no value. Then the term has
      no value in this world. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Equiv.
Import ListNotations.

(** The outcome of a turn in the interpreter. It is the value and the state that the
    computation [Turn c] stands for. *)
Definition rdone : rvl := r_cstr "done"%string rvnil.
Definition rstop : rvl := r_cstr "stop"%string rvnil.
Definition rvoid : rst := mk [] 0 (fun _ => false) [] None.

Section real.
  (** A world is an environment and a state of the interpreter, or it is empty.
      In the empty world no unknown stands for a value. [J] bounds the fuel of each call.
      *)
  Context (J : nat) (W : option (renv * rst)).
  (** The relation "stands for", for each type of the domain. *)
  Inductive Rc : comp → rvl → rst → Prop :=
    | Rc_init ρ0 μ0 : W = Some (ρ0, μ0) → Rc Init (r_exp ρ0) μ0
    | Rc_call s v m x e ρ a μ r μ' : Rs s (r_clos x e ρ) → Rv v a → Rm m μ →
        ev J e (rcons x (rw_v a) ρ) μ = Some (Done r μ') → Rc (Call s v m) r μ'
    | Rc_others m μ μ' : W ≠ None → Rm m μ → nx μ = Some μ' → Rc (Others m) runit μ'
    | Rc_done c r μ : Rc c r μ → Rc (Turn c) rdone rvoid
    | Rc_stop c μ : W ≠ None → Rz c μ → Rc (Turn c) rstop μ
  with Rs : shdw → rvl → Prop :=
    | Rs_ans c r μ : Rc c r μ → Rs (Ans c) r
    | Rs_read s x ρ r : Rs s (r_exp ρ) → rread x ρ = Some r → Rs (Read s x) r
    | Rs_dstr s c i vs r : Rs s (r_cstr c vs) → rnth i vs = Some r → Rs (Dstr s c i) r
    | Rs_deref m a μ k r : W ≠ None → Rm m μ → Rv a (r_ad k) →
      nth_error (cells μ) k = Some r → Rs (Deref m a) r
    | Rs_new c k r μ : Rc c r μ → Rs (New c k) (r_ad (List.length (cells μ) + k))
    | Rs_pick c k r μ : Rc c r μ → Rs (Pick c k) (rbool (orc μ (cnt μ + k)))
  with Re : nv → renv → Prop :=
    | Re_mt : Re nv_mt rnil
    | Re_sh s ρ : Rs s (r_exp ρ) → Re (nv_sh s) ρ
    | Re_bd x w w' σ ρ : Rw w w' → Re σ ρ → Re (nv_bd x w σ) (rcons x w' ρ)
  with Rw : wvl → rwvl → Prop :=
    | Rw_v v r : Rv v r → Rw (wvl_v v) (rw_v r)
    | Rw_mu N v r : (∀ ℓ, N ≤ ℓ → Rv (su_vl (op ℓ) 0 v) (rsu (rop ℓ) 0 r)) →
      Rw (wvl_mu v) (rw_mu r)
    | Rw_an ℓ : Rw (wvl_an (F ℓ)) (rw_an (F ℓ))
  with Rv : vl → rvl → Prop :=
    | Rv_exp σ ρ : Re σ ρ → Rv (vl_exp σ) (r_exp ρ)
    | Rv_sh s r : Rs s r → Rv (vl_sh s) r
    | Rv_clos x e σ ρ : Re σ ρ → Rv (vl_clos x (den e) σ) (r_clos x e ρ)
    | Rv_cstr c vs rs : Rl vs rs → Rv (vl_cstr c vs) (r_cstr c rs)
    | Rv_ad k : Rv (vl_ad k) (r_ad k)
  with Rl : vls → rvls → Prop :=
    | Rl_nil : Rl vnil rvnil
    | Rl_cons v vs r rs : Rv v r → Rl vs rs → Rl (vcons v vs) (rvcons r rs)
  with Rm : st → rst → Prop :=
    | Rm_mt ω : Rm (st_mt ω) (mk [] 0 ω [] None)
    | Rm_ans c r μ : Rc c r μ → Rm (st_ans c) μ
    | Rm_ref m v μ r : Rm m μ → Rv v r → Rm (st_ref m v) (ralloc μ r)
    | Rm_put m a v μ k r : Rm m μ → Rv a (r_ad k) → k < List.length (cells μ) → Rv v r →
      Rm (st_put m a v) (rupd μ k r)
    | Rm_flip m μ : Rm m μ → Rm (st_flip m) (rflip μ)
    | Rm_fork m v μ r : Rm m μ → Rv v r → Rm (st_fork m v) (rfork μ r)
    | Rm_next m m1 μ μ1 : Rm m μ → Rm m1 μ1 → Rm (st_next m m1) (rnext μ μ1)
  (** The computation [c] stops at a yield that has no answer, in the state [μ]. *)
  with Rz : comp → rst → Prop :=
    | Rz_call s v m x e ρ a μ μ' : Rs s (r_clos x e ρ) → Rv v a → Rm m μ →
        ev J e (rcons x (rw_v a) ρ) μ = Some (Stop μ') → Rz (Call s v m) μ'
    | Rz_others m μ : Rm m μ → nx μ = None → Rz (Others m) μ.
End real.
Scheme Rc_i := Minimality for Rc Sort Prop with Rs_i := Minimality for Rs Sort Prop
  with Re_i := Minimality for Re Sort Prop with Rw_i := Minimality for Rw Sort Prop
  with Rv_i := Minimality for Rv Sort Prop with Rl_i := Minimality for Rl Sort Prop
  with Rm_i := Minimality for Rm Sort Prop with Rz_i := Minimality for Rz Sort Prop.
Combined Scheme R_mutind from Rc_i, Rs_i, Re_i, Rw_i, Rv_i, Rl_i, Rm_i,
  Rz_i.
Create HintDb real. Global Hint Constructors Rc Rs Re Rw Rv Rl Rm Rz : real.

(** ** Fuel *)

(** More fuel for the calls keeps the relation. *)
Lemma R_mono J J' W (L : J ≤ J') :
  (∀ c r μ, Rc J W c r μ → Rc J' W c r μ) ∧ (∀ s r, Rs J W s r → Rs J' W s r) ∧
    (∀ σ ρ, Re J W σ ρ → Re J' W σ ρ) ∧
  (∀ w r, Rw J W w r → Rw J' W w r) ∧ (∀ v r, Rv J W v r → Rv J' W v r) ∧
    (∀ vs r, Rl J W vs r → Rl J' W vs r) ∧ (∀ m μ, Rm J W m μ → Rm J' W m μ) ∧
  (∀ c μ, Rz J W c μ → Rz J' W c μ).
Proof.
  apply R_mutind; intros; eauto with real; econstructor; eauto; eapply ev_mono; eauto.
Qed.
Lemma Rz_mono J J' W c μ : J ≤ J' → Rz J W c μ → Rz J' W c μ.
Proof. intros L. apply R_mono, L. Qed.

(** ** Well-formed values *)

(** The environment and the state of the world are well formed. *)
Definition wfw (W : option (renv * rst)) : Prop :=
  match W with
  | Some (ρ, μ) => rwf_env anyl 0 ρ ∧ rwf_st anyl μ | None => True
  end.
Section wf.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W).
  (** The body of a recursive value is well formed when it is well formed after
      open. *)
  Lemma wf_open_inv ℓ v : wf_vl anyl 0 (su_vl (op ℓ) 0 v) → wf_vl anyl 1 v.
  Proof.
    intros H. eapply (wf_su_inv_vl _ _ _ 1 0 0); [exact H|]. intros k [i|x]; simpl; auto.
    rewrite !Nat.add_0_r. beq; simpl; lia.
  Qed.
  Lemma rwf_open_inv ℓ v : rwf anyl 0 (rsu (rop ℓ) 0 v) → rwf anyl 1 v.
  Proof.
    intros H. eapply (rwf_su_inv _ _ _ 1 0 0); [exact H|]. intros k [i|x]; simpl; auto.
    rewrite !Nat.add_0_r. beq; simpl; lia.
  Qed.

  (** The 2 sides of the relation are well formed. *)
  Lemma R_wf :
    (∀ c r μ, Rc J W c r μ → wf_comp anyl 0 c ∧ rwf anyl 0 r ∧ rwf_st anyl μ) ∧
      (∀ s r, Rs J W s r → wf_shdw anyl 0 s ∧ rwf anyl 0 r) ∧
    (∀ σ ρ, Re J W σ ρ → wf_nv anyl 0 σ ∧ rwf_env anyl 0 ρ) ∧
      (∀ w r, Rw J W w r → wf_wvl anyl 0 w ∧ rwf_w anyl 0 r) ∧
    (∀ v r, Rv J W v r → wf_vl anyl 0 v ∧ rwf anyl 0 r) ∧
      (∀ vs r, Rl J W vs r → wf_vls anyl 0 vs ∧ rwf_vls anyl 0 r) ∧
    (∀ m μ, Rm J W m μ → wf_st anyl 0 m ∧ rwf_st anyl μ) ∧
      (∀ c μ, Rz J W c μ → wf_comp anyl 0 c ∧ rwf_st anyl μ).
  Proof.
    apply R_mutind; try (intros; sp; [simpl; auto|first [apply rwf_alloc|
      apply rwf_upd|apply rwf_flip|apply rwf_fork|apply rwf_next]; auto]; fail);
      simpl; intros; sp; auto; try exact I.
    - subst W. apply HW.
    - subst W. apply HW.
    - eapply ev_wf in H5 as [? ?]; [| |eauto]; simpl; eauto.
    - eapply ev_wf in H5 as [? ?]; [| |eauto]; simpl; eauto.
    - eapply rwf_nx; eauto.
    - eapply rwf_read; eauto.
    - eapply rwf_nth; eauto.
    - eapply rwf_cell; eauto.
    - eapply wf_open_inv. apply (H0 N (le_n _)).
    - eapply rwf_open_inv. apply (H0 N (le_n _)).
    - exists e. reflexivity.
    - apply ev_wfo with (Q := anyl) in H5; simpl; auto. simpl in H5.
      eapply rwf_st_mono; [exact H5|]. intros. exact I.
  Qed.
End wf.

(** ** Renaming, and replacement of an anchor by a recursive value *)

(** The function [h] keeps the names of the world. *)
Definition fixes (h : loc → rwvl) (W : option (renv * rst)) : Prop :=
  match W with
  | Some (ρ, μ) => rsu_env (rnm h) 0 ρ = ρ ∧ rsu_st (rnm h) μ = μ | None => True
  end.
Section su.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W).
  Context (g : loc → wvl) (h : loc → rwvl) (B : nat).
  Context (Hgh : ∀ ℓ, Rw J W (g ℓ) (h ℓ)) (H0h : h 0 = rw_an (F 0)).
  Context (Hg : ∀ ℓ, B ≤ ℓ → g ℓ = wvl_an (F ℓ)) (Hh : ∀ ℓ, B ≤ ℓ → h ℓ = rw_an (F ℓ)).
  Context (Hw : fixes h W).
  Let gl : lc g.
  Proof. intros ℓ.
  exact (proj1 (proj1 (proj2 (proj2 (proj2 (R_wf J W HW)))) _ _ (Hgh ℓ))). Qed.
  Let hl : rlc h.
  Proof. intros ℓ.
  exact (proj2 (proj1 (proj2 (proj2 (proj2 (R_wf J W HW)))) _ _ (Hgh ℓ))). Qed.

  (** Open commutes with a replacement that keeps the name [ℓ]. *)
  Lemma op_nm ℓ v : g ℓ = wvl_an (F ℓ) → wf_vl anyl 1 v →
    su_vl (op ℓ) 0 (su_vl (nm g) 1 v) = su_vl (nm g) 0 (su_vl (op ℓ) 0 v).
  Proof.
    intros E H. rewrite (nm_depth_vl g 1 0), !su_su_vl.
    eapply (su_ext_vl anyl _ _ 1 0 0); [exact H|]. intros k [i|x] Hx; simpl in *; auto.
    - beq; simpl; auto.
    - eapply (su_id_wvl anyl _ 0); [apply gl|]. intros k' [i|y] Hi; simpl in *; auto.
      beq; auto. lia.
  Qed.
  Lemma rop_nm ℓ v : h ℓ = rw_an (F ℓ) → rwf anyl 1 v →
    rsu (rop ℓ) 0 (rsu (rnm h) 1 v) = rsu (rnm h) 0 (rsu (rop ℓ) 0 v).
  Proof.
    intros E H. rewrite (rnm_depth h 1 0), !rsu_su.
    eapply (rsu_ext anyl _ _ 1 0 0); [exact H|]. intros k [i|x] Hx; simpl in *; auto.
    - beq; simpl; auto.
    - eapply (rsu_id_w anyl _ 0); [apply hl|]. intros k' [i|y] Hi; simpl in *; auto.
      beq; auto. lia.
  Qed.

  (** A replacement of anchors on the 2 sides keeps the relation. The functions
      [g] and [h] must give related weak values. They must also keep the names
      of the world, each large name and the dead anchor. *)
  Lemma R_su :
    (∀ c r μ, Rc J W c r μ →
      Rc J W (su_comp (nm g) 0 c) (rsu (rnm h) 0 r) (rsu_st (rnm h) μ)) ∧
    (∀ s r, Rs J W s r → Rs J W (su_shdw (nm g) 0 s) (rsu (rnm h) 0 r)) ∧
    (∀ σ ρ, Re J W σ ρ → Re J W (su_nv (nm g) 0 σ) (rsu_env (rnm h) 0 ρ)) ∧
    (∀ w r, Rw J W w r → Rw J W (su_wvl (nm g) 0 w) (rsu_w (rnm h) 0 r)) ∧
    (∀ v r, Rv J W v r → Rv J W (su_vl (nm g) 0 v) (rsu (rnm h) 0 r)) ∧
    (∀ vs r, Rl J W vs r → Rl J W (su_vls (nm g) 0 vs) (rsu_vls (rnm h) 0 r)) ∧
    (∀ m μ, Rm J W m μ → Rm J W (su_st (nm g) 0 m) (rsu_st (rnm h) μ)) ∧
    (∀ c μ, Rz J W c μ → Rz J W (su_comp (nm g) 0 c) (rsu_st (rnm h) μ)).
  Proof.
    pose proof (R_wf J W HW) as (Wc & Ws & We & Ww & Wv & Wl & Wm & Wz).
    apply R_mutind; simpl; intros; eauto with real.
    - subst W. destruct Hw as [E1 E2]. rewrite E1, E2. constructor. auto.
    - econstructor; eauto. pose proof (ev_su J h e (rcons x (rw_v a) ρ) μ hl) as E.
      rewrite H5 in E. apply E; simpl.
      + split; [eapply Wv; eauto|]. apply Ws in H. simpl in H. tauto.
      + eapply Wm; eauto.
    - econstructor; eauto. rewrite rsu_nx, H2. reflexivity.
    - econstructor; eauto. apply Ws in H as [_ H]. simpl in H.
      pose proof (rread_su h x ρ hl H) as E. rewrite H1 in E. exact E.
    - econstructor; eauto. rewrite rnth_su, H1. reflexivity.
    - econstructor; eauto. rewrite rsu_cells, nth_error_map, H4. reflexivity.
    - pose proof (Rs_new J W _ k _ _ H0) as E. rewrite rsu_cells, length_map in E.
      exact E.
    - pose proof (Rs_pick J W _ k _ _ H0) as E. rewrite rsu_orc, rsu_cnt in E. exact E.
    - assert (Rw J W (wvl_mu v) (rw_mu r)) as R by (econstructor; eauto).
      apply Ww in R as [R1 R2]. simpl in *.
      apply (Rw_mu _ _ (Nat.max N B)). intros ℓ L.
      rewrite op_nm by (try (apply Hg; lia); auto).
      rewrite rop_nm by (try (apply Hh; lia); auto). apply H0. lia.
    - pose proof (Rm_ref J W _ _ _ _ H0 H2) as E. rewrite <- rsu_alloc in E. exact E.
    - assert (k < List.length (cells (rsu_st (rnm h) μ))) as L
        by (rewrite rsu_cells, length_map; auto).
      pose proof (Rm_put J W _ _ _ _ _ _ H0 H2 L H5) as E. rewrite <- rsu_upd in E.
      exact E.
    - pose proof (Rm_flip J W _ _ H0) as E. rewrite <- rsu_flip in E. exact E.
    - pose proof (Rm_fork J W _ _ _ _ H0 H2) as E. rewrite <- rsu_fork in E. exact E.
    - pose proof (Rm_next J W _ _ _ _ H0 H2) as E. rewrite <- rsu_next in E. exact E.
    - econstructor; eauto. pose proof (ev_su J h e (rcons x (rw_v a) ρ) μ hl) as E.
      rewrite H5 in E. apply E; auto; [|eapply Wm; eauto].
      split; [eapply Wv; eauto|]. apply Ws in H. simpl in H. tauto.
    - constructor; auto. rewrite rsu_nx, H1. reflexivity.
  Qed.
End su.

(** ** Lifted values *)

(** Put the denotation of a term in the place of the term of each closure. *)
Fixpoint lift (v : rvl) : vl :=
  match v with
  | r_exp ρ => vl_exp (lift_env ρ) | r_clos x e ρ => vl_clos x (den e) (lift_env ρ)
  | r_cstr c vs => vl_cstr c (lift_vls vs) | r_ad k => vl_ad k
  end
with lift_env ρ :=
  match ρ with
  | rnil => nv_mt | rcons x w ρ => nv_bd x (lift_w w) (lift_env ρ)
  end
with lift_w w :=
  match w with
  | rw_v v => wvl_v (lift v) | rw_mu v => wvl_mu (lift v) | rw_an a => wvl_an a
  end
with lift_vls vs :=
  match vs with
  | rvnil => vnil | rvcons v vs => vcons (lift v) (lift_vls vs)
  end.

(** The state after [n] choices. *)
Fixpoint flips (n : nat) (m : st) : st :=
  match n with
  | 0 => m | S n => st_flip (flips n m)
  end.

(** A view of a state without unknowns. It has the parts of a state of the
    interpreter, with a denotation in the place of each term. *)
Inductive view := vw (cs : list vl) (n : nat) (ω : nat → bool) (fs : list vl)
  (m1 : option view).

(** The cells of a view. *)
Definition vcells (s : view) : list vl := let (cs, _, _, _, _) := s in cs.

(** The view of a state of the interpreter. *)
Fixpoint view_of (μ : rst) : view :=
  match μ with
  | mk cs n ω fs μ1 => vw (map lift cs) n ω (map lift fs)
      match μ1 with Some μ1 => Some (view_of μ1) | None => None end
  end.

(** A state with the view [s]. *)
Fixpoint stof (s : view) : st :=
  match s with
  | vw cs n ω fs m1 =>
    let m := fold_left st_fork fs (fold_left st_ref cs (flips n (st_mt ω))) in
    match m1 with Some m1 => st_next m (stof m1) | None => m end
  end.

(** The lift of a state of the interpreter. *)
Definition lift_st (μ : rst) : st := stof (view_of μ).

(** The lift commutes with a replacement. *)
Lemma lift_su (g : nat → anc → wvl) (g' : nat → anc → rwvl)
  (E : ∀ k a, lift_w (g' k a) = g k a) :
  (∀ X k, lift (rsu g' k X) = su_vl g k (lift X)) ∧
    (∀ X k, lift_env (rsu_env g' k X) = su_nv g k (lift_env X)) ∧
  (∀ X k, lift_w (rsu_w g' k X) = su_wvl g k (lift_w X)) ∧
    (∀ X k, lift_vls (rsu_vls g' k X) = su_vls g k (lift_vls X)).
Proof. apply rvl_mutind; simpl; intros; f_equal; auto. Qed.
(** The lift commutes with open and close. *)
Lemma lift_open ℓ r : lift (rsu (rop ℓ) 0 r) = su_vl (op ℓ) 0 (lift r).
Proof. apply lift_su. intros k [i|x]; simpl; auto. beq; auto. Qed.
Lemma lift_close ℓ r : lift (rsu (rcl ℓ) 0 r) = su_vl (cl ℓ) 0 (lift r).
Proof. apply lift_su. intros k [i|x]; simpl; auto. beq; auto. Qed.
(** The lift of a well-formed value is well formed. *)
Lemma wf_lift Q : (∀ X k, rwf Q k X → wf_vl Q k (lift X)) ∧
  (∀ X k, rwf_env Q k X → wf_nv Q k (lift_env X)) ∧
  (∀ X k, rwf_w Q k X → wf_wvl Q k (lift_w X)) ∧
    (∀ X k, rwf_vls Q k X → wf_vls Q k (lift_vls X)).
Proof. apply rvl_mutind; simpl; intros; sp; auto. exists e. reflexivity. Qed.
(** Close after open gives the same value, when the name is fresh. *)
Lemma cl_op ℓ v : wf_vl (fun x => x ≠ ℓ) 1 v → su_vl (cl ℓ) 0 (su_vl (op ℓ) 0 v) = v.
Proof.
  intros H. rewrite su_su_vl. eapply (su_id_vl _ _ 1 0); [exact H|].
  intros k [i|x] Hx; simpl in *; rewrite ?Nat.add_0_r.
  - beq; simpl; auto. rewrite Nat.eqb_refl. auto.
  - beq; auto. contradiction.
Qed.
Lemma rcl_op ℓ v : rwf (fun x => x ≠ ℓ) 1 v → rsu (rcl ℓ) 0 (rsu (rop ℓ) 0 v) = v.
Proof.
  intros H. rewrite rsu_su. eapply (rsu_id _ _ 1 0); [exact H|].
  intros k [i|x] Hx; simpl in *; rewrite ?Nat.add_0_r.
  - beq; simpl; auto. rewrite Nat.eqb_refl. auto.
  - beq; auto. contradiction.
Qed.

(** In the empty world no shadow stands for a value. Thus a value stands for
    [r] only when it is [lift r]. *)
Lemma R_empty J : (∀ c r μ, Rc J None c r μ → False) ∧ (∀ s r, Rs J None s r → False) ∧
  (∀ σ ρ, Re J None σ ρ → σ = lift_env ρ) ∧
  (∀ w r, Rw J None w r → w = lift_w r) ∧ (∀ v r, Rv J None v r → v = lift r) ∧
    (∀ vs r, Rl J None vs r → vs = lift_vls r) ∧ (∀ m μ, Rm J None m μ → True) ∧
  (∀ c μ, Rz J None c μ → True).
Proof.
  pose proof (R_wf J None I) as (_ & _ & _ & Ww & _).
  apply R_mutind; simpl; intros; try contradiction; try (f_equal; auto; fail); auto;
    try discriminate.
  assert (Rw J None (wvl_mu v) (rw_mu r)) as R by (econstructor; eauto).
  apply Ww in R as [R1 R2]. simpl in *. f_equal.
  set (ℓ := S (Nat.max N (Nat.max (sup_vl v) (rsup r)))).
  specialize (H0 ℓ ltac:(unfold ℓ; lia)). apply (f_equal (su_vl (cl ℓ) 0)) in H0.
  rewrite lift_open, !cl_op in H0; auto.
  - apply wf_lift. eapply rwf_mono; [apply (rwf_lt anyl 1 r ℓ R2); unfold ℓ; lia|]. simpl.
    intros x []. lia.
  - eapply wf_mono_vl; [apply (wf_lt_vl anyl 1 v ℓ R1); unfold ℓ; lia|]. simpl.
    intros x []. lia.
Qed.
