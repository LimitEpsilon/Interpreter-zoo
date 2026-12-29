(** * Inference of the inputs to link with

    A summary can start from the inputs [(σ, m)], and not from the unknown inputs. For
    example, [m] can say that a file is open. The term must run in the inputs [(σ1, m1)]
    of a caller. This file finds inputs [σ0] such that the linking of [(σ0, m1)] into
    [(σ, m)] covers [(σ1, m1)]. Then the caller links [(σ0, m1)] into the summary, and the
    analysis does not read the term again.

    ** Main definitions

    - [path σ s]: the value of a path of names that starts at [Init].
    - [content m a]: the possible contents of a cell, with their conditions.
    - [mt_vl], [mt_nv], [mt_st]: match the inputs of the summary with the inputs of the
      caller. A name of the summary without a value gets the value of the caller.
    - [abduce σ m σ1 m1]: the solutions. Each solution has the missing conditions and the
      environment [σ0].
    - [abduce_pre]: the conditions that the caller must ask from its own callers.

    ** Main results

    - [R_exact]: a value without closures stands for at most 1 value.
    - [abduce_covers]: the linking of a solution into the inputs of the summary covers the
      inputs of the caller, when the missing conditions are true.
    - [abduce_ok]: the summary after the linking is sound for the caller.
    - [abduce_pre_ok]: each condition list of [abduce_pre] is sufficient.

    ** Notes

    - The search needs no frame. The start state of the summary is [Init] with writes, and
      a write tells that the cell has this value. A write of the value that a cell already
      has does not change the state. So the state to link with is the full state [m1].
    - No theorem tells that the search finds each solution. The search has no solution
      when the inputs of the summary have a closure or the result of an unknown call.
    - A name of the summary can stand for each value of the caller, also for a closure or
      for the environment of a library. A comparison of 2 closures has no solution.
    - The names in a recursive binding of the caller have no value in [path]. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From State Require PreemptRel.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases Precond.
Import ListNotations.
Local Open Scope list_scope.

(** ** Values with 1 meaning *)

(** A value that is equal to itself in the test [same_vl] has no closure and no top value.
    It stands for at most 1 value of the interpreter. *)
Lemma R_exact J W :
  (∀ c r μ, Rc J W c r μ → same_comp c c = true → ∀ r' μ', Rc J W c r' μ' →
    r = r' ∧ μ = μ') ∧
  (∀ s r, Rs J W s r → same_shdw s s = true → ∀ r', Rs J W s r' → r = r') ∧
  (∀ σ ρ, Re J W σ ρ → same_nv σ σ = true → ∀ ρ', Re J W σ ρ' → ρ = ρ') ∧
  (∀ w r, Rw J W w r → True) ∧
  (∀ v r, Rv J W v r → same_vl v v = true → ∀ r', Rv J W v r' → r = r') ∧
  (∀ vs r, Rl J W vs r → same_vls vs vs = true → ∀ r', Rl J W vs r' → r = r') ∧
  (∀ m μ, Rm J W m μ → same_st m m = true → ∀ μ', Rm J W m μ' → μ = μ').
Proof.
  apply R_mutind; intros; auto; simpl in *; try discriminate;
    repeat match goal with H : (_ && _)%bool = true |- _ =>
      apply andb_prop in H as [? ?] end;
    match goal with H : _ |- _ = _ => inversion H; subst
      | H : Rc _ _ _ _ _ |- _ ∧ _ => inversion H; subst end;
    repeat match goal with
      | IH : ?X = true → _, K : ?X = true |- _ => specialize (IH K)
      | IH : ∀ r, Rs J W ?s r → _ = r, K : Rs J W ?s _ |- _ =>
          pose proof (IH _ K); clear IH; subst
      | IH : ∀ r, Rv J W ?s r → _ = r, K : Rv J W ?s _ |- _ =>
          pose proof (IH _ K); clear IH; subst
      | IH : ∀ r, Re J W ?s r → _ = r, K : Re J W ?s _ |- _ =>
          pose proof (IH _ K); clear IH; subst
      | IH : ∀ r, Rl J W ?s r → _ = r, K : Rl J W ?s _ |- _ =>
          pose proof (IH _ K); clear IH; subst
      | IH : ∀ r, Rm J W ?s r → _ = r, K : Rm J W ?s _ |- _ =>
          pose proof (IH _ K); clear IH; subst
      | IH : ∀ r m, Rc J W ?s r m → _, K : Rc J W ?s _ _ |- _ =>
          destruct (IH _ _ K); clear IH; subst
    end; try (split; congruence); try congruence.
Qed.

(** ** The search *)

(** The value of the name [x] in the environment [σ]. *)
Fixpoint find (x : var) (σ : nv) : option vl :=
  match σ with
  | nv_mt => None | nv_sh s => Some (vl_sh (Read s x))
  | nv_bd y w σ => if String.eqb x y then match w with wvl_v v => Some v | _ => None end
    else find x σ
  end.
(** The environment [σ] is a list of bindings without the name [x]. *)
Fixpoint unbound (x : var) (σ : nv) : bool :=
  match σ with
  | nv_mt => true | nv_sh _ => false
  | nv_bd y _ σ => negb (String.eqb x y) && unbound x σ
  end.
(** The value of a path of names from [Init], when the environment [σ] is the answer of
    [Init]. *)
Fixpoint path (σ : nv) (s : shdw) : option vl :=
  match s with
  | Read (Ans Init) x => find x σ
  | Read s x => match path σ s with
    | Some v => match to_nv v with Some σ1 => find x σ1 | None => None end
    | None => None end
  | _ => None
  end.
(** The value can be an address. *)
Definition is_adr (v : vl) : bool :=
  match v with vl_sh _ | vl_ad _ => true | _ => false end.
(** The conditions under which the addresses [a] and [b] are equal or different. *)
Definition eqc (a b : vl) (r : bool) : list (list cnd) :=
  match acmp a b with
  | Some r' => if eqb r r' then [[]] else []
  | None => if (same_vl a a && same_vl b b && is_adr b)%bool then [[Cmp a b r]] else []
  end.
(** The conditions under which [u] and [v] are the same value. *)
Definition same_as (u v : vl) : list (list cnd) :=
  if same_vl u v then [[]] else match acmp u v with
  | None => if (same_vl u u && same_vl v v && (is_adr u && is_adr v))%bool
      then [[Cmp u v true]] else []
  | _ => [] end.
(** The content of the cell [a] in the state [m]. The boolean tells that a write of [m]
    gives the content. In the other case the content is a shadow. *)
Fixpoint content (m : st) (a : vl) : cs (vl * bool) :=
  match m with
  | st_mt _ => [] | st_ans _ => [([], (vl_sh (Deref m a), false))]
  | st_ref m v => cbind (units (eqc a (new_at m 0) true)) (fun _ => [([], (v, true))]) ++
      cbind (units (eqc a (new_at m 0) false)) (fun _ => content m a)
  | st_put m b v => cbind (units (eqc a b true)) (fun _ => [([], (v, true))]) ++
      cbind (units (eqc a b false)) (fun _ => content m a)
  | st_flip m | st_fork m _ | st_next m _ => content m a
  end.
(** The conditions under which [v] is the constructor [c] with [n] fields. *)
Definition is_con (v : vl) (c : cstr) (n : nat) : list (list cnd) :=
  match v with
  | vl_cstr c' vs => if String.eqb c' c && Nat.eqb (vlen vs) n then [[]] else []
  | vl_sh s => if same_shdw s s then [[Con s c n]] else [] | _ => []
  end.
(** Field number [i] of the value [v], that is the constructor [c]. *)
Definition field (v : vl) (c : cstr) (i : nat) : option vl :=
  match v with
  | vl_cstr _ vs => vnth i vs | vl_sh s => Some (vl_sh (Dstr s c i)) | _ => None
  end.

Section matching.
  (** The search can add names to the inputs. *)
  Context (add : bool).
  (** Match the shadow [s] with the value [v]. A name without a value gets the value [v].
      In the other case the 2 values must be the same. *)
  Definition mt_sh (s : shdw) (v : vl) (σ : nv) : cs nv :=
    let old := match path σ s with
      | Some u => map (fun K => (K, σ)) (same_as u v) | None => [] end in
    match s with
    | Read (Ans Init) x => if (add && unbound x σ)%bool then [([], nv_bd x (wvl_v v) σ)]
        else old
    | _ => old
    end.
  (** Match a value, an environment or the fields of a constructor. The result has the
      missing conditions and the inputs. *)
  Fixpoint mt_vl (p v : vl) (σ : nv) : cs nv :=
    match p with
    | vl_sh s => mt_sh s v σ
    | vl_cstr c ps => cbind (units (is_con v c (vlen ps))) (fun _ => mt_vls ps v c 0 σ)
    | vl_exp σp => match v with vl_exp σv => mt_nv σp σv σ | _ => [] end
    | vl_ad i => match v with
      | vl_ad j => if Nat.eqb i j then [([], σ)] else [] | _ => [] end
    | vl_clos _ _ _ => []
    end
  with mt_vls (ps : vls) (v : vl) (c : cstr) (i : nat) (σ : nv) : cs nv :=
    match ps with
    | vnil => [([], σ)]
    | vcons p ps => match field v c i with
      | Some u => cbind (mt_vl p u σ) (mt_vls ps v c (S i)) | None => [] end
    end
  with mt_nv (σp σv : nv) (σ : nv) : cs nv :=
    match σp, σv with
    | nv_mt, nv_mt => [([], σ)]
    | nv_sh s, _ => mt_sh s (vl_exp σv) σ
    | nv_bd x (wvl_v p) σp, nv_bd y (wvl_v v) σv =>
      if String.eqb x y then cbind (mt_vl p v σ) (mt_nv σp σv) else []
    | _, _ => []
    end.
  (** Match the start state [m] of the summary with the state [m1]. A write in [m] tells
      that the cell has this value. So the value must be in [m1]. *)
  Fixpoint mt_st (m m1 : st) (σ : nv) : cs nv :=
    match m with
    | st_ans Init => [([], σ)]
    | st_put m (vl_sh s) p => cbind (mt_st m m1 σ) (fun σ => match path σ s with
      | Some a => if same_vl a a then cbind (content m1 a) (fun '(u, known) =>
          if (known : bool) then mt_vl p u σ else match p with
            | vl_cstr c ps => cbind (units (is_con u c (vlen ps))) (fun _ => mt_vl p u σ)
            | _ => [] end) else []
      | None => [] end)
    | _ => []
    end.
End matching.
(** The solutions for the summary with the inputs [(σ, m)], when the term runs in the
    inputs [(σ1, m1)]. Each solution has the missing conditions and the environment to
    link with. The state to link with is [m1]. *)
Definition abduce (σ : nv) (m : st) (σ1 : nv) (m1 : st) : cs nv :=
  match σ with
  | nv_sh (Ans Init) => mt_st false m m1 σ1
  | _ => cbind (mt_nv true σ σ1 nv_mt) (mt_st true m m1)
  end.

(** ** Values of the analysis in a world *)

Section world.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W).
  Notation holds K := (Forall (tr (seen J W)) K).
  (** A value of the analysis stands for the value [r] of the interpreter. The other 2
      definitions are for an environment and for a state. *)
  Definition sv (v : vl) (r : rvl) : Prop := ∃ v0, co_vl is_top eq v0 v ∧ Rv J W v0 r.
  Definition sn (σ : nv) (ρ : renv) : Prop := ∃ σ0, co_nv is_top eq σ0 σ ∧ Re J W σ0 ρ.
  Definition sm (m : st) (μ : rst) : Prop := ∃ m0, co_st is_top eq m0 m ∧ Rm J W m0 μ.

  (** The analysis compares a value only when it has no closure and no top value. The
      semantics then has the same form, up to the relation without a top value. *)
  Lemma ex_w v v0 : same_vl v v = true → co_vl no_rank eq v0 v →
    co_vl none eq v0 v ∧ same_vl v0 v0 = true.
  Proof.
    intros Q G. destruct same_rank_l as (_ & _ & _ & _ & Lv & _).
    destruct (same_co_all true eq eq) as (_ & _ & _ & _ & Sv & _).
    split; [now apply strict_all; eauto|].
    destruct (late_true no_rank eq) as (_ & Tv & _). apply Tv in G.
    rewrite (Sv _ _ G _ _ G); auto; intros _; exact (Lv _ _ Q).
  Qed.
  (** The same fact for the relation of the instance. *)
  Lemma ex_v v v0 : same_vl v v = true → co_vl is_top eq v0 v →
    co_vl none eq v0 v ∧ same_vl v0 v0 = true.
  Proof. intros Q G. apply ex_w; auto. now apply up_all. Qed.
  (** Such a value stands for 1 value. *)
  Lemma sv_one v r r' : same_vl v v = true → sv v r → sv v r' → r = r'.
  Proof.
    intros Q (v0 & G & R) (v1 & G' & R'). destruct (ex_v _ _ Q G) as [N Q0].
    destruct (ex_v _ _ Q G') as [N' _].
    rewrite <- (proj1 none_same _ _ _ _ N N' Q) in R'.
    destruct (R_exact J W) as (_ & _ & _ & _ & X & _). exact (X _ _ R Q0 _ R').
  Qed.
  (** The 2 definitions of "stands for a cell" agree. *)
  Lemma at_sv a i : same_vl a a = true → at_ad J W a i ↔ sv a (r_ad i).
  Proof.
    intros Q. split; intros (a0 & G & R); exists a0; split; auto.
    - now apply up_none.
    - now apply (ex_v a a0).
  Qed.
  (** The parts of the shadow of a name with 1 meaning. *)
  Lemma same_read s x : same_shdw (Read s x) (Read s x) = true → same_shdw s s = true.
  Proof. cbn [same_shdw]. intros Q. now apply andb_prop in Q as [Q _]. Qed.
  Lemma sv_read s x r : same_shdw s s = true → sv (vl_sh (Read s x)) r →
    ∃ ρ, sv (vl_sh s) (r_exp ρ) ∧ rread x ρ = Some r.
  Proof.
    intros Q (v0 & G & R). destruct (ex_v (vl_sh (Read s x)) v0) as [N _]; auto.
    { cbn. now rewrite Q, String.eqb_refl. }
    inversion N as [? ? []| |? ? N1| | |]; subst. inversion N1; subst.
    inversion R as [|? ? R1| | |]; subst. inversion R1; subst.
    eexists. split; [|eassumption]. eexists. split; [|constructor; eassumption].
    apply up_none. now constructor.
  Qed.

  (** A state without closures has 1 meaning. *)
  Lemma sm_one m μ μ' : same_st m m = true → sm m μ → sm m μ' → μ = μ'.
  Proof.
    intros Q (m0 & G & R) (m1 & G' & R').
    destruct same_rank_l as (_ & _ & _ & _ & _ & _ & Lm).
    destruct (same_co_all true eq eq) as (_ & _ & _ & _ & _ & _ & Sm).
    destruct (late_true no_rank eq) as (_ & _ & _ & Tm).
    assert (∀ m0, co_st is_top eq m0 m → co_st none eq m0 m) as X.
    { intros m2 G2. apply up_all in G2. apply strict_all; auto. exact (Lm _ _ Q). }
    pose proof (Tm _ _ (proj2 (proj2 up_all) _ _ G)) as G1.
    assert (same_st m0 m0 = true) as Q0
      by (rewrite (Sm _ _ G1 _ _ G1); auto; intros _; exact (Lm _ _ Q)).
    rewrite <- (proj2 (proj2 none_same) _ _ _ _ (X _ G) (X _ G') Q) in R'.
    destruct (R_exact J W) as (_ & _ & _ & _ & _ & _ & Y). exact (Y _ _ R Q0 _ R').
  Qed.
  (** The parts of a read with 1 meaning. *)
  Lemma sv_deref m a r : same_shdw (Deref m a) (Deref m a) = true →
    sv (vl_sh (Deref m a)) r → same_st m m = true ∧
    ∃ μ i, sm m μ ∧ sv a (r_ad i) ∧ nth_error (cells μ) i = Some r.
  Proof.
    intros Q (v0 & G & R). destruct (ex_v (vl_sh (Deref m a)) v0 Q G) as [N _].
    inversion N as [? ? []| |? ? N1| | |]; subst.
    inversion N1 as [| | |m0 ? a0 ? N2 N3| |]; subst.
    inversion R as [|? ? R1| | |]; subst.
    inversion R1 as [| | |? ? μ i ? _ R2 R3 E| |]; subst.
    split; [cbn [same_shdw] in Q; now apply andb_prop in Q as [Q _]|].
    exists μ, i. repeat split; auto.
    - exists m0. split; auto. destruct (co_mono_all none is_top eq eq none_top)
        as (_ & _ & _ & _ & _ & _ & X). auto.
    - exists a0. split; auto. now apply up_none.
  Qed.

  (** *** Names and paths *)

  (** The value of a name. An unknown environment gives a shadow, and the environment can
      have no value for the name. *)
  Lemma find_ok σ ρ x v : sn σ ρ → find x σ = Some v →
    (∃ r, rread x ρ = Some r ∧ sv v r) ∨
    (∃ s, v = vl_sh (Read s x) ∧
      (same_shdw s s = true → ∀ r, sv v r → rread x ρ = Some r)).
  Proof.
    revert ρ. induction σ as [|s|y w σ IH] using nv_ind1; intros ρ (σ0 & G & R) E;
      cbn [find] in E.
    - discriminate.
    - injection E as <-. right. exists s. split; auto. intros Q r S.
      destruct (sv_read _ _ _ Q S) as (ρ' & S' & E). enough (r_exp ρ = r_exp ρ') as X.
      { injection X as ->. exact E. }
      apply (sv_one (vl_sh s)); auto. inversion G as [? ? T| |s0 ? G1|]; subst.
      + exists (vl_exp σ0). split; [now apply co_top|now constructor].
      + inversion R; subst. exists (vl_sh s0). split; now constructor.
    - inversion G as [| | |? w0 ? σ1 ? G1 G2]; subst.
      inversion R as [| |? ? w1 ? ρ1 R1 R2]; subst. simpl. destruct (String.eqb x y).
      + destruct w; try discriminate. injection E as <-. left.
        inversion G1; subst. inversion R1; subst. simpl. eexists. split; [reflexivity|].
        eexists. eauto.
      + apply IH; auto. eexists. eauto.
  Qed.
  (** The name [x] has no value. *)
  Lemma unbound_ok σ ρ x : sn σ ρ → unbound x σ = true → rread x ρ = None.
  Proof.
    revert ρ. induction σ as [|s|y w σ IH] using nv_ind1; intros ρ (σ0 & G & R) E;
      cbn [unbound] in E; try discriminate.
    - inversion G; subst. now inversion R.
    - inversion G; subst. inversion R; subst. simpl. apply andb_prop in E as [E1 E2].
      destruct (String.eqb x y); [discriminate|]. apply IH; auto. eexists. eauto.
  Qed.
  (** The environment [ρ0] has all bindings of [ρ]. *)
  Definition covers (ρ0 ρ : renv) : Prop :=
    ∀ x r, rread x ρ = Some r → rread x ρ0 = Some r.
  Lemma covers_tr ρ0 ρ1 ρ2 : covers ρ0 ρ1 → covers ρ1 ρ2 → covers ρ0 ρ2.
  Proof. unfold covers. auto. Qed.

  Section inner.
    Context (μ : rst) (ρ0 : renv).
    Notation W0 := (Some (ρ0, μ)).
    (** The path [s] has the value [v] in the inner world [W0]. *)
    Definition at_path (s : shdw) (v : vl) : Prop :=
      (∃ r, Rs J W0 s r ∧ sv v r) ∨
      (∃ s1, v = vl_sh s1 ∧ (same_shdw s1 s1 = true → ∀ r, sv v r → Rs J W0 s r)).
    (** Add 1 name to a path. *)
    Lemma path_step s u σ1 x v : at_path s u → to_nv u = Some σ1 → find x σ1 = Some v →
      at_path (Read s x) v.
    Proof.
      intros P E F. destruct P as [(r0 & R0 & S0)|(s1 & -> & P)].
      - destruct u as [σ|s1| | |]; try discriminate; injection E as <-.
        + destruct S0 as (v0 & G & R). inversion G as [|σ0 ? G1| | | |]; subst.
          inversion R; subst.
          destruct (find_ok σ ρ x v) as [(r & E & S1)|(s1 & -> & P)]; eauto.
          * eexists. eauto.
          * left. exists r. split; auto. econstructor; eauto.
          * right. exists (Read s1 x). split; auto. intros Q r S1. econstructor; eauto.
            apply P; auto. now apply same_read in Q.
        + injection F as <-. right. exists (Read s1 x). split; auto. intros Q r S1.
          apply same_read in Q. destruct (sv_read _ _ _ Q S1) as (ρ' & S2 & E).
          rewrite (sv_one (vl_sh s1) _ _ Q S0 S2) in R0. econstructor; eauto.
      - injection E as <-. injection F as <-. right. exists (Read s1 x). split; auto.
        intros Q r S1. apply same_read in Q.
        destruct (sv_read _ _ _ Q S1) as (ρ' & S2 & E). econstructor; eauto.
    Qed.
    (** The value of a path is correct in the inner world. *)
    Lemma path_ok σ ρ : sn σ ρ → covers ρ0 ρ → ∀ s v, path σ s = Some v → at_path s v.
    Proof.
      intros H C. fix IH 1. intros [c|s x| | | |] v E; try discriminate.
      specialize (IH s).
      assert (∀ u σ1, path σ s = Some u → to_nv u = Some σ1 → find x σ1 = Some v →
        at_path (Read s x) v) as X by (intros u σ1 E1; apply path_step; auto).
      assert (s = Ans Init ∨ match path σ s with
        | Some u => match to_nv u with Some σ1 => find x σ1 | None => None end
        | None => None end = Some v) as [->|Y]
        by (destruct s as [[]| | | | |]; auto).
      - clear X. cbn [path] in E. assert (Rs J W0 (Ans Init) (r_exp ρ0)) as I
          by (econstructor; constructor; reflexivity).
        destruct (find_ok σ ρ x v H E) as [(r & E1 & S1)|(s1 & -> & P)].
        + left. exists r. split; auto. econstructor; eauto.
        + right. exists (Read s1 x). split; auto. intros Q r S1. econstructor; eauto.
          apply C, P; auto. now apply same_read in Q.
      - destruct (path σ s) as [u|]; [|discriminate].
        destruct (to_nv u) as [σ1|] eqn:E1; [|discriminate]. eauto.
    Qed.
    (** The path stands for the meaning of its value, when this value has 1 meaning. *)
    Lemma path_sv σ ρ s v r : sn σ ρ → covers ρ0 ρ → path σ s = Some v →
      same_vl v v = true → sv v r → Rs J W0 s r.
    Proof.
      intros H C E Q S1.
      destruct (path_ok σ ρ H C s v E) as [(r' & R & S2)|(s1 & -> & P)].
      - now rewrite (sv_one _ _ _ Q S1 S2).
      - auto.
    Qed.
  End inner.

  (** *** Conditions *)

  (** The conditions of [eqc] tell the answer to the comparison. *)
  Lemma eqc_ok a b r K k : In K (eqc a b r) → holds K → same_vl a a = true →
    (∃ b0, co_vl no_rank eq b0 b ∧ Rv J W b0 (r_ad k)) → (r = true → sv a (r_ad k)) ∧
      ∀ i, sv a (r_ad i) → r = Nat.eqb i k.
  Proof.
    intros I HK Qa (b0 & Gb & Rb).
    assert (same_vl b b = true → sv b (r_ad k)) as Sb.
    { intros Q. exists b0. split; auto. apply up_none. now apply ex_w. }
    unfold eqc in I. destruct (acmp a b) as [r'|] eqn:E.
    - destruct (eqb r r') eqn:Er; [|destruct I]. apply eqb_prop in Er as <-.
      clear I. split.
      + intros ->. apply acmp_cases in E as [[-> _]|[(c & i & j & -> & -> & E)|
          (i & j & -> & -> & E)]]; auto; symmetry in E; apply Nat.eqb_eq in E as ->; auto.
      + intros i (a0 & Ga & Ra).
        destruct (ex_v a a0 Qa Ga) as [Na _]. apply up_all in Ga.
        destruct (late_true no_rank eq) as (_ & Tv & _).
        destruct (acmp_co true eq a0 a b0 b (Tv _ _ Ga) (Tv _ _ Gb)) as [X|(_ & X & _)];
          [|congruence]. rewrite E in X. symmetry in X.
        pose proof (acmp_R J W HW (or_intror (ev_lift J)) a0 b0 i k Ra Rb) as Y.
        now rewrite X in Y.
    - destruct (_ && _)%bool eqn:Q; [|destruct I]. destruct I as [<-|[]].
      apply andb_prop in Q as [Q _]. apply andb_prop in Q as [_ Qb].
      inversion HK as [|? ? T _]; subst. apply tr_cmp in T as (i & j & A & B & ->).
      apply at_sv in A, B; auto.
      pose proof (sv_one _ _ _ Qb (Sb Qb) B) as X. injection X as <-. split.
      + intros X. apply Nat.eqb_eq in X as ->. auto.
      + intros i' A'. pose proof (sv_one _ _ _ Qa A A') as X. now injection X as <-.
  Qed.
  (** The conditions of [same_as] tell that [u] and [v] stand for the same value. *)
  Lemma same_as_ok u v K r : In K (same_as u v) → holds K → sv v r →
    same_vl u u = true ∧ sv u r.
  Proof.
    intros I HK Sv. unfold same_as in I. destruct (same_vl u v) eqn:Q.
    - apply same_sound in Q as E. subst v. auto.
    - destruct (acmp u v); [destruct I|]. destruct (_ && _)%bool eqn:Q1; [|destruct I].
      destruct I as [<-|[]]. apply andb_prop in Q1 as [Q1 _].
      apply andb_prop in Q1 as [Qu Qv]. inversion HK as [|? ? T _]; subst.
      apply tr_cmp in T as (i & j & A & B & E). symmetry in E.
      apply Nat.eqb_eq in E as ->.
      apply at_sv in A, B; auto. now rewrite (sv_one _ _ _ Qv Sv B).
  Qed.

  (** The conditions of a sequence are the conditions of its 2 parts. *)
  Lemma glue_inv K1 K2 K : In K (glue K1 K2) → holds K → holds K1 ∧ holds K2.
  Proof.
    pose proof (good_seen J W HW (or_intror (ev_lift J))) as Hg. revert K1.
    induction K2 as [|q K2 IH]; intros K1 I HK; cbn [glue] in I.
    - destruct I as [<-|[]]. auto.
    - destruct (existsb (clash q) K1); [destruct I|].
      destruct (IH _ I HK) as [H1 H2]. destruct (existsb (dup q) K1) eqn:E.
      + split; auto. constructor; auto. apply existsb_exists in E as (q' & Iq & D).
        rewrite Forall_forall in H1. eapply dup_ok; eauto.
      + apply Forall_app in H1 as [H1 H3]. split; auto. constructor; auto.
        now inversion H3.
  Qed.
  (** The parts of a case of a sequence. *)
  Lemma cbind_inv {A B} (C : cs A) (f : A → cs B) K b : In (K, b) (cbind C f) → holds K →
    ∃ K1 a K2, In (K1, a) C ∧ holds K1 ∧ In (K2, b) (f a) ∧ holds K2.
  Proof.
    intros I HK. apply in_flat_map in I as ([K1 a] & I1 & I). cbn [fst snd] in I.
    unfold join in I. cbn [flat_map] in I. rewrite app_nil_r in I.
    apply in_flat_map in I as ([K2 b'] & I2 & I). cbn [fst snd] in I.
    apply in_map_iff in I as (K' & [= -> ->] & I).
    destruct (glue_inv _ _ _ I HK). eauto 10.
  Qed.
  Lemma units_inv {B} Ks (f : unit → cs B) K b : In (K, b) (cbind (units Ks) f) →
    holds K → ∃ K1 K2, In K1 Ks ∧ holds K1 ∧ In (K2, b) (f tt) ∧ holds K2.
  Proof.
    intros I HK. apply cbind_inv in I as (K1 & [] & K2 & I1 & H1 & I2 & H2); auto.
    apply in_map_iff in I1 as (K' & [= ->] & I1). eauto 10.
  Qed.

  (** *** Cells *)

  (** Related states have related addresses of the next allocation. *)
  Lemma new_at_weak m m' k : co_st no_rank eq m m' →
    co_vl no_rank eq (new_at m k) (new_at m' k).
  Proof.
    intros H. revert k. ind H; intros k; simpl; auto with cov.
  Qed.

  (** A known content is the value of the cell. In the other case, the cell has the same
      value in the state after an unknown computation. *)
  Lemma content_ok a : same_vl a a = true → ∀ m μ K u b, sm m μ →
    In (K, (u, b)) (content m a) → holds K →
    if (b : bool) then ∃ i r, sv a (r_ad i) ∧ nth_error (cells μ) i = Some r ∧ sv u r
    else ∃ c μ1, u = vl_sh (Deref (st_ans c) a) ∧ sm (st_ans c) μ1 ∧
      ∀ i, sv a (r_ad i) → nth_error (cells μ) i = nth_error (cells μ1) i.
  Proof.
    intros Qa m.
    induction m as [ω|c|m v IH|m b0 v IH|m IH|m v IH|m m1 IH _] using st_ind1;
      intros μ K u b S I HK; cbn [content] in I.
    - destruct I.
    - destruct I as [[= <- <- <-]|[]]. exists c, μ. auto.
    - destruct S as (m0 & G & R). inversion G as [| | |m2 ? v0 ? G1 G2| | | |]; subst.
      inversion R as [| |? ? μ2 r R1 R2| | | |]; subst.
      assert (∃ b0, co_vl no_rank eq b0 (new_at m 0) ∧
        Rv J W b0 (r_ad (List.length (cells μ2)))) as Sb.
      { exists (new_at m2 0). split.
        - apply new_at_weak. now apply up_all.
        - pose proof (R_new_at J W _ _ 0 R1) as X. now rewrite Nat.add_0_r in X. }
      apply in_app_or in I as [I|I];
        apply units_inv in I as (K1 & K2 & I1 & H1 & I2 & H2); auto;
        destruct (eqc_ok _ _ _ _ _ I1 H1 Qa Sb) as [E1 E2].
      + destruct I2 as [[= <- <- <-]|[]]. exists (List.length (cells μ2)), r.
        repeat split; auto; [|eexists; eauto]. simpl.
        rewrite nth_error_app2, Nat.sub_diag; auto.
      + assert (∀ i, sv a (r_ad i) →
          nth_error (cells (ralloc μ2 r)) i = nth_error (cells μ2) i) as E.
        { intros i Sa. specialize (E2 i Sa). symmetry in E2. apply Nat.eqb_neq in E2.
          simpl. destruct (Nat.lt_ge_cases i (List.length (cells μ2)));
            [now rewrite nth_error_app1|].
          rewrite (proj2 (nth_error_None (cells μ2) i)) by auto. apply nth_error_None.
          rewrite length_app. simpl. lia. }
        specialize (IH μ2 K2 u b (ex_intro _ m2 (conj G1 R1)) I2 H2). destruct b.
        * destruct IH as (i & r' & Sa & N & Su). exists i, r'. now rewrite E.
        * destruct IH as (c & μ3 & -> & S3 & N). exists c, μ3. repeat split; auto.
          intros i Sa. rewrite E; auto.
    - destruct S as (m0 & G & R).
      inversion G as [| | | |m2 ? b1 ? v0 ? G1 G2 G3| | |]; subst.
      inversion R as [| | |? ? ? μ2 k r R1 R2 L R3| | |]; subst.
      assert (∃ b2, co_vl no_rank eq b2 b0 ∧ Rv J W b2 (r_ad k)) as Sb
        by (exists b1; split; auto; now apply up_all).
      apply in_app_or in I as [I|I];
        apply units_inv in I as (K1 & K2 & I1 & H1 & I2 & H2); auto;
        destruct (eqc_ok _ _ _ _ _ I1 H1 Qa Sb) as [E1 E2].
      + destruct I2 as [[= <- <- <-]|[]]. exists k, r.
        repeat split; auto; [|eexists; eauto]. simpl.
        clear -L. revert k L. induction (cells μ2); intros [|j]; simpl; auto; try lia.
        intros. apply IHl. lia.
      + assert (∀ i, sv a (r_ad i) →
          nth_error (cells (rupd μ2 k r)) i = nth_error (cells μ2) i) as E.
        { intros i Sa. specialize (E2 i Sa). symmetry in E2. apply Nat.eqb_neq in E2.
          simpl. apply PreemptRel.upd_ne. auto. }
        specialize (IH μ2 K2 u b (ex_intro _ m2 (conj G1 R1)) I2 H2). destruct b.
        * destruct IH as (i & r' & Sa & N & Su). exists i, r'. now rewrite E.
        * destruct IH as (c & μ3 & -> & S3 & N). exists c, μ3. repeat split; auto.
          intros i Sa. rewrite E; auto.
    - destruct S as (m0 & G & R). inversion G as [| | | | |m2 ? G1| |]; subst.
      inversion R as [| | | |? μ2 R1| |]; subst.
      exact (IH μ2 K u b (ex_intro _ _ (conj G1 R1)) I HK).
    - destruct S as (m0 & G & R). inversion G as [| | | | | |m2 ? v0 ? G1 _|]; subst.
      inversion R as [| | | | |? ? μ2 ? R1 _|]; subst.
      exact (IH μ2 K u b (ex_intro _ _ (conj G1 R1)) I HK).
    - destruct S as (m0 & G & R). inversion G as [| | | | | | |m2 ? m3 ? G1 _]; subst.
      inversion R as [| | | | | |? ? μ2 ? R1 _]; subst.
      exact (IH μ2 K u b (ex_intro _ _ (conj G1 R1)) I HK).
  Qed.

  (** *** Constructors *)

  (** The conditions of [is_con] tell the constructor, and the fields have a meaning. *)
  Lemma is_con_ok v c n K r : In K (is_con v c n) → holds K → sv v r →
    ∃ rs, r = r_cstr c rs ∧ rlen rs = n ∧
      ∀ i u ri, field v c i = Some u → rnth i rs = Some ri → sv u ri.
  Proof.
    intros I HK S. destruct v as [|s| |c' vs|]; cbn [is_con] in I; try contradiction.
    - destruct (same_shdw s s) eqn:Q; [|destruct I]. destruct I as [<-|[]].
      inversion HK as [|? ? T _]; subst. destruct T as (s0 & N & rs & R & E).
      assert (sv (vl_sh s) (r_cstr c rs)) as S1.
      { exists (vl_sh s0). split; [apply up_none; now constructor|now constructor]. }
      rewrite (sv_one (vl_sh s) _ _ Q S S1). exists rs. repeat split; auto.
      intros i u ri [= <-] Er. exists (vl_sh (Dstr s0 c i)).
      split; [apply up_none; now repeat constructor|]. constructor. econstructor; eauto.
    - destruct (_ && _)%bool eqn:Q; [|destruct I]. apply andb_prop in Q as [Q1 Q2].
      apply String.eqb_eq in Q1 as ->. apply Nat.eqb_eq in Q2.
      destruct S as (v0 & G & R). inversion G as [| | | |? vs0 ? G1|]; subst.
      inversion R as [| | |? ? rs R1|]; subst. exists rs. repeat split.
      + rewrite <- (vlen_co _ _ _ _ G1). symmetry. eapply R_len; eauto.
      + intros i u ri F E. cbn [field] in F. pose proof (vnth_co _ _ i _ _ G1) as X.
        rewrite F in X. destruct (R_nth J W i _ _ ri R1 E) as (v & F' & Rv).
        rewrite F' in X. exists v. auto.
  Qed.

  (** *** The search *)

  Section search.
    Context (add : bool) (μ : rst).
    (** In each solution of [C] with true conditions, the property [Q] is true for each
        environment that has all bindings of the solution. *)
    Definition solves (C : cs nv) (ρ : renv) (Q : renv → Prop) : Prop :=
      ∀ K σ, In (K, σ) C → holds K → ∃ ρ', sn σ ρ' ∧ covers ρ' ρ ∧
        (add = false → ρ' = ρ) ∧ ∀ ρ0, covers ρ0 ρ' → Q ρ0.
    (** The laws of [solves]. *)
    Lemma solves_nil ρ Q : solves [] ρ Q. Proof. intros K σ []. Qed.
    Lemma solves_ret σ ρ (Q : renv → Prop) : sn σ ρ → (∀ ρ0, covers ρ0 ρ → Q ρ0) →
      solves [([], σ)] ρ Q.
    Proof.
      intros S H K σ' [[= <- <-]|[]] _. exists ρ. repeat split; auto. unfold covers. auto.
    Qed.
    Lemma solves_imp C ρ (Q1 Q : renv → Prop) : solves C ρ Q1 → (∀ ρ0, Q1 ρ0 → Q ρ0) →
      solves C ρ Q.
    Proof.
      intros H HQ K σ I HK. destruct (H K σ I HK) as (ρ' & A & B & C' & D).
      exists ρ'. repeat split; auto.
    Qed.
    Lemma solves_bind C f ρ (Q1 Q2 Q : renv → Prop) : solves C ρ Q1 →
      (∀ σ ρ', sn σ ρ' → covers ρ' ρ → (add = false → ρ' = ρ) → solves (f σ) ρ' Q2) →
      (∀ ρ0, Q1 ρ0 → Q2 ρ0 → Q ρ0) → solves (cbind C f) ρ Q.
    Proof.
      intros H1 H2 HQ K σ I HK.
      apply cbind_inv in I as (K1 & σ1 & K2 & I1 & F1 & I2 & F2); auto.
      destruct (H1 _ _ I1 F1) as (ρ1 & S1 & C1 & A1 & P1).
      destruct (H2 σ1 ρ1 S1 C1 A1 _ _ I2 F2) as (ρ2 & S2 & C2 & A2 & P2).
      exists ρ2. repeat split; auto.
      - eapply covers_tr; eauto.
      - intros E. rewrite A2; auto.
      - intros ρ0 C0. apply HQ; auto. apply P1. eapply covers_tr; eauto.
    Qed.
    Lemma solves_if {B} (Ks : cs B) f ρ Q :
      (∀ K b, In (K, b) Ks → holds K → solves (f b) ρ Q) → solves (cbind Ks f) ρ Q.
    Proof.
      intros H K σ I HK. apply cbind_inv in I as (K1 & b & K2 & I1 & F1 & I2 & F2); auto.
      exact (H _ _ I1 F1 _ _ I2 F2).
    Qed.
    (** The conditions of a case without a result. *)
    Lemma units_in {Ks K u} : In (K, u) (units Ks) → In K Ks.
    Proof. intros I. apply in_map_iff in I as (K' & [= -> _] & I). exact I. Qed.

    (** A path has no closure. *)
    Lemma path_co σ : ∀ s v, path σ s = Some v → co_shdw is_top eq s s.
    Proof.
      fix IH 1. intros [c|s x| | | |] v E; try discriminate. specialize (IH s).
      constructor. destruct s as [[]| | | | |]; try discriminate; [repeat constructor|].
      cbn [path] in E. fold path in E.
      match type of E with match ?X with _ => _ end = _ => destruct X eqn:E1 end;
        [eauto|discriminate].
    Qed.
    (** The inner world. *)
    Notation In0 ρ0 := (Some (ρ0, μ)).
    (** Each solution of a match is correct. The summary part [p] stands for the value of
        the caller, and [p] is related to itself. *)
    Lemma mt_sh_ok s v r σ ρ : sn σ ρ → sv v r →
      solves (mt_sh add s v σ) ρ (fun ρ0 => Rs J (In0 ρ0) s r ∧ co_shdw is_top eq s s).
    Proof.
      intros H S.
      assert (solves match path σ s with
        | Some u => map (fun K => (K, σ)) (same_as u v) | None => [] end ρ
        (fun ρ0 => Rs J (In0 ρ0) s r ∧ co_shdw is_top eq s s)) as X.
      { destruct (path σ s) as [u|] eqn:E; [|apply solves_nil]. intros K σ' I HK.
        apply in_map_iff in I as (K' & [= -> <-] & I).
        destruct (same_as_ok _ _ _ _ I HK S) as [Q Su].
        exists ρ. repeat split; auto; [unfold covers; auto| |].
        - eapply path_sv; eauto.
        - eapply path_co; eauto. }
      destruct s as [|[[]| | | | |] x| | | |]; try exact X. cbn [mt_sh].
      destruct (add && unbound x σ)%bool eqn:A; [|exact X].
      apply andb_prop in A as [A U]. intros K σ' [[= <- <-]|[]] _.
      exists (rcons x (rw_v r) ρ). pose proof (unbound_ok _ _ _ H U) as N. repeat split.
      - destruct H as (σ0 & G & R), S as (v0 & G' & R').
        exists (nv_bd x (wvl_v v0) σ0). split; repeat constructor; auto.
      - intros y r' E. simpl. destruct (String.eqb_spec y x); [congruence|auto].
      - congruence.
      - econstructor; [econstructor; constructor; reflexivity|]. apply H0. simpl.
        now rewrite String.eqb_refl.
      - repeat constructor.
    Qed.

    Lemma mt_ok :
      (∀ c : comp, True) ∧ (∀ s : shdw, True) ∧
      (∀ σp σv ρv σ ρ, sn σ ρ → sn σv ρv → solves (mt_nv add σp σv σ) ρ
        (fun ρ0 => Re J (In0 ρ0) σp ρv ∧ co_nv is_top eq σp σp)) ∧
      (∀ w, match w with wvl_v p => ∀ v r σ ρ, sn σ ρ → sv v r →
        solves (mt_vl add p v σ) ρ (fun ρ0 => Rv J (In0 ρ0) p r ∧ co_vl is_top eq p p)
        | _ => True end) ∧
      (∀ p v r σ ρ, sn σ ρ → sv v r →
        solves (mt_vl add p v σ) ρ (fun ρ0 => Rv J (In0 ρ0) p r ∧ co_vl is_top eq p p)) ∧
      (∀ ps v c rs i rs' σ ρ, sn σ ρ →
        (∀ i u ri, field v c i = Some u → rnth i rs = Some ri → sv u ri) →
        rlen rs' = vlen ps → (∀ j, rnth j rs' = rnth (i + j) rs) →
        solves (mt_vls add ps v c i σ) ρ
          (fun ρ0 => Rl J (In0 ρ0) ps rs' ∧ co_vls is_top eq ps ps)) ∧
      (∀ m : st, True).
    Proof.
      apply dom_mutind; auto.
      - intros [|s|y w σv] ρv σ ρ H S; cbn [mt_nv]; try apply solves_nil.
        apply solves_ret; auto. intros ρ0 _. destruct S as (σ0 & G & R).
        inversion G; subst. inversion R; subst. repeat constructor.
      - intros s _ σv ρv σ ρ H S. cbn [mt_nv].
        assert (sv (vl_exp σv) (r_exp ρv)) as S1.
        { destruct S as (σ0 & G & R). exists (vl_exp σ0). split; constructor; auto. }
        eapply solves_imp; [apply (mt_sh_ok s _ _ _ _ H S1)|]. intros ρ0 [A1 A2].
        split; [now apply Re_sh|now apply co_esh].
      - intros x w IHw σp IH σv ρv σ ρ H S. cbn [mt_nv].
        destruct w as [p| |]; try apply solves_nil.
        destruct σv as [| |y [v| |] σv]; try apply solves_nil.
        destruct (String.eqb_spec x y) as [->|]; [|apply solves_nil].
        destruct S as (σ0 & G & R). inversion G as [| | |? w0 ? σ1 ? G1 G2]; subst.
        inversion G1; subst. inversion R as [| |? ? w1 ? ρ1 R1 R2]; subst.
        inversion R1; subst.
        eapply solves_bind; [apply IHw; [exact H|eexists; eauto]| |].
        + intros σ' ρ' S' _ _. apply (IH σv ρ1); auto. eexists. eauto.
        + cbn beta. intros ρ0 [A1 A2] [B1 B2]. split; repeat constructor; auto.
      - intros σp IH v r σ ρ H S. cbn [mt_vl]. destruct v as [σv| | | |];
          try apply solves_nil. destruct S as (v0 & G & R).
        inversion G as [|σ0 ? G1| | | |]; subst. inversion R as [? ρv R1| | | |]; subst.
        eapply solves_imp; [apply (IH σv ρv σ ρ H (ex_intro _ _ (conj G1 R1)))|].
        intros ρ0 [A1 A2]. split; [now apply Rv_exp|now apply co_exp].
      - intros s _ v r σ ρ H S. cbn [mt_vl].
        eapply solves_imp; [apply (mt_sh_ok s _ _ _ _ H S)|]. intros ρ0 [A1 A2].
        split; [now apply Rv_sh|now apply co_sh].
      - intros x b σp _ v r σ ρ H S. apply solves_nil.
      - intros c ps IH v r σ ρ H S. cbn [mt_vl]. apply solves_if. intros K [] I HK.
        apply units_in in I. destruct (is_con_ok _ _ _ _ _ I HK S) as (rs & -> & L & F).
        eapply solves_imp; [apply (IH v c rs 0 rs σ ρ H F L (fun _ => eq_refl))|].
        intros ρ0 [A1 A2]. split; [now apply Rv_cstr|now apply co_cstr].
      - intros i v r σ ρ H S. cbn [mt_vl]. destruct v as [| | | |j]; try apply solves_nil.
        destruct (Nat.eqb_spec i j) as [->|]; [|apply solves_nil]. apply solves_ret; auto.
        intros ρ0 _. destruct S as (v0 & G & R). inversion G; subst. inversion R; subst.
        repeat constructor.
      - intros v c rs i rs' σ ρ H F L E. cbn [mt_vls].
        apply solves_ret; auto. intros ρ0 _. destruct rs'; [|discriminate].
        repeat constructor.
      - intros p IHp ps IH v c rs i rs' σ ρ H F L E. cbn [mt_vls].
        destruct (field v c i) as [u|] eqn:Eu; [|apply solves_nil].
        destruct rs' as [|r rs']; [discriminate|]. injection L as L.
        assert (rnth i rs = Some r) as Er.
        { specialize (E 0). rewrite Nat.add_0_r in E. now rewrite <- E. }
        eapply solves_bind; [apply (IHp u r); eauto| |].
        + intros σ' ρ' S' _ _. apply (IH v c rs (S i) rs'); auto. intros j.
          specialize (E (S j)). simpl in E. now rewrite E, <- plus_n_Sm.
        + cbn beta. intros ρ0 [A1 A2] [B1 B2]. split; constructor; auto.
    Qed.

    (** A write of the value that the cell already has does not change the state. *)
    Lemma rupd_same i r : nth_error (cells μ) i = Some r → rupd μ i r = μ.
    Proof.
      intros N. destruct μ as [cs n ω fs m1]. unfold rupd.
      cbn [cells cnt orc forks nx] in *.
      f_equal. revert i N. induction cs as [|a cs IH]; intros [|i] N; simpl in *;
        try discriminate; [congruence|]. now rewrite IH.
    Qed.
    (** Each write of the start state [m] is true in the state [m1]. *)
    Lemma mt_st_ok m1 : sm m1 μ → ∀ m σ ρ, sn σ ρ → solves (mt_st add m m1 σ) ρ
      (fun ρ0 => Rm J (In0 ρ0) m μ ∧ co_st is_top eq m m).
    Proof.
      intros M m.
      induction m as [ω|c|m v IH|m a p IH|m IH|m v IH|m m2 IH _] using st_ind1;
        intros σ ρ H; cbn [mt_st]; try apply solves_nil.
      - destruct c; try apply solves_nil. apply solves_ret; auto. intros ρ0 _.
        split; [eapply Rm_ans; now apply Rc_init|apply co_sans, co_init].
      - destruct a as [|s| | |]; try apply solves_nil.
        eapply (solves_bind _ _ _ _ (fun ρ0 => ∃ i r, Rs J (In0 ρ0) s (r_ad i) ∧
          nth_error (cells μ) i = Some r ∧ Rv J (In0 ρ0) p r ∧ co_shdw is_top eq s s ∧
          co_vl is_top eq p p)); [apply (IH σ ρ H)| |].
        + clear IH. intros σ1 ρ1 H1 _ _. clear σ ρ H.
          rename σ1 into σ, ρ1 into ρ, H1 into H.
          destruct (path σ s) as [a|] eqn:E;
            [|apply solves_nil]. destruct (same_vl a a) eqn:Q; [|apply solves_nil].
          apply solves_if. intros K [u b] I HK.
          pose proof (content_ok a Q m1 μ K u b M I HK) as X.
          assert (∀ i r, sv a (r_ad i) → nth_error (cells μ) i = Some r → sv u r →
            solves (mt_vl add p u σ) ρ (fun ρ0 => ∃ i r, Rs J (In0 ρ0) s (r_ad i) ∧
              nth_error (cells μ) i = Some r ∧ Rv J (In0 ρ0) p r ∧ co_shdw is_top eq s s ∧
              co_vl is_top eq p p)) as Y.
          { intros i r Sa N Su K' σ' I' HK'.
            destruct (proj1 (proj2 (proj2 (proj2 (proj2 mt_ok)))) p u r σ ρ H Su
              K' σ' I' HK') as (ρ' & A & B & C & D).
            exists ρ'. repeat split; auto. intros ρ0 C0. destruct (D ρ0 C0).
            exists i, r. repeat split; auto; [|eapply path_co; eauto].
            eapply path_sv; [exact H|eapply covers_tr; eauto|exact E|exact Q|exact Sa]. }
          destruct b.
          * destruct X as (i & r & Sa & N & Su). eauto.
          * destruct p as [| | |c ps|]; try apply solves_nil.
            destruct X as (c1 & μ1 & -> & M1 & N1).
            apply solves_if. intros K1 [] I1 HK1. apply units_in in I1.
            cbn [is_con] in I1. destruct (same_shdw _ _) eqn:Q1 in I1; [|destruct I1].
            destruct I1 as [<-|[]]. inversion HK1 as [|? ? T _]; subst.
            destruct T as (s0 & N0 & rs & R & _).
            assert (sv (vl_sh (Deref (st_ans c1) a)) (r_cstr c rs)) as Su.
            { exists (vl_sh s0).
              split; [apply up_none; now constructor|now constructor]. }
            destruct (sv_deref _ _ _ Q1 Su) as (Q2 & μ2 & i & M2 & Sa & N2).
            rewrite (sm_one _ _ _ Q2 M2 M1) in N2.
            rewrite <- (N1 i Sa) in N2. eauto.
        + intros ρ0 [A1 A2] (i & r & B1 & B2 & B3 & B4 & B5).
          split; [|constructor; auto; now apply co_sh].
          rewrite <- (rupd_same i r B2) at 2. constructor; auto; [now constructor|].
          apply nth_error_Some. congruence.
    Qed.
  End search.
End world.

(** ** Soundness *)

(** The inputs [(σ1, m1)] stand for [(ρ, μ)], and the missing conditions [M] are true.
    Then some [(ρ0, μ)] is the meaning of the inputs [(σ0, m1)] of the solution. In this
    inner world, the inputs [(σ, m)] of the summary also stand for [(ρ, μ)]. So the
    linking of [(σ0, m1)] into [(σ, m)] covers [(σ1, m1)]. *)
Theorem abduce_covers J W σ m σ1 m1 ρ μ M σ0 : wfw W → sn J W σ1 ρ → sm J W m1 μ →
  In (M, σ0) (abduce σ m σ1 m1) → Forall (tr (seen J W)) M →
  ∃ ρ0, sn J W σ0 ρ0 ∧ Re J (Some (ρ0, μ)) σ ρ ∧ Rm J (Some (ρ0, μ)) m μ ∧
    co_nv is_top eq σ σ ∧ co_st is_top eq m m.
Proof.
  intros HW S1 S2 I HM.
  assert (In (M, σ0) (cbind (mt_nv true σ σ1 nv_mt) (mt_st true m m1)) →
    ∃ ρ0, sn J W σ0 ρ0 ∧ Re J (Some (ρ0, μ)) σ ρ ∧ Rm J (Some (ρ0, μ)) m μ ∧
    co_nv is_top eq σ σ ∧ co_st is_top eq m m) as X.
  { clear I. intros I.
    assert (solves J W true (cbind (mt_nv true σ σ1 nv_mt) (mt_st true m m1)) rnil
      (fun ρ0 => (Re J (Some (ρ0, μ)) σ ρ ∧ co_nv is_top eq σ σ) ∧
        (Rm J (Some (ρ0, μ)) m μ ∧ co_st is_top eq m m))) as X.
    { eapply solves_bind; [exact HW| | |intros ρ0 A B; exact (conj A B)].
      - apply (mt_ok J W HW true μ); auto. exists nv_mt. split; constructor.
      - intros σ' ρ' S' _ _. apply mt_st_ok; auto. }
    destruct (X _ _ I HM) as (ρ0 & A & _ & _ & D). exists ρ0.
    destruct (D ρ0 (fun _ _ E => E)) as [[D1 D2] [D3 D4]]. auto. }
  destruct σ as [|s|]; try exact (X I). destruct s as [[]| | | | |]; try exact (X I).
  clear X. destruct (mt_st_ok J W HW false μ m1 S2 m σ1 ρ S1 _ _ I HM)
    as (ρ0 & A & _ & E & D).
  rewrite (E eq_refl) in *. exists ρ. destruct (D ρ (fun _ _ E => E)) as [D1 D2].
  repeat split; auto.
  - constructor. econstructor. constructor. reflexivity.
  - apply co_esh. repeat constructor.
Qed.

(** The analysis uses the summary of [e] with the inputs [(σ, m)] for the inputs
    [(σ1, m1)]. *)
Theorem abduce_ok k N W σ m σ1 m1 ρ μ σ1' m1' M σ0 e j o : wfw W → means W σ1 m1 ρ μ →
  co_nv is_top eq σ1 σ1' → co_st is_top eq m1 m1' →
  In (M, σ0) (abduce σ m σ1' m1') → given W M → ev j e ρ μ = Some o →
  shows gcs W o (link_c k N σ0 m1' (eval (cases k N) e σ m)).
Proof.
  intros HW (J1 & R1 & R2) G1 G2 I (J2 & HM) E. set (J := Nat.max J1 J2).
  assert (J1 ≤ J ∧ J2 ≤ J) as [L1 L2] by (unfold J; lia).
  destruct (abduce_covers J W σ m σ1' m1' ρ μ M σ0 HW) as
    (ρ0 & (σ2 & G3 & R3) & R4 & R5 & C1 & C2); auto.
  - exists σ1. split; [exact G1|exact (Re_up _ _ _ _ _ L1 R1)].
  - exists m1. split; [exact G2|exact (Rm_up _ _ _ _ _ L1 R2)].
  - eapply Forall_impl; [|exact HM]. intros q. now apply tr_mono.
  - eapply (modular (fun e => e) _ _ _ _ _ (eval_ok _ _ _ _ _ _ (cases_ops k N))
      (link_c_ok k N) W σ2 m1 ρ0 μ σ m ρ μ); eauto.
    + exists J. split; [exact R3|exact (Rm_up _ _ _ _ _ L1 R2)].
    + exists J. auto.
Qed.

(** The conditions that the caller must ask from its own callers: the missing conditions
    of a solution, and a precondition of the linked summary [C]. *)
Definition abduce_pre (k : option nat) (N : nat) (ok : vl * st → bool) (σ : nv) (m : st)
  (C : cs (vl * st)) (σ1 : nv) (m1 : st) : list (list cnd) :=
  flat_map (fun p => flat_map (glue (fst p)) (pre ok (link_c k N (snd p) m1 C)))
    (abduce σ m σ1 m1).
(** Each of these conditions is sufficient. *)
Theorem abduce_pre_ok k N W σ m σ1 m1 ρ μ σ1' m1' ok K e j r μ' : wfw W →
  means W σ1 m1 ρ μ → co_nv is_top eq σ1 σ1' → co_st is_top eq m1 m1' →
  In K (abduce_pre k N ok σ m (eval (cases k N) e σ m) σ1' m1') → given W K →
  ev j e ρ μ = Some (Done r μ') → ∃ p, ok p = true ∧ tells W r μ' p.
Proof.
  intros HW HM G1 G2 I (J & HK) E. apply in_flat_map in I as ([M σ0] & I1 & I).
  apply in_flat_map in I as (K' & I2 & I). cbn [fst snd] in *.
  destruct (glue_inv J W HW _ _ _ I HK) as [H1 H2].
  eapply pre_ok; [exact HW| |exact I2|exists J; exact H2].
  eapply abduce_ok; eauto. exists J. exact H1.
Qed.
