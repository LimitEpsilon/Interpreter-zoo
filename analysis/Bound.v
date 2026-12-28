(** * An analysis with a bound on the rank of shadows

    The analysis has a parameter [k]. Each shadow with a rank above [k] becomes the top
    value, and an unknown demand shows that the analysis can lose demands. So the bound 0
    gives a worst-case method, and [None] gives the symbolic relational method.

    ** Main definitions

    - [trim]: replace each shadow with a rank above the bound by the top value.
    - [norm]: keep only the first unknown demand of each path.
    - [after r t]: the trace [t], below an unknown demand when an input has no rank.
    - [link_k]: the abstract linking.
    - [bounded]: the analysis as an instance of the signature.
    - [apart]: the analysis of [Link e1 e2] from 2 separate denotations.

    ** Main results

    - [link_k_ok], [bounded_ok]: the 2 conditions of the framework.
    - [bounded_result]: a leaf of the abstract denotation is sound for the result of the
      term, in each environment and in each state.
    - [bounded_con]: when each leaf has the constructor name [c], the result has this
      name.
    - [apart_result]: a leaf of [apart] is sound for the result of the linked program.

    ** Notes

    - The analysis has a second parameter, the fuel [N]. The fuel makes the analysis
      finite for a function that calls itself. Without fuel the result is the top value,
      so the analysis is sound for each [N].
    - A shadow with the top value in it also becomes the top value. For example, this is a
      call with an argument that is the top value.
    - An allocation after an unknown call has an address with the shadow of the call in
      it. When this shadow becomes the top value, the analysis loses the address. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Top Signature Framework Leaves.
Import ListNotations.

(** ** The bound *)

(** The rank [r] is not above the bound [k]. The bound [None] permits each rank. *)
Definition fits (k : option nat) (r : option nat) : bool :=
  match r, k with
  | None, _ => false | Some _, None => true | Some r, Some k => Nat.leb r k
  end.

Section trim.
  Context (k : option nat).
  (** Replace each shadow with a rank above the bound by the top value. *)
  Definition trim_comp (c : comp) : comp := if fits k (rk_comp c) then c else top_c.
  Definition trim_shdw (s : shdw) : shdw := if fits k (rk_shdw s) then s else top.
  Fixpoint trim_nv (σ : nv) : nv :=
    match σ with
    | nv_mt => nv_mt | nv_sh s => nv_sh (trim_shdw s)
    | nv_bd x w σ => nv_bd x (trim_wvl w) (trim_nv σ)
    end
  with trim_wvl w :=
    match w with
    | wvl_v v => wvl_v (trim_vl v) | wvl_mu v => wvl_mu (trim_vl v) | wvl_an _ => w
    end
  with trim_vl v :=
    match v with
    | vl_exp σ => vl_exp (trim_nv σ) | vl_sh s => vl_sh (trim_shdw s)
    | vl_clos x b σ => vl_clos x b (trim_nv σ) | vl_cstr c vs => vl_cstr c (trim_vls vs)
    | vl_ad _ => v
    end
  with trim_vls vs :=
    match vs with vnil => vnil | vcons v vs => vcons (trim_vl v) (trim_vls vs) end.
  Fixpoint trim_st (m : st) : st :=
    match m with
    | st_mt _ => m | st_ans c => st_ans (trim_comp c)
    | st_ref m v => st_ref (trim_st m) (trim_vl v)
    | st_put m a v => st_put (trim_st m) (trim_vl a) (trim_vl v)
    | st_flip m => st_flip (trim_st m)
    | st_fork m v => st_fork (trim_st m) (trim_vl v)
    | st_next m m1 => st_next (trim_st m) (trim_st m1)
    end.
  (** A leaf, a guard or a branch node with a shadow above the bound gets an unknown
      demand. *)
  Fixpoint trim (t : trace (vl * st)) : trace (vl * st) :=
    match t with
    | Bot => Bot
    | Ret (v, m) =>
      if fits k (rmax (rk_vl v) (rk_st m)) then Ret (v, m)
      else unknown (Ret (trim_vl v, trim_st m))
    | Guard u t => if fits k (rk_vl u) then Guard u (trim t) else unknown (trim t)
    | Match s bs =>
      let bs' := map (fun b => (fst b, trim (snd b))) bs in
      if fits k (rk_shdw s) then Match s bs' else unknown (Match top bs')
    end.

  (** Only 1 unknown demand stays on a path. *)
  Fixpoint norm {A} (t : trace A) : trace A :=
    match t with
    | Guard u t => match rk_vl u with None => unknown t | Some _ => Guard u (norm t) end
    | Match s bs => Match s (map (fun b => (fst b, norm (snd b))) bs) | _ => t
    end.
  Lemma norm_co {A A' : Type} R (PA : bool → A → A' → Prop) b t t' : grows PA →
    co_tr is_top R PA b t t' → co_tr is_top R PA b t (norm t').
  Proof.
    intros G H.
    cut (co_tr is_top R PA b t t' ∧ co_tr is_top R PA b t (norm t')); [tauto|].
    revert b t t' H.
    assert (∀ b t t', co_tr is_top R PA b t t' → co_tr is_top R PA true t t') as Up
      by (intros ? ? ? H; eapply late_up; [exact G| |exact H]; auto).
    apply co_tree_rule; cbn [norm].
    - split; constructor.
    - split; now constructor.
    - intros b u u' t t' Hu [H1 H2]. split; [now constructor|].
      destruct (rk_vl u'); [now constructor|]. apply unknown_co; [reflexivity|].
      constructor. eauto.
    - intros b s s' bs bs' Hs F. split; constructor; auto;
        induction F as [|p p' bs bs' (E & H1 & H2) _ IH]; simpl; constructor; auto.
    - intros u t t' [H1 H2]. split; now constructor.
    - intros s bs t' F.
      split; constructor; (eapply Forall_impl; [|exact F]); simpl; tauto.
    - intros b u' t t' Hu [H1 H2]. split; [now apply te_skip|].
      destruct (rk_vl u'); [now apply te_skip|]. now apply unknown_co.
    - intros s' bs' p' t Hs Hp [H1 H2]. split; [eapply te_pick; eauto|].
      eapply te_pick with (p' := (fst p', norm (snd p'))); auto. apply in_map_iff. eauto.
  Qed.

  (** A value with a rank has no top value in it. *)
  (** A part with a rank has no top value in it. So the relation holds for each set [T].
      *)
  Lemma strict_all T R :
    (∀ c c', co_comp no_rank R c c' → rk_comp c' ≠ None → co_comp T R c c') ∧
    (∀ c c', co_shdw no_rank R c c' → rk_shdw c' ≠ None → co_shdw T R c c') ∧
    (∀ c c', co_nv no_rank R c c' → rk_nv c' ≠ None → co_nv T R c c') ∧
    (∀ c c', co_wvl no_rank R c c' → rk_wvl c' ≠ None → co_wvl T R c c') ∧
    (∀ c c', co_vl no_rank R c c' → rk_vl c' ≠ None → co_vl T R c c') ∧
    (∀ c c', co_vls no_rank R c c' → rk_vls c' ≠ None → co_vls T R c c') ∧
    (∀ c c', co_st no_rank R c c' → rk_st c' ≠ None → co_st T R c c').
  Proof.
    co_induct; try (match goal with H : rk_comp (Others _) ≠ None |- _ =>
        apply rk_others_some in H; auto with cov end);
      simpl in *; unfold no_rank in *; simpl in *; rewrite ?S_some, ?rmax_some in *;
      try congruence; intuition auto with cov.
  Qed.
  Lemma fits_some r : fits k r = true → r ≠ None.
  Proof. destruct r; simpl; congruence. Qed.
  (** The change is sound. After it, the only shadow without a rank is [top]. *)
  Lemma trim_shdw_co R s s' : co_shdw no_rank R s s' →
      co_vl is_top R (vl_sh s) (vl_sh (trim_shdw s')).
  Proof.
    intros H. unfold trim_shdw. destruct (fits k (rk_shdw s')) eqn:E.
    - apply fits_some in E. apply co_sh. now apply strict_all.
    - now apply co_top.
  Qed.
  Lemma trim_no_rank s : no_rank s → trim_shdw s = top.
  Proof. unfold no_rank, trim_shdw. now intros ->. Qed.
  Lemma trim_all R :
    (∀ c c', co_comp no_rank R c c' → True) ∧ (∀ c c', co_shdw no_rank R c c' → True) ∧
    (∀ c c', co_nv no_rank R c c' → co_nv is_top R c (trim_nv c')) ∧
    (∀ c c', co_wvl no_rank R c c' → co_wvl is_top R c (trim_wvl c')) ∧
    (∀ c c', co_vl no_rank R c c' → co_vl is_top R c (trim_vl c')) ∧
    (∀ c c', co_vls no_rank R c c' → co_vls is_top R c (trim_vls c')) ∧
    (∀ c c', co_st no_rank R c c' → co_st is_top R c (trim_st c')).
  Proof.
    co_induct; simpl; auto with cov.
    - rewrite trim_no_rank by assumption. now apply co_etop.
    - unfold trim_shdw. destruct (fits k (rk_shdw s')) eqn:E; [|now apply co_etop].
      apply fits_some in E. apply co_esh. now apply strict_all.
    - rewrite trim_no_rank by assumption. now apply co_top.
    - now apply trim_shdw_co.
    - unfold no_rank in *. unfold trim_comp. simpl in *.
      match goal with H : _ = None |- _ => rewrite H end. now apply co_mtop.
    - unfold trim_comp. destruct (fits k (rk_comp c')) eqn:E; [|now apply co_mtop].
      apply fits_some in E. apply co_sans. now apply strict_all.
  Qed.
  Lemma trim_vl_co R v v' : co_vl no_rank R v v' → co_vl is_top R v (trim_vl v').
  Proof. apply (trim_all R). Qed.
  (** The relation on traces before the change. The values can have each shadow without a
      rank. *)
  Notation co_loose R PA := (co_tree no_rank (fun _ => co_vl no_rank R)
    (fun _ => co_shdw no_rank R) (fun _ => PA)).
  (** The set [late T true] is [T], and each set [late T b] is a part of [T]. *)
  Lemma late_true T R :
    (∀ c c', co_nv T R c c' → co_nv (late T true) R c c') ∧
    (∀ c c', co_vl T R c c' → co_vl (late T true) R c c') ∧
    (∀ c c', co_shdw T R c c' → co_shdw (late T true) R c c') ∧
    (∀ c c', co_st T R c c' → co_st (late T true) R c c').
  Proof.
    destruct (co_mono_all T (late T true) R R ltac:(now split))
      as (_ & A2 & A3 & _ & A5 & _ & A7). auto.
  Qed.
  Lemma late_all T R b :
    (∀ c c', co_nv (late T b) R c c' → co_nv T R c c') ∧
    (∀ c c', co_vl (late T b) R c c' → co_vl T R c c') ∧
    (∀ c c', co_shdw (late T b) R c c' → co_shdw T R c c') ∧
    (∀ c c', co_st (late T b) R c c' → co_st T R c c').
  Proof.
    destruct (co_mono_all (late T b) T R R ltac:(now intros s []))
      as (_ & A2 & A3 & _ & A5 & _ & A7). auto.
  Qed.
  (** The change is sound for a trace. *)
  Lemma trim_co R b t t' : co_loose R (co_out no_rank R) b t t' →
      co_tr is_top R (co_outs is_top R) b t (trim t').
  Proof.
    destruct (late_true is_top R) as (_ & Lv & _ & Lm).
    pose proof (late_grows is_top R) as (_ & _ & _ & _ & _ & _ & G).
    assert (∀ b t t', co_tr is_top R (co_outs is_top R) b t t' →
      co_tr is_top R (co_outs is_top R) true t t') as Up
      by (intros ? ? ? H; eapply late_up; [exact G| |exact H]; auto).
    revert b t t'. apply co_tree_rule; cbn [trim].
    - constructor.
    - intros b [v m] [v' m'] [H1 H2]. simpl in H1, H2. destruct (fits _ _) eqn:E.
      + apply fits_some, rmax_some in E as [E1 E2]. constructor.
        split; now apply strict_all.
      + apply unknown_co; [reflexivity|]. constructor.
        split; simpl; [apply Lv|apply Lm]; now apply trim_all.
    - intros b u u' t t' Hu Ht. destruct (fits k (rk_vl u')) eqn:E.
      + constructor; auto. apply fits_some in E. now apply strict_all.
      + apply unknown_co; [reflexivity|]. constructor. eauto.
    - intros b s s' bs bs' Hs F. destruct (fits k (rk_shdw s')) eqn:E.
      + apply fits_some in E. constructor; [now apply strict_all|].
        induction F as [|p p' bs bs' [E' K] _ IH]; simpl; constructor; auto.
      + apply unknown_co; [reflexivity|]. apply te_split. rewrite Forall_forall.
        intros p Hp.
        destruct (F2_left _ _ _ F p Hp) as (p' & B1 & _ & B2).
        eapply te_pick with (p' := (fst p', trim (snd p'))); [reflexivity| |eauto].
        apply in_map_iff. eauto.
    - intros. constructor. auto.
    - intros. constructor. auto.
    - intros b u' t t' Hu Ht. assert (rk_vl u' = None) as ->; [|now apply unknown_co].
      destruct u' as [[]| | | |]; simpl in *; try contradiction; assumption.
    - intros s' bs' p' t Hs Hp Ht. rewrite Hs. apply unknown_co; [reflexivity|].
      eapply te_pick with (p' := (fst p', trim (snd p'))); [reflexivity| |exact Ht].
      apply in_map_iff. eauto.
  Qed.
  (** The relation of a linking is a relation before the change. *)
  Lemma loose {A A' : Type} T R (PA : bool → A → A' → Prop) (PB : A → A' → Prop) b t t' :
    (∀ s, T s → no_rank s) → (∀ i a a', PA i a a' → PB a a') → co_tr T R PA b t t' →
    co_loose R PB b t t'.
  Proof.
    intros HT HP H. destruct (co_mono_all T no_rank R R HT) as (_ & M1 & _ & _ & M2 & _).
    eapply co_tree_mono; [| | | |exact H|apply trall_all]; auto;
      intros i u u' Hu _;
      [apply M2; [now apply (late_all T R i)|auto]|
       apply M1; [now apply (late_all T R i)|auto]|eauto].
  Qed.
  Lemma loose_out R b t t' : co_tr no_rank R (co_outs no_rank R) b t t' →
    co_loose R (co_out no_rank R) b t t'.
  Proof.
    apply loose; auto. intros i p p' []. split; now apply (late_all no_rank R i).
  Qed.
End trim.
Notation co_loose R PA := (co_tree no_rank (fun _ => co_vl no_rank R)
  (fun _ => co_shdw no_rank R) (fun _ => PA)).

(** ** The instance *)

Section bounded.
  Context (k : option nat) (N : nat).
  (** An operation on parts with the rank [r]. The top value in 1 part can hide a call. So
      the operation then starts with an unknown demand. *)
  Definition after (r : option nat) (t : trace (vl * st)) : trace (vl * st) :=
    match r with None => unknown t | Some _ => t end.
  (** The abstract linking: link with the fuel [N], and then apply the bound. *)
  Definition link_k (σ : nv) (m : st) (t : trace (vl * st)) : trace (vl * st) :=
    after (rmax (rk_nv σ) (rk_st m)) (trim k (link_tr (linkb_t N) (linkv_t N) σ m t)).
  (** The instance. It does the operations of the free instance, and then applies the
      bound [k] to the result. *)
  Definition bounded : sig := {|
    V := vl; E := nv; W := wvl; M := st; T := trace (vl * st);
    e0 := E0; m0 := M0; emp := nv_mt; bd := nv_bd; ent := wvl_v; md := vl_exp;
    clos x _ t := vl_clos x (fun _ => t) E0; con c vs := vl_cstr c (vls_of vs);
    addr m := trim_vl k (new_at m 0); coin m := trim_vl k (pick_at m 0);
    alloc := st_ref; toss := st_flip; spawn := st_fork;
    ret v m := after (rmax (rk_vl v) (rk_st m)) (Ret (v, m));
    seq t h := norm (let* (v, m) := t in h v m);
    run σ m _ t := link_k σ m t;
    rd x := trim k (rd (free N) x);
    ap f a m := after (rmax (rk_vl f) (rmax (rk_vl a) (rk_st m)))
      (trim k (let* (v, m') := State.Semantics.ap (linkb_t N) f a m in
        match f with vl_sh _ => demand v (Ret (v, m')) | _ => Ret (v, m') end));
    enter v h := let* σ := oret (to_nv v) in
      if fits k (rk_nv σ) then demand (vl_exp σ) (h σ) else unknown (h σ);
    knot x _ t h :=
      let* (v, m) := killg 1 (link_k (nv_bd x (wvl_an (F 1)) E0) M0 t) in
      let u := wvl_mu (su_vl (cl 1) 0 v) in h u (su_st (nm (sub 1 u)) 0 m);
    sw v bs :=
      match v with
      | vl_cstr c vs => pick_br c (of_vls vs) bs
      | vl_sh s =>
        let bs' := map (fun '(c, i, h) => ((c, i), h (map (trim_vl k) (fields s c i)))) bs
        in if fits k (rk_shdw s) then Match s bs' else unknown (Match s bs')
      | _ => Bot
      end;
    get a m := trim k (get (free N) a m); put a v m := trim k (put (free N) a v m);
    yld := trim k (yld (free N)) |}.

  Notation gvv := (co_vl is_top eq).
  Notation gee := (co_nv is_top eq).
  Notation gww := (co_wvl is_top eq).
  Notation gmm := (co_st is_top eq).
  Notation gtt := (co_tr is_top eq (co_outs is_top eq) false).
  (** The relations of the instance have only [top] as a top value. *)
  Lemma up_all :
    (∀ v v', gvv v v' → co_vl no_rank eq v v') ∧
    (∀ v v', gee v v' → co_nv no_rank eq v v') ∧
    (∀ v v', gmm v v' → co_st no_rank eq v v').
  Proof.
    destruct (co_mono_all is_top no_rank eq eq top_rank)
      as (_ & _ & H1 & _ & H2 & _ & H3).
    repeat split; intros; auto.
  Qed.
  (** The same relation below a node, and after an unknown demand. *)
  Lemma after_ok r b t t' : (r ≠ None → co_tr is_top eq (co_outs is_top eq) b t t') →
    co_tr is_top eq (co_outs is_top eq) true t t' →
    co_tr is_top eq (co_outs is_top eq) b t (after r t').
  Proof.
    intros H1 H2. destruct r; simpl; [apply H1; discriminate|]. now apply unknown_co.
  Qed.
  Lemma gtt_up b t t' : gtt t t' → co_tr is_top eq (co_outs is_top eq) b t t'.
  Proof. apply late_up; [apply late_grows|discriminate]. Qed.
  (** The abstract linking is sound. This is the first condition. *)
  Theorem link_k_ok : link_sound gee gmm gtt link_k.
  Proof.
    intros n σ m t σ' m' t' H1 H2 Ht. destruct (linkb_t_co N n) as [L1 L2].
    destruct up_all as (_ & Ue & Um). apply Ue in H1. apply Um in H2.
    apply after_ok.
    - intros [E1 E2]%rmax_some. apply trim_co, loose_out, link_tr_co; auto;
        now apply (strict_all (nr false)).
    - apply trim_co, loose_out, link_tr_co; auto using gtt_up; now apply late_true.
  Qed.
  (** The names of a denotation, and the bodies of the closures of the instance. *)
  Lemma sup_dead_all :
    (∀ c k, wf_comp (fun ℓ => ℓ = 0) k c → sup_comp c = 0) ∧
    (∀ c k, wf_shdw (fun ℓ => ℓ = 0) k c → sup_shdw c = 0) ∧
    (∀ c k, wf_nv (fun ℓ => ℓ = 0) k c → sup_nv c = 0) ∧
    (∀ c k, wf_wvl (fun ℓ => ℓ = 0) k c → sup_wvl c = 0) ∧
    (∀ c k, wf_vl (fun ℓ => ℓ = 0) k c → sup_vl c = 0) ∧
    (∀ c k, wf_vls (fun ℓ => ℓ = 0) k c → sup_vls c = 0) ∧
    (∀ c k, wf_st (fun ℓ => ℓ = 0) k c → sup_st c = 0).
  Proof.
    apply dom_mutind; simpl; intros; auto;
      repeat match goal with H : _ ∧ _ |- _ => destruct H end;
      repeat match goal with H : ∀ k, _ → _ = 0 |- _ => erewrite H by eassumption;
        clear H end;
      auto. destruct a; auto.
  Qed.
  Lemma body_ok e t' : (∀ n, gtt (denote n e) t') → co_body (den e) (fun _ => t').
  Proof.
    intros H n j. unfold den.
    destruct sup_dead_all as (_ & S1 & _ & _ & S2 & _ & S3).
    pose proof (wf_denote n e (fun ℓ => ℓ = 0) eq_refl) as W.
    eapply co_tree_mono; [| | | |exact (H n)|exact W]; auto.
    1,2: intros i u u' Hu Wu; eapply (co_mono_all (late is_top i) _ eq dead_pair);
      [auto|exact Hu|]; intros a a' <- La _;
      first [rewrite (S2 _ _ Wu) in La|rewrite (S1 _ _ Wu) in La]; split; lia.
    intros i u u' [Hu Hm] [Wu Wm].
    split; (eapply (co_mono_all (late is_top i) _ eq dead_pair); [auto|eassumption|]);
      intros a a' <- La _;
      [rewrite (S2 _ _ Wu) in La|rewrite (S3 _ _ Wm) in La]; split; lia.
  Qed.
  (** Lists of values. *)
  Lemma vls_co R vs vs' : Forall2 (co_vl is_top R) vs vs' →
      co_vls is_top R (vls_of vs) (vls_of vs').
  Proof. induction 1; simpl; auto with cov. Qed.
  Lemma of_co R vs vs' : co_vls is_top R vs vs' →
      Forall2 (co_vl is_top R) (of_vls vs) (of_vls vs').
  Proof. intros H. ind H; simpl; auto. Qed.

  (** The fields of a shadow, and the fields of the top value. *)
  Lemma fields_co s s' c i : co_vl no_rank eq (vl_sh s) (vl_sh s') →
    Forall2 gvv (fields s c i) (map (trim_vl k) (fields s' c i)).
  Proof.
    intros H. unfold fields. rewrite map_map.
    induction (List.seq 0 i); simpl; constructor; auto.
    inversion H; subst.
    - apply (trim_vl_co k eq _ (vl_sh (Dstr s' c a))). constructor. unfold no_rank in *.
      simpl. now rewrite H2.
    - apply (trim_vl_co k eq _ (vl_sh (Dstr s' c a))). auto with cov.
  Qed.
  Lemma fields_top (vs : list vl) s' c i : no_rank s' → List.length vs = i →
    Forall2 gvv vs (map (trim_vl k) (fields s' c i)).
  Proof.
    intros H <-. unfold fields. rewrite map_map. generalize 0.
    induction vs; simpl; intros; constructor; auto.
    rewrite trim_no_rank; [now apply co_top|]. unfold no_rank in *. simpl. now rewrite H.
  Qed.
  (** The selection of a branch. *)
  Lemma pick_br_in {A} c vs (bs : list (cstr * nat * (list vl → trace A))) :
    pick_br c vs bs = Bot ∨ ∃ b, In b bs ∧ snd (fst b) = List.length vs ∧
      pick_br c vs bs = snd b vs.
  Proof.
    induction bs as [|[[c' n'] h] bs IH]; simpl; auto.
    destruct (String.eqb c c' && Nat.eqb (List.length vs) n')%bool eqn:E.
    - right. apply andb_true_iff in E as [_ E]. apply Nat.eqb_eq in E.
      eexists. split; [now left|]. auto.
    - destruct IH as [IH|(b & ? & ? & ?)]; eauto 10.
  Qed.

  (** A read of a cell waits only for a shadow of a read. *)
  Lemma look_wait m a s : look m a = Wait s → isopen (vl_sh s) = true.
  Proof.
    assert (walk m a = Wait s → isopen (vl_sh s) = true) as X.
    { induction m; simpl; try discriminate; auto; try (now intros [= <-]);
        destruct (acmp _ _) as [[]|]; auto; try discriminate; now intros [= <-]. }
    destruct a; simpl; auto; discriminate.
  Qed.

  (** Each operation is sound. This is the second condition. *)
  Theorem bounded_ok : ops_sound bounded gvv gee gww gmm gtt.
  Proof.
    destruct up_all as (Uv & Ue & Um).
    assert (∀ v v', gvv v v' → rk_vl v' ≠ None → co_vl (nr false) eq v v') as Sv
      by (intros v v' H; apply (strict_all (nr false)), Uv, H).
    assert (∀ v v', gmm v v' → rk_st v' ≠ None → co_st (nr false) eq v v') as Sm
      by (intros v v' H; apply (strict_all (nr false)), Um, H).
    destruct (late_true no_rank eq) as (_ & Tv & _ & Tm).
    destruct (late_true is_top eq) as (Te & _).
    constructor; try (simpl; auto with cov; fail).
    - intros x e t' H. apply co_clos; [auto with cov|]. apply body_ok, H.
    - intros c vs vs' F. apply co_cstr, vls_co, F.
    - intros m m' H. apply trim_vl_co, (late_all no_rank eq true), new_at_co, Tm, Um, H.
    - intros m m' H. apply trim_vl_co, (late_all no_rank eq true), pick_at_co, Tm, Um, H.
    - intros v m v' m' H1 H2. apply after_ok.
      + intros [E1 E2]%rmax_some. constructor.
        split; [apply (strict_all (late is_top false)), E1|
          apply (strict_all (late is_top false)), E2]; auto.
      + constructor. split; now apply late_true.
    - intros n t t' h h' Ht K. apply norm_co; [apply late_grows|].
      eapply co_bind; [exact Ht|].
      intros i [v m] [v' m'] _ [H1 H2]. apply gtt_up, K; now apply (late_all is_top eq i).
    - apply (run_link gee gmm gtt link_k); [constructor|exact link_k_ok].
    - intros n x. apply trim_co. simpl. constructor; [|constructor; split]; simpl;
        auto 7 with cov.
    - intros n f f' a a' m m' Hf Ha Hm.
      assert (∀ i, co_vl (nr i) eq f f' → co_vl (nr i) eq a a' → co_st (nr i) eq m m' →
        co_tr is_top eq (co_outs is_top eq) i (ap (free n) f a m) (trim k
          (let* (v, m1) := State.Semantics.ap (linkb_t N) f' a' m' in
            match f' with vl_sh _ => demand v (Ret (v, m1)) | _ => Ret (v, m1) end)))
        as X.
      { intros i Hf1 Ha1 Hm1. apply trim_co, loose_out.
        destruct Hf1 as [f s' [-> H]| | |x b b' σ σ' Hs Hb| |]; try (constructor; fail).
        - assert (no_rank (Ans (Call s' a' m'))) as Z.
          { unfold no_rank in *. simpl. now rewrite H. }
          simpl. apply te_skip; [exact Z|]. now apply co_tree_all, co_any.
        - simpl. constructor; [auto with cov|]. constructor. split; simpl; auto with cov.
        - eapply co_bind;
            [apply (ap_co _ _ (proj1 (linkb_t_co N n)) eq eq_refl i); eauto with cov|].
          intros j [v m1] [v' m1'] _ Ho. constructor. exact Ho. }
      cbn [ap bounded]. apply after_ok.
      + intros [E1 [E2 E3]%rmax_some]%rmax_some. apply X; auto.
      + apply X; auto.
    - intros n v v' h h' Hv K. cbn [enter bounded free].
      eapply co_bind with (PA := fun _ => gee); [apply co_oret, to_nv_co, Hv|].
      intros i σ σ' _ Hσ. simpl. destruct (fits k (rk_nv σ')) eqn:E.
      + apply fits_some in E. apply demand_co; [|now apply gtt_up, K].
        apply co_exp. apply (strict_all (late is_top i)); auto.
      + apply unknown_co; [reflexivity|]. apply demand_left. now apply gtt_up, K.
    - intros n x e t t' h h' Ht K. cbn [knot free bounded].
      assert (gtt (linkb n (nv_bd x (wvl_an (F 1)) E0) M0 (den e))
        (link_k (nv_bd x (wvl_an (F 1)) E0) M0 t')) as L.
      { apply (run_link gee gmm gtt link_k) with (t := t);
          [constructor|exact link_k_ok| | |exact Ht]; auto 7 with cov. }
      assert (∀ i g j s, late is_top i s → late is_top i (su_shdw g j s)) as Su
        by (intros i g j s; apply late_su, top_su).
      eapply co_bind.
      + unfold killg. eapply co_tmap; [| | | | |exact L].
        1,2: intros i u u' Hu; eapply (co_su_all (late is_top i) (Su i) eq eq);
          [| |exact Hu]; simpl; [constructor|]; intros _ a a' <-; constructor;
          reflexivity.
        * intros i a a' Ha. exact Ha.
        * intros u. apply open_su. intros s. apply top_su.
        * intros s. apply top_su.
      + intros i [v m] [v' m'] _ [H1 H2]. simpl in H1, H2.
        apply (late_all is_top eq i) in H1, H2.
        assert (gvv (su_vl (cl 1) 0 v) (su_vl (cl 1) 0 v')) as Q.
        { eapply (co_su_all is_top top_su eq eq); [| |exact H1]; simpl; [constructor|].
          intros j a a' <-. destruct (Nat.eqb a 1); now constructor. }
        apply gtt_up, K; [now constructor|].
        eapply (co_su_all is_top top_su eq eq); [| |exact H2]; simpl; [constructor|].
        intros j a a' <-. unfold sub. destruct (Nat.eqb a 1); now constructor.
    - intros n v v' bs bs' Hv F. destruct Hv; try (constructor; fail).
      + cbn [sw bounded]. replace (fits k (rk_shdw s')) with false by now rewrite H.
        apply top_rank in H as Hr. apply unknown_co; [reflexivity|].
        assert (∀ b vs, In b bs → List.length vs = snd (fst b) →
          co_tr is_top eq (co_outs is_top eq) true (snd b vs) (Match s' (map
            (fun '(c, i, h) => ((c, i), h (map (trim_vl k) (fields s' c i)))) bs'))) as P.
        { intros b vs Hb Hl.
          destruct (F2_left _ _ _ F b Hb) as ([[c' i'] h'] & B1 & B2 & B3).
          eapply te_pick; [exact H|apply in_map_iff; exists (c', i', h'); eauto|].
          cbn [snd]. apply gtt_up, B3. apply fields_top; auto. rewrite Hl, B2.
          reflexivity. }
        destruct v; try (constructor; fail); cbn [sw free].
        * apply te_split, Forall_map, Forall_forall. intros [[c i] h] Hb. cbn [snd].
          apply (P (c, i, h)); auto. unfold fields. now rewrite length_map, length_seq.
        * destruct (pick_br_in c (of_vls vs) bs) as [->|(b & B1 & B2 & ->)];
            [constructor|]. apply P; auto.
      + cbn [sw free bounded].
        assert (∀ i, co_shdw (late is_top i) eq s s' →
          co_tr is_top eq (co_outs is_top eq) i
          (Match s (map (fun '(c, i, h) => ((c, i), h (fields s c i))) bs))
          (Match s' (map (fun '(c, i, h) =>
            ((c, i), h (map (trim_vl k) (fields s' c i)))) bs'))) as X.
        { intros i Hs. constructor; auto. clear Hs.
          induction F as [|[[c j] h] [p h'] bs bs' [E K] _ IH]; simpl; constructor; auto.
          simpl in E. subst p. split; auto. cbn [snd].
          apply gtt_up, K, fields_co. auto with cov. }
        destruct (fits k (rk_shdw s')) eqn:E.
        * apply fits_some in E. apply X, strict_all; auto.
          assert (co_vl no_rank eq (vl_sh s) (vl_sh s')) as Y by auto with cov.
          inversion Y; subst; [congruence|assumption].
        * apply unknown_co; [reflexivity|]. apply X. now apply late_true.
      + cbn [sw free bounded]. pose proof (of_co _ _ _ H) as Hl.
        assert (List.length (of_vls vs) = List.length (of_vls vs')) as El.
        { clear - Hl. induction Hl; simpl; auto. }
        induction F as [|[[c1 i] h] [p h'] bs bs' [E K] _ IH]; simpl; [constructor|].
        simpl in E. subst p. rewrite <- El. destruct (_ && _)%bool; auto.
    - intros n a m a' m' Ha Hm. apply Uv in Ha. apply Um in Hm. apply trim_co.
      pose proof (look_co true eq m m' a a' (Tm _ _ Hm) (Tv _ _ Ha)) as L.
      cbn [get free]. unfold dr. destruct (late_all no_rank eq true) as (_ & Fv & Fs & _).
      destruct (look m' a') as [v'|s'|] eqn:E'; simpl in L.
      + destruct (look m a); try contradiction. constructor. split; auto.
      + simpl. unfold demand at 2. rewrite (look_wait _ _ _ E').
        destruct L as [[_ L]|(s & E & L)].
        * apply te_skip; [exact L|]. destruct (look m a); simpl; [|apply demand_left|];
            constructor; split; simpl; auto with cov.
        * rewrite E. simpl. unfold demand. rewrite (look_wait _ _ _ E).
          constructor; [|constructor; split]; simpl; auto with cov.
      + destruct (look m a); try contradiction. constructor.
    - intros n a a' v v' m m' Ha Hv Hm. apply Uv in Ha, Hv. apply Um in Hm. apply trim_co.
      pose proof (look_co true eq m m' a a' (Tm _ _ Hm) (Tv _ _ Ha)) as L.
      cbn [put free]. unfold dr. destruct (late_all no_rank eq true) as (_ & Fv & Fs & _).
      assert (co_out no_rank eq (v, st_put m a v) (v', st_put m' a' v')) as O
        by (split; simpl; auto with cov).
      destruct (look m' a') as [v1'|s'|] eqn:E'; simpl in L.
      + destruct (look m a); try contradiction. constructor. exact O.
      + simpl. unfold demand at 2. rewrite (look_wait _ _ _ E').
        destruct L as [[_ L]|(s & E & L)].
        * apply te_skip; [exact L|]. destruct (look m a); simpl; [|apply demand_left|];
            constructor; exact O.
        * rewrite E. simpl. unfold demand. rewrite (look_wait _ _ _ E).
          constructor; [|constructor; exact O]. auto with cov.
      + destruct (look m a); try contradiction. constructor.
    - intros n. apply trim_co. simpl. constructor; [|constructor; split]; simpl;
        auto 7 with cov.
  Qed.
End bounded.

(** ** The result of a term *)

(** A property of each abstract leaf gives a property of each leaf. *)
Lemma co_leaves {A A' : Type} T PG PS (PA : bool → A → A' → Prop) (P : A' → Prop) b
  t t' : co_tree T PG PS PA b t t' → leaves P t' →
  leaves (fun a => ∃ i a', PA i a a' ∧ P a') t.
Proof.
  revert b t t'.
  apply (co_tree_rule _ _ _ _
    (fun _ t t' => leaves P t' → leaves (fun a => ∃ i a', PA i a a' ∧ P a') t));
    try (simpl; eauto; fail).
  - intros i s s' bs bs' _ F L. apply leaves_match in L. apply leaves_match.
    induction F as [|b b' bs bs' [_ K] _ IH]; inversion L; subst; constructor; auto.
  - intros s bs t' F L. apply leaves_match. rewrite Forall_forall in *. auto.
  - intros s' bs' b' t _ Hb K L. apply leaves_match in L. rewrite Forall_forall in L.
    auto.
Qed.

Section result.
  Context (k : option nat) (N : nat).
  (** The leaf [p'] is sound for a leaf that stands for the result [r] and the store
      [μ']. *)
  Definition tells W (r : rvl) (μ' : rst) (p' : vl * st) : Prop :=
    ∃ J p, leafo J W (Done r μ') p ∧ co_out is_top eq p p'.
  (** A leaf of a sound abstract trace tells the result. *)
  Lemma shows_leaf W r μ' (P : vl * st → Prop) t' :
    shows (co_tr is_top eq (co_outs is_top eq) false) W (Done r μ') t' → leaves P t' →
    ∃ p', tells W r μ' p' ∧ P p'.
  Proof.
    intros (t & G & J & F) L.
    destruct (done_leaf _ _ _ _ _ _ F (co_leaves _ _ _ _ _ _ _ _ G L))
      as (p & Lp & i & p' & G' & Hp).
    exists p'. split; [exists J, p|]; auto. split; auto.
    destruct G'. split; now apply (late_all is_top eq i).
  Qed.
  (** Each property of the abstract leaves holds for a leaf that tells the result. *)
  Theorem bounded_result e (P : vl * st → Prop) ρ μ j r μ' :
    leaves P (den_in (bounded k N) e) → rwf_env anyl 0 ρ → rwf_st anyl μ →
    ev j e ρ μ = Some (Done r μ') → ∃ p', tells (Some (ρ, μ)) r μ' p' ∧ P p'.
  Proof.
    intros L H1 H2 E. eapply shows_leaf; [|exact L].
    exact (denote_shows (bounded k N) _ _ _ _ _ (bounded_ok k N) ρ μ j e _ H1 H2 E).
  Qed.
  (** The value of a leaf has the constructor name [c]. *)
  Definition has_con (c : cstr) (p : vl * st) : Prop := ∃ vs, fst p = vl_cstr c vs.
  Lemma tells_con W r μ' c p' : tells W r μ' p' → has_con c p' → ∃ rs, r = r_cstr c rs.
  Proof.
    intros (J & [v m] & [L _] & [G _]) [vs E]. simpl in *. rewrite E in G.
    inversion G; subst. inversion L; subst. eauto.
  Qed.
  Corollary bounded_con e c ρ μ j r μ' :
    leaves (has_con c) (den_in (bounded k N) e) → rwf_env anyl 0 ρ → rwf_st anyl μ →
    ev j e ρ μ = Some (Done r μ') → ∃ rs, r = r_cstr c rs.
  Proof.
    intros L H1 H2 E. destruct (bounded_result e _ ρ μ j r μ' L H1 H2 E) as (p' & T & C).
    exact (tells_con _ _ _ _ _ T C).
  Qed.

  (** The analysis of a linked program that starts in the empty store with the oracle [ω].
      It uses only the 2 abstract denotations and the abstract linking. *)
  Definition apart (ω : nat → bool) (e1 e2 : tm) : trace (vl * st) :=
    seq (bounded k N) (link_k k N nv_mt (st_mt ω) (den_in (bounded k N) e1))
      (fun v m => enter (bounded k N) v
        (fun σ => link_k k N σ m (den_in (bounded k N) e2))).
  Theorem apart_result ω e1 e2 (P : vl * st → Prop) j r μ' : leaves P (apart ω e1 e2) →
    ev j (Link e1 e2) rnil (mk [] 0 ω [] None) = Some (Done r μ') →
    ∃ p', tells None r μ' p' ∧ P p'.
  Proof.
    intros L E. eapply shows_leaf; [|exact L].
    apply (linked (bounded k N) _ _ _ _ _ (link_k k N) (bounded_ok k N) (link_k_ok k N)
      None nv_mt (st_mt ω) rnil (mk [] 0 ω [] None) nv_mt (st_mt ω) j e1 e2);
      auto with cov.
    - exact I.
    - exists 0. split; constructor.
  Qed.
End result.
