(** * An analysis of the demands

    A run of a thread stops at a yield. In the shadow semantics, this is a guard on the
    answer of a yield. So an analysis of threads must know the demands of each path, and
    not only its result. This file adds the demands to the instance [cases]. A demand has
    conditions, as a result has.

    ** Main definitions

    - [dmd δ t u]: the path that [δ] selects in [t] demands the value [u].
    - [dems k t]: the demands of the trace [t] with their conditions.
    - [cdem]: the cases of the results, and the cases of the demands.
    - [gds t r]: the cases [r] have the result and each demand of each path of [t].
    - [link_s k N]: the abstract linking.
    - [stops k N]: the instance.
    - [halts J W μ' u']: the demand [u'] tells that the run stops in the state [μ'].

    ** Main results

    - [link_tr_dmd]: a demand after linking comes from the linking of a demand or from the
      linking of a leaf.
    - [link_s_ok]: the abstract linking is sound.
    - [stops_ops]: each operation of the instance is sound.
    - [stops_result]: each run that stops has a demand with true conditions, and this
      demand tells the state of the stop.

    ** Notes

    - The demand [top] is an unknown demand. It says that the path can have each demand.
    - The number of the demands is important for the speed. The function [slim] removes a
      demand when an earlier demand with fewer conditions is the same or unknown. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases.
Import ListNotations.
Local Open Scope list_scope.

(** ** The demands on a path *)

(** The path that [δ] selects in [t] has a guard for the value [u], or it has a branch
    on [u]. *)
Definition dmd {A} (δ : valuation) (t : trace A) (u : vl) : Prop :=
  wp {| Og := fun _ => True; Om := isc δ; Sg := eq u; Sm := fun s => u = vl_sh s |}
    (fun _ => False) t.

Section path.
  Context (δ : valuation).
  (** The demands of each constructor and of each operation on traces. *)
  Lemma dmd_guard {A} v (t : trace A) u : dmd δ (Guard v t) u ↔ u = v ∨ dmd δ t u.
  Proof. unfold dmd. simpl. tauto. Qed.
  Lemma dmd_match {A} s bs u : dmd δ (Match s bs : trace A) u ↔ u = vl_sh s ∨
    ∃ c n, isc δ s c n ∧ dmd δ (sel c n bs) u.
  Proof. unfold dmd. rewrite wp_match. reflexivity. Qed.
  Lemma dmd_demand {A} v (t : trace A) u : dmd δ (demand v t) u →
    (isopen v = true ∧ u = v) ∨ dmd δ t u.
  Proof. unfold demand. destruct (isopen v); [rewrite dmd_guard; tauto|auto]. Qed.
  Lemma dmd_oret {A} (o : option A) u : ¬ dmd δ (oret o) u.
  Proof. unfold dmd. destruct o; simpl; tauto. Qed.
  (** The demands of a sequence. *)
  Lemma dmd_bind {A B} (t : trace A) (k : A → trace B) u : dmd δ (bind t k) u →
    dmd δ t u ∨ ∃ a, pth δ t a ∧ dmd δ (k a) u.
  Proof.
    revert t. apply (tree_mutind (fun t => dmd δ (bind t k) u →
        dmd δ t u ∨ ∃ a, pth δ t a ∧ dmd δ (k a) u)
      (fun bs => ∀ c n, dmd δ (bind (sel c n bs) k) u →
        dmd δ (sel c n bs) u ∨ ∃ a, pth δ (sel c n bs) a ∧ dmd δ (k a) u)).
    - intros [].
    - intros a H. right. exists a. split; [reflexivity|exact H].
    - intros v t IH H. cbn [bind] in H. apply dmd_guard in H as [->|H].
      + left. apply dmd_guard. auto.
      + destruct (IH H) as [H1|(a & P & H1)]; [left; apply dmd_guard; auto|].
        right. exists a. split; auto. now apply pth_guard.
    - intros s bs IH H.
      change (bind (Match s bs) k)
        with (Match s (map (fun b => (fst b, bind (snd b) k)) bs)) in H.
      apply dmd_match in H as [->|(c & n & C & H)]; [left; apply dmd_match; auto|].
      pose proof (sel_map (fun t => bind t k) eq_refl c n bs) as E. cbv beta in E.
      rewrite E in H. destruct (IH c n H) as [H1|(a & P & H1)].
      + left. apply dmd_match. eauto.
      + right. exists a. split; auto. apply pth_match. eauto.
    - intros c n [].
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
End path.

(** The observer that stops at the demands in [Z] stops at 1 of them. *)
Lemma wp_dmd {A} (O : obs) δ (t : trace A) : (∀ s c n, Om O s c n → isc δ s c n) →
  (∀ s, ¬ Sm O s) → wp O (fun _ => False) t → ∃ u, Sg O u ∧ dmd δ t u.
Proof.
  intros Hm Hs. revert t. apply (tree_mutind
    (fun t => wp O (fun _ => False) t → ∃ u, Sg O u ∧ dmd δ t u)
    (fun bs => ∀ c n, wp O (fun _ => False) (sel c n bs) →
      ∃ u, Sg O u ∧ dmd δ (sel c n bs) u)); try (intros; contradiction).
  - intros u t IH [H|[_ H]]; [exists u; split; auto; apply dmd_guard; auto|].
    destruct (IH H) as (v & H1 & H2). exists v. split; auto. apply dmd_guard. auto.
  - intros s bs IH H. apply wp_match in H as [H|(c & n & H1 & H2)]; [destruct (Hs _ H)|].
    destruct (IH c n H2) as (v & H3 & H4). exists v. split; auto. apply dmd_match.
    right. exists c, n. auto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** ** The cases of the demands *)

Section demands.
  Context (k : option nat).
  Notation dom u := (co_vl is_top eq u).
  (** The demand for a value above the bound is unknown. *)
  Definition dem (u : vl) : vl := if fits k (rk_vl u) then u else vl_sh top.
  (** The cases of the demands of a trace. An unknown demand stands for itself and for
      each demand after it. *)
  Fixpoint dems {A} (t : trace A) : cs vl :=
    match t with
    | Bot | Ret _ => []
    | Guard u t =>
      if fits k (rk_vl u) then ([], u) :: dems t else [([], vl_sh top)]
    | Match s bs =>
      if fits k (rk_shdw s) then
        ([], vl_sh s) :: flat_map (fun b =>
          join (ask k (vl_sh s) (fst (fst b)) (snd (fst b))) (dems (snd b))) bs
      else [([], vl_sh top)]
    end.
  (** The unknown demand is sound for each demand. *)
  Lemma dom_top u : dom u (vl_sh top). Proof. constructor. reflexivity. Qed.
  Lemma has_top δ u : has δ [([], vl_sh top)] (dom u).
  Proof. exists [], (vl_sh top). simpl. auto using dom_top. Qed.

  Context (δ : valuation) (H : good δ).
  Lemma has_cons {A} p (C : cs A) P : has δ C P → has δ (p :: C) P.
  Proof. intros (K & a & I & F & HP). exists K, a. simpl. auto. Qed.
  (** The demands of a trace have a case with true conditions. *)
  Lemma dems_ok {A A'} (PA : A → A' → Prop) t t' u :
    co_loose eq PA false t t' → dmd δ t u → has δ (dems t') (dom u).
  Proof.
    intros T. revert u. remember false as i eqn:Ei. revert i t t' T Ei.
    apply (co_tree_rule _ _ _ _ (fun i t t' => i = false → ∀ u, dmd δ t u →
      has δ (dems t') (dom u))); cbn [dems]; try discriminate.
    - intros _ t' _ u [].
    - intros _ a a' Ha _ u [].
    - intros i v v' t t' Hv IH E u D.
      destruct (fits k (rk_vl v')) eqn:F; [|apply has_top].
      apply dmd_guard in D as [->|D]; [|apply has_cons; auto].
      exists [], v'. simpl. repeat split; auto.
      apply strict_all; auto. now apply fits_some in F.
    - intros i s s' bs bs' Hs F E u D. destruct (fits k (rk_shdw s')) eqn:X;
        [|apply has_top].
      apply dmd_match in D as [->|(c & n & C & D)].
      + exists [], (vl_sh s'). simpl. repeat split; auto. apply co_sh.
        apply strict_all; auto. now apply fits_some in X.
      + apply has_cons. assert (some_of δ (ask k (vl_sh s') c n)) as Q
          by (eapply ask_ok; [exact H|apply co_sh; exact Hs|exact C]).
        induction F as [|[[c1 n1] t] [p' t'] bs bs' [E1 K] _ IH]; simpl in D;
          [destruct D|].
        simpl in E1, K. subst p'. cbn [flat_map fst snd].
        destruct (String.eqb c c1 && Nat.eqb n n1)%bool eqn:B.
        * apply andb_prop in B as [B1 B2]. apply String.eqb_eq in B1.
          apply Nat.eqb_eq in B2.
          subst c1 n1.
          destruct (join_ok δ H _ _ _ Q (K E u D)) as (K1 & a' & I & F1 & HP).
          exists K1, a'. repeat split; auto. apply in_or_app. auto.
        * destruct (IH D) as (K1 & a' & I & F1 & HP). exists K1, a'. repeat split; auto.
          apply in_or_app. auto.
    - intros b v' t t' Hv _ E u D.
      replace (fits k (rk_vl v')) with false; [apply has_top|].
      destruct v' as [[|s| ]|s| | |]; simpl in Hv; try contradiction; red in Hv; simpl;
        now rewrite Hv.
  Qed.
End demands.

(** ** The demands of a linked trace *)

(** The demand for the value [v] after linking. A known value has no demand. *)
Definition mark (v : vl) : trace unit :=
  match v with vl_sh _ | vl_exp (nv_sh _) => Guard v (Ret tt) | _ => Ret tt end.
Lemma mark_co (T : shdw → Prop) R b u u' : co_vl (late T b) R u u' →
  co_tr T R (fun _ _ _ => True) b (mark u) (mark u').
Proof.
  assert (∀ b, co_tr T R (fun _ (_ _ : unit) => True) b (Ret tt) (Ret tt)) as X
    by (intros; apply te_ret; exact I).
  assert (∀ u, co_tr T R (fun _ (_ _ : unit) => True) true (mark u) (Ret tt)) as Y.
  { intros v. destruct v as [[|s| ]|s| | |]; simpl; auto; apply te_drop; auto. }
  intros H. destruct H as [u s' [E H]|σ σ' H|s s' H| | |]; simpl; auto.
  - subst b. apply te_skip; auto.
  - inversion H as [σ0 s' [E H1]| |s s' H1|]; subst; simpl; auto.
    + apply te_skip; auto. exact (Y (vl_exp σ)).
    + constructor; auto with cov.
  - constructor; auto with cov.
Qed.

Section link.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  Context (σ : nv) (m0 : st) (δ : valuation).
  Notation LV := (link_vl en lk σ m0). Notation LS := (link_shdw en lk σ m0).
  Notation LM := (link_st en lk σ m0).
  (** A demand after linking comes from a demand or from the leaf before linking. *)
  Lemma link_tr_dmd t u : dmd δ (link_tr en lk σ m0 t) u →
    (∃ w, dmd (below en lk σ m0 δ) t w ∧ dmd δ (let* v := LV w in mark v) u) ∨
    (∃ p, pth (below en lk σ m0 δ) t p ∧
      dmd δ (let* v := LV (fst p) in let* m := LM (snd p) in Ret (v, m)) u).
  Proof.
    set (B := below en lk σ m0 δ).
    set (G := fun t => (∃ w, dmd B t w ∧ dmd δ (let* v := LV w in mark v) u) ∨
      (∃ p, pth B t p ∧ dmd δ (let* v := LV (fst p) in let* m := LM (snd p) in
        Ret (v, m)) u)). change (dmd δ (link_tr en lk σ m0 t) u → G t).
    assert (∀ {A B} (t : trace A) (k : A → trace B) a, pth δ t a → dmd δ (k a) u →
      dmd δ (bind t k) u) as Bi.
    { intros A B0 t0 k a P D. unfold dmd. apply wp_bind. eapply wp_ole; [| |exact P].
      - repeat split; simpl; tauto.
      - intros ? <-. exact D. }
    assert (∀ {A B} (t : trace A) (k : A → trace B), dmd δ t u → dmd δ (bind t k) u)
      as Bl.
    { intros A B0 t0 k D. unfold dmd. apply wp_bind.
      eapply wp_ole; [apply ole_refl| |exact D].
      intros ? []. }
    revert t. apply (tree_mutind (fun t => dmd δ (link_tr en lk σ m0 t) u → G t)
      (fun bs => ∀ c n, dmd δ (link_tr en lk σ m0 (sel c n bs)) u → G (sel c n bs))).
    - intros [].
    - intros [v m] D. right. exists (v, m). split; [reflexivity|exact D].
    - intros w t IH D. cbn [link_tr link_tree] in D.
      apply dmd_bind in D as [D|(v & P & D)].
      + left. exists w. split; [apply dmd_guard; auto|]. now apply Bl.
      + apply dmd_demand in D as [[O ->]|D].
        * left. exists w. split; [apply dmd_guard; auto|]. eapply Bi; [exact P|].
          destruct v as [[| | ]| | | |]; try discriminate; apply dmd_guard; auto.
        * destruct (IH D) as [(w1 & D1 & D2)|(p & P1 & D2)].
          -- left. exists w1. split; auto. apply dmd_guard. auto.
          -- right. exists p. split; auto. now apply pth_guard.
    - intros s bs IH D. cbn [link_tr link_tree] in D.
      apply dmd_bind in D as [D|(v & P & D)].
      + left. exists (vl_sh s). split; [apply dmd_match; auto|]. now apply Bl.
      + assert ((u = v ∧ ∃ s, v = vl_sh s) ∨ ∃ c n, isv δ v c n ∧
          dmd δ (link_tr en lk σ m0 (sel c n bs)) u) as [[-> (s' & ->)]|(c & n & C & D1)].
        { pose proof (fun c n => sel_map (link_tr en lk σ m0) eq_refl c n bs) as E.
          cbv beta in E. destruct v; cbn [branch] in D; try (exfalso; exact D).
          - apply dmd_match in D as [->|(c & n & C & D)];
              [left; eauto|]. right. rewrite E in D. eauto.
          - rewrite E in D. right. exists c, (vlen vs). simpl. auto. }
        * left. exists (vl_sh s). split; [apply dmd_match; auto|]. eapply Bi; [exact P|].
          apply dmd_guard. auto.
        * assert (isc B s c n) as Q by (exists v; auto).
          destruct (IH c n D1) as [(w1 & D2 & D3)|(p & P1 & D2)].
          -- left. exists w1. split; auto. apply dmd_match. right. eauto.
          -- right. exists p. split; auto. apply pth_match. eauto.
    - intros c n [].
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
End link.

(** ** The abstract linking *)

Section stops.
  Context (k : option nat) (N : nat).
  Notation en' := (linkb_t N). Notation lk' := (linkv_t N).
  Notation gvv := (co_vl is_top eq).
  Notation gee := (co_nv is_top eq).
  Notation gww := (co_wvl is_top eq).
  Notation gmm := (co_st is_top eq).
  Notation dom u := (co_vl is_top eq u).
  (** The type of the abstract traces: the cases of the results and of the demands. *)
  Definition cdem : Type := cs (vl * st) * cs vl.
  (** Each path has a case for its leaf and a case for each of its demands. *)
  Definition gds (t : trace (vl * st)) (r : cdem) : Prop :=
    gcs t (fst r) ∧ ∀ δ u, good δ → dmd δ t u → has δ (snd r) (dom u).
  (** The unknown demand. *)
  Definition any_dem : cs vl := [([], vl_sh top)].
  (** The cases of [C] when the conditions [K] are true after linking. *)
  Definition conds {A} (σ : nv) (m : st) (K : list cnd) (C : cs A) : cs A :=
    fold_right (fun q C => cbind (link_cnd k N σ m q) (fun _ => C)) C K.
  (** The demands of the abstract linking of a demand and of a leaf. *)
  Definition link_dem (σ : nv) (m : st) (u : vl) : cs vl :=
    match rk_vl u with
    | None => any_dem
    | Some _ => dems k (let* v := link_vl en' lk' σ m u in mark v)
    end.
  Definition link_leaf (σ : nv) (m : st) (p : vl * st) : cs vl :=
    match rmax (rk_vl (fst p)) (rk_st (snd p)) with
    | None => any_dem | Some _ => dems k (link_out N σ m p)
    end.
  (** The abstract linking. When an input has the top value, a demand can be unknown. *)
  Definition link_d (σ : nv) (m : st) (r : cdem) : cs vl :=
    match rmax (rk_nv σ) (rk_st m) with
    | None => any_dem
    | Some _ =>
      flat_map (fun p => conds σ m (fst p) (link_dem σ m (snd p))) (snd r) ++
      flat_map (fun p => conds σ m (fst p) (link_leaf σ m (snd p))) (fst r)
    end.
  Definition link_s (σ : nv) (m : st) (r : cdem) : cdem :=
    (link_c k N σ m (fst r), link_d σ m r).

  (** The conditions keep the true case. *)
  Lemma conds_ok {A} n σ m σ' m' δ K (C : cs A) P : gee σ σ' → gmm m m' → good δ →
    Forall (tr (below (linkb n) (linkv n) σ m δ)) K → has δ C P →
    has δ (conds σ' m' K C) P.
  Proof.
    intros H1 H2 Hδ F HC. induction F as [|q K Q F IH]; [exact HC|].
    eapply (cbind_ok δ Hδ); [exact (link_cnd_ok k N n σ m σ' m' δ q H1 H2 Hδ Q)|].
    intros; exact IH.
  Qed.
  (** The abstract linking is sound. *)
  Theorem link_s_ok : link_sound gee gmm gds link_s.
  Proof.
    intros n σ m t σ' m' [C D] H1 H2 [Ht Hd]. split; [apply (link_c_ok k N); auto|].
    intros δ u Hδ P. simpl in Ht, Hd. cbn [snd link_s]. unfold link_d.
    destruct (rmax (rk_nv σ') (rk_st m')) eqn:R; [|apply has_top].
    pose proof (good_below (linkb n) (linkv n) σ m δ Hδ) as Hb.
    destruct up_all as (Uv & Ue & Um).
    assert (co_nv (nr false) eq σ σ' ∧ co_st (nr false) eq m m') as [S1 S2].
    { apply rmax_some in R as [R1 R2] || (assert (rmax (rk_nv σ') (rk_st m') ≠ None) as X
        by congruence; apply rmax_some in X as [R1 R2]).
      split; apply (strict_all (nr false)); auto. }
    destruct (linkb_t_co N n) as [L1 L2].
    destruct (link_all _ _ _ _ L1 L2 eq eq_refl _ _ _ _ false S1 S2)
      as (_ & _ & _ & _ & Lv & _).
    destruct (link_loose N n σ m σ' m' false S1 S2) as (_ & _ & Lo).
    cbn [fst snd].
    apply link_tr_dmd in P as [(w & P1 & P2)|(p & P1 & P2)].
    - destruct (Hd _ _ Hb P1) as (K & w' & I & F & G).
      destruct (conds_ok n σ m σ' m' δ K (link_dem σ' m' w') (dom u) H1 H2 Hδ F)
        as (K1 & u' & I1 & F1 & G1).
      + unfold link_dem. destruct (rk_vl w') eqn:Rw; [|apply has_top].
        eapply (dems_ok k δ Hδ (fun _ _ => True)); [|exact P2].
        eapply (loose no_rank eq (fun _ _ _ => True)); auto.
        eapply co_bind;
          [apply Lv; apply (strict_all (late is_top false)); auto; congruence|].
        intros i v v' _ Hv. apply mark_co. exact Hv.
      + exists K1, u'. repeat split; auto. apply in_or_app. left. apply in_flat_map.
        exists (K, w'). auto.
    - destruct (Ht _ _ Hb P1) as (K & p' & I & F & [G1 G2]).
      destruct (conds_ok n σ m σ' m' δ K (link_leaf σ' m' p') (dom u) H1 H2 Hδ F)
        as (K1 & u' & I1 & F1 & G3).
      + unfold link_leaf. destruct (rmax (rk_vl (fst p')) (rk_st (snd p'))) eqn:Rw;
          [|apply has_top].
        assert (rmax (rk_vl (fst p')) (rk_st (snd p')) ≠ None) as X by congruence.
        apply rmax_some in X as [R1 R2].
        eapply (dems_ok k δ Hδ); [|exact P2]. apply Lo.
        split; apply (strict_all (late is_top false)); auto.
      + exists K1, u'. repeat split; auto. apply in_or_app. right. apply in_flat_map.
        exists (K, p'). auto.
  Qed.

  (** ** Fewer cases *)

  (** The case [p] covers the case [q]. It has fewer conditions, and its demand is the
      same or unknown. *)
  Definition covers (p q : list cnd * vl) : bool :=
    forallb (fun c => existsb (dup c) (fst q)) (fst p) &&
      (same_vl (snd q) (snd p) || match rk_vl (snd p) with None => true | _ => false end).
  (** Remove each case that an earlier case covers. *)
  Fixpoint slim_in (E D : cs vl) : cs vl :=
    match D with
    | [] => rev E
    | q :: D =>
      let q := (fst q, match rk_vl (snd q) with None => vl_sh top | _ => snd q end) in
      slim_in (if existsb (fun p => covers p q) E then E else q :: E) D
    end.
  (** The demands that stay. *)
  Definition slim (D : cs vl) : cs vl := slim_in [] D.
  Lemma slim_ok δ D u : good δ → has δ D (dom u) → has δ (slim D) (dom u).
  Proof.
    intros H. unfold slim. assert (∀ E, (∀ p, In p E → rk_vl (snd p) = None →
      snd p = vl_sh top) → has δ E (dom u) ∨ has δ D (dom u) →
      has δ (slim_in E D) (dom u)) as X; [|intros; apply X; auto; intros p []].
    induction D as [|q D IH]; intros E Ht HE; cbn [slim_in]; cbv zeta.
    - destruct HE as [(K & a & I & F & P)|(K & a & [] & _)]. exists K, a.
      repeat split; auto. now apply in_rev in I.
    - set (q1 := (fst q, match rk_vl (snd q) with None => vl_sh top | _ => snd q end)).
      apply IH.
      + intros p. destruct (existsb _ E); auto. intros [<-|I]; auto. simpl.
        destruct (rk_vl (snd q)) eqn:R; [congruence|auto].
      + destruct HE as [HE|(K & a & [->|I] & F & P)].
        * left. destruct (existsb _ E); auto. now apply has_cons.
        * left. assert (Forall (tr δ) (fst q1) ∧ dom u (snd q1)) as [F1 P1].
          { subst q1. simpl. destruct (rk_vl a); auto using dom_top. }
          destruct (existsb _ E) eqn:Q.
          -- apply existsb_exists in Q as ([K1 a1] & I1 & Q).
             apply andb_prop in Q as [Q1 Q2]. exists K1, a1. repeat split; auto.
             ++ rewrite Forall_forall in *. intros c Ic. cbn [fst] in Q1.
                rewrite forallb_forall in Q1. specialize (Q1 c Ic).
                apply existsb_exists in Q1 as (c' & Ic' & Q1). eapply dup_ok; eauto.
             ++ destruct same_sound as (_ & _ & _ & _ & Sv & _). cbn [snd] in Q2.
                apply orb_prop in Q2 as [Q2|Q2].
                ** apply Sv in Q2. now rewrite <- Q2.
                ** pose proof (Ht _ I1) as T1. simpl in T1.
                   destruct (rk_vl a1); [discriminate|]. rewrite T1; auto using dom_top.
          -- exists (fst q1), (snd q1). simpl. auto.
        * right. exists K, a. auto.
  Qed.

  (** ** The instance *)

  (** The cases of a trace of [bounded]. *)
  Definition cases2 (t : trace (vl * st)) : cdem := (cases_of k t, dems k t).
  (** The union of the cases of many branches. *)
  Definition union {A B} (L : list (cs A * cs B)) : cs A * cs B :=
    (flat_map fst L, flat_map snd L).
  (** Add 1 of the condition lists [Ks] to each case. *)
  Definition joins {A B} (Ks : list (list cnd)) (r : cs A * cs B) : cs A * cs B :=
    (join Ks (fst r), join Ks (snd r)).
  (** The branch of a known constructor. *)
  Fixpoint pick_d {A} (c : cstr) (vs : list A)
    (bs : list (cstr * nat * (list A → cdem))) : cdem :=
    match bs with
    | [] => ([], [])
    | (c', n, h) :: bs =>
      if String.eqb c c' && Nat.eqb (List.length vs) n then h vs else pick_d c vs bs
    end%bool.
  Notation kl := (nm (rn (kap 1))).
  (** The sequence. It keeps the demands of its first part. *)
  Definition seq_d (r : cdem) (h : vl → st → cdem) : cdem :=
    let q := union (map (fun p => joins [fst p] (h (fst (snd p)) (snd (snd p)))) (fst r))
    in (fst q, slim (snd r ++ snd q)).
  (** The operations. Most operations come from [bounded]. *)
  Definition stops : sig := {|
    V := vl; E := nv; W := wvl; M := st; T := cdem;
    e0 := E0; m0 := M0; emp := nv_mt; bd := nv_bd; ent := wvl_v; md := vl_exp;
    clos x e _ := let t := den_in (bounded k N) e in vl_clos x (fun _ => t) E0;
    con c vs := vl_cstr c (vls_of vs);
    addr m := trim_vl k (new_at m 0); coin m := trim_vl k (pick_at m 0);
    alloc := st_ref; toss := st_flip; spawn := st_fork;
    ret v m := ([([], (v, m))], []); seq := seq_d;
    run σ m _ r := let q := link_s σ m r in (fst q, slim (snd q));
    rd x := cases2 (rd (bounded k N) x);
    ap f a m := cases2 (ap (bounded k N) f a m);
    enter v h := match to_nv v with
      | Some σ => let q := h σ in
        (fst q, (if isopen (vl_exp σ) then [([], dem k (vl_exp σ))] else []) ++ snd q)
      | None => ([], []) end;
    knot x _ r h :=
      let q := link_s (nv_bd x (wvl_an (F 1)) E0) M0 r in
      seq_d (map (fun p => (map kill_cnd (fst p), snd p)) (fst q),
          map (fun p => (map kill_cnd (fst p), su_vl kl 0 (snd p))) (snd q)) (fun v m =>
        let u := wvl_mu (su_vl (cl 1) 0 v) in h u (su_st (nm (sub 1 u)) 0 m));
    sw v bs :=
      match v with
      | vl_cstr c vs => pick_d c (of_vls vs) bs
      | vl_sh s =>
        let q := union (map (fun '(c, i, h) =>
          joins (ask k v c i) (h (map (trim_vl k) (fields s c i)))) bs) in
        (fst q, slim (([], dem k v) :: snd q))
      | _ => ([], [])
      end;
    get a m := cases2 (get (bounded k N) a m);
    put a v m := cases2 (put (bounded k N) a v m);
    yld := cases2 (yld (bounded k N)) |}.

  (** ** The instance is sound *)

  (** The composition of [map] and [flat_map]. *)
  Lemma fm_map {A B C} (g : B → list C) (f : A → B) l :
    flat_map g (map f l) = flat_map (fun a => g (f a)) l.
  Proof. induction l; simpl; congruence. Qed.
  (** The demands after the replacement of the anchor 1. *)
  Lemma dmd_killg {A} δ (t : trace A) u : dmd δ (killg 1 t) u →
    ∃ w, u = su_vl kl 0 w ∧ dmd (alive δ) t w.
  Proof.
    revert t. unfold killg. set (f := tmap (su_vl kl 0) (su_shdw kl 0) (fun a : A => a)).
    apply (tree_mutind
      (fun t => dmd δ (f t) u → ∃ w, u = su_vl kl 0 w ∧ dmd (alive δ) t w)
      (fun bs => ∀ c n, dmd δ (f (sel c n bs)) u →
        ∃ w, u = su_vl kl 0 w ∧ dmd (alive δ) (sel c n bs) w));
      subst f; cbv beta; try (intros; contradiction).
    - intros v t IH P. cbn [tmap] in P. apply dmd_guard in P as [->|P].
      + exists v. split; auto. apply dmd_guard. auto.
      + destruct (IH P) as (w & E & Q). exists w. split; auto. apply dmd_guard. auto.
    - intros s bs IH P. cbn [tmap] in P. apply dmd_match in P as [->|(c & n & C & P)].
      + exists (vl_sh s). split; auto. apply dmd_match. auto.
      + pose proof (sel_map (tmap (su_vl kl 0) (su_shdw kl 0) (fun a : A => a))
          eq_refl c n bs) as E. cbv beta in E. rewrite E in P.
        destruct (IH c n P) as (w & E1 & Q). exists w. split; auto. apply dmd_match.
        right. exists c, n. auto.
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
  (** The cases of a sound trace are sound. *)
  Lemma cases2_ok t t' : co_tr is_top eq (co_outs is_top eq) false t t' →
    gds t (cases2 t').
  Proof.
    intros T. split; [apply (cases_top k false), T|]. intros δ u H.
    apply (dems_ok k δ H (fun _ _ => True)).
    exact (loose is_top eq _ _ _ _ _ top_rank (fun _ _ _ _ => I) T).
  Qed.
  (** The sequence is sound. *)
  Lemma seq_ok (t : trace (vl * st)) r h h' : gds t r →
    (∀ v m v' m', gvv v v' → gmm m m' → gds (h v m) (h' v' m')) →
    gds (let* (v, m) := t in h v m) (seq_d r h').
  Proof.
    intros [Ht Hd] K. split.
    - intros δ p H P. apply pth_bind in P as ([v m] & P1 & P2).
      cbn [seq_d fst union]. rewrite fm_map. cbn [fst joins].
      eapply (cbind_ok δ H (fst r) (fun p => fst (h' (fst p) (snd p))));
        [exact (Ht δ _ H P1)|]. intros [v' m'] [G1 G2].
      exact (proj1 (K v m v' m' G1 G2) δ p H P2).
    - intros δ u H P. cbn [seq_d snd]. apply slim_ok; auto.
      apply dmd_bind in P as [P|([v m] & P1 & P2)].
      + destruct (Hd δ u H P) as (K1 & a & I & F & G). exists K1, a.
        repeat split; auto. apply in_or_app. auto.
      + destruct (Ht δ _ H P1) as (K1 & [v' m'] & I & F & [G1 G2]).
        destruct (join_ok δ H [K1] (snd (h' v' m')) (dom u)) as (K2 & a & I2 & F2 & G3).
        * exists K1. simpl. auto.
        * exact (proj2 (K v m v' m' G1 G2) δ u H P2).
        * exists K2, a. repeat split; auto. apply in_or_app. right.
          cbn [snd union]. rewrite fm_map. apply in_flat_map. exists (K1, (v', m')). auto.
  Qed.
  (** The branch of a known constructor is sound. *)
  Notation gbr2 := (gbr stops gvv gds).
  (** An empty trace has no path. *)
  Lemma gds_bot r : gds Bot r. Proof. split; [intros δ p H []|intros δ u H []]. Qed.
  Lemma pick_d_ok (vs vs' : list vl) c bs bs' : Forall2 gvv vs vs' → Forall2 gbr2 bs bs' →
    gds (pick_br c vs bs) (pick_d c vs' bs').
  Proof.
    intros Hv F. induction F as [|[[c1 i] h] [p h'] bs bs' [E K] _ IH]; simpl;
      [apply gds_bot|]. simpl in E, K. subst p.
    rewrite <- (Forall2_length Hv). destruct (_ && _)%bool; auto.
  Qed.
  (** The branch on a shadow. *)
  Lemma sw_shadow δ s' c vs (t : trace (vl * st)) bs bs' : good δ → Forall2 gbr2 bs bs' →
    pick_br c vs bs = t → some_of δ (ask k (vl_sh s') c (List.length vs)) →
    Forall2 gvv vs (map (trim_vl k) (fields s' c (List.length vs))) →
    let q := union (map (fun '(c, i, h) =>
      joins (ask k (vl_sh s') c i) (h (map (trim_vl k) (fields s' c i)))) bs') in
    (∀ p, pth δ t p → has δ (fst q) (co_out is_top eq p)) ∧
    (∀ u, dmd δ t u → has δ (snd q) (dom u)).
  Proof.
    intros H F <- Q Hf. cbn zeta. cbn [union fst snd]. rewrite !fm_map.
    induction F as [|[[c1 i] h] [p h'] bs bs' [E K] _ IH]; simpl; [split; intros ? []|].
    simpl in E, K. subst p. destruct IH as [IH1 IH2].
    destruct (String.eqb c c1 && Nat.eqb (List.length vs) i)%bool eqn:B.
    - apply andb_prop in B as [B1 B2]. apply String.eqb_eq in B1.
      apply Nat.eqb_eq in B2. subst c1 i. destruct (K _ _ Hf) as [K1 K2].
      split; intros x P.
      + destruct (join_ok δ H _ _ _ Q (K1 δ x H P)) as (K3 & a & I & F1 & G).
        exists K3, a. repeat split; auto; try apply G. apply in_or_app. auto.
      + destruct (join_ok δ H _ _ _ Q (K2 δ x H P)) as (K3 & a & I & F1 & G).
        exists K3, a. repeat split; auto. apply in_or_app. auto.
    - split; intros x P; [destruct (IH1 x P) as (K3 & a & I & F1 & G)|
        destruct (IH2 x P) as (K3 & a & I & F1 & G)];
        exists K3, a; repeat split; auto; try apply G; apply in_or_app; auto.
  Qed.
  (** The demand of a sound value is sound. *)
  Lemma dem_ok v v' : gvv v v' → co_vl is_top eq v (dem k v').
  Proof. intros G. unfold dem. destruct (fits _ _); [exact G|apply dom_top]. Qed.

  (** Each operation is sound. *)
  Theorem stops_ops : ops_sound stops gvv gee gww gmm gds.
  Proof.
    pose proof (bounded_ok k N) as Bk. pose proof (cases_ops k N) as Ck.
    destruct up_all as (Uv & Ue & Um).
    constructor.
    - exact (o_e0 _ _ _ _ _ _ Bk).
    - exact (o_m0 _ _ _ _ _ _ Bk).
    - exact (o_emp _ _ _ _ _ _ Bk).
    - exact (o_bd _ _ _ _ _ _ Bk).
    - exact (o_ent _ _ _ _ _ _ Bk).
    - exact (o_md _ _ _ _ _ _ Bk).
    - intros x e t' _. exact (o_clos _ _ _ _ _ _ Bk x e _ (fun n =>
        denote_sound _ _ _ _ _ _ Bk e n)).
    - exact (o_con _ _ _ _ _ _ Bk).
    - exact (o_addr _ _ _ _ _ _ Bk).
    - exact (o_coin _ _ _ _ _ _ Bk).
    - exact (o_alloc _ _ _ _ _ _ Bk).
    - exact (o_toss _ _ _ _ _ _ Bk).
    - exact (o_spawn _ _ _ _ _ _ Bk).
    - intros v m v' m' H1 H2. split; [exact (o_ret _ _ _ _ _ _ Ck v m v' m' H1 H2)|].
      intros δ u H [].
    - intros n t r h h' Ht K. apply seq_ok; auto.
    - intros n σ m e t σ' m' r H1 H2 G. cbn [run stops free].
      assert (gds (linkb n σ m (den e)) (link_s σ' m' r)) as [L1 L2].
      { apply (run_link gee gmm gds link_s) with (t := t);
          [apply gds_bot|exact link_s_ok|auto|auto|exact G]. }
      split; [exact L1|]. intros δ u H P. apply slim_ok; auto.
    - intros n x. apply cases2_ok. exact (o_rd _ _ _ _ _ _ Bk n x).
    - intros n f f' a a' m m' Hf Ha Hm. apply cases2_ok.
      exact (o_ap _ _ _ _ _ _ Bk n f f' a a' m m' Hf Ha Hm).
    - intros n v v' h h' Hv K. cbn [enter free stops].
      pose proof (to_nv_co _ _ _ _ Hv) as X. split.
      + intros δ p H P. apply pth_bind in P as (σ & P1 & P2). apply pth_oret in P1.
        rewrite P1 in X. destruct (to_nv v') as [σ'|]; [|destruct X].
        apply pth_demand in P2. exact (proj1 (K σ σ' X) δ p H P2).
      + intros δ u H P. apply dmd_bind in P as [P|(σ & P1 & P2)];
          [destruct (dmd_oret _ _ _ P)|]. apply pth_oret in P1.
        rewrite P1 in X. destruct (to_nv v') as [σ'|]; [|destruct X].
        cbn [snd]. apply dmd_demand in P2 as [[O ->]|P2].
        * assert (isopen (vl_exp σ') = true) as ->.
          { inversion X; subst; auto; discriminate. }
          exists [], (dem k (vl_exp σ')). simpl. repeat split; auto.
          apply dem_ok. now constructor.
        * destruct (proj2 (K σ σ' X) δ u H P2) as (K1 & a & I & F & G).
          exists K1, a. repeat split; auto. apply in_or_app. auto.
    - intros n x e t r h h' Ht K. cbn [knot free stops].
      assert (gds (linkb n (nv_bd x (wvl_an (F 1)) E0) M0 (den e))
        (link_s (nv_bd x (wvl_an (F 1)) E0) M0 r)) as [L1 L2].
      { apply (run_link gee gmm gds link_s) with (t := t);
          [apply gds_bot|exact link_s_ok| | |exact Ht]; auto 7 with cov. }
      apply (seq_ok _ _ (fun v m => let u := wvl_mu (su_vl (cl 1) 0 v) in
        h u (su_st (nm (sub 1 u)) 0 m))).
      + split.
        * intros δ p H P. apply pth_killg in P.
          destruct (L1 _ _ (good_alive δ H) P) as (K1 & p' & I & F1 & G).
          exists (map kill_cnd K1), p'. repeat split; try apply G.
          -- cbn [fst]. apply in_map_iff. exists (K1, p'). auto.
          -- apply Forall_map. eapply Forall_impl; [|exact F1]. intros q. apply tr_kill.
        * intros δ u H P. apply dmd_killg in P as (w & -> & P).
          destruct (L2 _ _ (good_alive δ H) P) as (K1 & w' & I & F1 & G).
          exists (map kill_cnd K1), (su_vl kl 0 w'). repeat split.
          -- cbn [snd]. apply in_map_iff. exists (K1, w'). auto.
          -- apply Forall_map. eapply Forall_impl; [|exact F1]. intros q. apply tr_kill.
          -- eapply (co_su_all is_top top_su eq eq); [| |exact G]; [constructor|].
             intros j a a' <-. constructor. reflexivity.
      + intros v m v' m' G1 G2. cbv zeta.
        assert (gvv (su_vl (cl 1) 0 v) (su_vl (cl 1) 0 v')) as Q.
        { eapply (co_su_all is_top top_su eq eq); [| |exact G1]; simpl; [constructor|].
          intros j a a' <-. destruct (Nat.eqb a 1); now constructor. }
        apply K; [now constructor|].
        eapply (co_su_all is_top top_su eq eq); [| |exact G2]; simpl; [constructor|].
        intros j a a' <-. unfold sub. destruct (Nat.eqb a 1); now constructor.
    - intros n v v' bs bs' Hv F. destruct v as [σ|s|x b σ|c vs|i];
        try (apply gds_bot; fail).
      + assert (∃ s', v' = vl_sh s') as (s' & ->) by (inversion Hv; subst; eauto).
        cbn [sw free stops].
        assert (∀ c n1, sel c n1 (map (fun '(c, i, h) => ((c, i), h (fields s c i))) bs) =
          pick_br c (fields s c n1) bs) as Sel.
        { intros c n1. clear. induction bs as [|[[c1 i] h] bs IH]; simpl; auto.
          replace (List.length (fields s c n1)) with n1
            by (unfold fields; now rewrite length_map, length_seq). rewrite IH.
          destruct (String.eqb c c1 && Nat.eqb n1 i)%bool eqn:B1; auto.
          apply andb_prop in B1 as [B1 B2]. apply String.eqb_eq in B1.
          apply Nat.eqb_eq in B2. now subst. }
        assert (∀ δ c n1, good δ → isc δ s c n1 → let q := union (map (fun '(c, i, h) =>
            joins (ask k (vl_sh s') c i) (h (map (trim_vl k) (fields s' c i)))) bs') in
          (∀ p, pth δ (pick_br c (fields s c n1) bs) p →
            has δ (fst q) (co_out is_top eq p)) ∧
          (∀ u, dmd δ (pick_br c (fields s c n1) bs) u → has δ (snd q) (dom u))) as X.
        { intros δ c n1 H C. assert (List.length (fields s c n1) = n1) as El
            by (unfold fields; now rewrite length_map, length_seq).
          eapply sw_shadow; eauto; rewrite El.
          - eapply (ask_ok k δ H); [apply Uv; exact Hv|exact C].
          - apply fields_co. now apply Uv. }
        split.
        * intros δ p H P. apply pth_match in P as (c & n1 & C & P).
          apply (proj1 (X δ c n1 H C) p). now rewrite <- Sel.
        * intros δ u H P. cbn [snd]. apply slim_ok; auto.
          apply dmd_match in P as [->|(c & n1 & C & P)].
          -- exists [], (dem k (vl_sh s')). simpl. repeat split; auto. now apply dem_ok.
          -- apply has_cons, (proj2 (X δ c n1 H C) u). now rewrite <- Sel.
      + inversion Hv as [? s' Hs| | | |? vs1 vs' Hs|]; subst.
        * red in Hs. subst s'. cbn [sw free stops].
          assert (∀ δ, good δ → let q := union (map (fun '(c, i, h) =>
              joins (ask k (vl_sh top) c i) (h (map (trim_vl k) (fields top c i))))
              bs') in
            (∀ p, pth δ (pick_br c (of_vls vs) bs) p →
              has δ (fst q) (co_out is_top eq p)) ∧
            (∀ u, dmd δ (pick_br c (of_vls vs) bs) u → has δ (snd q) (dom u))) as X.
          { intros δ H. eapply sw_shadow; eauto; [|apply fields_top; reflexivity].
            exists []. split; [|constructor]. unfold ask. simpl. auto. }
          split; [exact (fun δ p H => proj1 (X δ H) p)|]. intros δ u H P. cbn [snd].
          apply slim_ok; auto. apply has_cons. exact (proj2 (X δ H) u P).
        * cbn [sw free stops]. apply pick_d_ok; auto. now apply of_co.
    - intros n a m a' m' Ha Hm. apply cases2_ok.
      exact (o_get _ _ _ _ _ _ Bk n a m a' m' Ha Hm).
    - intros n a a' v v' m m' Ha Hv Hm. apply cases2_ok.
      exact (o_put _ _ _ _ _ _ Bk n a a' v v' m m' Ha Hv Hm).
    - intros n. apply cases2_ok. exact (o_yld _ _ _ _ _ _ Bk n).
  Qed.
End stops.

(** ** The stops of a term *)

Section result.
  Context (k : option nat) (N : nat).
  (** The demand [u'] tells that the run stops in the state [μ']. *)
  Definition halts J W (μ' : rst) (u' : vl) : Prop :=
    ∃ c, Rz J W c μ' ∧ co_vl is_top eq (vl_sh (Ans c)) u'.
  (** When a trace gives a stop in the world [W], some demand of the summary has true
      conditions and tells this stop. *)
  Lemma stop_at J W μ' r t : wfw W → gds t r →
    wp (world J W (ends (Stop (A := rvl) μ'))) (leafo J W (Stop μ')) t →
    ∃ K u', In (K, u') (snd r) ∧ Forall (tr (seen J W)) K ∧ halts J W μ' u'.
  Proof.
    intros HW [_ G] F.
    destruct (wp_dmd (world J W (ends (Stop (A := rvl) μ'))) (seen J W) t)
      as (u & (c & μ & -> & Z & <-) & D); auto.
    destruct (G _ _ (good_seen J W HW (or_intror (ev_lift J))) D)
      as (K & u' & I & T & O).
    exists K, u'. repeat split; auto. exists c. auto.
  Qed.
  (** A sound list of demands has a case that tells the stop of a run. *)
  Lemma shows_stop W μ' r : wfw W → shows gds W (Stop μ') r →
    ∃ J K u', In (K, u') (snd r) ∧ Forall (tr (seen J W)) K ∧ halts J W μ' u'.
  Proof.
    intros HW (t & G & J & F). exists J. eapply stop_at; eauto.
  Qed.
  (** The first part of the summary tells the result of a run, as in [cases]. *)
  Lemma shows_done W r μ' q : wfw W → shows gds W (Done r μ') q →
    ∃ J K p', In (K, p') (fst q) ∧ Forall (tr (seen J W)) K ∧ tells W r μ' p'.
  Proof.
    intros HW (t & [G _] & J & F). apply shows_case; auto. exists t. split; [exact G|].
    exists J. exact F.
  Qed.
  (** For each run of [e] that stops, some demand of the summary has true conditions and
      tells the state of the stop. *)
  Theorem stops_result e ρ μ j μ' : rwf_env anyl 0 ρ → rwf_st anyl μ →
    ev j e ρ μ = Some (Stop μ') → ∃ J K u', In (K, u') (snd (den_in (stops k N) e)) ∧
      Forall (tr (seen J (Some (ρ, μ)))) K ∧ halts J (Some (ρ, μ)) μ' u'.
  Proof.
    intros H1 H2 E. apply shows_stop; [split; auto|].
    exact (denote_shows (stops k N) _ _ _ _ _ (stops_ops k N) ρ μ j e _ H1 H2 E).
  Qed.
End result.
