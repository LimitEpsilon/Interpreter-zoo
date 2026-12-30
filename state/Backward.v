(** * An outcome of linking is an outcome of the interpreter

    This file proves the backward direction of adequacy. When linking gives a
    leaf or stops, the interpreter gives an outcome.

    ** Main definitions

    - [conv e ρ μ]: the term [e] has an outcome in the interpreter.
    - [sound O W]: the observer [O] is sound at the world [W]. That is, when a
      guard passes and its parts stand for values, the demand has an answer.
      When the thread stops at a guard, the demand has no answer.
    - [below n O σ m]: the observer of a trace before linking. It accepts a
      guard when [O] accepts the linked guard.
    - [reads O s]: the observer [O] has an answer to a question about [s].
    - [turning O]: the observer of a turn before [cut]. It answers a demand of an
      unknown computation [c] when [O] answers a question about [Turn c].

    ** Main results

    - [sound_below]: linking keeps an observer sound.
    - [sound_turning]: the observer of a turn is sound.
    - [sound_kap]: the dead anchor keeps an observer sound.
    - [backward]: the backward direction, for each sound observer.
    - [sound_world]: the observer of a world is sound.

    ** Notes

    - The proof is an induction on the fuel of linking. It does not know that
      a guard stands for a value, because this is the claim. Thus the theorem
      is about each sound observer, and not only about a world.
    - The first 5 fields of [sound] are the demands that can have no answer. So
      they are also the reason for each branch node and for each guard, except
      the guard of a yield. A question about [Turn c] is also a demand of a call.
      Without an answer for a yield the thread stops, and
      [conv] accepts this outcome. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward.
Import ListNotations.

(** The term [e] has an outcome in the interpreter. *)
Definition conv (e : tm) (ρ : renv) (μ : rst) : Prop := ∃ k o, ev k e ρ μ = Some o.

(** The observer [O] accepts the guard [u]. The guard passes, or the thread stops
    at it. *)
Definition takes (O : obs) (u : vl) : Prop := Og O u ∨ Sg O u.

(** The observer [O] accepts the scrutinee [s]. It selects a branch, or the thread stops
    at the branch node. *)
Definition reads (O : obs) (s : shdw) : Prop := (∃ c k, Om O s c k) ∨ Sm O s.

(** A sound observer at a world. When it accepts a guard and the parts of the
    guard stand for values, the demand has an answer. A scrutinee [Ans (Turn c)] is
    also a demand, because no guard comes before it. When the thread stops, the
    guard has no value. When a guard passes, its computation does not stop. *)
Record sound (O : obs) (W : option (renv * rst)) : Prop := {
  so_read : ∀ J s ρ x, Rs J W s (r_exp ρ) → takes O (vl_sh (Read s x)) →
    ∃ r, rread x ρ = Some r;
  so_mod : ∀ J s r, Rs J W s r → takes O (vl_exp (nv_sh s)) → ∃ ρ, r = r_exp ρ;
  so_call : ∀ J s v m r a μ, Rs J W s r → Rv J W v a → Rm J W m μ →
    takes O (vl_sh (Ans (Call s v m))) →
    ∃ x e ρ, r = r_clos x e ρ ∧ conv e (rcons x (rw_v a) ρ) μ;
  so_turn : ∀ J s v m r a μ, Rs J W s r → Rv J W v a → Rm J W m μ →
    reads O (Ans (Turn (Call s v m))) →
    ∃ x e ρ, r = r_clos x e ρ ∧ conv e (rcons x (rw_v a) ρ) μ;
  so_cell : ∀ J m a μ r, Rm J W m μ → Rv J W a r → takes O (vl_sh (Deref m a)) →
    ∃ k c, r = r_ad k ∧ nth_error (cells μ) k = Some c;
  so_match : ∀ J s r c k, Rs J W s r → Om O s c k → ∃ vs, r = r_cstr c vs ∧ rlen vs = k;
  so_stop : ∀ J u r, Sg O u → Rv J W u r → False;
  so_stopm : ∀ J s r, Sm O s → Rs J W s r → False;
  so_pass : ∀ J c μ, Og O (vl_sh (Ans c)) → Rz J W c μ → False }.

(** ** Laws of [wp] *)

(** A trace with a result has a leaf, or the thread stops. *)
Lemma wp_some {A} O (P : A → Prop) : ∀ t, wp O P t →
  (∃ a, P a) ∨ (∃ u, Sg O u) ∨ (∃ s, Sm O s).
Proof.
  apply (tree_mutind (fun t => wp O P t → (∃ a, P a) ∨ (∃ u, Sg O u) ∨ (∃ s, Sm O s))
    (fun bs => ∀ c n, wp O P (sel c n bs) →
      (∃ a, P a) ∨ (∃ u, Sg O u) ∨ (∃ s, Sm O s))); simpl; try tauto; eauto.
  - intros u t IH [?|[]]; eauto.
  - intros s bs IH H. change (wp O P (Match s bs)) in H.
    apply wp_match in H as [?|(c & n & _ & H)]; eauto.
  - intros c' n' t bs IH1 IH2 c n. destruct (_ && _); eauto.
Qed.

(** An observer without a stop gives a leaf. *)
Lemma wp_leaf {A} O (P : A → Prop) t : wp (quiet O) P t → ∃ a, P a.
Proof. intros H. apply wp_some in H as [?|[(? & [])|(? & [])]]; auto. Qed.

(** The path is unique. Thus 1 witness is sufficient for its leaf. *)
Lemma wp_choose {A X} O (P : X → A → Prop) : ∀ t, wp (quiet O) (fun a => ∃ x, P x a) t →
  ∃ x, wp (quiet O) (P x) t.
Proof.
  apply (tree_mutind (fun t => wp (quiet O) (fun a => ∃ x, P x a) t →
      ∃ x, wp (quiet O) (P x) t)
    (fun bs => ∀ c n0, wp (quiet O) (fun a => ∃ x, P x a) (sel c n0 bs) →
    ∃ x, wp (quiet O) (P x) (sel c n0 bs))); simpl; try tauto; auto.
  - intros u t IH [[]|[H1 H2]]. destruct (IH H2) as (n & ?). exists n. auto.
  - intros s bs IH H. change (wp (quiet O) (fun a => ∃ x, P x a) (Match s bs)) in H.
    apply wp_match in H as [[]|(c & n0 & M & H)]. destruct (IH _ _ H) as (n & ?).
    exists n.
    apply (wp_match (quiet O) (P n)). eauto.
  - intros c' n' t bs IH1 IH2 c n. destruct (_ && _); auto.
Qed.

(** The converse of [wp_tmap]. *)
Lemma wp_tmap_inv {A B} O O' (P : B → Prop) g gs (h : A → B) (Hg : ∀ u, Og O' (g u) →
  Og O u) (Hs : ∀ s c n, Om O' (gs s) c n → Om O s c n) (Zg : ∀ u, Sg O' (g u) → Sg O u)
  (Zs : ∀ s, Sm O' (gs s) → Sm O s) :
  ∀ t, wp O' P (tmap g gs h t) → wp O (fun a => P (h a)) t.
Proof.
  apply (tree_mutind (fun t => wp O' P (tmap g gs h t) → wp O (fun a => P (h a)) t)
    (fun bs => ∀ c n, wp O' P (tmap g gs h (sel c n bs)) →
    wp O (fun a => P (h a)) (sel c n bs))); auto.
  - intros u t IH [|[]]; [left|right; split]; auto.
  - intros s bs IH H.
    change (tmap g gs h (Match s bs))
      with (Match (gs s) (map (fun b => (fst b, tmap g gs h (snd b))) bs)) in H.
    apply wp_match in H as [H|(c & n & M & H)]; [left; auto|].
    apply wp_match. right. exists c, n. split; auto.
    pose proof (sel_map (tmap g gs h) eq_refl c n bs) as E. cbv beta in E. rewrite E in H.
    auto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** The rule for [oret]. *)
Lemma wp_oret {A} O (P : A → Prop) (o : option A) : wp O P (oret o) → ∃ a, o = Some a ∧
  P a.
Proof. destruct o; simpl; [eauto|tauto]. Qed.
(** A sound observer agrees with the observer of its world. *)
Lemma sound_agree O J W Z : sound O W → agree (world J W Z) O.
Proof.
  intros HO. split; [|split; [|split; [|split]]].
  - intros s c k c' k' (vs & Hs & <-) M.
    destruct (so_match _ _ HO _ _ _ _ _ Hs M) as (vs' & [= -> ->] & <-). auto.
  - intros u (c & μ & -> & H & _) H'. eapply so_pass; eauto.
  - intros u (_ & r & H) H'. eapply so_stop; eauto.
  - intros s c n [].
  - intros s c n (vs & H & _) H'. eapply so_stopm; eauto.
Qed.

(** An observer without a stop is also sound. *)
Lemma sound_quiet O W : sound O W → sound (quiet O) W.
Proof.
  intros HO.
  assert (∀ u, takes (quiet O) u → takes O u) as T by (intros u [H|[]]; left; exact H).
  constructor; intros J; intros.
  - eapply so_read; eauto. - eapply so_mod; eauto. - eapply so_call; eauto.
  - eapply so_turn; eauto. destruct H2 as [H2|[]]. left. exact H2.
  - eapply so_cell; eauto. - eapply so_match; eauto. - contradiction. - contradiction.
  - eapply (so_pass _ _ HO); eauto.
Qed.

(** The path at a small fuel is the path at a large fuel. *)
Lemma up {A} O J W Z (HO : sound O W) (t : nat → trace A) (P Q : A → Prop) n : chain t →
  from (world J W Z) P t → wp O Q (t n) →
  wp (both (world J W Z) O) (fun a => P a ∧ Q a) (t n).
Proof.
  intros C (n0 & F) H.
  eapply (wp_up (world J W Z) O P Q (sound_agree O J W Z HO));
    [apply (C n (Nat.max n n0)); lia|exact H|apply F; lia].
Qed.

(** The leaf at a small fuel is the leaf at a large fuel. *)
Lemma up1 {A} O J W (HO : sound O W) (t : nat → trace A) (P Q : A → Prop) n : chain t →
  from (world J W none) P t → wp O Q (t n) → ∃ a, P a ∧ Q a.
Proof.
  intros C F H. pose proof (up O J W none HO t P Q n C F H) as X.
  apply wp_some in X as [?|[(u & (c & μ & _ & _ & []) & _)|(s & [] & _)]]. auto.
Qed.

(** More fuel for the calls keeps the relation, for each type. *)
Lemma Rv_up J J' W v r : J ≤ J' → Rv J W v r → Rv J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.
Lemma Rs_up J J' W v r : J ≤ J' → Rs J W v r → Rs J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.
Lemma Re_up J J' W v r : J ≤ J' → Re J W v r → Re J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.
Lemma Rm_up J J' W v r : J ≤ J' → Rm J W v r → Rm J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.
Lemma Rw_up J J' W v r : J ≤ J' → Rw J W v r → Rw J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.
Lemma Rl_up J J' W v r : J ≤ J' → Rl J W v r → Rl J' W v r.
Proof. intros L. apply (R_mono J J' W L). Qed.

(** More fuel for the calls keeps a computation that stops. *)
Lemma Rz_up J J' W c μ : J ≤ J' → Rz J W c μ → Rz J' W c μ.
Proof. apply Rz_mono. Qed.

(** The statement for linking, at the fuel [n]. *)
Definition Bwd (n : nat) : Prop := ∀ O W J σ m ρ μ e, wfw W → sound O W → Re J W σ ρ →
  Rm J W m μ →
  wp O (fun _ => True) (linkb n σ m (den e)) → conv e ρ μ.

(** A trace with a result has a result without a condition. *)
Lemma wp_true {A} O (P : A → Prop) t : wp O P t → wp O (fun _ => True) t.
Proof. apply wp_imp. auto. Qed.

(** ** The operations on values *)
Section ops.
  Context (n : nat) (IH : Bwd n) (O : obs) (W : option (renv * rst)) (HW : wfw W)
    (HO : sound O W) (J : nat).

  (** The observer accepts the guard for a demand that can fail. *)
  Definition pass (v : vl) : Prop := isopen v = true → takes O v.

  (** The rule for a demand. A value that stands for a value does not stop the
      thread. *)
  Lemma wp_pass {A} (P : A → Prop) v t : wp O P (demand v t) → pass v.
  Proof. intros [[_ H]|[H _]]%wp_demand E; [right|left]; auto. Qed.
  Lemma wp_next {A} (P : A → Prop) v t r : Rv J W v r → wp O P (demand v t) → wp O P t.
  Proof.
    intros H [[_ H']|[_ H']]%wp_demand; auto. exfalso. eapply so_stop; eauto.
  Qed.

  (** The application of a function. *)
  Lemma ap_bwd f a m rf ra μ : (∀ s, f = vl_sh s → takes O (vl_sh (Ans (Call s a m)))) →
    Rv J W f rf → Rv J W a ra → Rm J W m μ → wp O (fun _ => True) (ap (linkb n) f a m) →
    ∃ x e ρ, rf = r_clos x e ρ ∧ conv e (rcons x (rw_v ra) ρ) μ.
  Proof.
    intros HP Hf Ha Hm H.
    inversion Hf as [|s ? Hs|x e σ ρ Hσ| |]; subst; simpl in H; try contradiction.
    - eapply so_call; eauto.
    - exists x, e, ρ. split; auto. eapply (IH O W J); eauto with real.
  Qed.

  (** The read of a variable. *)
  Lemma rd_bwd x v r : Rv J W v (r_exp r) → wp O pass (rd x v) →
    ∃ r', rread x r = Some r'.
  Proof.
    intros Hv H. inversion Hv as [σ ? Hσ|s ? Hs| | |]; subst; simpl in H.
    - destruct (rread x r) as [r'|] eqn:E; eauto. exfalso.
      apply wp_oret in H as (v & E' & P).
      destruct (R_read_none J W x σ r Hσ E) as [E1|(s & ρ' & E1 & Hs & E2)];
        [congruence|].
      rewrite E1 in E'. injection E' as <-.
      destruct (so_read _ _ HO _ _ _ _ Hs (P eq_refl)) as (? & ?). congruence.
    - eapply so_read; eauto.
  Qed.

  (** The read of a cell. *)
  Lemma dr_bwd m a μ r : Rm J W m μ → Rv J W a r → match look m a with Known _ => True
    | Wait s => pass (vl_sh s) | Wrong => False end → ∃ k c, r = r_ad k ∧
    nth_error (cells μ) k = Some c.
  Proof.
    intros Hm Ha H. assert (W = None ∨ EvL J) as HE by (right; apply ev_lift).
    destruct r as [| | |k].
    1-3: exfalso; pose proof (R_look_bad J W HW HE _ _ _ _ Hm Ha ltac:(discriminate))
      as B; destruct (look m a); auto;
      destruct B as (_ & m' & μ' & -> & Hm');
        destruct (so_cell _ _ HO _ _ _ _ _ Hm' Ha (H eq_refl)) as (? & ? & ? & _);
        discriminate.
    pose proof (R_look J W HW HE _ _ _ _ Hm Ha) as B.
    destruct (look m a); [| |contradiction].
    - destruct B as (c & E & _). eauto.
    - destruct B as (_ & m' & μ' & -> & Hm' & E).
      destruct (so_cell _ _ HO _ _ _ _ _ Hm' Ha (H eq_refl)) as (k' & c & [= <-] & E').
      rewrite E in E'. eauto.
  Qed.

  (** The use of a value as a module. *)
  Lemma mod_bwd v r σ : Rv J W v r → to_nv v = Some σ → pass (vl_exp σ) →
    ∃ ρ, r = r_exp ρ ∧ Re J W σ ρ.
  Proof.
    intros Hv E P.
    inversion Hv as [? ? Hσ|s ? Hs| | |]; subst; simpl in E; try discriminate; injection E
      as <-; eauto.
    destruct (so_mod _ _ HO _ _ _ Hs (P eq_refl)) as (ρ & ->). eauto with real.
  Qed.
End ops.

(** ** The end of a turn *)

(** The observer of a trace before [cut]. A guard for a computation passes when [O]
    selects the branch for a computation that is done. *)
Definition turning (O : obs) : obs :=
  {| Og := fun u => match u with
       | vl_sh (Ans c) => at_stop c = false ∧ Om O (Ans (Turn c)) "done"%string 0
       | _ => Og O u end;
     Om := Om O; Sm := Sm O;
     Sg := fun u => match u with
       | vl_sh (Ans c) => at_stop c = true ∨ Om O (Ans (Turn c)) "stop"%string 0 ∨
         Sm O (Ans (Turn c))
       | _ => Sg O u end |}.
(** This observer is sound. *)
Lemma sound_turning O W : sound O W → sound (turning O) W.
Proof.
  intros HO. constructor; intros J.
  - intros s ρ x Hs H. eapply so_read; eauto.
  - intros s r Hs H. eapply so_mod; eauto.
  - intros s v m r a μ Hs Hv Hm H. eapply (so_turn _ _ HO); eauto.
    destruct H as [[_ H]|[H|[H|H]]]; [left; eauto|discriminate|left; eauto|right; auto].
  - intros s v m r a μ Hs Hv Hm H. eapply (so_turn _ _ HO); eauto.
  - intros m a μ r Hm Ha H. eapply so_cell; eauto.
  - intros s r c k Hs H. eapply (so_match _ _ HO); eauto.
  - intros u r H Hu.
    destruct u as [|[c| | | | |]| | |]; try exact (so_stop _ _ HO _ _ _ H Hu).
    inversion Hu as [|? ? Hs| | |]; subst. inversion Hs as [? ? μ Hc| | | | |]; subst.
    assert (Rs J W (Ans (Turn c)) rdone) as D by eauto with real.
    destruct H as [H|[H|H]].
    + rewrite (at_stop_done _ _ _ _ _ Hc) in H. discriminate.
    + destruct (so_match _ _ HO _ _ _ _ _ D H) as (vs & E & _). discriminate.
    + exact (so_stopm _ _ HO _ _ _ H D).
  - intros s r H Hs. exact (so_stopm _ _ HO _ _ _ H Hs).
  - intros c μ [N H] Hc. apply stop_st_R in Hc as [_ [Hc|Hc]]; [congruence|].
    destruct (so_match _ _ HO J (Ans (Turn c)) rstop _ _ (Rs_ans _ _ _ _ _ Hc) H)
      as (vs & E & _). discriminate.
Qed.
(** The converse of [wp_cut]. *)
Lemma wp_cut_inv {B} O (Q : B → Prop) (fd : vl * st → B) (fs : st → B) :
  (∀ t, wp O Q (cut fd fs t) → wp (turning O) (fun p => Q (fd p)) t) ∧
  (∀ bs c k, wp O Q (cut fd fs (sel c k bs)) →
    wp (turning O) (fun p => Q (fd p)) (sel c k bs)).
Proof.
  apply tree_mutind; try (simpl; auto; fail).
  - intros u t IH H. cbn [cut] in H. destruct u as [|[c| | | | |]| | |];
      try (destruct H as [H|[H1 H2]]; [left|right; split]; auto; fail).
    destruct (at_stop c) eqn:E; [left; simpl; auto|].
    apply wp_match in H as [H|(c' & k & M & H)]; [left; simpl; auto|]. cbn [sel] in H.
    destruct (String.eqb c' "done" && Nat.eqb k 0) eqn:E1.
    + apply andb_prop in E1 as [->%String.eqb_eq ->%Nat.eqb_eq]. right.
      split; [simpl; auto|]. auto.
    + destruct (String.eqb c' "stop" && Nat.eqb k 0) eqn:E2; [|contradiction].
      apply andb_prop in E2 as [->%String.eqb_eq ->%Nat.eqb_eq]. left. simpl. auto.
  - intros s bs IH H. cbn [cut] in H. apply wp_match in H as [H|(c & k & M & H)];
      apply wp_match; [left; exact H|right]. exists c, k. split; [exact M|].
    rewrite (sel_map (cut fd fs) eq_refl) in H. auto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** ** Linking keeps an observer sound *)
Section link.
  Context (n : nat) (IH : Bwd n) (O : obs) (W : option (renv * rst)) (HW : wfw W)
    (HO : sound O W) (J : nat).
  Context (σ : nv) (m : st) (ρ : renv) (μ : rst) (Hσ : Re J W σ ρ) (Hm : Rm J W m μ).
  Notation Wi := (Some (ρ, μ)).
  Notation LS := (link_shdw (linkb n) (linkv n) σ m).
  Notation LV := (link_vl (linkb n) (linkv n) σ m).
  Notation LM := (link_st (linkb n) (linkv n) σ m).

  (** The value [v] selects the branch with the constructor name [c] and [k]
      fields. *)
  Definition shape (c : cstr) (k : nat) (v : vl) : Prop :=
    match v with
    | vl_sh s => Om O s c k | vl_cstr c' vs => c = c' ∧ vlen vs = k | _ => False
    end.

  (** The observer of a trace before linking. *)
  Definition below : obs :=
    {| Og := fun u => wp (quiet O) (fun v => isopen v = true → Og O v) (LV u);
       Om := fun s c k => wp (quiet O) (shape c k) (LS s);
       Sg := fun u => wp O (fun v => isopen v = true ∧ Sg O v) (LV u);
       Sm := fun s => wp O (fun v => ∃ s', v = vl_sh s' ∧ Sm O s') (LS s) |}.

  (** A guard that [below] accepts. *)
  Lemma takes_below u : takes below u → wp O (pass O) (LV u).
  Proof.
    intros [H|H]; simpl in H.
    - eapply wp_ole; [apply ole_quiet| |exact H]. intros v Hv E. left. auto.
    - eapply wp_imp; [|exact H]. intros v [_ Hv] E. right. auto.
  Qed.

  (** When a linked trace has a result, the trace has a result for the observer
      [below]. The function [lf] links into a leaf. *)
  Lemma wp_below_tree {A B} (lf : A → trace B) (Q : B → Prop) :
    (∀ t, wp O Q (link_tree (linkb n) (linkv n) σ m lf t) →
      wp below (fun a => wp O Q (lf a)) t) ∧
    (∀ bs c k, wp O Q (link_tree (linkb n) (linkv n) σ m lf (sel c k bs)) →
      wp below (fun a => wp O Q (lf a)) (sel c k bs)).
  Proof.
    apply tree_mutind; simpl; auto.
    - intros u t IHt H. rewrite wp_bind in H.
      assert (wp O (fun v => ((isopen v = true → Og O v) ∧
        wp O Q (link_tree (linkb n) (linkv n) σ m lf t)) ∨
        (isopen v = true ∧ Sg O v)) (LV u)) as H'.
      { eapply wp_imp; [|exact H]. cbv beta. intros v Hv%wp_demand. tauto. }
      apply wp_or in H' as [H'|H']; [right|left; exact H']. split.
      + eapply wp_imp; [|exact H']. cbv beta. tauto.
      + apply wp_leaf in H' as (v & _ & Hv). auto.
    - intros s bs IHb H. rewrite wp_bind in H.
      change (wp below (fun a => wp O Q (lf a)) (Match s bs)). apply wp_match.
      assert (wp O (fun v => (∃ p : cstr * nat, shape (fst p) (snd p) v ∧
        wp O Q (link_tree (linkb n) (linkv n) σ m lf (sel (fst p) (snd p) bs))) ∨
        ∃ s', v = vl_sh s' ∧ Sm O s') (LS s)) as H'.
      { eapply wp_imp; [|exact H]. cbv beta. intros v Hv.
      destruct v as [?|s0|? ? ?|c vs|?]; simpl branch in Hv; simpl in Hv;
        try contradiction.
        - change (wp O Q (Match s0
            (map (fun b => (fst b, link_tree (linkb n) (linkv n) σ m lf (snd b))) bs)))
            in Hv. apply wp_match in Hv as [Hv|(c & k & M & Hv)]; [right; eauto|].
          rewrite (sel_brs (link_tree (linkb n) (linkv n) σ m lf)) in Hv by auto.
          left. exists (c, k). auto.
        - rewrite (sel_brs (link_tree (linkb n) (linkv n) σ m lf)) in Hv by auto.
          left. exists (c, vlen vs). simpl. auto. }
      apply wp_or in H' as [H'|H']; [right|left; exact H'].
      apply wp_choose in H' as ([c k] & H'). simpl in H'. exists c, k. split.
      + simpl. eapply wp_imp; [|exact H']. cbv beta. tauto.
      + apply wp_leaf in H' as (v & _ & Hv). auto.
    - intros c' n' t bs IH1 IH2 c k. destruct (_ && _); auto.
  Qed.
  Lemma wp_below t : wp O (fun _ => True) (link_tr (linkb n) (linkv n) σ m t) →
    wp below (fun _ => True) t.
  Proof. intros H. exact (wp_true _ _ _ (proj1 (wp_below_tree _ _) t H)). Qed.
  Let Wσ : wf_nv anyl 0 σ. Proof. apply (Re_wf J W HW _ _ Hσ). Qed.
  Let Wm : wf_st anyl 0 m. Proof. apply (Rm_wf J W HW _ _ Hm). Qed.

  (** The world of the environment and the state is well formed. *)
  Lemma wf_inner : wfw Wi.
  Proof. split; [apply (Re_wf J W HW _ _ Hσ)|apply (Rm_wf J W HW _ _ Hm)]. Qed.
  Section K.
    Context (K : nat).
    Let J' := Nat.max J K.
    Let T := transfer K J' W HW (or_intror (ev_lift J')) (Nat.le_max_r J K)
      (proj1 (forward K)) σ m ρ μ (Re_up _ _ _ _ _ (Nat.le_max_l J K) Hσ)
      (Rm_up _ _ _ _ _ (Nat.le_max_l J K) Hm).

    (** Let [s] stand for [r] in the inner world. When linking into [s] has a
        result, this result stands for [r] in the outer world. *)
    Lemma up_s O1 (H1 : sound O1 W) s r Q : Rs K Wi s r → wp O1 Q (LS s) →
      ∃ v, Rv J' W v r ∧ Q v.
    Proof.
      intros H.
      eapply (up1 O1 J' W H1 (fun n => link_shdw (linkb n) (linkv n) σ m s));
        [apply chain_link; auto; eapply (Rs_wf K Wi wf_inner); eauto|apply T; auto].
    Qed.
    Lemma up_v O1 (H1 : sound O1 W) s r Q : Rv K Wi s r → wp O1 Q (LV s) →
      ∃ v, Rv J' W v r ∧ Q v.
    Proof.
      intros H.
      eapply (up1 O1 J' W H1 (fun n => link_vl (linkb n) (linkv n) σ m s));
        [apply chain_link; auto; eapply (Rv_wf K Wi wf_inner); eauto|apply T; auto].
    Qed.
    Lemma up_m O1 (H1 : sound O1 W) s r Q : Rm K Wi s r → wp O1 Q (LM s) →
      ∃ v, Rm J' W v r ∧ Q v.
    Proof.
      intros H.
      eapply (up1 O1 J' W H1 (fun n => link_st (linkb n) (linkv n) σ m s));
        [apply chain_link; auto; eapply (Rm_wf K Wi wf_inner); eauto|apply T; auto].
    Qed.
  End K.

  (** Linking keeps an observer sound. *)
  Lemma sound_below : sound below Wi.
  Proof.
    constructor.
    - intros K s ρ1 x Hs H%takes_below. simpl in H. rewrite wp_bind in H.
      apply (up_s K _ HO _ _ _ Hs) in H as (v & Hv & H). eapply rd_bwd; eauto.
    - intros K s r Hs H%takes_below. simpl in H. rewrite !wp_bind in H.
      apply (up_s K _ HO _ _ _ Hs) in H as (v & Hv & H).
      apply wp_oret in H as (σ' & E & H). simpl in H.
      destruct (mod_bwd O W HO _ _ _ _ Hv E H) as (ρ' & -> & _). eauto.
    - intros K s v m1 r a μ1 Hs Hv Hm1 H%takes_below. simpl in H. rewrite !wp_bind in H.
      apply (up_s K _ HO _ _ _ Hs) in H as (f & Hf & H).
      rewrite wp_bind in H. apply (up_v K _ HO _ _ _ Hv) in H as (a' & Ha & H).
      rewrite wp_bind in H. apply (up_m K _ HO _ _ _ Hm1) in H as (m' & Hm' & H).
      eapply (ap_bwd n IH O W HW HO);
        [|exact Hf|exact Ha|exact Hm'|exact (wp_true _ _ _ H)]. intros s' ->.
      exact (H eq_refl).
    - intros K s v m1 r a μ1 Hs Hv Hm1 H.
      assert (wp O (fun v => (∃ c k, shape c k v) ∨ ∃ s', v = vl_sh s' ∧ Sm O s')
        (LS (Ans (Turn (Call s v m1))))) as H'.
      { destruct H as [(c & k & H)|H]; simpl in H.
        - eapply wp_ole; [apply ole_quiet| |exact H]. eauto.
        - eapply wp_imp; [|exact H]. auto. }
      clear H. cbn [link_shdw link_comp] in H'. rewrite wp_bind in H'.
      apply wp_cut_inv in H'. rewrite wp_bind in H'.
      pose proof (sound_turning O W HO) as HO'.
      apply (up_s K _ HO' _ _ _ Hs) in H' as (f & Hf & H). rewrite wp_bind in H.
      apply (up_v K _ HO' _ _ _ Hv) in H as (a' & Ha & H). rewrite wp_bind in H.
      apply (up_m K _ HO' _ _ _ Hm1) in H as (m' & Hm' & H).
      inversion Hf as [|s' ? Hs'|x e σ1 ρ1 Hσ1| |]; subst; simpl in H; try contradiction.
      + eapply (so_turn _ _ HO); eauto. destruct H as [(c & k & H)|(? & [= <-] & H)];
          [left; eauto|right; exact H].
      + exists x, e, ρ1. split; auto.
        eapply (IH (turning O) W _ _ m' (rcons x (rw_v a) ρ1)); eauto with real.
        exact (wp_true _ _ _ H).
    - intros K m1 a μ1 r Hm1 Ha H%takes_below. simpl in H. rewrite wp_bind in H.
      apply (up_m K _ HO _ _ _ Hm1) in H as (m' & Hm' & H).
      rewrite wp_bind in H. apply (up_v K _ HO _ _ _ Ha) in H as (a' & Ha' & H).
      eapply (dr_bwd O W HW HO); [exact Hm'|exact Ha'|].
      unfold dr in H. destruct (look m' a'); simpl in H; auto.
    - intros K s r c k Hs H. simpl in H.
      apply (wp_ole _ O _ _ (ole_quiet O) (fun _ x => x)) in H.
      apply (up_s K _ HO _ _ _ Hs) in H as (v & Hv & H).
      destruct v; simpl in H; try contradiction.
      + inversion Hv as [|? ? Hs'| | |]; subst. eapply so_match; eauto.
      + destruct H as [<- <-]. inversion Hv as [| | |? ? rs Hl|]; subst. exists rs.
        rewrite (R_len _ _ _ _ Hl). auto.
    - intros K u r H Hu. simpl in H.
      apply (up_v K _ HO _ _ _ Hu) in H as (v & Hv & _ & H). eapply so_stop; eauto.
    - intros K s r H Hs. simpl in H.
      apply (up_s K _ HO _ _ _ Hs) in H as (v & Hv & s' & -> & H).
      inversion Hv; subst. eapply so_stopm; eauto.
    - intros K c μ1 H Hc. simpl in H. rewrite wp_bind in H.
      pose proof (Nat.le_max_l J K) as L1. pose proof (Nat.le_max_r J K) as L2.
      pose proof (transfer K (Nat.max J K) W HW (or_intror (ev_lift _)) L2
        (proj1 (forward K)) σ m ρ μ (Re_up _ _ _ _ _ L1 Hσ) (Rm_up _ _ _ _ _ L1 Hm))
        as (_ & _ & _ & _ & _ & _ & _ & F). specialize (F c μ1 Hc (eq μ1) eq_refl).
      eapply (up (quiet O) _ W _ (sound_quiet O W HO)
        (fun n => link_comp (linkb n) (linkv n) σ m c)) in H;
        [|apply chain_link; auto|exact F].
      + apply wp_some in H as [(p & (c' & -> & Hc') & H)|[(u & _ & [])|(s & _ & [])]].
        simpl in H. eapply so_pass; eauto.
      + destruct Hc as [? ? ? ? ? ? ? ? ? A1 A2 A3|? ? A1]; simpl;
          [split; [|split]|]; eapply (R_wf K Wi wf_inner); eassumption.
  Qed.
End link.

(** ** The dead anchor keeps an observer sound *)

(** The observer of a trace before linking kills the anchor [ℓ]. *)
Definition killo (ℓ : loc) (O : obs) : obs :=
  {| Og := fun u => Og O (su_vl (Rn (kap ℓ)) 0 u); Om := fun s c k =>
  Om O (su_shdw (Rn (kap ℓ)) 0 s) c k; Sg := fun u => Sg O (su_vl (Rn (kap ℓ)) 0 u);
  Sm := fun s => Sm O (su_shdw (Rn (kap ℓ)) 0 s) |}.

(** A renaming gives weak values without open indices. *)
Lemma rlc_rrn ξ : rlc (rrn ξ). Proof. intros ℓ. simpl. auto. Qed.

(** A term has a result when it has a result with the dead anchor in the place
    of [ℓ]. *)
Lemma conv_kap ℓ e ρ μ : rwf_env anyl 0 ρ → rwf_st anyl μ →
  conv e (rsu_env (rnm (rrn (kap ℓ))) 0 ρ) (rsu_st (rnm (rrn (kap ℓ))) μ) → conv e ρ μ.
Proof.
  intros H1 H2 (k & o & E).
  pose proof (ev_su k (rrn (kap ℓ)) e ρ μ (rlc_rrn _) H1 H2) as H.
  destruct (ev k e ρ μ) as [o1|] eqn:E1; [exists k, o1; auto|].
  rewrite H in E; [discriminate|]. intros x. eexists. reflexivity.
Qed.

(** The dead anchor in the place of a fresh anchor keeps an observer sound. *)
Lemma sound_kap ℓ O W : ℓ ≠ 0 → wfw W → frw ℓ W → sound O W → sound (killo ℓ O) W.
Proof.
  intros N HW Hℓ HO. constructor; intros J.
  - intros s ρ x Hs H. simpl in H.
    pose proof (proj1 (proj2 (R_kap J W HW ℓ Hℓ)) _ _ Hs) as Hs'. simpl in Hs'.
    destruct (so_read _ _ HO _ _ _ _ Hs' H) as (r & E).
    pose proof (rread_su (rrn (kap ℓ)) x ρ (rlc_rrn _) (proj2 (Rs_wf J W HW _ _ Hs)))
      as B. destruct (rread x ρ) as [r1|]; [eauto|]. rewrite B in E; [discriminate|].
    intros y. eexists. reflexivity.
  - intros s r Hs H. simpl in H.
    pose proof (proj1 (proj2 (R_kap J W HW ℓ Hℓ)) _ _ Hs) as Hs'.
    destruct (so_mod _ _ HO _ _ _ Hs' H) as (ρ & E). destruct r; try discriminate. eauto.
  - intros s v m r a μ Hs Hv Hm H. simpl in H.
    pose proof (R_kap J W HW ℓ Hℓ) as (_ & Ks & _ & _ & Kv & _ & Km & _).
    destruct (so_call _ _ HO _ _ _ _ _ _ _ (Ks _ _ Hs) (Kv _ _ Hv) (Km _ _ Hm) H)
      as (x & e & ρ & E & C). destruct r as [|x' e' ρ'| |]; try discriminate. simpl in E.
    injection E as <- <- <-.
    exists x', e', ρ'. split; auto.
    apply (conv_kap ℓ); [|apply (Rm_wf J W HW _ _ Hm)|exact C].
    split; [apply (Rv_wf J W HW _ _ Hv)|apply (Rs_wf J W HW _ _ Hs)].
  - intros s v m r a μ Hs Hv Hm H. simpl in H.
    pose proof (R_kap J W HW ℓ Hℓ) as (_ & Ks & _ & _ & Kv & _ & Km & _).
    destruct (so_turn _ _ HO _ _ _ _ _ _ _ (Ks _ _ Hs) (Kv _ _ Hv) (Km _ _ Hm) H)
      as (x & e & ρ & E & C). destruct r as [|x' e' ρ'| |]; try discriminate. simpl in E.
    injection E as <- <- <-.
    exists x', e', ρ'. split; auto.
    apply (conv_kap ℓ); [|apply (Rm_wf J W HW _ _ Hm)|exact C].
    split; [apply (Rv_wf J W HW _ _ Hv)|apply (Rs_wf J W HW _ _ Hs)].
  - intros m a μ r Hm Ha H. simpl in H.
    pose proof (R_kap J W HW ℓ Hℓ) as (_ & _ & _ & _ & Kv & _ & Km & _).
    destruct (so_cell _ _ HO _ _ _ _ _ (Km _ _ Hm) (Kv _ _ Ha) H) as (k & c & E & E').
    destruct r; try discriminate. simpl in E. injection E as ->. simpl in E'.
    rewrite rsu_cells, nth_error_map in E'.
    destruct (nth_error (cells μ) k) as [c'|] eqn:X; [eauto|discriminate].
  - intros s r c k Hs H. simpl in H.
    pose proof (proj1 (proj2 (R_kap J W HW ℓ Hℓ)) _ _ Hs) as Hs'.
    destruct (so_match _ _ HO _ _ _ _ _ Hs' H) as (vs & E & E').
    destruct r; try discriminate.
    simpl in E. injection E as -> <-. rewrite rlen_su in E'. eauto.
  - intros u r H Hu. eapply (so_stop _ _ HO); [exact H|].
    apply (R_kap J W HW ℓ Hℓ). exact Hu.
  - intros s r H Hs. eapply (so_stopm _ _ HO); [exact H|].
    apply (R_kap J W HW ℓ Hℓ). exact Hs.
  - intros c μ H Hc. eapply (so_pass _ _ HO); [exact H|].
    apply (R_kap J W HW ℓ Hℓ). exact Hc.
Qed.

(** ** The denotation *)
Section den.
  Context (n : nat) (IH : Bwd n) (O : obs) (ρ : renv) (μ : rst) (HW : wfw (Some (ρ, μ)))
    (HO : sound O (Some (ρ, μ))).
  Notation W := (Some (ρ, μ)).

  (** The unknown environment stands for the environment of the world. *)
  Lemma RE0 J : Re J W E0 ρ. Proof. repeat econstructor. Qed.

  (** The unknown state stands for the state of the world. *)
  Lemma RM0 J : Rm J W M0 μ. Proof. repeat econstructor. Qed.
  Local Hint Resolve RE0 RM0 : core.

  (** The leaf of a denotation stands for the result of the interpreter. *)
  Lemma up_d k e r μ1 Q : ev k e ρ μ = Some (Done r μ1) → wp O Q (denote n e) →
    ∃ v m, Rv k W v r ∧ Rm k W m μ1 ∧ Q (v, m).
  Proof.
    intros E H. eapply (up1 O k W HO (fun n => denote n e) (leaf k W r μ1)) in H;
      [|apply chain_denote|].
    - destruct H as ([v m] & [H1 H2] & H). eauto.
    - apply (proj2 (forward k) k ρ μ e (Done r μ1)); eauto. apply ev_lift.
  Qed.

  (** The leaf of linking stands for the result of the interpreter. *)
  Lemma up_b J k σ m e ρ1 μ1 r μ' Q : Re J W σ ρ1 → Rm J W m μ1 →
    ev k e ρ1 μ1 = Some (Done r μ') → wp O Q (linkb n σ m (den e)) →
    ∃ v m', Rv (Nat.max J k) W v r ∧ Rm (Nat.max J k) W m' μ' ∧ Q (v, m').
  Proof.
    intros H1 H2 E H.
    eapply (up1 O (Nat.max J k) W HO (fun n => linkb n σ m (den e))
      (leaf (Nat.max J k) W r μ')) in H.
    - destruct H as ([v m'] & [H3 H4] & H). eauto.
    - apply chain_linkb;
        [apply (Re_wf J W HW _ _ H1)|apply (Rm_wf J W HW _ _ H2)|exists e; reflexivity].
    - refine (proj1 (forward k) (Nat.max J k) W σ m ρ1 μ1 e (Done r μ') HW
        (or_intror (ev_lift _)) (Nat.le_max_r _ _) _ _ E);
        [eapply Re_up; [|exact H1]|eapply Rm_up; [|exact H2]]; lia.
  Qed.

  (** More fuel keeps an outcome. *)
  Lemma ev_up k k' e ρ1 μ1 o : ev k e ρ1 μ1 = Some o → k ≤ k' → ev k' e ρ1 μ1 = Some o.
  Proof. intros. eapply ev_mono; eauto. Qed.

  (** The fields of a constructor term. *)
  Lemma list_bwd es : ∀ J m μ1, Rm J W m μ1 → wp O (fun _ => True) (denote_list n es m) →
    ∃ K o, evs (fun e μ => ev K e ρ μ) es μ1 = Some o.
  Proof.
    induction es as [|e es IHs]; intros J m μ1 Hm H; simpl in H |- *; [exists 0; eauto|].
    rewrite wp_bind in H.
    destruct (IH O W J E0 m ρ μ1 e HW HO (RE0 J) Hm (wp_true _ _ _ H))
      as (k & [r μ2|μ2] & E); [|exists k; rewrite E; eauto].
    destruct (up_b J _ _ _ _ _ _ _ _ _ (RE0 J) Hm E H) as (v & m1 & _ & Hm1 & H');
      clear H; rename H' into H.
    rewrite wp_bind in H.
    destruct (IHs _ _ _ Hm1 (wp_true _ _ _ H)) as (K & o & E').
    exists (Nat.max k K). rewrite (ev_up _ _ _ _ _ _ E) by lia.
    erewrite evs_mono; [|intros ? ? ? X; apply (ev_up K); [exact X|lia]|exact E'].
    destruct o; eauto.
  Qed.

  (** The branches of a match on a constructor value. *)
  Lemma sel_bwd J c vs rs m μ1 bs : Rl J W vs rs → Rm J W m μ1 →
    wp O (fun _ => True) (denote_sel n c vs m bs) →
    ∃ xs e, rsel c (rlen rs) bs = Some (xs, e) ∧ conv e (rbindV xs rs ρ) μ1.
  Proof.
    intros Hv Hm. induction bs as [|c' xs e bs IHb]; simpl; [tauto|].
    rewrite (R_len J W _ _ Hv). destruct (_ && _); auto. intros H.
    exists xs, e. split; auto. eapply (IH O W J); eauto. apply R_bindV; auto.
  Qed.

  (** The branches of a match on a shadow. *)
  Lemma brs_bwd J s c rs m μ1 bs : Rs J W s (r_cstr c rs) → Rm J W m μ1 →
    wp O (fun _ => True) (sel c (rlen rs) (denote_brs n s m bs)) →
    ∃ xs e, rsel c (rlen rs) bs = Some (xs, e) ∧ conv e (rbindV xs rs ρ) μ1.
  Proof.
    intros Hs Hm. induction bs as [|c' xs e bs IHb]; simpl; [tauto|].
    destruct (String.eqb c c' && Nat.eqb (rlen rs) (List.length xs)) eqn:B; auto.
    intros H.
    apply andb_prop in B as [B1 B]. apply Nat.eqb_eq in B.
    apply String.eqb_eq in B1 as <-. exists xs, e. split; auto. eapply (IH O W J); eauto.
    eapply R_bindD; eauto.
  Qed.

  (** When a denotation has a result for a sound observer, the term has an
      outcome in the interpreter. *)
  Lemma den_bwd e : wp O (fun _ => True) (denote n e) → conv e ρ μ.
  Proof.
    (** Use a run of the interpreter at a larger fuel. *)
    Ltac low E := rewrite (ev_up _ _ _ _ _ _ E) by lia; cbv beta iota.
    (** The term stops when its first subterm stops. *)
    Ltac halt k E := exists (S k); cbn [ev]; rewrite E; eauto; fail.
    induction e; cbn [denote].
    - (* Var *) intros H.
      assert (takes O (vl_sh (Read (Ans Init) x))) as Hg
        by (destruct H as [H|[H _]]; [right|left]; exact H).
      destruct (so_read _ _ HO 0 (Ans Init) ρ x ltac:(repeat econstructor) Hg) as (r & E).
      exists 1. simpl. rewrite E. eauto.
    - (* Fn *) intros _. exists 1. simpl. eauto.
    - (* App *) intros H. rewrite wp_bind in H.
      destruct (IHe1 (wp_true _ _ _ H)) as (k1 & [rf μ1|μ1] & E1); [|halt k1 E1].
      destruct (up_d _ _ _ _ _ E1 H) as (f & m1 & Hf & Hm1 & H'); clear H;
        rename H' into H. rewrite wp_bind in H.
      destruct (IH O W k1 E0 m1 ρ μ1 e2 HW HO (RE0 _) Hm1 (wp_true _ _ _ H))
        as (k2 & [ra μ2|μ2] & E2);
        [|exists (S (Nat.max k1 k2)); cbn [ev]; low E1; low E2; eauto].
      destruct (up_b k1 _ _ _ _ _ _ _ _ _ (RE0 k1) Hm1 E2 H) as (a & m2 & Ha & Hm2 & H');
        clear H; rename H' into H.
      unfold app in H. rewrite wp_bind in H.
      destruct (ap_bwd n IH O W HW HO (Nat.max k1 k2) f a m2 rf ra μ2)
        as (x & e & ρ' & -> & k3 & o & E3);
        [intros s ->; simpl in H; destruct H as [H|[H _]]; [right|left]; exact H|
        eapply Rv_up; [|exact Hf]; lia|exact Ha|exact Hm2|exact (wp_true _ _ _ H)|].
      exists (S (Nat.max k1 (Nat.max k2 k3))), o. cbn [ev]. low E1. low E2. low E3.
      auto.
    - (* Link *) intros H. rewrite wp_bind in H.
      destruct (IHe1 (wp_true _ _ _ H)) as (k1 & [r1 μ1|μ1] & E1); [|halt k1 E1].
      destruct (up_d _ _ _ _ _ E1 H) as (v & m1 & Hv & Hm1 & H'); clear H;
        rename H' into H.
      rewrite wp_bind in H. apply wp_oret in H as (σ & Eσ & H).
      destruct (mod_bwd O W HO _ _ _ _ Hv Eσ (wp_pass O _ _ _ H)) as (ρ1 & -> & Hσ).
      apply (wp_next O W HO k1 _ _ _ (r_exp ρ1)) in H; [|constructor; exact Hσ].
      destruct (IH O W k1 σ m1 ρ1 μ1 e2 HW HO Hσ Hm1 H) as (k2 & o & E2).
      exists (S (Nat.max k1 k2)), o. cbn [ev]. low E1. low E2. auto.
    - (* Mt *) intros _. exists 1. simpl. eauto.
    - (* Bind *) intros H. change (wp O (fun _ => True) (denote n (Bind x e1 e2))) in H.
      rewrite denote_bind, wp_bind in H. set (ℓ := rfresh ρ μ).
      pose proof (frw_fresh ρ μ HW) as Hℓ. fold ℓ in Hℓ.
      assert (wp (killo ℓ O) (fun _ => True)
        (linkb n (nv_bd x (wvl_an (F ℓ)) E0) M0 (den e1))) as H1.
      { pose proof (wp_true _ _ _ H) as H1.
      rewrite (right_side_any n ℓ) in H1 by (unfold ℓ, rfresh; lia).
      apply (wp_tmap_inv (killo ℓ O) O (fun _ => True)) in H1; auto. }
      destruct (IH (killo ℓ O) W 0 (nv_bd x (wvl_an (F ℓ)) E0) M0
        (rcons x (rw_an (F ℓ)) ρ) μ e1 HW (sound_kap ℓ O W ltac:(discriminate) HW Hℓ HO)
        ltac:(constructor; [constructor|apply RE0]) (RM0 0) H1)
        as (k1 & [r1 μ1|μ1] & E1);
        [|exists (S k1); cbn [ev]; cbv zeta; fold ℓ; rewrite E1; cbn [hide]; eauto].
      set (u := rw_mu (rsu (rcl ℓ) 0 r1)).
      pose proof (right_fwd k1 k1 (proj1 (forward k1)) ρ μ HW (ev_lift k1) (le_n _) x e1
        _ E1) as F1.
      eapply (up1 O k1 W HO _ _ _ n (chain_right x e1) F1) in H.
      destruct H as ([w m1] & [Hw Hm1] & H). simpl in Hw, Hm1. fold ℓ u in Hw, Hm1.
      rewrite wp_bind in H.
      assert (Re k1 W (nv_bd x w E0) (rcons x u ρ))
        as Hσ by (constructor; [exact Hw|apply RE0]).
      destruct (IH O W k1 _ m1 _ _ e2 HW HO Hσ Hm1 (wp_true _ _ _ H))
        as (k2 & [r2 μ2|μ2] & E2);
        [|exists (S (Nat.max k1 k2)); cbn [ev]; cbv zeta; fold ℓ; low E1; cbn [hide];
          fold u; low E2; eauto].
      destruct (up_b k1 _ _ _ _ _ _ _ _ _ Hσ Hm1 E2 H) as (v2 & m2 & Hv2 & Hm2 & H');
        clear H; rename H' into H.
      rewrite wp_bind in H. apply wp_oret in H as (σ & Eσ & H).
      destruct (mod_bwd O W HO _ _ _ _ Hv2 Eσ (wp_pass O _ _ _ H)) as (ρ2 & -> & _).
      exists (S (Nat.max k1 k2)). cbn [ev]. cbv zeta. fold ℓ.
      low E1. cbn [hide]. fold u. low E2. eauto.
    - (* Cstr *) intros H. rewrite wp_bind in H.
      destruct (list_bwd _ 0 M0 μ (RM0 0) (wp_true _ _ _ H)) as (K & o & E).
      exists (S K). cbn [ev]. rewrite E. destruct o; eauto.
    - (* Case *) match goal with B : branches |- _ => rename B into b end. intros H.
      rewrite wp_bind in H.
      destruct (IHe (wp_true _ _ _ H)) as (k1 & [rv μ1|μ1] & E1); [|halt k1 E1].
      destruct (up_d _ _ _ _ _ E1 H) as (v & m1 & Hv & Hm1 & H'); clear H;
        rename H' into H.
      assert (∃ c rs xs e', rv = r_cstr c rs ∧ rsel c (rlen rs) b = Some (xs, e') ∧
        conv e' (rbindV xs rs ρ) μ1) as (c & rs & xs & e' & -> & Es & k2 & o & E2).
      { inversion Hv as [|s ? Hs| |c vs rs Hl|]; subst; simpl in H; try contradiction.
        - change (wp O (fun _ => True) (Match s (denote_brs n s m1 b))) in H.
          apply wp_match in H as [H|(c & k & M & H)];
            [exfalso; exact (so_stopm _ _ HO _ _ _ H Hs)|].
          destruct (so_match _ _ HO _ _ _ _ _ Hs M) as (rs & -> & <-).
          destruct (brs_bwd _ _ _ _ _ _ _ Hs Hm1 H) as (xs & e' & Es & C).
          exists c, rs, xs, e'. auto.
        - destruct (sel_bwd _ _ _ _ _ _ _ Hl Hm1 H) as (xs & e' & Es & C).
          exists c, rs, xs, e'. auto. }
      exists (S (Nat.max k1 k2)), o. cbn [ev]. low E1. rewrite Es. low E2. auto.
    - (* Ref *) intros H. rewrite wp_bind in H.
      destruct (IHe (wp_true _ _ _ H)) as (k1 & [r1 μ1|μ1] & E1); halt k1 E1.
    - (* Get *) intros H. rewrite wp_bind in H.
      destruct (IHe (wp_true _ _ _ H)) as (k1 & [r1 μ1|μ1] & E1); [|halt k1 E1].
      destruct (up_d _ _ _ _ _ E1 H) as (a & m1 & Ha & Hm1 & H'); clear H;
        rename H' into H.
      destruct (dr_bwd O W HW HO k1 m1 a μ1 r1 Hm1 Ha) as (k & c & -> & Ec).
      { unfold dr in H. destruct (look m1 a); simpl in H; auto. exact (wp_pass O _ _ _ H).
      }
      exists (S k1). cbn [ev]. rewrite E1, Ec. eauto.
    - (* Put *) intros H. rewrite wp_bind in H.
      destruct (IHe1 (wp_true _ _ _ H)) as (k1 & [r1 μ1|μ1] & E1); [|halt k1 E1].
      destruct (up_d _ _ _ _ _ E1 H) as (a & m1 & Ha & Hm1 & H'); clear H;
        rename H' into H. rewrite wp_bind in H.
      destruct (IH O W k1 E0 m1 ρ μ1 e2 HW HO (RE0 _) Hm1 (wp_true _ _ _ H))
        as (k2 & [r2 μ2|μ2] & E2);
        [|exists (S (Nat.max k1 k2)); cbn [ev]; low E1; low E2; eauto].
      destruct (up_b k1 _ _ _ _ _ _ _ _ _ (RE0 k1) Hm1 E2 H) as (v & m2 & Hv & Hm2 & H');
        clear H; rename H' into H.
      destruct (dr_bwd O W HW HO (Nat.max k1 k2) m2 a μ2 r1 Hm2
        (Rv_up _ _ _ _ _ (Nat.le_max_l _ _) Ha)) as (k & c & -> & Ec).
      { unfold dr in H. destruct (look m2 a); simpl in H; auto. exact (wp_pass O _ _ _ H).
      }
      exists (S (Nat.max k1 k2)). cbn [ev]. low E1. low E2. rewrite Ec. eauto.
    - (* Flip *) intros _. exists 1. simpl. eauto.
    - (* Fork *) intros H. rewrite wp_bind in H.
      destruct (IHe (wp_true _ _ _ H)) as (k1 & [r1 μ1|μ1] & E1); halt k1 E1.
    - (* Yield *) intros _. exists 1. simpl. destruct (nx μ); eauto.
  Qed.
End den.

(** ** The theorem *)

(** The backward direction, for each sound observer. *)
Theorem backward n : Bwd n.
Proof.
  induction n as [|n IH]; intros O W J σ m ρ μ e HW HO Hσ Hm H;
    [rewrite linkb_0 in H; contradiction|].
  rewrite linkb_S in H. apply (den_bwd n IH (below n O σ m) ρ μ).
  - eapply (wf_inner W HW J); eauto.
  - eapply (sound_below n IH O W HW HO J); eauto.
  - apply (wp_below n O σ m). exact H.
Qed.

(** ** The observer of a world is sound *)

(** The observer of the empty world is sound. *)
Lemma sound_empty J Z : sound (world J None Z) None.
Proof.
  pose proof (fun J => proj1 (proj2 (R_empty J))) as N.
  assert (∀ J s r, Rv J None (vl_sh s) r → False) as Nv.
  { intros J' s r H. inversion H as [|? ? H'| | |]; subst. exact (N _ _ _ H'). }
  constructor; intros J'.
  - intros s ρ x H. destruct (N _ _ _ H).
  - intros s r H. destruct (N _ _ _ H).
  - intros s v m r a μ H. destruct (N _ _ _ H).
  - intros s v m r a μ H. destruct (N _ _ _ H).
  - intros m a μ r _ _ [(_ & r' & H)|(c & μ' & E & _)];
      [destruct (Nv _ _ _ H)|discriminate].
  - intros s r c k H. destruct (N _ _ _ H).
  - intros u r (c & μ & -> & _) H. exact (Nv _ _ _ H).
  - intros s r [].
  - intros c μ (_ & r & H) _. exact (Nv _ _ _ H).
Qed.

(** A term has an outcome when a term with the same denotation has an outcome,
    in inputs with the same lift. *)
Lemma conv_lift e e' ρ ρ' μ μ' : den e = den e' → lift_env ρ = lift_env ρ' → meq μ μ' →
  rwf_env anyl 0 ρ → rwf_env anyl 0 ρ' → rwf_st anyl μ → rwf_st anyl μ' → conv e ρ μ →
  conv e' ρ' μ'.
Proof.
  intros Ed Eρ Eμ W1 W2 W3 W4 (k & o & E).
  destruct (proj1 (forward k) k None (lift_env ρ) (lift_st μ) ρ μ e o I
    (or_introl eq_refl) (le_n _) (R_lift_env _ _ _ W1) (R_lift_st _ _ _ W3) E) as (n & F).
  specialize (F n (le_n _)). rewrite Ed, Eρ, (meq_lift _ _ Eμ) in F.
  eapply (backward n (world k None (ends o)) None k (lift_env ρ') (lift_st μ') ρ' μ' e' I
    (sound_empty k _));
    [apply R_lift_env; auto|apply R_lift_st; auto|exact (wp_true _ _ _ F)].
Qed.

(** A computation that has a value does not stop. *)
Lemma Rc_Rz J J' W c r μ μ' : wfw W → Rc J W c r μ → Rz J' W c μ' → False.
Proof.
  intros HW H H'. set (K := Nat.max J J').
  apply (proj1 (R_mono J K W (Nat.le_max_l _ _))) in H.
  apply (Rz_mono J' K W _ _ (Nat.le_max_r _ _)) in H'.
  exact (proj2 (proj1 (R_det_all K W HW (or_intror (ev_lift K))) _ _ _ H) _ H').
Qed.

(** The observer of a world is sound. *)
Lemma sound_world J W Z : wfw W → sound (world J W Z) W.
Proof.
  intros HW.
  assert (∀ J1 J2, (∀ s r r', Rs J1 W s r → Rs J2 W s r' → lift r = lift r') ∧
    (∀ v r r', Rv J1 W v r → Rv J2 W v r' → lift r = lift r') ∧
    (∀ m μ μ', Rm J1 W m μ → Rm J2 W m μ' → meq μ μ')) as D.
  { intros J1 J2.
  destruct (R_det (Nat.max J1 J2) W HW (or_intror (ev_lift _)))
    as (_ & Ds & _ & _ & Dv & _ & Dm & _).
    split; [|split]; intros; [eapply Ds|eapply Dv|eapply Dm];
      (eapply Rs_up || eapply Rv_up || eapply Rm_up); try eassumption; lia. }
  assert (∀ J' s v m r a μ, Rs J' W s r → Rv J' W v a → Rm J' W m μ →
    (∃ r' μ1, Rc J W (Call s v m) r' μ1) ∨ (∃ μ1, Rz J W (Call s v m) μ1) →
    ∃ x e ρ, r = r_clos x e ρ ∧ conv e (rcons x (rw_v a) ρ) μ) as C.
  { intros J' s v m r a μ Hs Hv Hm H.
    assert (∃ x e ρ a' μ2 o, Rs J W s (r_clos x e ρ) ∧ Rv J W v a' ∧ Rm J W m μ2 ∧
      ev J e (rcons x (rw_v a') ρ) μ2 = Some o)
      as (x' & e' & ρ' & a' & μ2 & o & Hs' & Hv' & Hm' & E)
      by (destruct H as [(r' & μ1 & H)|(μ1 & H)]; inversion H; subst; eauto 12).
    pose proof (proj1 (D _ _) _ _ _ Hs Hs') as El.
    destruct r as [|x e ρ| |]; try discriminate. simpl in El. injection El as -> Ed El.
    pose proof (proj1 (proj2 (D _ _)) _ _ _ Hv Hv') as Ea.
    pose proof (proj2 (proj2 (D _ _)) _ _ _ Hm Hm') as Em.
    exists x', e, ρ. split; auto. apply (Rs_wf _ W HW) in Hs as [_ Hs], Hs' as [_ Hs'].
    apply (Rv_wf _ W HW) in Hv as [_ Hv], Hv' as [_ Hv'].
    apply (Rm_wf _ W HW) in Hm as [_ Hm], Hm' as [_ Hm'].
    apply (conv_lift e' e (rcons x' (rw_v a') ρ') (rcons x' (rw_v a) ρ) μ2 μ); auto;
      simpl; auto; [congruence| |exists J, o; exact E]. unfold meq in *. congruence. }
  constructor; intros J'.
  - intros s ρ x Hs [(_ & r & H)|(c & μ & E & _)]; [|discriminate].
    inversion H as [|? ? H'| | |]; subst.
    inversion H' as [|? ? ρ' ? Hs' E| | | |]; subst.
    pose proof (proj1 (D _ _) _ _ _ Hs Hs') as El. simpl in El. injection El as El.
    pose proof (read_lift x ρ) as A. rewrite El, read_lift, E in A.
    destruct (rread x ρ); [eauto|discriminate].
  - intros s r Hs [(_ & r' & H)|(c & μ & E & _)]; [|discriminate].
    inversion H as [? ? H'| | | |]; subst.
    inversion H' as [|? ? Hs'|]; subst. pose proof (proj1 (D _ _) _ _ _ Hs Hs') as El.
    destruct r; try discriminate. eauto.
  - intros s v m r a μ Hs Hv Hm H. eapply C; eauto.
    destruct H as [(_ & r' & H)|(c & μ1 & [= <-] & H & _)]; [left|right; eauto].
    inversion H as [|? ? H'| | |]; subst. inversion H'; subst. eauto.
  - intros s v m r a μ Hs Hv Hm [(c & k & vs & H & _)|[]]. eapply C; eauto.
    inversion H as [? ? μ1 Hc| | | | |]; subst. inversion Hc; subst; eauto.
  - intros m a μ r Hm Ha [(_ & r' & H)|(c & μ1 & E & _)]; [|discriminate].
    inversion H as [|? ? H'| | |]; subst.
    inversion H' as [| | |? ? μ' k ? _ Hm' Ha' E| |]; subst.
    pose proof (proj1 (proj2 (D _ _)) _ _ _ Ha Ha') as El. destruct r; try discriminate.
    simpl in El. injection El as ->.
    pose proof (proj2 (proj2 (D _ _)) _ _ _ Hm Hm') as (Em & _)%meq_parts.
    apply (f_equal (fun l => nth_error l k)) in Em. rewrite !nth_error_map, E in Em.
    destruct (nth_error (cells μ) k) as [c|] eqn:X; [|discriminate]. eauto.
  - intros s r c k Hs (vs & Hs' & <-). pose proof (proj1 (D _ _) _ _ _ Hs Hs') as El.
    destruct r as [| |c' rs|]; try discriminate. simpl in El. injection El as -> El.
    exists rs. split; auto. rewrite <- !len_lift. congruence.
  - intros u r (c & μ & -> & Hc & _) H. inversion H as [|? ? H'| | |]; subst.
    inversion H' as [? ? μ1 Hc'| | | | |]; subst. eapply Rc_Rz; eauto.
  - intros s r [].
  - intros c μ (_ & r & H) Hc. inversion H as [|? ? H'| | |]; subst.
    inversion H' as [? ? μ1 Hc'| | | | |]; subst. eapply Rc_Rz; eauto.
Qed.
