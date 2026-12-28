(** * Simplification of a table

    A separate analysis stores a table for each module. A linking reads only a part of
    this table. This file removes the facts that no linking reads. The simplified table
    is sound, and its linking is at least as precise.

    ** Main definitions

    - [part a p]: the atom [a] mentions the place [p].
    - [closes t r K]: the set [K] has the place [r] of the result and the places of the
      state. It also has each place that an atom at a place of [K] mentions.
    - [kept t r]: the smallest set of this kind.
    - [keep K t]: the table [t] with only the atoms at the places of [K].
    - [simple]: the simplification of a result of the analysis.
    - [n_kept], [cut]: the computation of the set and of the table for a list of facts.

    ** Main results

    - [d_keep]: the simplified table describes the same objects at a kept place.
    - [simple_ok], [simple_env], [simple_st]: the simplification is sound for a result,
      for an environment and for a state.
    - [simple_same]: a table and its simplification describe the same traces.
    - [simple_link_ok]: the linking of simplified tables is sound.
    - [simple_link_incl]: this linking is at least as precise.
    - [cut_ok]: the same result for a list of facts, with a check by computation.

    ** Notes

    - A simplified table has no facts about the subterms of its module. So the theorems
      of [Points.v] do not hold for it.
    - The gain in precision can be strict. The calls inside a module leave facts at the
      places of the body of a function. The simplification removes these facts when only
      the function stays reachable. [SimplifyExamples.v] has an example. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Interp StandsFor Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table Closure Solve.
Import ListNotations.
Local Open Scope list_scope.

(** ** The reachable places *)

(** The places that a computation, a shadow or an atom mentions. *)
Definition part_c (c : acomp) (p : place) : Prop :=
  match c with c_call _ q r => p = q ∨ p = r | _ => False end.
Definition part_s (s : ashd) (p : place) : Prop :=
  match s with
  | s_ans c => part_c c p | s_read q _ | s_fld q _ _ | s_deref q => p = q | _ => False
  end.
Definition part (a : atom) (p : place) : Prop :=
  match a with
  | a_clos ℓ _ => p = p_env ℓ | a_con _ ps => In p ps | a_bd _ q => p = q
  | a_sh s _ => part_s s p | _ => False
  end.
(** The set [K] has the places of the unknown computations and of the state, and it is
    closed. *)
Definition closed (t : tab) (K : place → Prop) : Prop :=
  (K p_cell ∧ K p_thr) ∧ (∀ c p, base t c → part_c c p → K p) ∧ (∀ p, pad t p → K p) ∧
  (∀ p a q, K p → at_ t p a → part a q → K q).
Definition closes (t : tab) (r : place) (K : place → Prop) : Prop := K r ∧ closed t K.
(** The smallest set. *)
Definition kept (t : tab) (r p : place) : Prop := ∀ K, closes t r K → K p.
(** It has the property. *)
Lemma kept_closes t r : closes t r (kept t r).
Proof.
  split; [|split; [split|split; [|split]]].
  - intros K [H _]. exact H.
  - intros K (_ & [H _] & _). exact H.
  - intros K (_ & [_ H] & _). exact H.
  - intros c p B P K (_ & _ & H & _). eauto.
  - intros p P K (_ & _ & _ & H & _). auto.
  - intros p a q H1 A P K H. pose proof (H1 K H) as X.
    destruct H as (_ & _ & _ & _ & H). eauto.
Qed.

(** The table with only the atoms at the places of [K]. It enters no term. *)
Definition keep (K : place → Prop) (t : tab) : tab :=
  {| at_ p a := K p ∧ at_ t p a; base := base t; go _ := False; pad := pad t |}.
(** It has fewer facts. *)
Lemma keep_incl K t : incl (keep K t) t.
Proof. repeat split; simpl; auto. intros p a H. apply H. Qed.

(** ** The simplified table describes the same objects *)

Section kept_table.
  Context (t : tab) (K : place → Prop) (C : closed t K) (Φ : nat → place → Prop).
  Local Notation T := (keep K t).
  (** The atoms of a kept place, and the unknown state. *)
  Lemma keep_at p : K p → sub (at_ t p) (at_ T p).
  Proof. intros H a A. split; auto. Qed.
  Lemma keep_opn : opn t → opn T.
  Proof.
    intros [H|(q & a & H1 & H2 & H3)]; [left; exact H|]. right. exists q, a.
    split; [exact H1|split; [split; [apply C, H1|exact H2]|exact H3]].
  Qed.
  (** The atoms of the set [S] mention only kept places. *)
  Definition shut (S : atom → Prop) : Prop := ∀ a p, S a → part a p → K p.
  Definition shut_s (S : atom → Prop) : Prop :=
    ∀ s X, S (a_sh s X) → ∀ p, part_s s p → K p.
  (** The atoms of a kept place mention only kept places. *)
  Lemma shut_at p : K p → shut (at_ t p).
  Proof. intros H a q A P. destruct C as (_ & _ & _ & X). eauto. Qed.
  Lemma shut_under X S : shut S → shut_s (under X S).
  Proof. intros H s Y A p. exact (H _ p A). Qed.
  Lemma shut_all S : shut S → shut_s S.
  Proof. intros H s Y A p. exact (H _ p A). Qed.
  (** The simplified table describes the same objects. *)
  Lemma d_keep :
    (∀ c Δ a, base t a → mc t Φ Δ c a → mc T Φ Δ c a) ∧
    (∀ s Δ S, shut_s S → ds t Φ Δ s S → ds T Φ Δ s S) ∧
    (∀ σ Δ X S, shut S → dx t Φ Δ σ X S → dx T Φ Δ σ X S) ∧
    (∀ w Δ p, K p → dw t Φ Δ w p → dw T Φ Δ w p) ∧
    (∀ v Δ S, shut S → dv t Φ Δ v S → dv T Φ Δ v S) ∧
    (∀ vs Δ ps, (∀ p, In p ps → K p) → dl t Φ Δ vs ps → dl T Φ Δ vs ps) ∧
    (∀ m Δ, dm t Φ Δ m → dm T Φ Δ m).
  Proof.
    pose proof keep_opn as Io. pose proof shut_at as Sa.
    assert (∀ v Δ p, K p → (shut (at_ t p) → dv T Φ Δ v (at_ t p)) →
      dv T Φ Δ v (at_ T p)) as V.
    { intros v Δ p H D. eapply dv_sub; [apply keep_at, H|auto]. }
    assert (∀ x Δ p, K p → (shut_s (at_ t p) → ds T Φ Δ x (at_ t p)) →
      ds T Φ Δ x (at_ T p)) as W.
    { intros x Δ p H D. eapply ds_sub; [apply keep_at, H|]. apply D, shut_all, Sa, H. }
    destruct C as ((C1 & C2) & Cb & Cp & Ca).
    apply dom_mutind; simpl; intros;
      repeat match goal with a : acomp |- _ => destruct a end; repeat dcase; simpl; auto.
    - exact (W _ _ p (Cb _ p H2 (or_introl eq_refl)) (fun N => H _ _ N H3)).
    - exact (V _ _ q (Cb _ q H2 (or_intror eq_refl)) (fun N => H0 _ _ N H4)).
    - eauto.
    - assert (K x0) as N by (apply (H0 _ _ H3); reflexivity).
      exists x0, x1. split; [exact H1|split; [|exact H3]].
      eapply ds_sub; [apply sub_under, (keep_at x0 N)|].
      exact (H _ _ (shut_under _ _ (Sa _ N)) H2).
    - assert (K x) as N by (apply (H0 _ _ H2); reflexivity).
      exists x. split; [exact (W _ _ x N (fun X => H _ _ X H1))|exact H2].
    - assert (K x) as N by (apply (H1 _ _ H5); reflexivity).
      exists x. split; [exact (V _ _ x N (fun X => H0 _ _ X H3))|exact H5].
    - eauto.
    - eauto.
    - exact (H _ _ (shut_under _ _ H0) H1).
    - assert (K x0) as N by (apply (H1 _ _ H5); reflexivity). eauto.
    - exact (V _ _ p H0 (fun X => H _ _ X H1)).
    - exact (V _ (p :: Δ) p H0 (fun X => H _ _ X H1)).
    - exact (H _ _ (shut_all _ H0) H1).
    - assert (K (p_env x0)) as N by (apply (H0 _ _ H2); reflexivity).
      exists x0, x1. split; [auto|split; [exact H2|]].
      eapply (de_sub T); [exact (keep_at _ N)|]. exact (H _ _ _ (Sa _ N) H3).
    - exists x. split; [exact H1|]. apply H; [|exact H2]. intros p I. exact (H0 _ _ H1 I).
    - destruct ps as [|p ps]; [exact H2|]. destruct H2 as [H2 H3]. split.
      + exact (V _ _ p (H1 p (or_introl eq_refl)) (fun X => H _ _ X H2)).
      + apply H0; [|exact H3]. intros q I. apply H1. right. exact I.
    - eauto.
    - exact (V _ _ _ C1 (fun X => H0 _ _ X H2)).
    - exists x. split; [exact (V _ _ x (Cp _ H5) (fun X => H0 _ _ X H3))|exact H5].
    - exact (V _ _ _ C1 (fun X => H1 _ _ X H4)).
    - left. exact (V _ _ _ C2 (fun X => H0 _ _ X H2)).
  Qed.
End kept_table.

(** ** The simplification is sound *)

(** The simplification of a result. An environment has the same form. *)
Definition simple (r : ares) : ares := (keep (kept (fst r) (snd r)) (fst r), snd r).
(** A result with the facts at the places of a closed set. *)
Theorem keep_ok T t r K : closes t r K → cgt T (t, r) → cgt T (keep K t, r).
Proof.
  intros [R C]. apply leaves_imp. intros x [H1 H2].
  destruct (d_keep t K C no) as (_ & _ & _ & _ & Kv & _ & Km).
  split; [|exact (Km _ _ H2)].
  eapply dv_sub; [exact (keep_at t K r R)|]. exact (Kv _ _ _ (shut_at t K C r R) H1).
Qed.
Theorem keep_env σ t r K : closes t r K → cge σ (t, r) → cge σ (keep K t, r).
Proof.
  intros [R C] H. destruct (d_keep t K C no) as (_ & _ & Ke & _).
  eapply de_sub; [exact (keep_at t K r R)|]. exact (Ke _ _ _ _ (shut_at t K C r R) H).
Qed.
Theorem keep_st m t r K : closes t r K → cgm m t → cgm m (keep K t).
Proof. intros [R C]. apply (d_keep t K C no). Qed.
(** The same facts for the smallest set. *)
Corollary simple_ok T r : cgt T r → cgt T (simple r).
Proof. destruct r as [t r]. apply keep_ok, kept_closes. Qed.
(** The simplification loses nothing. The 2 tables describe the same traces. *)
Theorem simple_same T r : cgt T (simple r) ↔ cgt T r.
Proof.
  split; [|apply simple_ok]. destruct r as [t r]. apply leaves_good, keep_incl.
Qed.
Corollary simple_env σ r : cge σ r → cge σ (simple r).
Proof. destruct r as [t r]. apply keep_env, kept_closes. Qed.
Corollary simple_st m r : cgm m (fst r) → cgm m (fst (simple r)).
Proof. eapply keep_st, kept_closes. Qed.

(** ** The linking of simplified tables *)

Section link.
  Context {dp : depth}.
  (** A linking of smaller tables has fewer facts. *)
  Lemma link_smaller t0 t0' r0 m m' t t' r : incl t0 t0' → incl m m' → incl t t' →
    incl (fst (cfa_link (t0, r0) m (t, r))) (fst (cfa_link (t0', r0) m' (t', r))).
  Proof.
    intros H1 H2 H3. apply h_incl. intros u (I1 & I2 & L & C). apply lfp_incl.
    split; [exact (incl_trans _ _ _ H1 I1)|split; [exact (incl_trans _ _ _ H2 I2)|]].
    split; [exact (resolves_incl _ _ _ _ H3 L)|exact C].
  Qed.
  (** The linking of a simplified result is sound, and it is at least as precise. *)
  Theorem simple_link_ok : link_sound cge cgm cgt (fun σ m t => cfa_link σ m (simple t)).
  Proof. intros n σ m T σ' m' t' H1 H2 H3. apply cfa_link_ok; auto using simple_ok. Qed.
  Theorem simple_link_incl σ m t :
    incl (fst (cfa_link σ m (simple t))) (fst (cfa_link σ m t)).
  Proof.
    destruct σ, t. apply link_smaller; [apply incl_refl|apply incl_refl|apply keep_incl].
  Qed.
  (** The result for [Link e1 e2] from 2 simplified tables. *)
  Theorem simple_join ℓ e1 e2 n (J := join (simple (cfa_den e1)) (simple (cfa_den e2))) :
    cgt (denote n (er (LLink ℓ e1 e2))) J ∧
    incl (fst J) (fst (join (cfa_den e1) (cfa_den e2))).
  Proof.
    split; [|apply link_smaller; apply keep_incl].
    cbn [denote er]. eapply leaves_bind; [apply simple_ok, (cfa_den_ok e1 n)|].
    intros [v m1] [Hv Hm]. eapply leaves_bind;
      [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv E)|].
    intros σ Hσ. apply leaves_demand.
    apply (link_key er cge cgm cgt (fun e => simple (cfa_den e)) cfa_link);
      [intros a; exact I|intros k e; apply simple_ok, cfa_den_ok|
      exact cfa_link_ok|exact Hσ|exact Hm].
  Qed.
End link.

(** ** The simplification of a list of facts *)

(** The lists of the places that an atom mentions. *)
Definition parts_c (c : acomp) : list place :=
  match c with c_call _ q r => [q; r] | _ => [] end.
Definition parts (a : atom) : list place :=
  match a with
  | a_clos ℓ _ => [p_env ℓ] | a_con _ ps => ps | a_bd _ q => [q]
  | a_sh s _ => match s with
    | s_ans c => parts_c c | s_read q _ | s_fld q _ _ | s_deref q => [q] | _ => [] end
  | _ => []
  end.
(** The lists have each place. *)
Lemma in_parts_c c p : part_c c p → In p (parts_c c).
Proof. destruct c; simpl; try tauto. intros [-> | ->]; auto. Qed.
Lemma in_parts a p : part a p → In p (parts a).
Proof.
  destruct a as [| | | | |[]]; simpl; try tauto; try (intros ->; auto).
  apply in_parts_c.
Qed.
(** The test for a place in a list. *)
Definition memp (p : place) (K : list place) : bool :=
  if in_dec place_dec p K then true else false.
Lemma memp_ok p K : memp p K = true ↔ In p K.
Proof. unfold memp. destruct (in_dec place_dec p K); split; auto; discriminate. Qed.
(** The places that the facts [l] add to the list [K]. *)
Definition n_kept (r : place) (l : list fact) (K : list place) : list place :=
  r :: p_cell :: p_thr :: flat_map (fun f => match f with
    | f_at p a => if memp p K then parts a else [] | f_base c => parts_c c
    | f_pad p => [p] | f_go _ => [] end) l.
(** The reachable places, for at most [n] rounds. *)
Fixpoint reach_run (n : nat) (r : place) (l : list fact) (K : list place) : list place :=
  match n with
  | 0 => K | S n => let K' := nodup place_dec (n_kept r l K) in
      if Nat.eqb (List.length K') (List.length K) then K else reach_run n r l K'
  end.
(** The facts at the places of [K]. *)
Definition cut (K : list place) (l : list fact) : list fact :=
  filter (fun f => match f with
    | f_at p _ => memp p K | f_go _ => false | _ => true end) l.
(** The test that [K] is closed. *)
Definition is_kept (r : place) (l : list fact) (K : list place) : bool :=
  forallb (fun p => memp p K) (n_kept r l K).
(** The test is correct. *)
Lemma is_kept_ok r l K : is_kept r l K = true →
  closes (tab_of l) r (fun p => In p K).
Proof.
  unfold is_kept. rewrite forallb_forall. intros H.
  assert (∀ p, In p (n_kept r l K) → In p K) as I by (intros p X; apply memp_ok, H, X).
  clear H. split; [apply I; simpl; auto|]. split; [split; apply I; simpl; auto|].
  split; [|split].
  - intros c p B P. apply I. do 3 right. apply in_flat_map. exists (f_base c).
    split; [exact B|apply in_parts_c, P].
  - intros p P. apply I. do 3 right. apply in_flat_map. exists (f_pad p). simpl. auto.
  - intros p a q H A P. apply I. do 3 right. apply in_flat_map. exists (f_at p a).
    split; [exact A|]. apply memp_ok in H. rewrite H. apply in_parts, P.
Qed.
(** The list has the facts of the simplified table. *)
Lemma cut_incl K l : incl (keep (fun p => In p K) (tab_of l)) (tab_of (cut K l)).
Proof.
  repeat split; simpl; intros; apply filter_In; split; try tauto.
  apply memp_ok. tauto.
Qed.
(** The simplified list is sound for a result, for an environment and for a state. *)
Theorem cut_ok r l K : is_kept r l K = true →
  (∀ T, cgt T (tab_of l, r) → cgt T (tab_of (cut K l), r)) ∧
  (∀ σ, cge σ (tab_of l, r) → cge σ (tab_of (cut K l), r)) ∧
  (∀ m, cgm m (tab_of l) → cgm m (tab_of (cut K l))).
Proof.
  intros H. apply is_kept_ok in H. pose proof (cut_incl K l) as I. split; [|split].
  - intros T G. eapply leaves_good; [exact I|]. exact (keep_ok _ _ _ _ H G).
  - intros σ G. eapply de_mono; [exact I|apply nle_refl|apply dle_refl| |].
    + intros a. apply I.
    + exact (keep_env _ _ _ _ H G).
  - intros m G. eapply dm_mono; [exact I|apply nle_refl|apply dle_refl|].
    exact (keep_st _ _ _ _ H G).
Qed.
(** The simplification by computation. *)
Definition simple_run (r : place) (l : list fact) : list fact :=
  cut (reach_run 40 r l []) l.
