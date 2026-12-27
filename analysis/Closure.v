(** * The closure analysis is sound

    This file says when a value is described by a table. Then it proves the 2
    conditions of a sound modular analysis for the closure analysis.

    ** Main definitions

    - [dv t Φ Δ v p]: the table [t] describes the value [v] at the place [p]. The
      other 6 relations are for the other 6 types of the domain. The relation [Φ] gives
      the places of the names, and the list [Δ] gives the places of the indexes.
    - [cge], [cgm], [cgt]: the relation "sound" for environments, states and traces.
    - [join]: the result for a link from the separate results for its 2 parts.
    - [covers]: a place has the kind of a value of the interpreter.

    ** Main results

    - [d_link]: linking keeps the place of a value. This is the soundness of the
      abstract linking.
    - [d_denote]: the leaves of the denotation are at the place of the term.
    - [cfa_link_ok], [cfa_eval_ok]: the 2 conditions of a sound modular analysis.
    - [join_ok], [join_no_loss]: the separate analysis of the 2 parts of a link is
      sound. It is at least as precise as the analysis of the link.
    - [cfa_result]: a table of a term, linked with its environment, covers the result of
      the interpreter.

    ** Notes

    - The proof of [run_ok_all] uses the table [largest]. The denotation of the body of a
      function has the unknown environment at its start. The largest table describes
      this denotation, and linking it gives the facts of the table of the caller.
    - The theorems are about the result of a term. [Points.v] has the theorems about
      the subterms that a run enters.
    - A closure of the domain holds the denotation of its body, and not the term. So
      [covers] gives a label and a term with the same denotation. The parameter name
      gives the label. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table.
Import ListNotations.
Local Open Scope string_scope.

(** The 7 relations. The table [t] describes an object at a place. *)
Section describes.
  Context (t : tab) (Φ : nat → place → Prop).
  Fixpoint mc (Δ : list place) (c : comp) (a : acomp) {struct c} : Prop :=
    match c, a with
    | Init, c_init => True
    | Call s v m, c_call p q => ds Δ s p ∧ dv Δ v q ∧ dm Δ m
    | Others m, c_others => dm Δ m
    | _, _ => False
    end
  with ds (Δ : list place) (s : shdw) (p : place) {struct s} : Prop :=
    match s with
    | Ans c => ∃ a, mc Δ c a ∧ base t a ∧ at_ t p (a_sh (s_ans a))
    | Read s x => ∃ q, ds Δ s q ∧ at_ t p (a_sh (s_read q x))
    | Dstr s c i => ∃ q, ds Δ s q ∧ at_ t p (a_sh (s_fld q c i))
    | Deref m a => (dm Δ m ∧ opn t) ∧ (∃ q, dv Δ a q) ∧ at_ t p (a_sh s_deref)
    | New c _ => (∃ a, mc Δ c a ∧ base t a) ∧ at_ t p (a_sh s_new)
    | Pick c _ => (∃ a, mc Δ c a ∧ base t a) ∧ at_ t p (a_sh s_pick)
    end
  with de (Δ : list place) (σ : nv) (p : place) {struct σ} : Prop :=
    match σ with
    | nv_mt => at_ t p a_mt | nv_sh s => ds Δ s p
    | nv_bd x w σ => (∃ q, dw Δ w q ∧ at_ t p (a_bd x q)) ∧ de Δ σ p
    end
  with dw (Δ : list place) (w : wvl) (p : place) {struct w} : Prop :=
    match w with
    | wvl_v v => dv Δ v p | wvl_mu v => dv (p :: Δ) v p
    | wvl_an a => match a with B i => nth_error Δ i = Some p | F ℓ => ℓ = 0 ∨ Φ ℓ p end
    end
  with dv (Δ : list place) (v : vl) (p : place) {struct v} : Prop :=
    match v with
    | vl_exp σ => de Δ σ p | vl_sh s => ds Δ s p
    | vl_clos x b σ => ∃ ℓ e, (x = par ℓ ∧ b = den (er e)) ∧ at_ t p (a_clos ℓ e) ∧
        de Δ σ (p_env ℓ)
    | vl_cstr c vs => ∃ ps, at_ t p (a_con c ps) ∧ dl Δ vs ps
    | vl_ad _ => at_ t p a_ad
    end
  with dl (Δ : list place) (vs : vls) (ps : list place) {struct vs} : Prop :=
    match vs, ps with
    | vnil, [] => True | vcons v vs, p :: ps => dv Δ v p ∧ dl Δ vs ps | _, _ => False
    end
  with dm (Δ : list place) (m : st) {struct m} : Prop :=
    match m with
    | st_mt _ => True | st_ans c => ∃ a, mc Δ c a ∧ base t a
    | st_ref m v => dm Δ m ∧ dv Δ v p_cell
    | st_put m a v => dm Δ m ∧ (∃ q, dv Δ a q ∧ pad t q) ∧ dv Δ v p_cell
    | st_flip m => dm Δ m | st_fork m v => dm Δ m ∧ dv Δ v p_thr
    | st_next m m1 => dm Δ m ∧ dm Δ m1
    end.
End describes.

(** [Ψ] has the places of [Φ] for each name up to [n], and [Δ'] starts with [Δ]. *)
Definition nle (Φ Ψ : nat → place → Prop) n := ∀ ℓ p, ℓ ≤ n → Φ ℓ p → Ψ ℓ p.
Definition dle (Δ Δ' : list place) := ∀ i p, nth_error Δ i = Some p →
  nth_error Δ' i = Some p.
(** The rules for these 2 relations. *)
Lemma nle_l Φ Ψ a b : nle Φ Ψ (Nat.max a b) → nle Φ Ψ a.
Proof. intros H ℓ p L. apply H. lia. Qed.
Lemma nle_r Φ Ψ a b : nle Φ Ψ (Nat.max a b) → nle Φ Ψ b.
Proof. intros H ℓ p L. apply H. lia. Qed.
Lemma dle_cons q Δ Δ' : dle Δ Δ' → dle (q :: Δ) (q :: Δ').
Proof. intros H [|i] p; simpl; auto. Qed.
Lemma nle_all (Φ Ψ : nat → place → Prop) n : (∀ ℓ p, Φ ℓ p → Ψ ℓ p) → nle Φ Ψ n.
Proof. intros H ℓ p _. auto. Qed.
Lemma dle_refl Δ : dle Δ Δ. Proof. intros i p. auto. Qed.
Lemma dle_nil Δ : dle [] Δ. Proof. intros [|i] p; discriminate. Qed.
Lemma nle_refl Φ n : nle Φ Φ n. Proof. apply nle_all. auto. Qed.
Create HintDb dd.
Global Hint Resolve nle_refl nle_l nle_r dle_cons dle_refl dle_nil : dd.

(** Solve 1 case of an induction on the domain. *)
Ltac dcase := match goal with
  | |- _ → _ => intro | |- _ ∧ _ => split
  | H : _ ∧ _ |- _ => destruct H | H : ∃ _, _ |- _ => destruct H
  | H : False |- _ => destruct H
  end.
Ltac dgo := repeat dcase; eauto 9 with dd.

(** A larger table, more places of names and a longer list keep the description. *)
Lemma d_mono t u Φ Ψ (I : incl t u) :
  (∀ c Δ Δ' a, nle Φ Ψ (sup_comp c) → dle Δ Δ' → mc t Φ Δ c a → mc u Ψ Δ' c a) ∧
  (∀ s Δ Δ' p, nle Φ Ψ (sup_shdw s) → dle Δ Δ' → ds t Φ Δ s p → ds u Ψ Δ' s p) ∧
  (∀ σ Δ Δ' p, nle Φ Ψ (sup_nv σ) → dle Δ Δ' → de t Φ Δ σ p → de u Ψ Δ' σ p) ∧
  (∀ w Δ Δ' p, nle Φ Ψ (sup_wvl w) → dle Δ Δ' → dw t Φ Δ w p → dw u Ψ Δ' w p) ∧
  (∀ v Δ Δ' p, nle Φ Ψ (sup_vl v) → dle Δ Δ' → dv t Φ Δ v p → dv u Ψ Δ' v p) ∧
  (∀ vs Δ Δ' ps, nle Φ Ψ (sup_vls vs) → dle Δ Δ' → dl t Φ Δ vs ps → dl u Ψ Δ' vs ps) ∧
  (∀ m Δ Δ', nle Φ Ψ (sup_st m) → dle Δ Δ' → dm t Φ Δ m → dm u Ψ Δ' m).
Proof.
  pose proof (opn_incl _ _ I) as Io. destruct I as (Ia & Ib & Ip).
  apply dom_mutind; simpl; intros;
    repeat match goal with a : acomp |- _ => destruct a end;
    try match goal with a : anc |- _ => destruct a end;
    try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
    try (dgo; fail).
  match goal with H : _ ∨ _ |- _ => destruct H; auto end.
Qed.

(** A replacement of the anchors keeps the description when it keeps the description
    of each anchor. *)
Lemma d_su t Φ Ψ g Δ Δ' (G : ∀ E a p, dw t Φ (E ++ Δ) (wvl_an a) p →
    dw t Ψ (E ++ Δ') (g (List.length E) a) p) :
  (∀ c E a, mc t Φ (E ++ Δ) c a → mc t Ψ (E ++ Δ') (su_comp g (List.length E) c) a) ∧
  (∀ s E p, ds t Φ (E ++ Δ) s p → ds t Ψ (E ++ Δ') (su_shdw g (List.length E) s) p) ∧
  (∀ σ E p, de t Φ (E ++ Δ) σ p → de t Ψ (E ++ Δ') (su_nv g (List.length E) σ) p) ∧
  (∀ w E p, dw t Φ (E ++ Δ) w p → dw t Ψ (E ++ Δ') (su_wvl g (List.length E) w) p) ∧
  (∀ v E p, dv t Φ (E ++ Δ) v p → dv t Ψ (E ++ Δ') (su_vl g (List.length E) v) p) ∧
  (∀ vs E ps, dl t Φ (E ++ Δ) vs ps → dl t Ψ (E ++ Δ') (su_vls g (List.length E) vs) ps) ∧
  (∀ m E, dm t Φ (E ++ Δ) m → dm t Ψ (E ++ Δ') (su_st g (List.length E) m)).
Proof.
  apply dom_mutind; simpl; intros;
    repeat match goal with a : acomp |- _ => destruct a end;
    try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
    try (dgo; fail).
  apply (H (p :: E)). exact H0.
Qed.

(** An object at [p] is also at each place that has the atoms of [p]. *)
Lemma ds_flows t Φ Δ s p q : flows t p q → ds t Φ Δ s p → ds t Φ Δ s q.
Proof. intros S. destruct s; simpl; dgo. Qed.
Lemma de_flows t Φ Δ σ p q : flows t p q → de t Φ Δ σ p → de t Φ Δ σ q.
Proof.
  intros S. induction σ using nv_ind1; simpl; [apply S|apply ds_flows, S|]. dgo.
Qed.
Lemma dv_flows t Φ Δ v p q : flows t p q → dv t Φ Δ v p → dv t Φ Δ v q.
Proof. intros S. destruct v; simpl; eauto using de_flows, ds_flows; dgo. Qed.

(** A shadow makes its place unknown, and it makes the state unknown. *)
Lemma ds_unk t Φ Δ s p : ds t Φ Δ s p → unk t p.
Proof. destruct s; simpl; intros; repeat dcase; eexists; eauto. Qed.
Lemma ds_opn t Φ Δ s p : ds t Φ Δ s p → opn t.
Proof.
  revert p.
  assert ((∀ c : comp, True) ∧ (∀ s, ∀ p, ds t Φ Δ s p → opn t) ∧ (∀ σ : nv, True) ∧
    (∀ w : wvl, True) ∧ (∀ v : vl, True) ∧ (∀ vs : vls, True) ∧ (∀ m : st, True)) as H;
      [|apply H].
  apply dom_mutind; simpl; auto; intros; repeat dcase; eauto; left; eauto.
Qed.
(** A value that is not an address and not a shadow has a different atom. *)
Lemma dv_atom t Φ Δ v p : dv t Φ Δ v p →
  (∃ k, v = vl_ad k) ∨ (∃ s, v = vl_sh s) ∨ ∃ a, at_ t p a ∧ a ≠ a_ad.
Proof.
  destruct v as [σ|s|x b σ|c vs|k]; simpl; eauto; intros H; right; [|eauto|..].
  - right. destruct σ as [|s|x w σ]; simpl in H.
    + exists a_mt. split; auto; discriminate.
    + destruct (ds_unk _ _ _ _ _ H) as [a K]. exists (a_sh a). split; auto; discriminate.
    + destruct H as [(q & _ & K) _]. exists (a_bd x q). split; auto; discriminate.
  - right. destruct H as (ℓ & e & _ & K & _). exists (a_clos ℓ e).
    split; auto; discriminate.
  - right. destruct H as (ps & K & _). exists (a_con c ps). split; auto; discriminate.
Qed.

(** ** The functions of the domain *)

(** The last element of a list. *)
Lemma nth_last (E : list place) q i p : nth_error (E ++ [q]) i = Some p →
  (i = List.length E ∧ p = q) ∨ (i <> List.length E ∧ nth_error E i = Some p).
Proof.
  destruct (Nat.lt_trichotomy i (List.length E)) as [L|[L|L]]; intros H.
  - right. rewrite nth_error_app1 in H; auto. split; auto; lia.
  - left. subst i. rewrite nth_error_app2, Nat.sub_diag in H; auto. injection H. auto.
  - rewrite (proj2 (nth_error_None _ _)) in H; [discriminate|].
    rewrite length_app. simpl. lia.
Qed.
(** [d_mono] for each type. *)
Lemma dv_mono t u Φ Ψ Δ Δ' v p : incl t u → nle Φ Ψ (sup_vl v) → dle Δ Δ' →
  dv t Φ Δ v p → dv u Ψ Δ' v p.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma dm_mono t u Φ Ψ Δ Δ' m : incl t u → nle Φ Ψ (sup_st m) → dle Δ Δ' →
  dm t Φ Δ m → dm u Ψ Δ' m.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma de_mono t u Φ Ψ Δ Δ' σ p : incl t u → nle Φ Ψ (sup_nv σ) → dle Δ Δ' →
  de t Φ Δ σ p → de u Ψ Δ' σ p.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma dw_mono t u Φ Ψ Δ Δ' w p : incl t u → nle Φ Ψ (sup_wvl w) → dle Δ Δ' →
  dw t Φ Δ w p → dw u Ψ Δ' w p.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Local Hint Resolve incl_refl : dd.

(** The replacements of the semantics keep the description. They are unroll, open,
    close, and the replacement of the anchor of a binding. *)
Lemma d_unroll t Φ v p : dv t Φ [p] v p → dv t Φ [] (unroll v) p.
Proof.
  intros H. unfold unroll.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Φ (un v) [p] [] _))))) v [] p H).
  intros E [i|ℓ] q; simpl; auto. intros N.
  apply nth_last in N as [[-> ->]|[L N]].
  - rewrite Nat.eqb_refl. simpl. eapply dv_mono; [| | |exact H]; auto with dd.
  - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. exact N.
Qed.
Lemma d_open t Φ ℓ v p q : Φ ℓ q → dv t Φ [q] v p → dv t Φ [] (su_vl (op ℓ) 0 v) p.
Proof.
  intros K H.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Φ (op ℓ) [q] [] _))))) v [] p H).
  intros E [i|ℓ'] q'; simpl; auto. intros N. apply nth_last in N as [[-> ->]|[L N]].
  - rewrite Nat.eqb_refl. simpl. auto.
  - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. exact N.
Qed.
Lemma d_close t Φ Ψ ℓ v p q : ℓ ≠ 0 → (∀ p, Φ ℓ p → p = q) →
  (∀ ℓ' p, ℓ' ≠ ℓ → Φ ℓ' p → Ψ ℓ' p) →
  dv t Φ [] v p → dv t Ψ [q] (su_vl (cl ℓ) 0 v) p.
Proof.
  intros Z K1 K2 H.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Ψ (cl ℓ) [] [q] _))))) v [] p H).
  intros E [i|ℓ'] q'; simpl.
  - rewrite app_nil_r. intros N. rewrite nth_error_app1; auto.
    apply nth_error_Some. rewrite N. discriminate.
  - destruct (Nat.eqb_spec ℓ' ℓ) as [->|L]; simpl.
    + intros [X|X]; [tauto|]. rewrite (K1 _ X), nth_error_app2, Nat.sub_diag; auto.
    + intros [X|X]; auto.
Qed.
Lemma d_plug t Φ Ψ ℓ w m q : (∀ ℓ' p, Φ ℓ' p → ℓ' = ℓ ∧ p = q) → ℓ ≠ 0 → dw t Ψ [] w q →
  dm t Φ [] m → dm t Ψ [] (su_st (nm (Domain.sub ℓ w)) 0 m).
Proof.
  intros K Z W H.
  refine (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Ψ (nm (Domain.sub ℓ w)) [] []
    _)))))) m [] H).
  intros E [i|ℓ'] q'; simpl; auto. unfold Domain.sub.
  destruct (Nat.eqb_spec ℓ' ℓ) as [->|L]; simpl.
  - intros [X|X]; [tauto|]. destruct (K _ _ X) as [_ ->].
    eapply dw_mono; [| | |exact W]; auto with dd.
  - intros [X|X]; auto. destruct (K _ _ X) as [X' _]. tauto.
Qed.

Section functions.
  Context (u : tab) (Φ : nat → place → Prop).
  Local Notation dv := (dv u Φ []). Local Notation ds := (ds u Φ []).
  Local Notation de := (de u Φ []). Local Notation dm := (dm u Φ []).
  Local Notation dl := (dl u Φ []). Local Notation dw := (dw u Φ []).
  (** The table describes a leaf. The value is at the place [r]. *)
  Definition good (r : place) (x : vl * st) : Prop := dv (fst x) r ∧ dm (snd x).

  (** Each function on values, on environments and on states keeps the description. *)
  Lemma d_read x σ v q p : de σ q → read x σ = Some v → reads u q x p → dv v p.
  Proof.
    intros H E [R1 R2]. revert H E. induction σ as [|s|y w σ IH] using nv_ind1; simpl.
    - discriminate.
    - intros H E. injection E as <-. simpl. exists q. split; auto.
      apply R2. eapply ds_unk, H.
    - intros [(q' & W & A) H]. destruct (String.eqb_spec x y) as [->|]; auto.
      specialize (R1 _ A). destruct w as [v'|v'|a]; simpl; intros E; [| |discriminate];
        injection E as <-; eapply dv_flows; eauto. apply d_unroll. exact W.
  Qed.
  Lemma d_nth i vs v : ∀ ps, dl vs ps → vnth i vs = Some v →
    ∃ q, nth_error ps i = Some q ∧ dv v q.
  Proof.
    revert i. induction vs as [|v' vs IH] using vls_ind1; intros i [|p ps]; simpl;
      try tauto; try discriminate.
    intros [H1 H2] E. destruct i as [|i]; simpl; [injection E as <-; eauto|eauto].
  Qed.
  Lemma d_to_nv v σ p : dv v p → to_nv v = Some σ → de σ p.
  Proof. destruct v; simpl; try discriminate; intros H E; injection E as <-; exact H. Qed.
  Lemma d_new m r k : dm m → news u r → dv (new_at m k) r.
  Proof.
    intros H [N1 N2]. revert k H. induction m using st_ind1; simpl; intros k H; auto;
      try (apply IHm; tauto).
    - split; auto. apply N2. destruct H as (a & _ & B). left. eauto.
    - apply IHm1. tauto.
  Qed.
  Lemma d_bool b r : picks u r → dv (vbool b) r.
  Proof. intros (P1 & P2 & _). exists []. destruct b; split; simpl; auto. Qed.
  Lemma d_pick m r k : dm m → picks u r → dv (pick_at m k) r.
  Proof.
    intros H N. revert k H. induction m using st_ind1; simpl; intros k H; auto;
      try (apply IHm; tauto).
    - apply d_bool, N.
    - split; auto. apply N. destruct H as (a & _ & B). left. eauto.
    - apply IHm1. tauto.
  Qed.
  Lemma d_cmp a b q q' : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a q → dv b q' →
    pad u q' →
    acmp a b = None → opn u.
  Proof.
    intros A Ha Hb P E. destruct A as [[k ->]|[s ->]]; [|eapply ds_opn, Ha].
    destruct (dv_atom _ _ _ _ _ Hb) as [[k' ->]|[[s ->]|(x & X1 & X2)]].
    - discriminate.
    - eapply ds_opn, Hb.
    - right. eauto.
  Qed.
  Lemma new_shape m k : (∃ i, new_at m k = vl_ad i) ∨ ∃ s, new_at m k = vl_sh s.
  Proof. revert k. induction m using st_ind1; simpl; eauto. Qed.
  Lemma d_cmp_new a m q : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a q → dm m →
    acmp a (new_at m 0) = None → opn u.
  Proof.
    intros A Ha Hm E. destruct A as [[k ->]|[s ->]]; [|eapply ds_opn, Ha].
    generalize 0, E, Hm. clear E Hm. induction m using st_ind1; simpl; intros i E Hm;
      try discriminate; try (eapply IHm; [exact E|]; tauto).
    - destruct Hm as (c' & _ & B). left. eauto.
    - eapply IHm1; [exact E|]. tauto.
  Qed.
  Lemma d_walk a q r m : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a q → derefs u r →
    dm m → match walk m a with Known v => dv v r | Wait s => ds s r | Wrong => True end.
  Proof.
    intros A Ha [D1 D2]. assert (∀ m, dm m → opn u → ds (Deref m a) r) as K.
    { intros m' Hm O. simpl. repeat split; eauto. }
    induction m using st_ind1; simpl; intros Hm; auto; try (apply IHm; tauto);
      try (apply IHm1; tauto).
    - apply (K (st_ans c)); auto. destruct Hm as (c' & _ & B). left. eauto.
    - destruct (acmp a (new_at m 0)) as [[]|] eqn:E.
      + eapply dv_flows; [exact D1|]. tauto.
      + tauto.
      + apply (K (st_ref m v)); auto. eapply d_cmp_new; eauto. tauto.
    - destruct Hm as (Hm & (q' & Hb & P) & Hv). destruct (acmp a a0) as [[]|] eqn:E.
      + eapply dv_flows; [exact D1|]. exact Hv.
      + tauto.
      + apply (K (st_put m a0 v)); [simpl; eauto 7|].
        exact (d_cmp _ _ _ _ A Ha Hb P E).
  Qed.
  Lemma d_look a q r m : dv a q → derefs u r → dm m →
    match look m a with Known v => dv v r | Wait s => ds s r | Wrong => True end.
  Proof. intros H D Hm. destruct a; simpl; auto; eapply d_walk; eauto. Qed.
  Lemma d_next m m1 : dm m → next m = Some m1 → dm m1.
  Proof.
    induction m using st_ind1; simpl; try discriminate; try tauto.
    intros H E. injection E as <-. tauto.
  Qed.
  Lemma d_resume m r : dm m → base u c_others → waits u r → dv (fst (resume m)) r.
  Proof.
    intros H B [W1 W2]. unfold resume. destruct (next m) as [m1|]; simpl.
    - exists []. auto.
    - exists c_others. auto.
  Qed.
  Lemma d_resume_st m : dm m → base u c_others → dm (snd (resume m)).
  Proof.
    intros H B. unfold resume. destruct (next m) as [m1|] eqn:E; simpl.
    - eapply d_next; eauto.
    - exists c_others. auto.
  Qed.
  Lemma good_flows p q x : flows u p q → good p x → good q x.
  Proof. intros S [H1 H2]. split; auto. eapply dv_flows; eauto. Qed.
End functions.

(** The leaves have each weaker property. *)
Lemma leaves_imp {A} (P Q : A → Prop) t : (∀ a, P a → Q a) → leaves P t → leaves Q t.
Proof.
  intros H. revert t. apply leaves_ind; simpl; auto.
  intros s bs F. apply (leaves_match Q s bs). exact F.
Qed.
Lemma leaves_oret {A} (P : A → Prop) o : (∀ a, o = Some a → P a) →
  leaves P (oret o : trace A).
Proof. destruct o; simpl; auto. Qed.

(** ** Linking *)

Section link.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  Context (t u : tab) (r0 : place) (L : resolves t u r0).
  Context (Hen : ∀ Φ σ m e, go u e → de u Φ [] σ (p_env (lab e)) → dm u Φ [] m →
    leaves (good u Φ (p_out (lab e))) (en σ m (den (er e)))).
  Context (Hlk : ∀ Φ σ m v p, de u Φ [] σ r0 → dm u Φ [] m → dv t Φ [] v p →
    leaves (fun v => dv u Φ [] v p) (lk σ m v)).

  (** The rule for the application of a function. *)
  Lemma d_ap Φ f a m p q : enters u p q → dv u Φ [] f p → dv u Φ [] a q → dm u Φ [] m →
    leaves (fun x => dm u Φ [] (snd x) ∧ ∀ r, gives u p q r → dv u Φ [] (fst x) r)
      (Semantics.ap en f a m).
  Proof.
    intros [E1 E2] Hf Ha Hm. destruct f as [σ|s|x b σ|c vs|k]; simpl; auto.
    - pose proof (ds_unk _ _ _ _ _ Hf) as K. split; [|intros r [_ G]];
        exists (c_call p q); simpl; auto 10.
    - destruct Hf as (ℓ & e & [-> ->] & A & Hs). destruct (E1 _ _ A) as (G & S & B).
      eapply leaves_imp; [|apply Hen; [exact G| |exact Hm]].
      + intros y [Hy1 Hy2]. split; auto. intros r [G1 _].
        eapply dv_flows; [|exact Hy1]. apply (G1 _ _ A).
      + simpl. split; [eauto|]. eapply de_flows; eauto.
  Qed.

  Context (Φ : nat → place → Prop) (σ0 : nv) (m0 : st).
  Context (Hσ : de u Φ [] σ0 r0) (Hm : dm u Φ [] m0).
  (** Linking keeps the place of each object. *)
  Lemma d_link :
    (∀ c a, mc t Φ [] c a → base t a →
      leaves (fun x => dm u Φ [] (snd x) ∧ ∀ r, val_c u r0 a r → dv u Φ [] (fst x) r)
        (link_comp en lk σ0 m0 c)) ∧
    (∀ s p, ds t Φ [] s p → leaves (fun v => dv u Φ [] v p) (link_shdw en lk σ0 m0 s)) ∧
    (∀ σ p, de t Φ [] σ p → leaves (fun σ => de u Φ [] σ p) (link_nv en lk σ0 m0 σ)) ∧
    (∀ w p, dw t Φ [] w p → leaves (fun w => dw u Φ [] w p) (link_wvl en lk σ0 m0 w)) ∧
    (∀ v p, dv t Φ [] v p → leaves (fun v => dv u Φ [] v p) (link_vl en lk σ0 m0 v)) ∧
    (∀ vs ps, dl t Φ [] vs ps → leaves (fun vs => dl u Φ [] vs ps)
      (link_vls en lk σ0 m0 vs)) ∧
    (∀ m, dm t Φ [] m → leaves (fun m => dm u Φ [] m) (link_st en lk σ0 m0 m)).
  Proof.
    destruct L as (La & Lb & Lp). apply dom_mutind; simpl.
    - intros [| |] H B; try tauto. split; simpl; auto. intros r V. eapply de_flows; eauto.
    - intros s IHs v IHv m IHm [|p q|] H B; try tauto. destruct H as (H1 & H2 & H3).
      eapply leaves_bind; [apply (IHs _ H1)|]. intros f Hf.
      eapply leaves_bind; [apply (IHv _ H2)|]. intros a Ha.
      eapply leaves_bind; [apply (IHm H3)|]. intros m' Hm'.
      apply (d_ap Φ f a m' p q); auto. exact (Lb _ B).
    - intros m IHm [| |] H B; try tauto. eapply leaves_bind; [apply (IHm H)|].
      intros m' Hm'. simpl. split.
      + apply (d_resume_st u Φ m' Hm' (Lb _ B)).
      + intros r W. apply d_resume; auto. exact (Lb _ B).
    - intros c IH p (a & H1 & H2 & H3). eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [_ K]. simpl. apply (K p). exact (La _ _ H3).
    - intros s IH x p (q & H1 & H2). eapply leaves_bind; [apply (IH _ H1)|].
      intros v Hv. pose proof (La _ _ H2) as R. simpl in R. destruct v; simpl; auto.
      + apply leaves_oret. intros v E. exact (d_read _ _ _ _ _ _ _ Hv E R).
      + exists q. split; auto. apply R. eapply ds_unk, Hv.
    - intros s IH c i p (q & H1 & H2). eapply leaves_bind; [apply (IH _ H1)|].
      intros v Hv. pose proof (La _ _ H2) as R. simpl in R. destruct v; simpl; auto.
      + exists q. split; auto. apply R. eapply ds_unk, Hv.
      + destruct (String.eqb_spec c c0) as [->|]; simpl; auto. apply leaves_oret.
        intros v E. destruct Hv as (ps & A & Hl).
        destruct (d_nth _ _ _ _ _ _ Hl E) as (q' & N & D).
        eapply dv_flows; [|exact D]. exact (proj1 R ps q' A N).
    - intros m IHm a IHa p ((H1 & H2) & (q & H3) & H4).
      eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHa _ H3)|]. intros a' Ha'.
      unfold dr. pose proof (d_look _ _ _ _ p _ Ha' (La _ _ H4) Hm') as K.
      destruct (look m' a'); simpl; auto.
    - intros c IH k p ((a & H1 & H2) & H3). eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. simpl. apply d_new; auto. exact (La _ _ H3).
    - intros c IH k p ((a & H1 & H2) & H3). eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. simpl. apply d_pick; auto. exact (La _ _ H3).
    - intros p H. apply (La _ _ H).
    - intros s IH p H. eapply leaves_bind; [apply (IH _ H)|]. intros v Hv.
      apply leaves_oret. intros σ E. exact (d_to_nv _ _ _ _ _ Hv E).
    - intros x w IHw σ IHσ p [(q & H1 & H2) H3].
      eapply leaves_bind; [apply (IHw _ H1)|]. intros w' Hw'.
      eapply leaves_bind; [apply (IHσ _ H3)|]. intros σ' Hσ'. simpl. split; auto.
      exists q. split; auto. exact (La _ _ H2).
    - intros v IH p H. eapply leaves_bind; [apply (IH _ H)|]. simpl. auto.
    - intros v IH p H. set (ℓ := fresh σ0 m0 v).
      set (Φ' := fun ℓ' q => (ℓ' ≠ ℓ ∧ Φ ℓ' q) ∨ (ℓ' = ℓ ∧ q = p)).
      assert (∀ n, n < ℓ → nle Φ Φ' n) as M.
      { intros n Hn ℓ' q Hl HΦ. left. split; auto. lia. }
      assert (sup_nv σ0 < ℓ ∧ sup_st m0 < ℓ ∧ sup_vl v < ℓ) as (F1 & F2 & F3).
      { unfold ℓ, fresh. lia. }
      eapply leaves_bind with (P := fun v => dv u Φ' [] v p).
      + unfold killg. eapply leaves_tmap; [|intros a Ha; exact Ha]. apply Hlk.
        * eapply de_mono; [| | |exact Hσ]; auto with dd.
        * eapply dm_mono; [| | |exact Hm]; auto with dd.
        * apply d_open with (q := p); [right; auto|].
          eapply dv_mono; [| | |exact H]; auto with dd.
      + intros v' Hv'. simpl. eapply d_close; [| | |exact Hv'].
        * unfold ℓ, fresh. lia.
        * intros q [[X _]|[_ X]]; tauto.
        * intros ℓ' q X [[_ Y]|[Y _]]; tauto.
    - intros [i|ℓ] p H; simpl; auto.
    - intros σ IH p H. eapply leaves_bind; [apply (IH _ H)|]. simpl. auto.
    - intros s IH p H. apply (IH _ H).
    - intros x b σ IH p (ℓ & e & E & A & H). eapply leaves_bind; [apply (IH _ H)|].
      intros σ' Hσ'. simpl. exists ℓ, e. split; [exact E|split; auto]. exact (La _ _ A).
    - intros c vs IH p (ps & A & H). eapply leaves_bind; [apply (IH _ H)|].
      intros vs' Hvs'. simpl. exists ps. split; auto. exact (La _ _ A).
    - intros k p H. exact (La _ _ H).
    - intros ps H. exact H.
    - intros v IHv vs IHvs [|p ps] H; [tauto|]. destruct H as [H1 H2].
      eapply leaves_bind; [apply (IHv _ H1)|]. intros v' Hv'.
      eapply leaves_bind; [apply (IHvs _ H2)|]. intros vs' Hvs'.
      split; [exact Hv'|exact Hvs'].
    - intros ω _. exact I.
    - intros c IH (a & H1 & H2). eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. exact K.
    - intros m IHm v IHv [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHv _ H2)|]. intros v' Hv'.
      split; [exact Hm'|exact Hv'].
    - intros m IHm a IHa v IHv (H1 & (q & H2 & P) & H3).
      eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHa _ H2)|]. intros a' Ha'.
      eapply leaves_bind; [apply (IHv _ H3)|]. intros v' Hv'.
      split; [exact Hm'|split; [exists q; split; [exact Ha'|exact (Lp _ P)]|exact Hv']].
    - intros m IHm H. eapply leaves_bind; [apply (IHm H)|]. intros m' Hm'. exact Hm'.
    - intros m IHm v IHv [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHv _ H2)|]. intros v' Hv'.
      split; [exact Hm'|exact Hv'].
    - intros m IHm m1 IHm1 [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHm1 H2)|]. intros m1' Hm1'.
      split; [exact Hm'|exact Hm1'].
  Qed.
End link.

(** Linking keeps the place of each leaf. *)
Lemma d_link_tr en lk t u r0 (L : resolves t u r0)
  (Hen : ∀ Φ σ m e, go u e → de u Φ [] σ (p_env (lab e)) → dm u Φ [] m →
    leaves (good u Φ (p_out (lab e))) (en σ m (den (er e))))
  (Hlk : ∀ Φ σ m v p, de u Φ [] σ r0 → dm u Φ [] m → dv t Φ [] v p →
    leaves (fun v => dv u Φ [] v p) (lk σ m v)) Φ σ m r :
  de u Φ [] σ r0 → dm u Φ [] m →
  ∀ T, leaves (good t Φ r) T → leaves (good u Φ r) (link_tr en lk σ m T).
Proof.
  intros Hσ Hm.
  destruct (d_link en lk t u r0 L Hen Hlk Φ σ m Hσ Hm) as (_ & _ & _ & _ & Kv & _ & Km).
  apply leaves_ind; simpl; auto.
  - intros [v m1] [H1 H2]. eapply leaves_bind; [apply (Kv _ _ H1)|]. intros v' Hv'.
    eapply leaves_bind; [apply (Km _ H2)|]. intros m' Hm'. split; auto.
  - intros g T IH. eapply leaves_bind; [apply any|]. intros g' _.
    apply leaves_demand, IH.
  - intros s bs F. eapply leaves_bind; [apply any|]. intros v _. destruct v; simpl; auto.
    + apply (leaves_match _ s0 (map (fun b => (fst b, link_tr en lk σ m (snd b))) bs)).
      apply Forall_map. exact F.
    + induction F as [|[[c' n'] T] bs HT _ IH]; simpl; auto. destruct (_ && _)%bool; auto.
Qed.

(** ** Evaluation *)

(** No name has a place. *)
Definition no (ℓ : nat) (p : place) : Prop := False.
(** The statement for the linking into a denotation, at the fuel [n]. *)
Definition run_ok (n : nat) : Prop := ∀ u, obeys u → ∀ Φ σ m e, go u e →
  de u Φ [] σ (p_env (lab e)) → dm u Φ [] m →
    leaves (good u Φ (p_out (lab e))) (linkb n σ m (den (er e))).

(** A list of places has the length of the list of values. *)
Lemma dl_len t Φ vs : ∀ ps, dl t Φ [] vs ps → List.length ps = vlen vs.
Proof.
  induction vs as [|v vs IH] using vls_ind1; intros [|p ps]; simpl; try tauto.
  intros [_ H]. f_equal. auto.
Qed.

Section denote.
  Context (n : nat) (R : run_ok n) (t : tab) (C : obeys t) (B : base t c_init).
  (** The analysis enters [e] in the unknown environment. *)
  Definition starts (e : ltm) : Prop :=
    go t e ∧ at_ t (p_env (lab e)) (a_sh (s_ans c_init)).
  Local Notation Good := (good t no).
  (** The unknown environment and the unknown state are described. *)
  Lemma d_E0 Φ e : starts e → de t Φ [] E0 (p_env (lab e)).
  Proof. intros [_ H]. simpl. exists c_init. simpl. auto. Qed.
  Lemma d_M0 Φ : dm t Φ [] M0.
  Proof. simpl. exists c_init. simpl. auto. Qed.
  Lemma here_starts E e : starts E → here t E e → starts e.
  Proof. intros [_ H] [G S]. split; auto. Qed.
  Lemma d_run Φ m e : starts e → dm t Φ [] m →
    leaves (good t Φ (p_out (lab e))) (linkb n E0 m (fun k => denote k (er e))).
  Proof. intros H Hm. apply (R t C); auto; [apply H|apply d_E0, H]. Qed.

  (** The rules for the variables of a pattern. *)
  Lemma d_bindV e c xs e' ps vs : starts e' → List.length ps = List.length xs →
    dl t no [] vs ps → (∀ i x, nth_error xs i = Some x →
      at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
      (∀ q, nth_error ps i = Some q → flows t q (p_fld (lab e) c i))) →
    de t no [] (bindV xs vs E0) (p_env (lab e')).
  Proof.
    intros St. assert (∀ j xs ps vs, List.length ps = List.length xs → dl t no [] vs ps →
      (∀ i x, nth_error xs i = Some x →
        at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c (j + i))) ∧
        (∀ q, nth_error ps i = Some q → flows t q (p_fld (lab e) c (j + i)))) →
      de t no [] (bindV xs vs E0) (p_env (lab e'))) as K; [|exact (K 0 xs ps vs)].
    clear xs ps vs. intros j xs. revert j.
    induction xs as [|x xs IH]; intros j ps vs Hl D H.
    - simpl. apply (d_E0 no e' St).
    - destruct ps as [|p ps]; [discriminate|]. destruct vs as [|v vs]; [destruct D|].
      destruct D as [D1 D2]. cbn [bindV]. split.
      + destruct (H 0 x eq_refl) as [A S]. rewrite Nat.add_0_r in A, S.
        exists (p_fld (lab e) c j). split; auto.
        eapply dv_flows; [apply S; reflexivity|exact D1].
      + apply (IH (S j) ps vs); auto. intros i y N. specialize (H (S i) y N).
        rewrite Nat.add_succ_r in H. exact H.
  Qed.
  Lemma d_bindD e c xs e' s : starts e' → ds t no [] s (p_out (lab e)) →
    (∀ i x, nth_error xs i = Some x →
      at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
      flds t (p_out (lab e)) c i (p_fld (lab e) c i)) →
    de t no [] (bindD xs s c 0 E0) (p_env (lab e')).
  Proof.
    intros St D. assert (∀ xs j, (∀ i x, nth_error xs i = Some x →
      at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c (j + i))) ∧
      flds t (p_out (lab e)) c (j + i) (p_fld (lab e) c (j + i))) →
      de t no [] (bindD xs s c j E0) (p_env (lab e'))) as K; [|exact (K xs 0)].
    clear xs. induction xs as [|x xs IH]; intros j H.
    - apply (d_E0 no e' St).
    - cbn [bindD]. split.
      + destruct (H 0 x eq_refl) as [A [_ F]]. rewrite Nat.add_0_r in A, F.
        exists (p_fld (lab e) c j). split; auto. simpl. exists (p_out (lab e)).
        split; auto.
        apply F. eapply ds_unk, D.
      + apply IH. intros i y N. specialize (H (S i) y N).
        rewrite Nat.add_succ_r in H. exact H.
  Qed.

  (** The leaves of the denotation are at the place of the term. *)
  Lemma d_denote :
    (∀ e, starts e → leaves (Good (p_out (lab e))) (denote n (er e))) ∧
    (∀ es m, (∀ e, In e (ltms_list es) → starts e) → dm t no [] m →
      leaves (fun x => dl t no [] (fst x) (map (fun e => p_out (lab e)) (ltms_list es)) ∧
        dm t no [] (snd x))
        (denote_list n (ers es) m)) ∧
    (∀ bs E e m, starts E → dm t no [] m →
      (∀ c xs e', In (c, xs, e') (lbrs_list bs) → here t E e' ∧
        flows t (p_out (lab e')) (p_out (lab E)) ∧
        ∀ i x, nth_error xs i = Some x →
          at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
          flds t (p_out (lab e)) c i (p_fld (lab e) c i)) →
      (∀ c vs, dv t no [] (vl_cstr c vs) (p_out (lab e)) →
        leaves (Good (p_out (lab E))) (denote_sel n c vs m (erb bs))) ∧
      (∀ s, ds t no [] s (p_out (lab e)) →
        Forall (fun b => leaves (Good (p_out (lab E))) (snd b))
          (denote_brs n s m (erb bs)))).
  Proof.
    apply ltm_mutind.
    - intros ℓ x H. pose proof (C _ (proj1 H)) as S. simpl. unfold demand. simpl.
      split; [|apply d_M0]. simpl. exists (p_env ℓ). split; [apply (d_E0 no _ H)|].
      apply S. eexists. apply H.
    - intros ℓ e _ H. pose proof (C _ (proj1 H)) as S. simpl. split; [|apply d_M0].
      simpl. exists ℓ, e. split; [auto|]. split; [exact S|]. apply (d_E0 no _ H).
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [f m1] [Hf Hm1]. eapply leaves_bind;
        [apply d_run; [apply (here_starts _ _ H S2)|exact Hm1]|].
      intros [a m2] [Ha Hm2]. unfold app. eapply leaves_bind.
      + apply (d_ap (linkb n) t); [|exact S3|exact Hf|exact Ha|exact Hm2].
        intros Φ σ m e. apply (R t C).
      + intros [v m'] [K1 K2]. assert (Good (p_out ℓ) (v, m')) as G.
        { split; auto. }
        destruct f; try exact G. apply leaves_demand. exact G.
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [v m1] [Hv Hm1]. eapply leaves_bind;
        [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv E)|].
      intros σ Hσ. apply leaves_demand. eapply leaves_imp; [|apply (R t C no)]; auto.
      + intros x. apply good_flows, S4.
      + eapply de_flows; eauto.
    - intros ℓ H. pose proof (C _ (proj1 H)) as S. simpl. split; [exact S|apply d_M0].
    - intros ℓ x e1 IH1 e2 IH2 H.
      destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4 & S5 & S6). cbn [er denote].
      set (Φ := fun (i : nat) q => i = 1 ∧ q = p_out (lab e1)).
      eapply leaves_bind with (P := good t Φ (p_out (lab e1))).
      { unfold killg. eapply leaves_tmap; [|intros a Ha; exact Ha].
        apply (R t C); [apply S1| |apply d_M0]. split.
        - exists (p_out (lab e1)). split; [right; split; auto|exact S3].
        - apply d_E0, (here_starts _ _ H S1). }
      intros [v1 m1] [Hv1 Hm1]. simpl in Hv1, Hm1. cbv zeta.
      set (u := wvl_mu (su_vl (cl 1) 0 v1)).
      assert (dw t no [] u (p_out (lab e1))) as Hu.
      { simpl. eapply d_close; [| | |exact Hv1]; [discriminate|intros q [_ X]; exact X|].
        intros i q X [Y _]. tauto. }
      eapply leaves_bind.
      { apply (R t C no _ _ e2); [apply S2| |].
        - split; [exists (p_out (lab e1)); auto|]. apply d_E0, (here_starts _ _ H S2).
        - eapply d_plug; [|discriminate|exact Hu|exact Hm1]. intros i q X. exact X. }
      intros [v2 m2] [Hv2 Hm2]. eapply leaves_bind;
        [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv2 E)|].
      intros σ Hσ. apply leaves_demand. split; [|exact Hm2]. cbn [fst]. split.
      + exists (p_out (lab e1)). auto.
      + eapply de_flows; [exact S5|exact Hσ].
    - intros ℓ c es IH H. destruct (C _ (proj1 H)) as (S1 & S2). cbn [er denote].
      eapply leaves_bind; [apply IH; [|apply d_M0]|].
      + intros e He. apply (here_starts _ _ H), S1, He.
      + intros [vs m] [K1 K2]. split; [|exact K2].
        exists (map (fun e => p_out (lab e)) (ltms_list es)). auto.
    - intros ℓ e IH bs IHb H. destruct (C _ (proj1 H)) as (S1 & S2). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [v m] [Hv Hm].
      destruct (IHb (LCase ℓ e bs) e m H Hm S2) as [K1 K2]. destruct v; simpl; auto.
      apply (leaves_match _ s (denote_brs n s m (erb bs))). apply K2. exact Hv.
    - intros ℓ e IH H. destruct (C _ (proj1 H)) as (S1 & S2 & S3). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [v m] [Hv Hm].
      split; [apply d_new; auto|]. simpl. split; auto. eapply dv_flows; eauto.
    - intros ℓ e IH H. destruct (C _ (proj1 H)) as (S1 & S2). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [a m] [Ha Hm].
      pose proof (d_look _ _ _ _ _ _ Ha S2 Hm) as K. unfold dr.
      cbn [fst snd] in K. destruct (look m a) as [v|s|]; [|cbn [bind]|exact I].
      + split; [exact K|exact Hm].
      + apply leaves_demand. split; [exact K|exact Hm].
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4 & S5).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [a m1] [Ha Hm1]. eapply leaves_bind;
        [apply d_run; [apply (here_starts _ _ H S2)|exact Hm1]|].
      intros [v m2] [Hv Hm2]. eapply leaves_bind; [apply any|]. intros v' _.
      assert (Good (p_out ℓ) (v, st_put m2 a v)) as G.
      { split; [eapply dv_flows; eauto|]. simpl. split; [exact Hm2|].
        split; [exists (p_out (lab e1)); auto|eapply dv_flows; eauto]. }
      destruct (look m2 a); try exact G. apply leaves_demand. exact G.
    - intros ℓ H. pose proof (C _ (proj1 H)) as S. split.
      + apply d_pick; [apply d_M0|exact S].
      + apply d_M0.
    - intros ℓ e IH H. destruct (C _ (proj1 H)) as (S1 & S2 & S3). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [v m] [Hv Hm].
      split; [exists []; simpl; auto|]. simpl. split; auto. eapply dv_flows; eauto.
    - intros ℓ H. destruct (C _ (proj1 H)) as (S1 & S2 & S3). cbn [er denote].
      apply leaves_demand. split; exists c_others; simpl; repeat split; auto;
        exists c_init; simpl; auto.
    - intros m _ Hm. simpl. auto.
    - intros e IH es IHs m H Hm. cbn [ers denote_list].
      eapply leaves_bind; [apply d_run; [apply H; left; auto|exact Hm]|].
      intros [v m1] [Hv Hm1].
      eapply leaves_bind; [apply IHs; [intros e' He'; apply H; right; auto|exact Hm1]|].
      intros [vs m2] [Hvs Hm2]. simpl. auto.
    - intros E e m _ _ _. split; simpl; auto.
    - intros c xs e' _ bs IH E e m HE Hm H.
      destruct (IH E e m HE Hm) as [K1 K2].
      { intros c0 xs0 e0 Hi. apply H. right. exact Hi. }
      destruct (H c xs e' (or_introl eq_refl)) as (S1 & S2 & S3).
      pose proof (here_starts _ _ HE S1) as St. split.
      + intros c0 vs Hv. cbn [erb denote_sel].
        destruct (String.eqb_spec c0 c) as [->|]; [|apply K1, Hv].
        destruct (Nat.eqb_spec (vlen vs) (List.length xs)) as [Hl|]; [|apply K1, Hv].
        cbn [andb].
        eapply leaves_imp; [|apply (R t C no)]; [intros x; apply good_flows, S2|..].
        * apply St.
        * destruct Hv as (ps & A & D). apply (d_bindV e c xs e' ps vs St); auto.
          -- rewrite (dl_len t _ _ _ D). exact Hl.
          -- intros i x N. destruct (S3 i x N) as [A' F]. split; auto.
             intros q Nq. exact (proj1 F ps q A Nq).
        * exact Hm.
      + intros s Hs. cbn [erb denote_brs]. constructor; [|apply K2, Hs]. cbn [snd].
        eapply leaves_imp; [|apply (R t C no)]; [intros x; apply good_flows, S2|..].
        * apply St.
        * apply (d_bindD e c xs e' s St Hs S3).
        * exact Hm.
  Qed.
End denote.

(** ** The 2 conditions *)

(** The statement for the linking into a value. *)
Lemma lk_ok n t u r0 : resolves t u r0 → obeys u → (∀ k, k < n → run_ok k) →
  ∀ Φ σ m v p, de u Φ [] σ r0 → dm u Φ [] m → dv t Φ [] v p →
    leaves (fun v => dv u Φ [] v p) (linkv n σ m v).
Proof.
  intros L C. induction n as [|n IH]; intros R Φ σ m v p Hσ Hm Hv.
  - rewrite linkv_0. exact I.
  - rewrite linkv_S.
    refine (proj1
      (proj2 (proj2 (proj2 (proj2 (d_link (linkb n) (linkv n) t u r0 L _ _ Φ σ m
      Hσ Hm))))) v p Hv).
    + intros Ψ σ1 m1 e. apply (R n); auto.
    + apply IH. intros k Hk. apply R. lia.
Qed.
(** The statement holds at each fuel. *)
Theorem run_ok_all n : run_ok n.
Proof.
  induction n as [n IH] using lt_wf_ind. destruct n as [|n]; intros u C Φ σ m e G Hσ Hm.
  - rewrite linkb_0. exact I.
  - rewrite linkb_S.
    apply (d_link_tr (linkb n) (linkv n) (largest u (p_env (lab e))) u (p_env (lab e)));
      auto.
    + apply resolves_largest.
    + intros Ψ σ1 m1 e1. apply (IH n); auto.
    + apply lk_ok; auto using resolves_largest.
    + assert (starts (largest u (p_env (lab e))) e) as St.
      { split; [exact G|]. intros a K. exact K. }
      eapply leaves_imp; [|exact (proj1 (d_denote n (IH n (Nat.lt_succ_diag_r n))
        (largest u (p_env (lab e))) (obeys_largest _ _ C) I) e St)].
      intros x [H1 H2]. split.
      * eapply dv_mono; [| | |exact H1]; auto with dd. intros ? ? _ [].
      * eapply dm_mono; [| | |exact H2]; auto with dd. intros ? ? _ [].
Qed.

(** The relation "sound" of the analysis. *)
Definition cge (σ : nv) (σ' : aenv) : Prop := de (fst σ') no [] σ (snd σ').
Definition cgm (m : st) (m' : tab) : Prop := dm m' no [] m.
Definition cgt (T : trace (vl * st)) (t : ares) : Prop :=
  leaves (good (fst t) no (snd t)) T.

(** A larger table also describes the leaves. *)
Lemma leaves_good t u r T : incl t u → leaves (good t no r) T → leaves (good u no r) T.
Proof.
  intros J. apply leaves_imp. intros x [H1 H2]. split.
  - eapply dv_mono; eauto with dd.
  - eapply dm_mono; eauto with dd.
Qed.
(** The abstract denotation is sound at each fuel. *)
Theorem cfa_den_ok e n : cgt (denote n (er e)) (cfa_den e).
Proof.
  destruct (least_den e) as (G & S & B & C).
  exact (proj1 (d_denote n (run_ok_all n) _ C B) e (conj G S)).
Qed.
(** The abstract linking is sound. *)
Theorem cfa_link_ok : link_sound cge cgm cgt cfa_link.
Proof.
  intros n σ m T σ' m' t' Hσ Hm Ht.
  destruct (least_link σ' m' (fst t')) as (I1 & I2 & L & C).
  apply (d_link_tr (linkb n) (linkv n) (fst t') _ (snd σ') L); auto.
  - intros Φ σ1 m1 e. apply run_ok_all, C.
  - apply lk_ok; auto using run_ok_all.
  - eapply de_mono; [exact I1| | |exact Hσ]; auto with dd.
  - eapply dm_mono; [exact I2| | |exact Hm]; auto with dd.
Qed.
(** The abstract evaluation is sound. *)
Theorem cfa_eval_ok : eval_sound er cge cgm cgt cfa_eval.
Proof.
  intros n e σ m σ' m' H1 H2.
  apply (leaves_good _ _ _ _ (proj2 (cfa_no_loss e σ' m'))).
  apply (link_key er cge cgm cgt cfa_den cfa_link); auto;
    [intros a; exact I| |exact cfa_link_ok].
  intros k e'. apply cfa_den_ok.
Qed.

(** ** Separate analysis of the 2 parts of a link *)

(** The result for [Link e1 e2], from the results for [e1] and for [e2]. *)
Definition join (t1 t2 : ares) : ares := cfa_link t1 (fst t1) t2.
(** The separate analysis is sound. *)
Theorem join_ok ℓ e1 e2 n : cgt (denote n (er (LLink ℓ e1 e2)))
  (join (cfa_den e1) (cfa_den e2)).
Proof.
  cbn [denote]. eapply leaves_bind; [apply (cfa_den_ok e1 n)|]. intros [v m1] [Hv Hm].
  eapply leaves_bind; [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv E)|].
  intros σ Hσ. apply leaves_demand.
  apply (link_key er cge cgm cgt cfa_den cfa_link);
    [intros a; exact I|intros k e; apply cfa_den_ok|
    exact cfa_link_ok|exact Hσ|exact Hm].
Qed.
(** The separate analysis is at least as precise as the analysis of the link. *)
Theorem join_no_loss ℓ e1 e2 (T := cfa_den (LLink ℓ e1 e2))
  (J := join (cfa_den e1) (cfa_den e2)) :
  incl (fst J) (fst T) ∧ flows (fst T) (snd J) (snd T).
Proof.
  split.
  - apply h_incl. intros w (G & S & B & C). destruct (C _ G) as (H1 & H2 & H3 & H4).
    assert (incl (fst (cfa_den e1)) w) as I1.
    { apply lfp_incl. split; [apply H1|split; [apply H1, S|auto]]. }
    apply lfp_incl. split; [|split; [|split]]; auto.
    apply (resolves_down _ _ (p_env (lab e2))); auto.
    apply (resolves_incl _ (largest w (p_env (lab e2)))); [|apply resolves_largest].
    apply lfp_incl. split; [|split; [|split]]; simpl; auto using obeys_largest.
    intros a K. exact K.
  - intros a K w Hw. destruct Hw as (G & S & B & C). apply (C _ G). apply K.
    split; [|split; [|split]]; auto.
Qed.

(** ** The result of the interpreter *)

(** The place [p] has the constructor, the function or the kind of the value [r]. *)
Definition covers (t : tab) (p : place) (r : rvl) : Prop :=
  match r with
  | r_exp rnil => at_ t p a_mt | r_exp (rcons x _ _) => ∃ q, at_ t p (a_bd x q)
  | r_clos x e _ => ∃ ℓ e', (x = par ℓ ∧ den e = den (er e')) ∧ at_ t p (a_clos ℓ e')
  | r_cstr c _ => ∃ ps, at_ t p (a_con c ps) | r_ad _ => at_ t p a_ad
  end.
(** A described value gives the kind of the value that it stands for, or the place is
    unknown. In the closed world it gives the kind. *)
Lemma dv_covers J W t Φ v r p : Rv J W v r → dv t Φ [] v p →
  covers t p r ∨ (unk t p ∧ W ≠ None).
Proof.
  intros H D. destruct H as [σ ρ H|s r H|x e σ ρ H|c vs rs H|k]; simpl in *.
  - destruct H as [|s ρ H|x w w' σ ρ H1 H2]; simpl in *; auto.
    + right. split; [eapply ds_unk, D|]. intros ->. eapply (R_empty J), H.
    + destruct D as [(q & _ & D) _]. eauto.
  - right. split; [eapply ds_unk, D|]. intros ->. eapply (R_empty J), H.
  - destruct D as (ℓ & e' & E & A & _). eauto.
  - destruct D as (ps & A & _). eauto.
  - auto.
Qed.
(** The same fact for a sound result of the analysis. *)
Lemma shows_covers W t r μ : shows cgt W (Done r μ) t →
  covers (fst t) (snd t) r ∨ (unk (fst t) (snd t) ∧ W ≠ None).
Proof.
  intros (T & G & J & F). destruct (done_leaf _ _ _ _ _ _ F G) as ([v m] & [L _] & D & _).
  eapply dv_covers; eauto.
Qed.
(** Each table that obeys the rules describes the result. *)
Theorem cfa_result t1 u σ m ρ μ σ' m' k e r μ' : means None σ m ρ μ → cge σ σ' →
  cgm m m' →
  is_den e t1 → is_link σ' m' t1 u → ev k (er e) ρ μ = Some (Done r μ') →
    covers u (p_out (lab e)) r.
Proof.
  intros M H1 H2 D L E. destruct L as (I1 & I2 & L & C).
  assert (incl (fst (cfa_link σ' m' (cfa_den e))) u) as I.
  { apply lfp_incl. split; [|split; [|split]]; auto.
    eapply resolves_incl; [|exact L]. apply lfp_incl, D. }
  destruct (eval_shows er cge cgm cgt (fun e σ' m' => cfa_link σ' m' (cfa_den e))) with
    (W := @None (renv * rst)) (σ := σ) (m := m) (ρ := ρ) (μ := μ) (σ' := σ') (m' := m')
    (k := k) (e := e) (o := Done r μ') as (T & G & F); auto; [|exact Logic.I|].
  - apply link_key;
      [intros a; exact Logic.I|intros n e'; apply cfa_den_ok|exact cfa_link_ok].
  - destruct (shows_covers None (u, p_out (lab e)) r μ') as [K|[_ K]];
      [|exact K|congruence].
    exists T. split; [|exact F]. apply (leaves_good _ _ _ _ I), G.
Qed.
