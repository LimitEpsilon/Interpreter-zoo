(** * The closure analysis is sound

    This file says when a value is described by a table. Then it proves the 2
    conditions of a sound modular analysis for the closure analysis.

    ** Main definitions

    - [dv t Φ Δ v S]: the table [t] describes the value [v] with the set [S] of atoms.
      The set is usually the set of the atoms at a place. The other 6 relations are for
      the other 6 types of the domain. The relation [Φ] gives the places of the names,
      and the list [Δ] gives the places of the indexes.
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

    - A description of an environment has a set of atoms, and not a place. It also has the
      list of the names that the bindings above hide. A hidden binding needs no atom and
      no place. So a table can omit the values that no term can read.
    - The proof of [run_ok_all] uses the table [largest]. The denotation of the body of a
      function has the unknown environment at its start. The largest table describes
      this denotation, and linking it gives the facts of the table of the caller.
    - The theorems are about the result of a term. [Points.v] has the theorems about
      the subterms that a run enters.
    - A closure of the domain holds the denotation of its body, and not the term. So
      [covers] gives a label and a term with the same denotation. The parameter name
      gives the number of the label. It does not give the call string. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table.
Import ListNotations.
Local Open Scope string_scope.

(** The function of thread 0. It has the number 0 and the empty environment. The program
    has no other function with this number. *)
Definition main_fn (v : vl) : Prop :=
  match v with vl_clos x _ nv_mt => x = par 0 | _ => False end.
(** The 7 relations. The table [t] describes an object of the domain. The values, the
    environments and the shadows have a description by a set of atoms. *)
Section describes.
  Context (t : tab) (Φ : nat → place → Prop).
  Fixpoint mc (Δ : list place) (c : comp) (a : acomp) {struct c} : Prop :=
    match c, a with
    | Init, c_init => True
    | Call s v m, c_call _ p q => ds Δ s (at_ t p) ∧ dv Δ v (at_ t q) ∧ dm Δ m
    | Others m, c_others => dm Δ m
    | _, _ => False
    end
  with ds (Δ : list place) (s : shdw) (S : atom → Prop) {struct s} : Prop :=
    match s with
    | Ans c => ∃ a, mc Δ c a ∧ base t a ∧ S (a_sh (s_ans a) [])
    | Read s x => ∃ q X, ¬ In x X ∧ ds Δ s (under X (at_ t q)) ∧ S (a_sh (s_read q x) [])
    | Dstr s c i => ∃ q, ds Δ s (at_ t q) ∧ S (a_sh (s_fld q c i) [])
    | Deref m a => (dm Δ m ∧ opn t) ∧ ∃ q, dv Δ a (at_ t q) ∧ S (a_sh (s_deref q) [])
    | New c _ => (∃ a, mc Δ c a ∧ base t a) ∧ S (a_sh s_new [])
    | Pick c _ => (∃ a, mc Δ c a ∧ base t a) ∧ S (a_sh s_pick [])
    end
  with dx (Δ : list place) (σ : nv) (X : list var) (S : atom → Prop) {struct σ} : Prop :=
    match σ with
    | nv_mt => S a_mt | nv_sh s => ds Δ s (under X S)
    | nv_bd x w σ => (¬ In x X → ∃ q, dw Δ w q ∧ S (a_bd x q)) ∧ dx Δ σ (add X [x]) S
    end
  with dw (Δ : list place) (w : wvl) (p : place) {struct w} : Prop :=
    match w with
    | wvl_v v => dv Δ v (at_ t p) | wvl_mu v => dv (p :: Δ) v (at_ t p)
    | wvl_an a => match a with B i => nth_error Δ i = Some p | F ℓ => ℓ = 0 ∨ Φ ℓ p end
    end
  with dv (Δ : list place) (v : vl) (S : atom → Prop) {struct v} : Prop :=
    match v with
    | vl_exp σ => dx Δ σ [] S | vl_sh s => ds Δ s S
    | vl_clos x b σ => ∃ ℓ e, (x = par (pt ℓ) ∧ b = den (er e)) ∧ S (a_clos ℓ e) ∧
        dx Δ σ [] (at_ t (p_env ℓ))
    | vl_cstr c vs => ∃ ps, S (a_con c ps) ∧ dl Δ vs ps
    | vl_ad _ => S a_ad
    end
  with dl (Δ : list place) (vs : vls) (ps : list place) {struct vs} : Prop :=
    match vs, ps with
    | vnil, [] => True | vcons v vs, p :: ps => dv Δ v (at_ t p) ∧ dl Δ vs ps
    | _, _ => False
    end
  with dm (Δ : list place) (m : st) {struct m} : Prop :=
    match m with
    | st_mt _ => True | st_ans c => ∃ a, mc Δ c a ∧ base t a
    | st_ref m v => dm Δ m ∧ dv Δ v (at_ t p_cell)
    | st_put m a v => dm Δ m ∧ (∃ q, dv Δ a (at_ t q) ∧ pad t q) ∧ dv Δ v (at_ t p_cell)
    | st_flip m => dm Δ m
    | st_fork m v => dm Δ m ∧ (dv Δ v (at_ t p_thr) ∨ main_fn v)
    | st_next m m1 => dm Δ m ∧ dm Δ m1
    end.
  (** The description of an environment with no hidden name. *)
  Definition de (Δ : list place) (σ : nv) (S : atom → Prop) : Prop := dx Δ σ [] S.
End describes.

(** [Ψ] has the places of [Φ] for each name up to [n], and [Δ'] starts with [Δ]. *)
Definition nle (Φ Ψ : nat → place → Prop) n := ∀ ℓ p, ℓ ≤ n → Φ ℓ p → Ψ ℓ p.
Definition dle (Δ Δ' : list place) := ∀ i p, nth_error Δ i = Some p →
  nth_error Δ' i = Some p.
(** The set [S'] has the atoms of [S]. *)
Definition sub (S S' : atom → Prop) := ∀ a, S a → S' a.
(** The rules for these 3 relations. *)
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
Lemma sub_refl S : sub S S. Proof. intros a. auto. Qed.
Lemma sub_under X S S' : sub S S' → sub (under X S) (under X S').
Proof. intros H a. apply under_mono, H. Qed.
Create HintDb dd.
Global Hint Resolve nle_refl nle_l nle_r dle_cons dle_refl dle_nil sub_refl sub_under :
  dd.

(** Solve 1 case of an induction on the domain. *)
Ltac dcase := match goal with
  | |- _ → _ => intro | |- _ ∧ _ => split
  | H : _ ∧ _ |- _ => destruct H | H : ∃ _, _ |- _ => destruct H
  | H : False |- _ => destruct H | H : _ ∨ main_fn _ |- _ => destruct H
  | H : ¬ ?P → _, N : ¬ ?P |- _ => specialize (H N)
  end.
Ltac dgo := repeat dcase; eauto 9 with dd.

(** A larger table, more places of names, a longer list and a larger set keep the
    description. *)
Lemma d_mono t u Φ Ψ (I : incl t u) :
  (∀ c Δ Δ' a, nle Φ Ψ (sup_comp c) → dle Δ Δ' → mc t Φ Δ c a → mc u Ψ Δ' c a) ∧
  (∀ s Δ Δ' S S', nle Φ Ψ (sup_shdw s) → dle Δ Δ' → sub S S' → ds t Φ Δ s S →
    ds u Ψ Δ' s S') ∧
  (∀ σ Δ Δ' X S S', nle Φ Ψ (sup_nv σ) → dle Δ Δ' → sub S S' → dx t Φ Δ σ X S →
    dx u Ψ Δ' σ X S') ∧
  (∀ w Δ Δ' p, nle Φ Ψ (sup_wvl w) → dle Δ Δ' → dw t Φ Δ w p → dw u Ψ Δ' w p) ∧
  (∀ v Δ Δ' S S', nle Φ Ψ (sup_vl v) → dle Δ Δ' → sub S S' → dv t Φ Δ v S →
    dv u Ψ Δ' v S') ∧
  (∀ vs Δ Δ' ps, nle Φ Ψ (sup_vls vs) → dle Δ Δ' → dl t Φ Δ vs ps → dl u Ψ Δ' vs ps) ∧
  (∀ m Δ Δ', nle Φ Ψ (sup_st m) → dle Δ Δ' → dm t Φ Δ m → dm u Ψ Δ' m).
Proof.
  pose proof (opn_incl _ _ I) as Io. destruct I as (Ia & Ib & Ip).
  assert (∀ p, sub (at_ t p) (at_ u p)) as Is by (intros p a; apply Ia).
  apply dom_mutind; simpl; intros;
    repeat match goal with a : acomp |- _ => destruct a end;
    try match goal with a : anc |- _ => destruct a end;
    try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
    try (dgo; fail).
  match goal with H : _ ∨ _ |- _ => destruct H; auto end.
Qed.

(** A replacement of the anchors keeps the function of thread 0. *)
Lemma main_su g k v : main_fn v → main_fn (su_vl g k v).
Proof. destruct v as [| |x b []| |]; simpl; tauto. Qed.
Local Hint Resolve main_su : dd.
(** A replacement of the anchors keeps the description when it keeps the description
    of each anchor. *)
Lemma d_su t Φ Ψ g Δ Δ' (G : ∀ E a p, dw t Φ (E ++ Δ) (wvl_an a) p →
    dw t Ψ (E ++ Δ') (g (List.length E) a) p) :
  (∀ c E a, mc t Φ (E ++ Δ) c a → mc t Ψ (E ++ Δ') (su_comp g (List.length E) c) a) ∧
  (∀ s E S, ds t Φ (E ++ Δ) s S → ds t Ψ (E ++ Δ') (su_shdw g (List.length E) s) S) ∧
  (∀ σ E X S, dx t Φ (E ++ Δ) σ X S →
    dx t Ψ (E ++ Δ') (su_nv g (List.length E) σ) X S) ∧
  (∀ w E p, dw t Φ (E ++ Δ) w p → dw t Ψ (E ++ Δ') (su_wvl g (List.length E) w) p) ∧
  (∀ v E S, dv t Φ (E ++ Δ) v S → dv t Ψ (E ++ Δ') (su_vl g (List.length E) v) S) ∧
  (∀ vs E ps, dl t Φ (E ++ Δ) vs ps → dl t Ψ (E ++ Δ') (su_vls g (List.length E) vs) ps) ∧
  (∀ m E, dm t Φ (E ++ Δ) m → dm t Ψ (E ++ Δ') (su_st g (List.length E) m)).
Proof.
  apply dom_mutind; simpl; intros;
    repeat match goal with a : acomp |- _ => destruct a end;
    try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
    try (dgo; fail).
  apply (H (p :: E)). exact H0.
Qed.

(** [d_mono] for each type. *)
Lemma dv_mono t u Φ Ψ Δ Δ' v S S' : incl t u → nle Φ Ψ (sup_vl v) → dle Δ Δ' →
  sub S S' → dv t Φ Δ v S → dv u Ψ Δ' v S'.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma ds_mono t u Φ Ψ Δ Δ' s S S' : incl t u → nle Φ Ψ (sup_shdw s) → dle Δ Δ' →
  sub S S' → ds t Φ Δ s S → ds u Ψ Δ' s S'.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma dm_mono t u Φ Ψ Δ Δ' m : incl t u → nle Φ Ψ (sup_st m) → dle Δ Δ' →
  dm t Φ Δ m → dm u Ψ Δ' m.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma de_mono t u Φ Ψ Δ Δ' σ S S' : incl t u → nle Φ Ψ (sup_nv σ) → dle Δ Δ' →
  sub S S' → de t Φ Δ σ S → de u Ψ Δ' σ S'.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Lemma dw_mono t u Φ Ψ Δ Δ' w p : incl t u → nle Φ Ψ (sup_wvl w) → dle Δ Δ' →
  dw t Φ Δ w p → dw u Ψ Δ' w p.
Proof. intros I. apply (d_mono t u Φ Ψ I). Qed.
Local Hint Resolve incl_refl : dd.
(** The description by a larger set. *)
Lemma ds_sub t Φ Δ s S S' : sub S S' → ds t Φ Δ s S → ds t Φ Δ s S'.
Proof. intros H D. eapply ds_mono; [| | |exact H|exact D]; auto with dd. Qed.
Lemma de_sub t Φ Δ σ S S' : sub S S' → de t Φ Δ σ S → de t Φ Δ σ S'.
Proof. intros H D. eapply de_mono; [| | |exact H|exact D]; auto with dd. Qed.
Lemma dv_sub t Φ Δ v S S' : sub S S' → dv t Φ Δ v S → dv t Φ Δ v S'.
Proof. intros H D. eapply dv_mono; [| | |exact H|exact D]; auto with dd. Qed.

(** The names that a set hides are hidden names of the description. *)
Lemma dx_under t Φ Δ σ S : ∀ X Y, dx t Φ Δ σ Y (under X S) → dx t Φ Δ σ (add X Y) S.
Proof.
  induction σ as [|s|z w σ IH] using nv_ind1; simpl; intros X Y H.
  - exact H.
  - eapply ds_sub; [|exact H]. intros a. apply under_add.
  - destruct H as [H1 H2]. split.
    + intros N. rewrite in_add in N. destruct H1 as (q & K1 & K2); [tauto|].
      exists q. split; [exact K1|]. apply K2. tauto.
    + rewrite <- add_assoc. apply IH, H2.
Qed.
(** The rules for an environment with 1 more binding, and for a shadow. *)
Lemma de_bd t Φ Δ x w σ S : (∃ q, dw t Φ Δ w q ∧ S (a_bd x q)) →
  de t Φ Δ σ (under [x] S) → de t Φ Δ (nv_bd x w σ) S.
Proof.
  intros H1 H2. split; [intros _; exact H1|]. exact (dx_under _ _ _ _ _ [x] [] H2).
Qed.
Lemma de_sh t Φ Δ s S : de t Φ Δ (nv_sh s) S ↔ ds t Φ Δ s S.
Proof. split; apply ds_sub; intros a; apply under_nil. Qed.

(** The description of a shadow has an atom for this shadow. It makes the state
    unknown. *)
Lemma ds_sh t Φ Δ s S : ds t Φ Δ s S → ∃ a, S (a_sh a []).
Proof. destruct s; simpl; intros; repeat dcase; eauto. Qed.
Lemma ds_unk t Φ Δ s p : ds t Φ Δ s (at_ t p) → unk t p.
Proof. intros H. destruct (ds_sh _ _ _ _ _ H) as [a K]. exists a, []. exact K. Qed.
Lemma ds_opn t Φ Δ s S : ds t Φ Δ s S → opn t.
Proof.
  revert S.
  assert ((∀ c : comp, True) ∧ (∀ s, ∀ S, ds t Φ Δ s S → opn t) ∧ (∀ σ : nv, True) ∧
    (∀ w : wvl, True) ∧ (∀ v : vl, True) ∧ (∀ vs : vls, True) ∧ (∀ m : st, True)) as H;
      [|apply H].
  apply dom_mutind; simpl; auto; intros; repeat dcase; eauto; left; eauto.
Qed.
(** A value that is not an address and not a shadow has a different atom. *)
Lemma dv_atom t Φ Δ v S : dv t Φ Δ v S →
  (∃ k, v = vl_ad k) ∨ (∃ s, v = vl_sh s) ∨ ∃ a, S a ∧ a ≠ a_ad.
Proof.
  destruct v as [σ|s|x b σ|c vs|k]; simpl; eauto; intros H; right; [|eauto|..].
  - right. destruct σ as [|s|x w σ]; simpl in H.
    + exists a_mt. split; auto; discriminate.
    + destruct (ds_sh _ _ _ _ _ H) as [a K]. eexists. split; [exact K|discriminate].
    + destruct H as [(q & _ & K) _]; [intros []|]. exists (a_bd x q).
      split; auto; discriminate.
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

(** The replacements of the semantics keep the description. They are unroll, open,
    close, and the replacement of the anchor of a binding. *)
Lemma d_unroll t Φ v p : dv t Φ [p] v (at_ t p) → dv t Φ [] (unroll v) (at_ t p).
Proof.
  intros H. unfold unroll.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Φ (un v) [p] [] _))))) v [] _ H).
  intros E [i|ℓ] q; simpl; auto. intros N.
  apply nth_last in N as [[-> ->]|[L N]].
  - rewrite Nat.eqb_refl. simpl. eapply dv_mono; [| | | |exact H]; auto with dd.
  - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. exact N.
Qed.
Lemma d_open t Φ ℓ v S q : Φ ℓ q → dv t Φ [q] v S → dv t Φ [] (su_vl (op ℓ) 0 v) S.
Proof.
  intros K H.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Φ (op ℓ) [q] [] _))))) v [] _ H).
  intros E [i|ℓ'] q'; simpl; auto. intros N. apply nth_last in N as [[-> ->]|[L N]].
  - rewrite Nat.eqb_refl. simpl. auto.
  - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. exact N.
Qed.
Lemma d_close t Φ Ψ ℓ v S q : ℓ ≠ 0 → (∀ p, Φ ℓ p → p = q) →
  (∀ ℓ' p, ℓ' ≠ ℓ → Φ ℓ' p → Ψ ℓ' p) →
  dv t Φ [] v S → dv t Ψ [q] (su_vl (cl ℓ) 0 v) S.
Proof.
  intros Z K1 K2 H.
  refine (proj1 (proj2 (proj2 (proj2 (proj2 (d_su t Φ Ψ (cl ℓ) [] [q] _))))) v [] _ H).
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

(** 1 more name below the names [X]. *)
Lemma under_cons x X S a : under (x :: X) S a ↔ under X (under [x] S) a.
Proof.
  rewrite under_add. destruct a; simpl; try tauto.
  - rewrite in_ins. tauto.
  - change (add (ins x X) X0) with (add (add [x] X) X0). rewrite <- add_assoc.
    reflexivity.
Qed.
(** The rule for the variables of a pattern. The environment [σ] below the variables has
    the atoms [S0]. *)
Lemma d_binds t Φ Δ σ S0 xs : ∀ ws S, List.length ws = List.length xs →
  de t Φ Δ σ S0 → sub S0 (under xs S) →
  (∀ i x w, nth_error xs i = Some x → nth_error ws i = Some w →
    ∃ q, dw t Φ Δ w q ∧ S (a_bd x q)) →
  de t Φ Δ (fold_right (fun '(x, w) σ => nv_bd x w σ) σ (combine xs ws)) S.
Proof.
  induction xs as [|x xs IH]; intros [|w ws] S Hl D H0 H; try discriminate; simpl.
  - eapply de_sub; [|exact D]. intros a K. apply under_nil, H0, K.
  - apply de_bd; [apply (H 0 x w); auto|]. apply IH; auto.
    + intros a K. apply under_cons, H0, K.
    + intros i y v N1 N2. destruct (H (Datatypes.S i) y v N1 N2) as (q & K1 & K2).
      exists q. split; auto. simpl. auto.
Qed.
(** The 2 functions for patterns. *)
Lemma bindV_fold xs : ∀ vs σ, vlen vs = List.length xs → ∃ ws,
  List.length ws = List.length xs ∧
  bindV xs vs σ = fold_right (fun '(x, w) σ => nv_bd x w σ) σ (combine xs ws) ∧
  ∀ i w, nth_error ws i = Some w → ∃ v, w = wvl_v v ∧ vnth i vs = Some v.
Proof.
  induction xs as [|x xs IH]; intros [|v vs] σ H; try discriminate; simpl in *.
  - exists []. split; auto. split; auto. intros [|i]; discriminate.
  - destruct (IH vs σ) as (ws & H1 & H2 & H3); [lia|]. exists (wvl_v v :: ws). simpl.
    split; [auto|split; [rewrite H2; auto|]].
    intros [|i] w; simpl; [intros [= <-]; eauto|apply H3].
Qed.
Lemma bindD_fold s c xs : ∀ j σ, ∃ ws, List.length ws = List.length xs ∧
  bindD xs s c j σ = fold_right (fun '(x, w) σ => nv_bd x w σ) σ (combine xs ws) ∧
  ∀ i w, nth_error ws i = Some w → w = wvl_v (vl_sh (Dstr s c (j + i))).
Proof.
  induction xs as [|x xs IH]; intros j σ; simpl.
  - exists []. split; auto. split; auto. intros [|i]; discriminate.
  - destruct (IH (S j) σ) as (ws & H1 & H2 & H3).
    exists (wvl_v (vl_sh (Dstr s c j)) :: ws). simpl.
    split; [auto|split; [rewrite H2; auto|]]. intros [|i] w; simpl.
    + rewrite Nat.add_0_r. intros [= <-]. auto.
    + intros N. rewrite Nat.add_succ_r. apply (H3 i w N).
Qed.

Section functions.
  Context (u : tab) (Φ : nat → place → Prop) (r0 : place).
  Local Notation dv := (dv u Φ []). Local Notation ds := (ds u Φ []).
  Local Notation de := (de u Φ []). Local Notation dm := (dm u Φ []).
  Local Notation dl := (dl u Φ []). Local Notation dw := (dw u Φ []).
  Local Notation vals := (vals u r0).
  (** The table describes a leaf. The value has the atoms of [S]. *)
  Definition good (S : atom → Prop) (x : vl * st) : Prop := dv (fst x) S ∧ dm (snd x).

  (** Each function on values, on environments and on states gives an object with the
      atoms of its shadow. *)
  Lemma d_read_x x q σ : ∀ X v, dx u Φ [] σ X (at_ u q) → ¬ In x X →
    read x σ = Some v → dv v (vals (s_read q x)).
  Proof.
    induction σ as [|s|y w σ IH] using nv_ind1; simpl; intros X v.
    - discriminate.
    - intros H N E. injection E as <-. simpl. exists q, X. split; [auto|split; [auto|]].
      right. split; auto. destruct (ds_sh _ _ _ _ _ H) as [a K]. simpl in K.
      eexists a, _. split; [exact K|]. rewrite in_add. simpl. tauto.
    - intros [K H] N. destruct (String.eqb_spec x y) as [->|Ne].
      + destruct (K N) as (q' & W & A).
        assert (sub (at_ u q') (vals (s_read q y))) as F.
        { intros a K1. left. eauto. }
        destruct w as [v'|v'|a]; simpl; intros E; [| |discriminate];
          injection E as <-; eapply dv_sub; eauto. apply d_unroll. exact W.
      + apply (IH (add X [y])); [exact H|].
        rewrite in_add. simpl. intros [|[|[]]]; auto.
  Qed.
  Lemma d_read x q σ X v : de σ (under X (at_ u q)) → ¬ In x X → read x σ = Some v →
    dv v (vals (s_read q x)).
  Proof.
    intros H N. apply (d_read_x x q σ (add X [])); [exact (dx_under _ _ _ _ _ X [] H)|].
    rewrite in_add. simpl. tauto.
  Qed.
  Lemma d_nth i vs v : ∀ ps, dl vs ps → vnth i vs = Some v →
    ∃ q, nth_error ps i = Some q ∧ dv v (at_ u q).
  Proof.
    revert i. induction vs as [|v' vs IH] using vls_ind1; intros i [|p ps]; simpl;
      try tauto; try discriminate.
    intros [H1 H2] E. destruct i as [|i]; simpl; [injection E as <-; eauto|eauto].
  Qed.
  Lemma d_to_nv v σ S : dv v S → to_nv v = Some σ → de σ S.
  Proof.
    destruct v; simpl; try discriminate; intros H E; injection E as <-; [exact H|].
    apply de_sh, H.
  Qed.
  Lemma d_new m k : dm m → dv (new_at m k) (vals s_new).
  Proof.
    intros H. revert k H. induction m using st_ind1; simpl; intros k H; auto;
      try (apply IHm; tauto).
    - split; auto. right. split; auto. destruct H as (a & _ & B). left. eauto.
    - apply IHm1. tauto.
  Qed.
  Lemma d_pick m k : dm m → dv (pick_at m k) (vals s_pick).
  Proof.
    intros H. revert k H. induction m using st_ind1; simpl; intros k H; auto;
      try (apply IHm; tauto).
    - exists []. split; [|simpl; auto]. destruct (ω k); auto.
    - split; auto. right. right. split; auto. destruct H as (a & _ & B). left. eauto.
    - apply IHm1. tauto.
  Qed.
  Lemma d_cmp a b S q' : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a S →
    dv b (at_ u q') → pad u q' → acmp a b = None → opn u.
  Proof.
    intros A Ha Hb P E. destruct A as [[k ->]|[s ->]]; [|eapply ds_opn, Ha].
    destruct (dv_atom _ _ _ _ _ Hb) as [[k' ->]|[[s ->]|(x & X1 & X2)]].
    - discriminate.
    - eapply ds_opn, Hb.
    - right. eauto.
  Qed.
  Lemma new_shape m k : (∃ i, new_at m k = vl_ad i) ∨ ∃ s, new_at m k = vl_sh s.
  Proof. revert k. induction m using st_ind1; simpl; eauto. Qed.
  Lemma d_cmp_new a m S : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a S → dm m →
    acmp a (new_at m 0) = None → opn u.
  Proof.
    intros A Ha Hm E. destruct A as [[k ->]|[s ->]]; [|eapply ds_opn, Ha].
    generalize 0, E, Hm. clear E Hm. induction m using st_ind1; simpl; intros i E Hm;
      try discriminate; try (eapply IHm; [exact E|]; tauto).
    - destruct Hm as (c' & _ & B). left. eauto.
    - eapply IHm1; [exact E|]. tauto.
  Qed.
  Lemma d_walk a q m : (∃ k, a = vl_ad k) ∨ (∃ s, a = vl_sh s) → dv a (at_ u q) →
    dm m → match walk m a with
    | Known v => dv v (vals (s_deref q)) | Wait s => ds s (vals (s_deref q))
    | Wrong => True end.
  Proof.
    intros A Ha. assert (∀ m, dm m → opn u → ds (Deref m a) (vals (s_deref q))) as K.
    { intros m' Hm O. simpl. repeat split; eauto. }
    assert (∀ v, dv v (at_ u p_cell) → dv v (vals (s_deref q))) as K1.
    { intros v. apply dv_sub. intros b B. left. exact B. }
    induction m using st_ind1; simpl; intros Hm; auto; try (apply IHm; tauto);
      try (apply IHm1; tauto).
    - apply (K (st_ans c)); auto. destruct Hm as (c' & _ & B). left. eauto.
    - destruct (acmp a (new_at m 0)) as [[]|] eqn:E.
      + apply K1. tauto.
      + tauto.
      + apply (K (st_ref m v)); auto. eapply d_cmp_new; eauto. tauto.
    - destruct Hm as (Hm & (q' & Hb & P) & Hv). destruct (acmp a a0) as [[]|] eqn:E.
      + apply K1, Hv.
      + tauto.
      + apply (K (st_put m a0 v)); [simpl; eauto 7|].
        exact (d_cmp _ _ _ _ A Ha Hb P E).
  Qed.
  Lemma d_look a q m : dv a (at_ u q) → dm m → match look m a with
    | Known v => dv v (vals (s_deref q)) | Wait s => ds s (vals (s_deref q))
    | Wrong => True end.
  Proof. intros H Hm. destruct a; simpl; auto; eapply d_walk; eauto. Qed.
  Lemma d_next m m1 : dm m → next m = Some m1 → dm m1.
  Proof.
    induction m using st_ind1; simpl; try discriminate; try tauto.
    intros H E. injection E as <-. tauto.
  Qed.
  Lemma d_resume m : dm m → base u c_others →
    dv (fst (resume m)) (vals (s_ans c_others)).
  Proof.
    intros H B. unfold resume. destruct (next m) as [m1|]; simpl.
    - exists []. auto.
    - exists c_others. auto.
  Qed.
  Lemma d_resume_st m : dm m → base u c_others → dm (snd (resume m)).
  Proof.
    intros H B. unfold resume. destruct (next m) as [m1|] eqn:E; simpl.
    - eapply d_next; eauto.
    - exists c_others. auto.
  Qed.
  (** A larger set of atoms also describes the result. *)
  Lemma good_sub S S' x : sub S S' → good S x → good S' x.
  Proof. intros H [H1 H2]. split; auto. eapply dv_sub; eauto. Qed.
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
  Context (Hen : ∀ Φ σ m e, go u e → de u Φ [] σ (at_ u (p_env (lab e))) →
    dm u Φ [] m → leaves (good u Φ (at_ u (p_out (lab e)))) (en σ m (den (er e)))).
  Context (Hlk : ∀ Φ σ m v S S', de u Φ [] σ (at_ u r0) → dm u Φ [] m → dv t Φ [] v S →
    (∀ a, S a → resolve u r0 a S') → leaves (fun v => dv u Φ [] v S') (lk σ m v)).

  (** The rule for the application of a function. *)
  Lemma d_ap Φ f a m γ p q r : enters u γ p q → dv u Φ [] f (at_ u p) →
    dv u Φ [] a (at_ u q) → dm u Φ [] m →
    leaves (fun x => dm u Φ [] (snd x) ∧
      dv u Φ [] (fst x) (vals u r (s_ans (c_call γ p q)))) (Semantics.ap en f a m).
  Proof.
    intros [E1 E2] Hf Ha Hm. destruct f as [σ|s|x b σ|c vs|k]; simpl; auto.
    - pose proof (ds_unk _ _ _ _ _ Hf) as K. split;
        exists (c_call γ p q); simpl; auto 10.
    - destruct Hf as (ℓ & e & [-> ->] & A & Hs). destruct (E1 _ _ A) as (G & S & B).
      rewrite <- (er_inn γ e). eapply leaves_imp; [|apply Hen; [exact G| |exact Hm]].
      + intros y [Hy1 Hy2]. split; auto. eapply dv_sub; [|exact Hy1].
        intros b K. left. eauto.
      + apply de_bd; [exists q; split; [exact Ha|exact B]|].
        eapply de_sub; [|exact Hs]. exact S.
  Qed.

  Context (Φ : nat → place → Prop) (σ0 : nv) (m0 : st).
  Context (Hσ : de u Φ [] σ0 (at_ u r0)) (Hm : dm u Φ [] m0).
  (** The set [S'] has the values of the atoms of [S]. *)
  Local Notation into S S' := (∀ a, S a → resolve u r0 a S').
  Local Lemma into_at p : into (at_ t p) (at_ u p). Proof. intros a. apply L. Qed.
  Local Lemma into_under X S S' : into S S' → into (under X S) (under X S').
  Proof.
    intros H a K. destruct a as [| | | | |s Y]; try exact (H _ K).
    - intros N. exact (H _ (K N)).
    - intros b V. apply under_add, (H _ K b V).
  Qed.
  (** The atoms of a shadow at a place of [t] are at the same place of [u]. *)
  Local Lemma into_sh S S' s : into S S' → S (a_sh s []) → sub (vals u r0 s) S'.
  Proof. intros H K b V. apply under_nil, (H _ K b V). Qed.
  Local Hint Resolve into_at into_under into_sh : core.
  (** Linking keeps the place of each object. *)
  Lemma d_link :
    (∀ c a, mc t Φ [] c a → base t a →
      leaves (fun x => dm u Φ [] (snd x) ∧ dv u Φ [] (fst x) (vals u r0 (s_ans a)))
        (link_comp en lk σ0 m0 c)) ∧
    (∀ s S S', ds t Φ [] s S → into S S' →
      leaves (fun v => dv u Φ [] v S') (link_shdw en lk σ0 m0 s)) ∧
    (∀ σ X S S', add X [] = X → dx t Φ [] σ X S → into S S' →
      leaves (fun σ => dx u Φ [] σ X S') (link_nv en lk σ0 m0 σ)) ∧
    (∀ w p, dw t Φ [] w p → leaves (fun w => dw u Φ [] w p) (link_wvl en lk σ0 m0 w)) ∧
    (∀ v S S', dv t Φ [] v S → into S S' →
      leaves (fun v => dv u Φ [] v S') (link_vl en lk σ0 m0 v)) ∧
    (∀ vs ps, dl t Φ [] vs ps → leaves (fun vs => dl u Φ [] vs ps)
      (link_vls en lk σ0 m0 vs)) ∧
    (∀ m, dm t Φ [] m → leaves (fun m => dm u Φ [] m) (link_st en lk σ0 m0 m)).
  Proof.
    destruct L as (La & Lb & Lp). apply dom_mutind; simpl.
    - intros [| |] H B; tauto.
    - intros s IHs v IHv m IHm [|γ p q|] H B; try tauto. destruct H as (H1 & H2 & H3).
      eapply leaves_bind; [apply (IHs _ _ H1 (into_at p))|]. intros f Hf.
      eapply leaves_bind; [apply (IHv _ _ H2 (into_at q))|]. intros a Ha.
      eapply leaves_bind; [apply (IHm H3)|]. intros m' Hm'.
      apply (d_ap Φ f a m' γ p q r0); auto. exact (Lb _ B).
    - intros m IHm [| |] H B; try tauto. eapply leaves_bind; [apply (IHm H)|].
      intros m' Hm'. simpl. split.
      + apply (d_resume_st u Φ m' Hm' (Lb _ B)).
      + apply (d_resume u Φ r0 m' Hm' (Lb _ B)).
    - intros c _ a H. destruct a; destruct H.
    - intros c IH S S' (a & H1 & H2 & H3) I. eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [_ K]. simpl. eapply dv_sub; [|exact K]. eauto.
    - intros s IH x S S' (q & X & N & H1 & H2) I.
      eapply leaves_bind; [apply (IH _ _ H1 (into_under _ _ _ (into_at q)))|].
      intros v Hv. destruct v; simpl; auto.
      + apply leaves_oret. intros v E. eapply dv_sub; [eapply into_sh; eauto|].
        eapply d_read; eauto.
      + assert (sub (vals u r0 (s_read q x)) S') as F by eauto.
        apply (ds_sub _ _ _ (Read s0 x) _ _ F).
        apply (d_read u Φ r0 x q (nv_sh s0) X (vl_sh (Read s0 x))
          (proj2 (de_sh _ _ _ _ _) Hv) N eq_refl).
    - intros s IH c i S S' (q & H1 & H2) I.
      eapply leaves_bind; [apply (IH _ _ H1 (into_at q))|].
      intros v Hv. assert (sub (vals u r0 (s_fld q c i)) S') as F by eauto.
      destruct v; simpl; auto.
      + exists q. split; auto. apply F. right. split; auto. eapply ds_unk, Hv.
      + destruct (String.eqb_spec c c0) as [->|]; simpl; auto. apply leaves_oret.
        intros v E. destruct Hv as (ps & A & Hl).
        destruct (d_nth _ _ _ _ _ _ Hl E) as (q' & N & D).
        eapply dv_sub; [|exact D]. intros b B. apply F. left. eauto 6.
    - intros m IHm a IHa S S' ((H1 & H2) & q & H3 & H4) I.
      eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHa _ _ H3 (into_at q))|]. intros a' Ha'.
      assert (sub (vals u r0 (s_deref q)) S') as F by eauto.
      unfold dr. pose proof (d_look u Φ r0 _ _ _ Ha' Hm') as K.
      destruct (look m' a'); simpl; auto; [eapply dv_sub|eapply ds_sub]; eauto.
    - intros c IH k S S' ((a & H1 & H2) & H3) I.
      eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. simpl. eapply dv_sub; [|apply (d_new u Φ r0)]; eauto.
    - intros c IH k S S' ((a & H1 & H2) & H3) I.
      eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. simpl. eapply dv_sub; [|apply (d_pick u Φ r0)]; eauto.
    - intros X S S' _ H I. apply (I _ H).
    - intros s IH X S S' N H I.
      eapply leaves_bind; [apply (IH _ _ H (into_under _ _ _ I))|]. intros v Hv.
      apply leaves_oret. intros σ E. rewrite <- N. apply dx_under.
      exact (d_to_nv _ _ _ _ _ Hv E).
    - intros x w IHw σ IHσ X S S' N [H1 H3] I.
      assert (leaves (fun w => ¬ In x X → ∃ q, dw u Φ [] w q ∧ S' (a_bd x q))
        (link_wvl en lk σ0 m0 w)) as K.
      { destruct (in_dec string_dec x X) as [B|B].
        - eapply leaves_imp; [|apply any]. intros w' _ B'. contradiction.
        - destruct (H1 B) as (q & K1 & K2).
          eapply leaves_imp; [|apply (IHw _ K1)]. intros w' Hw' _. exists q.
          split; [exact Hw'|exact (I _ K2)]. }
      eapply leaves_bind; [exact K|]. intros w' Hw'.
      eapply leaves_bind; [apply (IHσ (add X [x]) S S')|]; auto.
      { rewrite <- add_assoc. reflexivity. }
      intros σ' Hσ'. simpl. split; auto.
    - intros v IH p H. eapply leaves_bind; [apply (IH _ _ H (into_at p))|]. simpl. auto.
    - intros v IH p H. set (ℓ := fresh σ0 m0 v).
      set (Φ' := fun ℓ' q => (ℓ' ≠ ℓ ∧ Φ ℓ' q) ∨ (ℓ' = ℓ ∧ q = p)).
      assert (∀ n, n < ℓ → nle Φ Φ' n) as M.
      { intros n Hn ℓ' q Hl HΦ. left. split; auto. lia. }
      assert (sup_nv σ0 < ℓ ∧ sup_st m0 < ℓ ∧ sup_vl v < ℓ) as (F1 & F2 & F3).
      { unfold ℓ, fresh. lia. }
      eapply leaves_bind with (P := fun v => dv u Φ' [] v (at_ u p)).
      + unfold killg. eapply leaves_tmap; [|intros a Ha; exact Ha].
        apply Hlk with (S := at_ t p); [| | |apply into_at].
        * eapply de_mono; [| | | |exact Hσ]; auto with dd.
        * eapply dm_mono; [| | |exact Hm]; auto with dd.
        * apply d_open with (q := p); [right; auto|].
          eapply dv_mono; [| | | |exact H]; auto with dd.
      + intros v' Hv'. simpl. eapply d_close; [| | |exact Hv'].
        * unfold ℓ, fresh. lia.
        * intros q [[X _]|[_ X]]; tauto.
        * intros ℓ' q X [[_ Y]|[Y _]]; tauto.
    - intros [i|ℓ] p H; simpl; auto.
    - intros σ IH S S' H I. eapply leaves_bind; [apply (IH [] _ _ eq_refl H I)|].
      simpl. auto.
    - intros s IH S S' H I. apply (IH _ _ H I).
    - intros x b σ IH S S' (ℓ & e & E & A & H) I.
      eapply leaves_bind; [apply (IH [] _ _ eq_refl H (into_at (p_env ℓ)))|].
      intros σ' Hσ'. simpl. exists ℓ, e. split; [exact E|split; auto]. exact (I _ A).
    - intros c vs IH S S' (ps & A & H) I. eapply leaves_bind; [apply (IH _ H)|].
      intros vs' Hvs'. simpl. exists ps. split; auto. exact (I _ A).
    - intros k S S' H I. exact (I _ H).
    - intros ps H. exact H.
    - intros v IHv vs IHvs [|p ps] H; [tauto|]. destruct H as [H1 H2].
      eapply leaves_bind; [apply (IHv _ _ H1 (into_at p))|]. intros v' Hv'.
      eapply leaves_bind; [apply (IHvs _ H2)|]. intros vs' Hvs'.
      split; [exact Hv'|exact Hvs'].
    - intros ω _. exact I.
    - intros c IH (a & H1 & H2). eapply leaves_bind; [apply (IH _ H1 H2)|].
      intros [v m] [K _]. exact K.
    - intros m IHm v IHv [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHv _ _ H2 (into_at p_cell))|]. intros v' Hv'.
      split; [exact Hm'|exact Hv'].
    - intros m IHm a IHa v IHv (H1 & (q & H2 & P) & H3).
      eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHa _ _ H2 (into_at q))|]. intros a' Ha'.
      eapply leaves_bind; [apply (IHv _ _ H3 (into_at p_cell))|]. intros v' Hv'.
      split; [exact Hm'|split; [exists q; split; [exact Ha'|exact (Lp _ P)]|exact Hv']].
    - intros m IHm H. eapply leaves_bind; [apply (IHm H)|]. intros m' Hm'. exact Hm'.
    - intros m IHm v IHv [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind with (P := fun v => dv u Φ [] v (at_ u p_thr) ∨ main_fn v).
      + destruct H2 as [H2|H2].
        * eapply leaves_imp; [|apply (IHv _ _ H2 (into_at p_thr))]. auto.
        * destruct v as [| |x b []| |]; try contradiction. simpl. auto.
      + intros v' Hv'. split; [exact Hm'|exact Hv'].
    - intros m IHm m1 IHm1 [H1 H2]. eapply leaves_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply leaves_bind; [apply (IHm1 H2)|]. intros m1' Hm1'.
      split; [exact Hm'|exact Hm1'].
  Qed.
End link.

(** Linking keeps the place of each leaf. *)
Lemma d_link_tr en lk t u r0 (L : resolves t u r0)
  (Hen : ∀ Φ σ m e, go u e → de u Φ [] σ (at_ u (p_env (lab e))) → dm u Φ [] m →
    leaves (good u Φ (at_ u (p_out (lab e)))) (en σ m (den (er e))))
  (Hlk : ∀ Φ σ m v S S', de u Φ [] σ (at_ u r0) → dm u Φ [] m → dv t Φ [] v S →
    (∀ a, S a → resolve u r0 a S') → leaves (fun v => dv u Φ [] v S') (lk σ m v))
  Φ σ m r : de u Φ [] σ (at_ u r0) → dm u Φ [] m →
  ∀ T, leaves (good t Φ (at_ t r)) T → leaves (good u Φ (at_ u r)) (link_tr en lk σ m T).
Proof.
  intros Hσ Hm.
  destruct (d_link en lk t u r0 L Hen Hlk Φ σ m Hσ Hm) as (_ & _ & _ & _ & Kv & _ & Km).
  apply leaves_ind; simpl; auto.
  - intros [v m1] [H1 H2]. eapply leaves_bind.
    { apply (Kv _ _ (at_ u r) H1). apply L. }
    intros v' Hv'. eapply leaves_bind; [apply (Km _ H2)|]. intros m' Hm'. split; auto.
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
(** The linking into the denotation of each term of the table [u], at the fuel [n]. *)
Definition runs_at (n : nat) (u : tab) : Prop := ∀ Φ σ m e, go u e →
  de u Φ [] σ (at_ u (p_env (lab e))) → dm u Φ [] m →
    leaves (good u Φ (at_ u (p_out (lab e)))) (linkb n σ m (den (er e))).

Section rules.
Context `{dp : depth}.
(** The statement for each table that obeys the rules. *)
Definition run_ok (n : nat) : Prop := ∀ u, steps u → runs_at n u.

(** A list of places has the length of the list of values. *)
Lemma dl_len t Φ vs : ∀ ps, dl t Φ [] vs ps → List.length ps = vlen vs.
Proof.
  induction vs as [|v vs IH] using vls_ind1; intros [|p ps]; simpl; try tauto.
  intros [_ H]. f_equal. auto.
Qed.

Section denote.
  Context (n : nat) (R : run_ok n) (t : tab) (C : steps t) (B : base t c_init).
  (** The analysis enters [e] in the unknown environment. *)
  Definition starts (e : ltm) : Prop :=
    go t e ∧ at_ t (p_env (lab e)) (a_sh (s_ans c_init) []).
  Local Notation Good p := (good t no (at_ t p)).
  (** The unknown environment and the unknown state are described. *)
  Lemma d_E0 Φ e : starts e → de t Φ [] E0 (at_ t (p_env (lab e))).
  Proof. intros [_ H]. simpl. exists c_init. simpl. auto. Qed.
  Lemma d_M0 Φ : dm t Φ [] M0.
  Proof. simpl. exists c_init. simpl. auto. Qed.
  Lemma here_starts E e : starts E → here t [] E e → starts e.
  Proof. intros [_ H] [G S]. split; auto. apply (S _ H). Qed.
  (** The unknown environment below bindings of the names [X]. *)
  Lemma d_below Φ X E e : starts E → here t X E e →
    de t Φ [] E0 (under X (at_ t (p_env (lab e)))).
  Proof. intros H [_ S]. eapply de_sub; [exact S|]. apply d_E0, H. Qed.
  Lemma d_run Φ m e : starts e → dm t Φ [] m →
    leaves (good t Φ (at_ t (p_out (lab e)))) (linkb n E0 m (fun k => denote k (er e))).
  Proof. intros H Hm. apply (R t C); auto; [apply H|apply d_E0, H]. Qed.

  (** The rules for the variables of a pattern. *)
  Lemma d_bindV E e c xs e' ps vs : starts E → here t xs E e' →
    List.length ps = List.length xs → dl t no [] vs ps →
    (∀ i x, nth_error xs i = Some x →
      at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
      (∀ q, nth_error ps i = Some q → flows t q (p_fld (lab e) c i))) →
    de t no [] (bindV xs vs E0) (at_ t (p_env (lab e'))).
  Proof.
    intros St Hh Hl D H. pose proof (dl_len _ _ _ _ D) as Hv.
    destruct (bindV_fold xs vs E0) as (ws & H1 & -> & H2); [congruence|].
    eapply d_binds; [exact H1|apply (d_E0 no E St)|exact (proj2 Hh)|].
    intros i x w N1 N2. destruct (H2 i w N2) as (v & -> & N3).
    destruct (H i x N1) as [A F].
    destruct (d_nth _ _ _ _ _ _ D N3) as (q & N4 & K). exists (p_fld (lab e) c i).
    split; [|exact A]. simpl. eapply dv_sub; [exact (F q N4)|exact K].
  Qed.
  Lemma d_bindD E e c xs e' s : starts E → here t xs E e' →
    ds t no [] s (at_ t (p_out (lab e))) →
    (∀ i x, nth_error xs i = Some x →
      at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
      gets t (s_fld (p_out (lab e)) c i) (p_fld (lab e) c i)) →
    de t no [] (bindD xs s c 0 E0) (at_ t (p_env (lab e'))).
  Proof.
    intros St Hh D H. destruct (bindD_fold s c xs 0 E0) as (ws & H1 & -> & H2).
    eapply d_binds; [exact H1|apply (d_E0 no E St)|exact (proj2 Hh)|].
    intros i x w N1 N2. rewrite (H2 i w N2). destruct (H i x N1) as [A F].
    exists (p_fld (lab e) c i). split; [|exact A]. simpl. exists (p_out (lab e)).
    split; [exact D|]. apply F. right. split; [eapply ds_unk, D|reflexivity].
  Qed.

  (** The leaves of the denotation are at the place of the term. *)
  Lemma d_denote :
    (∀ e, starts e → leaves (Good (p_out (lab e))) (denote n (er e))) ∧
    (∀ es m, (∀ e, In e (ltms_list es) → starts e) → dm t no [] m →
      leaves (fun x => dl t no [] (fst x) (map (fun e => p_out (lab e)) (ltms_list es)) ∧
        dm t no [] (snd x))
        (denote_list n (ers es) m)) ∧
    (∀ bs E e m, starts E → dm t no [] m →
      (∀ c xs e', In (c, xs, e') (lbrs_list bs) → here t xs E e' ∧
        flows t (p_out (lab e')) (p_out (lab E)) ∧
        ∀ i x, nth_error xs i = Some x →
          at_ t (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ∧
          gets t (s_fld (p_out (lab e)) c i) (p_fld (lab e) c i)) →
      (∀ c vs, dv t no [] (vl_cstr c vs) (at_ t (p_out (lab e))) →
        leaves (Good (p_out (lab E))) (denote_sel n c vs m (erb bs))) ∧
      (∀ s, ds t no [] s (at_ t (p_out (lab e))) →
        Forall (fun b => leaves (Good (p_out (lab E))) (snd b))
          (denote_brs n s m (erb bs)))).
  Proof.
    apply ltm_mutind.
    - intros ℓ x H. pose proof (C _ (proj1 H)) as S. simpl. unfold demand. simpl.
      split; [|apply d_M0]. cbn [fst]. eapply dv_sub; [exact S|].
      apply (d_read t no (p_out ℓ) x (p_env ℓ) E0 [] (vl_sh (Read (Ans Init) x)));
        [|intros []|reflexivity].
      eapply de_sub; [|apply (d_E0 no _ H)]. intros a. apply under_nil.
    - intros ℓ e _ H. pose proof (C _ (proj1 H)) as S. simpl. split; [|apply d_M0].
      simpl. exists ℓ, e. split; [auto|]. split; [exact S|]. apply (d_E0 no _ H).
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [f m1] [Hf Hm1]. eapply leaves_bind;
        [apply d_run; [apply (here_starts _ _ H S2)|exact Hm1]|].
      intros [a m2] [Ha Hm2]. unfold app. eapply leaves_bind.
      + apply (d_ap (linkb n) t) with (r := p_out ℓ);
          [|exact S3|exact Hf|exact Ha|exact Hm2].
        intros Φ σ m e. apply (R t C).
      + intros [v m'] [K1 K2]. assert (Good (p_out ℓ) (v, m')) as G.
        { split; auto. eapply dv_sub; [exact S4|exact K2]. }
        destruct f; try exact G. apply leaves_demand. exact G.
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [v m1] [Hv Hm1]. eapply leaves_bind;
        [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv E)|].
      intros σ Hσ. apply leaves_demand. eapply leaves_imp; [|apply (R t C no)]; auto.
      + intros x. apply good_sub, S4.
      + eapply de_sub; [exact S3|exact Hσ].
    - intros ℓ H. pose proof (C _ (proj1 H)) as S. simpl. split; [exact S|apply d_M0].
    - intros ℓ x e1 IH1 e2 IH2 H.
      destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4 & S5 & S6). cbn [er denote].
      set (Φ := fun (i : nat) q => i = 1 ∧ q = p_out (lab e1)).
      eapply leaves_bind with (P := good t Φ (at_ t (p_out (lab e1)))).
      { unfold killg. eapply leaves_tmap; [|intros a Ha; exact Ha].
        apply (R t C); [apply S1| |apply d_M0]. apply de_bd.
        - exists (p_out (lab e1)). split; [right; split; auto|exact S3].
        - apply (d_below Φ [x] _ _ H S1). }
      intros [v1 m1] [Hv1 Hm1]. simpl in Hv1, Hm1. cbv zeta.
      set (u := wvl_mu (su_vl (cl 1) 0 v1)).
      assert (dw t no [] u (p_out (lab e1))) as Hu.
      { simpl. eapply d_close; [| | |exact Hv1]; [discriminate|intros q [_ X]; exact X|].
        intros i q X [Y _]. tauto. }
      eapply leaves_bind.
      { apply (R t C no _ _ e2); [apply S2| |].
        - apply de_bd; [exists (p_out (lab e1)); auto|]. apply (d_below no [x] _ _ H S2).
        - eapply d_plug; [|discriminate|exact Hu|exact Hm1]. intros i q X. exact X. }
      intros [v2 m2] [Hv2 Hm2]. eapply leaves_bind;
        [apply leaves_oret; intros σ E; exact (d_to_nv _ _ _ _ _ Hv2 E)|].
      intros σ Hσ. apply leaves_demand. split; [|exact Hm2]. cbn [fst]. apply de_bd.
      + exists (p_out (lab e1)). auto.
      + eapply de_sub; [exact S5|exact Hσ].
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
      split; [eapply dv_sub; [exact S3|apply d_new; auto]|]. simpl. split; auto.
      eapply dv_sub; [exact S2|exact Hv].
    - intros ℓ e IH H. destruct (C _ (proj1 H)) as (S1 & S2). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [a m] [Ha Hm].
      pose proof (d_look _ _ (p_out ℓ) _ _ _ Ha Hm) as K. unfold dr.
      cbn [fst snd] in K. destruct (look m a) as [v|s|]; [|cbn [bind]|exact I].
      + split; [eapply dv_sub; [exact S2|exact K]|exact Hm].
      + apply leaves_demand. split; [|exact Hm]. eapply ds_sub; [exact S2|exact K].
    - intros ℓ e1 IH1 e2 IH2 H. destruct (C _ (proj1 H)) as (S1 & S2 & S3 & S4 & S5).
      cbn [er denote]. eapply leaves_bind; [apply IH1, (here_starts _ _ H S1)|].
      intros [a m1] [Ha Hm1]. eapply leaves_bind;
        [apply d_run; [apply (here_starts _ _ H S2)|exact Hm1]|].
      intros [v m2] [Hv Hm2]. eapply leaves_bind; [apply any|]. intros v' _.
      assert (Good (p_out ℓ) (v, st_put m2 a v)) as G.
      { split; [eapply dv_sub; [exact S5|exact Hv]|]. simpl. split; [exact Hm2|].
        split; [exists (p_out (lab e1)); auto|eapply dv_sub; [exact S4|exact Hv]]. }
      destruct (look m2 a); try exact G. apply leaves_demand. exact G.
    - intros ℓ H. pose proof (C _ (proj1 H)) as S. split.
      + eapply dv_sub; [exact S|]. apply (d_pick t no (p_out ℓ) M0 0). apply d_M0.
      + apply d_M0.
    - intros ℓ e IH H. destruct (C _ (proj1 H)) as (S1 & S2 & S3). cbn [er denote].
      eapply leaves_bind; [apply IH, (here_starts _ _ H S1)|]. intros [v m] [Hv Hm].
      split; [exists []; simpl; auto|]. simpl. split; auto. left.
      eapply dv_sub; [exact S2|exact Hv].
    - intros ℓ H. destruct (C _ (proj1 H)) as (S1 & S2). cbn [er denote].
      apply leaves_demand. split; exists c_others; simpl; repeat split; auto;
        try (exists c_init; simpl; auto; fail). apply S2. simpl. auto.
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
      split.
      + intros c0 vs Hv. cbn [erb denote_sel].
        destruct (String.eqb_spec c0 c) as [->|]; [|apply K1, Hv].
        destruct (Nat.eqb_spec (vlen vs) (List.length xs)) as [Hl|]; [|apply K1, Hv].
        cbn [andb].
        eapply leaves_imp; [|apply (R t C no)]; [intros x; apply good_sub, S2|..].
        * apply S1.
        * destruct Hv as (ps & A & D). apply (d_bindV E e c xs e' ps vs HE S1); auto.
          -- rewrite (dl_len t _ _ _ D). exact Hl.
          -- intros i x N. destruct (S3 i x N) as [A' F]. split; auto.
             intros q Nq b K. apply F. left. eauto.
        * exact Hm.
      + intros s Hs. cbn [erb denote_brs]. constructor; [|apply K2, Hs]. cbn [snd].
        eapply leaves_imp; [|apply (R t C no)]; [intros x; apply good_sub, S2|..].
        * apply S1.
        * apply (d_bindD E e c xs e' s HE S1 Hs S3).
        * exact Hm.
  Qed.
End denote.

(** ** The 2 conditions *)

(** The statement for the linking into a value. *)
Lemma lk_ok n t u r0 : resolves t u r0 → (∀ k, k < n → runs_at k u) →
  ∀ Φ σ m v S S', de u Φ [] σ (at_ u r0) → dm u Φ [] m → dv t Φ [] v S →
    (∀ a, S a → resolve u r0 a S') → leaves (fun v => dv u Φ [] v S') (linkv n σ m v).
Proof.
  intros L. induction n as [|n IH]; intros R Φ σ m v S S' Hσ Hm Hv HS.
  - rewrite linkv_0. exact I.
  - rewrite linkv_S.
    refine (proj1
      (proj2 (proj2 (proj2 (proj2 (d_link (linkb n) (linkv n) t u r0 L _ _ Φ σ m
      Hσ Hm))))) v S S' Hv HS).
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
    + apply lk_ok; [apply resolves_largest|]. intros k Hk. apply IH; auto.
    + assert (starts (largest u (p_env (lab e))) e) as St.
      { split; [exact G|]. intros a K. apply under_nil, K. }
      eapply leaves_imp; [|exact (proj1 (d_denote n (IH n (Nat.lt_succ_diag_r n))
        (largest u (p_env (lab e))) (steps_largest _ _ C) I) e St)].
      intros x [H1 H2]. split.
      * eapply dv_mono; [| | | |exact H1]; auto with dd. intros ? ? _ [].
      * eapply dm_mono; [| | |exact H2]; auto with dd. intros ? ? _ [].
Qed.

(** The relation "sound" of the analysis. *)
Definition cge (σ : nv) (σ' : aenv) : Prop :=
  de (fst σ') no [] σ (at_ (fst σ') (snd σ')).
Definition cgm (m : st) (m' : tab) : Prop := dm m' no [] m.
Definition cgt (T : trace (vl * st)) (t : ares) : Prop :=
  leaves (good (fst t) no (at_ (fst t) (snd t))) T.

(** A larger table also describes the leaves. *)
Lemma leaves_good t u r T : incl t u → leaves (good t no (at_ t r)) T →
  leaves (good u no (at_ u r)) T.
Proof.
  intros J. apply leaves_imp. intros x [H1 H2]. split.
  - eapply dv_mono; [exact J| | | |exact H1]; auto with dd. intros a. apply J.
  - eapply dm_mono; eauto with dd.
Qed.
(** The abstract denotation is sound at each fuel. *)
Theorem cfa_den_ok e n : cgt (denote n (er e)) (cfa_den e).
Proof.
  destruct (least_den e) as (G & S & B & C).
  exact (proj1 (d_denote n (run_ok_all n) _ (proj1 C) B) e (conj G S)).
Qed.
(** The abstract linking is sound. *)
Theorem cfa_link_ok : link_sound cge cgm cgt cfa_link.
Proof.
  intros n σ m T σ' m' t' Hσ Hm Ht.
  destruct (least_link σ' m' (fst t')) as (I1 & I2 & L & C).
  apply (d_link_tr (linkb n) (linkv n) (fst t') _ (snd σ') L); auto.
  - intros Φ σ1 m1 e. apply run_ok_all, C.
  - apply lk_ok; auto. intros k _. apply run_ok_all, C.
  - eapply de_mono; [exact I1| | | |exact Hσ]; auto with dd. intros a. apply I1.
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
  - apply h_incl. intros w (G & S & B & C).
    destruct (proj1 C _ G) as (H1 & H2 & H3 & H4).
    assert (incl (fst (cfa_den e1)) w) as I1.
    { apply lfp_incl. split; [apply H1|split; [|auto]]. apply (proj2 H1 _ S). }
    apply lfp_incl. split; [|split; [|split]]; auto.
    apply (resolves_down _ _ (p_env (lab e2))); auto.
    apply (resolves_incl _ (largest w (p_env (lab e2)))); [|apply resolves_largest].
    apply lfp_incl. split; [|split; [|split]]; simpl; auto using obeys_largest.
    intros a K. apply under_nil, K.
  - intros a K w Hw. destruct Hw as (G & S & B & C). apply (proj1 C _ G). apply K.
    split; [|split; [|split]]; auto.
Qed.

(** ** The result of the interpreter *)

(** The place [p] has the constructor, the function or the kind of the value [r]. *)
Definition covers (t : tab) (p : place) (r : rvl) : Prop :=
  match r with
  | r_exp rnil => at_ t p a_mt | r_exp (rcons x _ _) => ∃ q, at_ t p (a_bd x q)
  | r_clos x e _ => ∃ ℓ e', (x = par (pt ℓ) ∧ den e = den (er e')) ∧
      at_ t p (a_clos ℓ e')
  | r_cstr c _ => ∃ ps, at_ t p (a_con c ps) | r_ad _ => at_ t p a_ad
  end.
(** A described value gives the kind of the value that it stands for, or the place is
    unknown. In the closed world it gives the kind. *)
Lemma dv_covers J W t Φ v r p : Rv J W v r → dv t Φ [] v (at_ t p) →
  covers t p r ∨ (unk t p ∧ W ≠ None).
Proof.
  intros H D. destruct H as [σ ρ H|s r H|x e σ ρ H|c vs rs H|k]; simpl in *.
  - destruct H as [|s ρ H|x w w' σ ρ H1 H2]; simpl in *; auto.
    + right. split; [eapply ds_unk, de_sh, D|]. intros ->. eapply (R_empty J), H.
    + destruct D as [(q & _ & D) _]; [intros []|]. eauto.
  - right. split; [eapply ds_unk, D|]. intros ->. eapply (R_empty J), H.
  - destruct D as (ℓ & e' & E & A & _). eauto.
  - destruct D as (ps & A & _). eauto.
  - auto.
Qed.
(** Each variable of a described environment is in the set, and its place has its kind. *)
Lemma de_covers J σ ρ t Φ S : Re J None σ ρ → de t Φ [] σ S →
  ∀ x v, rread x ρ = Some v → ∃ q, S (a_bd x q) ∧ covers t q v.
Proof.
  intros R D x v. assert (¬ In x []) as N0 by (intros []). revert D N0.
  unfold de. generalize (@nil var).
  induction R as [|s ρ Hs|y w w' σ ρ Hw Hσ IH]; intros X D N0; simpl.
  - discriminate.
  - destruct (proj1 (proj2 (R_empty J)) _ _ Hs).
  - destruct D as [D1 D2]. destruct (String.eqb_spec x y) as [->|N].
    + destruct (D1 N0) as (q & D3 & A). intros E.
      destruct (R_force J None I w w' v Hw E) as (v' & E1 & E2). exists q.
      split; auto. assert (dv t Φ [] v' (at_ t q)) as D4.
      { destruct w; simpl in E1; try discriminate; injection E1 as <-; [exact D3|].
        apply d_unroll, D3. }
      destruct (dv_covers J None t Φ v' v q E2 D4) as [K|[_ K]]; [exact K|congruence].
    + apply (IH (add X [y]) D2). rewrite in_add. simpl. intros [|[|[]]]; auto.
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
End rules.
