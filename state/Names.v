(** * Names and indices

    This file defines the well-formed values and proves the laws of the
    operations on anchors. The later files use these laws to compare 2 values
    with different names.

    ** Main definitions

    - [good]: a body that is the denotation of a term.
    - [wf_vl Q k v]: each body of [v] is good, and each name of [v] is in [Q].
      An index of [v] is below [k], or a recursive value of [v] binds it.
    - [rwf Q k v]: the same condition for a value of the interpreter.
    - [anyl]: the set of all names.

    ** Main results

    Each result has 1 lemma for each type. The suffix of the lemma is the
    type.

    - [wf_mono], [wf_sup], [wf_lt]: change the set of names.
    - [su_su]: 2 replacements are 1 replacement.
    - [su_ext]: 2 functions that agree on the anchors of a value give the same
      value.
    - [su_id]: a function that keeps the anchors of a value keeps the value.
    - [wf_su], [wf_su_inv]: a replacement keeps and reflects well-formed
      values.

    ** Tactics

    - [sp]: split each conjunction.
    - [beq]: do a case analysis on each comparison of 2 numbers. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference.

(** ** Well-formed values *)

(** The body [b] is the denotation of a term. *)
Definition good (b : body) : Prop := ∃ e, b = den e.

(** The anchor [a] is an index below [k] or a name in [Q]. *)
Definition ok (Q : loc → Prop) (k : nat) (a : anc) : Prop :=
  match a with
  | B i => i < k | F ℓ => Q ℓ
  end.

(** Well-formed values of the semantics, for each type. *)
Fixpoint wf_comp (Q : loc → Prop) (k : nat) (c : comp) : Prop :=
  match c with
  | Init => True | Call s v m => wf_shdw Q k s ∧ wf_vl Q k v ∧ wf_st Q k m
  | Others m => wf_st Q k m | Turn c => wf_comp Q k c
  end
with wf_shdw Q k s :=
  match s with
  | Ans c => wf_comp Q k c | Read s _ => wf_shdw Q k s | Dstr s _ _ => wf_shdw Q k s
  | Deref m a => wf_st Q k m ∧ wf_vl Q k a | New c _ => wf_comp Q k c
  | Pick c _ => wf_comp Q k c
  end
with wf_nv Q k σ :=
  match σ with
  | nv_mt => True | nv_sh s => wf_shdw Q k s | nv_bd _ w σ => wf_wvl Q k w ∧ wf_nv Q k σ
  end
with wf_wvl Q k w :=
  match w with
  | wvl_v v => wf_vl Q k v | wvl_mu v => wf_vl Q (S k) v | wvl_an a => ok Q k a
  end
with wf_vl Q k v :=
  match v with
  | vl_exp σ => wf_nv Q k σ | vl_sh s => wf_shdw Q k s
  | vl_clos _ b σ => good b ∧ wf_nv Q k σ | vl_cstr _ vs => wf_vls Q k vs
  | vl_ad _ => True
  end
with wf_vls Q k vs :=
  match vs with
  | vnil => True | vcons v vs => wf_vl Q k v ∧ wf_vls Q k vs
  end
with wf_st Q k m :=
  match m with
  | st_mt _ => True | st_ans c => wf_comp Q k c | st_ref m v => wf_st Q k m ∧ wf_vl Q k v
  | st_put m a v => wf_st Q k m ∧ wf_vl Q k a ∧ wf_vl Q k v | st_flip m => wf_st Q k m
  | st_fork m v => wf_st Q k m ∧ wf_vl Q k v | st_next m m1 => wf_st Q k m ∧ wf_st Q k m1
  end.

(** Well-formed values of the interpreter, for each type. *)
Fixpoint rwf (Q : loc → Prop) (k : nat) (v : rvl) : Prop :=
  match v with
  | r_exp ρ => rwf_env Q k ρ | r_clos _ _ ρ => rwf_env Q k ρ
  | r_cstr _ vs => rwf_vls Q k vs | r_ad _ => True
  end
with rwf_env Q k ρ :=
  match ρ with
  | rnil => True | rcons _ w ρ => rwf_w Q k w ∧ rwf_env Q k ρ
  end
with rwf_w Q k w :=
  match w with
  | rw_v v => rwf Q k v | rw_mu v => rwf Q (S k) v | rw_an a => ok Q k a
  end
with rwf_vls Q k vs :=
  match vs with
  | rvnil => True | rvcons v vs => rwf Q k v ∧ rwf_vls Q k vs
  end.

(** Each value of the state is well formed. *)
Fixpoint rwf_st (Q : loc → Prop) (μ : rst) : Prop :=
  match μ with
  | mk cs _ _ fs μ1 => Forall (rwf Q 0) cs ∧ Forall (rwf Q 0) fs ∧
      match μ1 with Some μ1 => rwf_st Q μ1 | None => True end
  end.

(** The set of all names. *)
Definition anyl (_ : loc) : Prop := True.
Global Hint Extern 0 (anyl _) => exact I : core.

(** Split each conjunction in the hypotheses and in the goal. *)
Ltac sp := repeat match goal with H : _ ∧ _ |- _ => destruct H | |- _ ∧ _ => split end.

(** Do a case analysis on each comparison of 2 numbers. *)
Ltac beq := repeat match goal with
  | |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b); try subst
  | H : context [Nat.eqb ?a ?b] |- _ => destruct (Nat.eqb_spec a b); try subst end.

(** ** The semantic domain *)
Create HintDb nm.

(** Close a goal with an induction hypothesis. *)
Ltac ihs := repeat match goal with IH : ∀ _, _
  |- _ => progress (try (eapply IH; eauto; lia)) end.

(** The first steps of a mutual induction. *)
Ltac mut := simpl; intros; sp; auto; try (f_equal; eauto; fail); eauto.

(** A conjunction with 1 property for each type of the domain. *)
Notation "'all7' P1 P2 P3 P4 P5 P6 P7" :=
  ((∀ c : comp, P1 c) ∧ (∀ s : shdw, P2 s) ∧ (∀ σ : nv, P3 σ) ∧ (∀ w : wvl, P4 w) ∧
  (∀ v : vl, P5 v) ∧ (∀ vs : vls, P6 vs) ∧ (∀ m : st, P7 m))
  (at level 10, P1 at level 9, P2 at level 9, P3 at level 9, P4 at level 9, P5 at level 9,
    P6 at level 9, P7 at level 9, only parsing).

(** A larger set of names and more indices keep a value well formed. *)
Lemma wf_mono_all (Q Q' : loc → Prop) (HQ : ∀ ℓ, Q ℓ → Q' ℓ) :
  all7 (fun X => ∀ k k', wf_comp Q k X → k ≤ k' → wf_comp Q' k' X)
    (fun X => ∀ k k', wf_shdw Q k X → k ≤ k' → wf_shdw Q' k' X)
    (fun X => ∀ k k', wf_nv Q k X → k ≤ k' → wf_nv Q' k' X)
      (fun X => ∀ k k', wf_wvl Q k X → k ≤ k' → wf_wvl Q' k' X)
    (fun X => ∀ k k', wf_vl Q k X → k ≤ k' → wf_vl Q' k' X)
      (fun X => ∀ k k', wf_vls Q k X → k ≤ k' → wf_vls Q' k' X)
    (fun X => ∀ k k', wf_st Q k X → k ≤ k' → wf_st Q' k' X).
Proof.
  apply dom_mutind; mut. - eapply H; eauto; lia. - destruct a; simpl in *; [lia|auto].
Qed.

(** Each name of a value is at most the largest name of the value. *)
Lemma wf_sup_all (Q : loc → Prop) :
  all7 (fun X => ∀ k n, wf_comp Q k X → sup_comp X ≤ n →
    wf_comp (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X) (fun X => ∀ k n, wf_shdw Q k X → sup_shdw X ≤ n →
    wf_shdw (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X)
    (fun X => ∀ k n, wf_nv Q k X → sup_nv X ≤ n → wf_nv (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X)
      (fun X => ∀ k n, wf_wvl Q k X → sup_wvl X ≤ n → wf_wvl (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X)
    (fun X => ∀ k n, wf_vl Q k X → sup_vl X ≤ n → wf_vl (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X)
      (fun X => ∀ k n, wf_vls Q k X → sup_vls X ≤ n → wf_vls (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X)
    (fun X => ∀ k n, wf_st Q k X → sup_st X ≤ n → wf_st (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X).
Proof.
  apply dom_mutind; simpl; intros; sp; auto;
    try (match goal with IH : ∀ k n, _ → ?f ?X ≤ n → _ |- _ ?k ?X => apply IH; auto;
      lia end).
  destruct a; simpl in *; auto.
Qed.

(** 2 replacements are 1 replacement. *)
Lemma su_su_all (g1 g2 : nat → anc → wvl) :
  all7 (fun X =>
    ∀ k, su_comp g2 k (su_comp g1 k X) = su_comp (fun k a => su_wvl g2 k (g1 k a)) k X)
    (fun X => ∀ k, su_shdw g2 k (su_shdw g1 k X) = su_shdw (fun k a =>
    su_wvl g2 k (g1 k a)) k X)
    (fun X => ∀ k, su_nv g2 k (su_nv g1 k X) = su_nv (fun k a => su_wvl g2 k (g1 k a)) k
      X) (fun X =>
      ∀ k, su_wvl g2 k (su_wvl g1 k X) = su_wvl (fun k a => su_wvl g2 k (g1 k a)) k X)
    (fun X => ∀ k, su_vl g2 k (su_vl g1 k X) = su_vl (fun k a => su_wvl g2 k (g1 k a)) k
      X) (fun X =>
      ∀ k, su_vls g2 k (su_vls g1 k X) = su_vls (fun k a => su_wvl g2 k (g1 k a)) k X)
    (fun X => ∀ k, su_st g2 k (su_st g1 k X) = su_st (fun k a => su_wvl g2 k (g1 k a)) k
      X).
Proof. apply dom_mutind; simpl; intros; f_equal; auto. Qed.
(** 2 functions that agree on the anchors of a value give the same value. [i]
    counts the open indices, and [j] and [j'] are the start depths. *)
Lemma su_ext_all (Q : loc → Prop) (g g' : nat → anc → wvl) i j j'
  (E : ∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) :
  all7 (fun X => ∀ k, wf_comp Q (k + i) X → su_comp g (k + j) X = su_comp g' (k + j') X)
    (fun X => ∀ k, wf_shdw Q (k + i) X → su_shdw g (k + j) X = su_shdw g' (k + j') X)
    (fun X => ∀ k, wf_nv Q (k + i) X → su_nv g (k + j) X = su_nv g' (k + j') X)
    (fun X => ∀ k, wf_wvl Q (k + i) X → su_wvl g (k + j) X = su_wvl g' (k + j') X)
    (fun X => ∀ k, wf_vl Q (k + i) X → su_vl g (k + j) X = su_vl g' (k + j') X)
    (fun X => ∀ k, wf_vls Q (k + i) X → su_vls g (k + j) X = su_vls g' (k + j') X)
    (fun X => ∀ k, wf_st Q (k + i) X → su_st g (k + j) X = su_st g' (k + j') X).
Proof.
  apply dom_mutind; simpl; intros; sp; auto; f_equal; auto. apply (H (S k)); auto.
Qed.

(** The function that keeps each anchor keeps each value. *)
Lemma su_an_all :
  all7 (fun X => ∀ k, su_comp (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_shdw (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_nv (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_wvl (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_vl (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_vls (fun _ a => wvl_an a) k X = X)
    (fun X => ∀ k, su_st (fun _ a => wvl_an a) k X = X).
Proof. apply dom_mutind; simpl; intros; f_equal; auto. Qed.
(** A replacement keeps a value well formed when it does so for each anchor. *)
Lemma wf_su_all (Q Q' : loc → Prop) (g : nat → anc → wvl) i j d
  (E : ∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) :
  all7 (fun X => ∀ k, wf_comp Q (k + i) X → wf_comp Q' (k + j) (su_comp g (k + d) X))
    (fun X => ∀ k, wf_shdw Q (k + i) X → wf_shdw Q' (k + j) (su_shdw g (k + d) X))
    (fun X => ∀ k, wf_nv Q (k + i) X → wf_nv Q' (k + j) (su_nv g (k + d) X))
    (fun X => ∀ k, wf_wvl Q (k + i) X → wf_wvl Q' (k + j) (su_wvl g (k + d) X))
    (fun X => ∀ k, wf_vl Q (k + i) X → wf_vl Q' (k + j) (su_vl g (k + d) X))
    (fun X => ∀ k, wf_vls Q (k + i) X → wf_vls Q' (k + j) (su_vls g (k + d) X))
    (fun X => ∀ k, wf_st Q (k + i) X → wf_st Q' (k + j) (su_st g (k + d) X)).
Proof. apply dom_mutind; simpl; intros; sp; auto. apply (H (S k)); auto. Qed.
(** A value is well formed when its replacement is well formed, if this holds
    for each anchor. *)
Lemma wf_su_inv_all (Q Q' : loc → Prop) (g : nat → anc → wvl) i j d
  (E : ∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) :
  all7 (fun X => ∀ k, wf_comp Q' (k + j) (su_comp g (k + d) X) → wf_comp Q (k + i) X)
    (fun X => ∀ k, wf_shdw Q' (k + j) (su_shdw g (k + d) X) → wf_shdw Q (k + i) X)
    (fun X => ∀ k, wf_nv Q' (k + j) (su_nv g (k + d) X) → wf_nv Q (k + i) X)
    (fun X => ∀ k, wf_wvl Q' (k + j) (su_wvl g (k + d) X) → wf_wvl Q (k + i) X)
    (fun X => ∀ k, wf_vl Q' (k + j) (su_vl g (k + d) X) → wf_vl Q (k + i) X)
    (fun X => ∀ k, wf_vls Q' (k + j) (su_vls g (k + d) X) → wf_vls Q (k + i) X)
    (fun X => ∀ k, wf_st Q' (k + j) (su_st g (k + d) X) → wf_st Q (k + i) X).
Proof. apply dom_mutind; simpl; intros; sp; eauto. apply (H (S k)); auto. Qed.
(** The laws for each type. *)
Lemma wf_mono_comp Q Q' k X : wf_comp Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_comp Q' k X.
Proof. intros H HQ. exact ((proj1 (wf_mono_all Q Q' HQ)) X k k H (le_n k)). Qed.
Lemma wf_sup_comp Q k X n : wf_comp Q k X → sup_comp X ≤ n →
  wf_comp (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (wf_sup_all Q)) X). Qed.
Lemma su_su_comp g1 g2 k X : su_comp g2 k (su_comp g1 k X) = su_comp
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (su_su_all g1 g2)) X). Qed.
Lemma su_ext_comp Q g g' i j j' X : wf_comp Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_comp g j X = su_comp g' j' X.
Proof. intros H E. exact ((proj1 (su_ext_all Q g g' i j j' E)) X 0 H). Qed.
Lemma su_id_comp Q g i j X : wf_comp Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_comp g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 su_an_all) X 0) at 2.
  eapply su_ext_comp with (j' := 0); eauto.
Qed.
Lemma wf_su_comp Q Q' g i j d X : wf_comp Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) →
  wf_comp Q' j (su_comp g d X).
Proof. intros H E. exact ((proj1 (wf_su_all Q Q' g i j d E)) X 0 H). Qed.
Lemma wf_su_inv_comp Q Q' g i j d X : wf_comp Q' j (su_comp g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_comp Q i X.
Proof. intros H E. exact ((proj1 (wf_su_inv_all Q Q' g i j d E)) X 0 H). Qed.
Lemma wf_mono_shdw Q Q' k X : wf_shdw Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_shdw Q' k X.
Proof. intros H HQ. exact ((proj1 (proj2 (wf_mono_all Q Q' HQ))) X k k H (le_n k)). Qed.
Lemma wf_sup_shdw Q k X n : wf_shdw Q k X → sup_shdw X ≤ n →
  wf_shdw (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (wf_sup_all Q))) X). Qed.
Lemma su_su_shdw g1 g2 k X : su_shdw g2 k (su_shdw g1 k X) = su_shdw
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (su_su_all g1 g2))) X). Qed.
Lemma su_ext_shdw Q g g' i j j' X : wf_shdw Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_shdw g j X = su_shdw g' j' X.
Proof. intros H E. exact ((proj1 (proj2 (su_ext_all Q g g' i j j' E))) X 0 H). Qed.
Lemma su_id_shdw Q g i j X : wf_shdw Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_shdw g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 su_an_all)) X 0) at 2.
  eapply su_ext_shdw with (j' := 0); eauto.
Qed.
Lemma wf_su_shdw Q Q' g i j d X : wf_shdw Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) →
  wf_shdw Q' j (su_shdw g d X).
Proof. intros H E. exact ((proj1 (proj2 (wf_su_all Q Q' g i j d E))) X 0 H). Qed.
Lemma wf_su_inv_shdw Q Q' g i j d X : wf_shdw Q' j (su_shdw g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_shdw Q i X.
Proof. intros H E. exact ((proj1 (proj2 (wf_su_inv_all Q Q' g i j d E))) X 0 H). Qed.
Lemma wf_mono_nv Q Q' k X : wf_nv Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_nv Q' k X.
Proof.
  intros H HQ. exact ((proj1 (proj2 (proj2 (wf_mono_all Q Q' HQ)))) X k k H (le_n k)).
Qed.
Lemma wf_sup_nv Q k X n : wf_nv Q k X → sup_nv X ≤ n → wf_nv (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (proj2 (wf_sup_all Q)))) X). Qed.
Lemma su_su_nv g1 g2 k X : su_nv g2 k (su_nv g1 k X) = su_nv
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (proj2 (su_su_all g1 g2)))) X). Qed.
Lemma su_ext_nv Q g g' i j j' X : wf_nv Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_nv g j X = su_nv g' j' X.
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (su_ext_all Q g g' i j j' E)))) X 0 H).
Qed.
Lemma su_id_nv Q g i j X : wf_nv Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_nv g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 (proj2 su_an_all))) X 0) at 2.
  eapply su_ext_nv with (j' := 0); eauto.
Qed.
Lemma wf_su_nv Q Q' g i j d X : wf_nv Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) → wf_nv Q' j (su_nv g d X).
Proof. intros H E. exact ((proj1 (proj2 (proj2 (wf_su_all Q Q' g i j d E)))) X 0 H). Qed.
Lemma wf_su_inv_nv Q Q' g i j d X : wf_nv Q' j (su_nv g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_nv Q i X.
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (wf_su_inv_all Q Q' g i j d E)))) X 0 H).
Qed.
Lemma wf_mono_wvl Q Q' k X : wf_wvl Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_wvl Q' k X.
Proof.
  intros H HQ.
  exact ((proj1 (proj2 (proj2 (proj2 (wf_mono_all Q Q' HQ))))) X k k H (le_n k)).
Qed.
Lemma wf_sup_wvl Q k X n : wf_wvl Q k X → sup_wvl X ≤ n →
  wf_wvl (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (wf_sup_all Q))))) X). Qed.
Lemma su_su_wvl g1 g2 k X : su_wvl g2 k (su_wvl g1 k X) = su_wvl
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (su_su_all g1 g2))))) X). Qed.
Lemma su_ext_wvl Q g g' i j j' X : wf_wvl Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_wvl g j X = su_wvl g' j' X.
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (proj2 (su_ext_all Q g g' i j j' E))))) X 0 H).
Qed.
Lemma su_id_wvl Q g i j X : wf_wvl Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_wvl g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 (proj2 (proj2 su_an_all)))) X 0) at 2.
  eapply su_ext_wvl with (j' := 0); eauto.
Qed.
Lemma wf_su_wvl Q Q' g i j d X : wf_wvl Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) → wf_wvl Q' j (su_wvl g d X).
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (proj2 (wf_su_all Q Q' g i j d E))))) X 0 H).
Qed.
Lemma wf_su_inv_wvl Q Q' g i j d X : wf_wvl Q' j (su_wvl g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_wvl Q i X.
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (wf_su_inv_all Q Q' g i j d E))))) X 0 H).
Qed.
Lemma wf_mono_vl Q Q' k X : wf_vl Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_vl Q' k X.
Proof.
  intros H HQ.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (wf_mono_all Q Q' HQ)))))) X k k H (le_n k)).
Qed.
Lemma wf_sup_vl Q k X n : wf_vl Q k X → sup_vl X ≤ n → wf_vl (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (wf_sup_all Q)))))) X). Qed.
Lemma su_su_vl g1 g2 k X : su_vl g2 k (su_vl g1 k X) = su_vl
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (su_su_all g1 g2)))))) X). Qed.
Lemma su_ext_vl Q g g' i j j' X : wf_vl Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_vl g j X = su_vl g' j' X.
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (su_ext_all Q g g' i j j' E)))))) X 0 H).
Qed.
Lemma su_id_vl Q g i j X : wf_vl Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_vl g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 (proj2 (proj2 (proj2 su_an_all))))) X 0) at 2.
  eapply su_ext_vl with (j' := 0); eauto.
Qed.
Lemma wf_su_vl Q Q' g i j d X : wf_vl Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) → wf_vl Q' j (su_vl g d X).
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (wf_su_all Q Q' g i j d E)))))) X 0 H).
Qed.
Lemma wf_su_inv_vl Q Q' g i j d X : wf_vl Q' j (su_vl g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_vl Q i X.
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (wf_su_inv_all Q Q' g i j d E)))))) X 0 H).
Qed.
Lemma wf_mono_vls Q Q' k X : wf_vls Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_vls Q' k X.
Proof.
  intros H HQ.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_mono_all Q Q' HQ))))))) X k k H
    (le_n k)).
Qed.
Lemma wf_sup_vls Q k X n : wf_vls Q k X → sup_vls X ≤ n →
  wf_vls (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_sup_all Q))))))) X). Qed.
Lemma su_su_vls g1 g2 k X : su_vls g2 k (su_vls g1 k X) = su_vls
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (su_su_all g1 g2))))))) X). Qed.
Lemma su_ext_vls Q g g' i j j' X : wf_vls Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_vls g j X = su_vls g' j' X.
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (su_ext_all Q g g' i j j' E))))))) X 0
    H).
Qed.
Lemma su_id_vls Q g i j X : wf_vls Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_vls g j X = X.
Proof.
  intros H E.
  rewrite <- ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 su_an_all)))))) X 0) at 2.
  eapply su_ext_vls with (j' := 0); eauto.
Qed.
Lemma wf_su_vls Q Q' g i j d X : wf_vls Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) → wf_vls Q' j (su_vls g d X).
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_su_all Q Q' g i j d E))))))) X 0
    H).
Qed.
Lemma wf_su_inv_vls Q Q' g i j d X : wf_vls Q' j (su_vls g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_vls Q i X.
Proof.
  intros H E.
  exact ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_su_inv_all Q Q' g i j d E))))))) X
    0 H).
Qed.
Lemma wf_mono_st Q Q' k X : wf_st Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → wf_st Q' k X.
Proof.
  intros H HQ.
  exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_mono_all Q Q' HQ))))))) X k k H
    (le_n k)).
Qed.
Lemma wf_sup_st Q k X n : wf_st Q k X → sup_st X ≤ n → wf_st (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_sup_all Q))))))) X). Qed.
Lemma su_su_st g1 g2 k X : su_st g2 k (su_st g1 k X) = su_st
  (fun k a => su_wvl g2 k (g1 k a)) k X.
Proof. apply ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (su_su_all g1 g2))))))) X). Qed.
Lemma su_ext_st Q g g' i j j' X : wf_st Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → su_st g j X = su_st g' j' X.
Proof.
  intros H E.
  exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (su_ext_all Q g g' i j j' E))))))) X 0
    H).
Qed.
Lemma su_id_st Q g i j X : wf_st Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = wvl_an a) → su_st g j X = X.
Proof.
  intros H E.
  rewrite <- ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 su_an_all)))))) X 0) at 2.
  eapply su_ext_st with (j' := 0); eauto.
Qed.
Lemma wf_su_st Q Q' g i j d X : wf_st Q i X →
  (∀ k a, ok Q (k + i) a → wf_wvl Q' (k + j) (g (k + d) a)) → wf_st Q' j (su_st g d X).
Proof.
  intros H E.
  exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_su_all Q Q' g i j d E))))))) X 0
    H).
Qed.
Lemma wf_su_inv_st Q Q' g i j d X : wf_st Q' j (su_st g d X) →
  (∀ k a, wf_wvl Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → wf_st Q i X.
Proof.
  intros H E.
  exact ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_su_inv_all Q Q' g i j d E))))))) X
    0 H).
Qed.

(** Add the condition that a name is below the bound. *)
Lemma wf_drop_all Q :
  (∀ X : comp, ∀ k k', wf_comp Q k X → wf_comp anyl k' X → wf_comp Q k' X) ∧
  (∀ X : shdw, ∀ k k', wf_shdw Q k X → wf_shdw anyl k' X → wf_shdw Q k' X) ∧
  (∀ X : nv, ∀ k k', wf_nv Q k X → wf_nv anyl k' X → wf_nv Q k' X) ∧
  (∀ X : wvl, ∀ k k', wf_wvl Q k X → wf_wvl anyl k' X → wf_wvl Q k' X) ∧
  (∀ X : vl, ∀ k k', wf_vl Q k X → wf_vl anyl k' X → wf_vl Q k' X) ∧
  (∀ X : vls, ∀ k k', wf_vls Q k X → wf_vls anyl k' X → wf_vls Q k' X) ∧
  (∀ X : st, ∀ k k', wf_st Q k X → wf_st anyl k' X → wf_st Q k' X).
Proof. apply dom_mutind; simpl; intros; sp; eauto. destruct a; simpl in *; auto. Qed.

(** ** The domain of the interpreter *)

(** The same laws for the values of the interpreter. *)
Lemma rwf_mono_all (Q Q' : loc → Prop) (HQ : ∀ ℓ, Q ℓ → Q' ℓ) :
  (∀ X : rvl, ∀ k k', rwf Q k X → k ≤ k' → rwf Q' k' X) ∧
  (∀ X : renv, ∀ k k', rwf_env Q k X → k ≤ k' → rwf_env Q' k' X) ∧
  (∀ X : rwvl, ∀ k k', rwf_w Q k X → k ≤ k' → rwf_w Q' k' X) ∧
  (∀ X : rvls, ∀ k k', rwf_vls Q k X → k ≤ k' → rwf_vls Q' k' X).
Proof.
  apply rvl_mutind; mut. - eapply H; eauto; lia. - destruct a; simpl in *; [lia|auto].
Qed.
Lemma rwf_sup_all (Q : loc → Prop) :
  (∀ X : rvl, ∀ k n, rwf Q k X → rsup X ≤ n → rwf (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X) ∧
  (∀ X : renv, ∀ k n, rwf_env Q k X → rsup_env X ≤ n →
    rwf_env (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X) ∧
  (∀ X : rwvl, ∀ k n, rwf_w Q k X → rsup_w X ≤ n → rwf_w (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X) ∧
  (∀ X : rvls, ∀ k n, rwf_vls Q k X → rsup_vls X ≤ n →
    rwf_vls (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X).
Proof.
  apply rvl_mutind; simpl; intros; sp; auto;
    try (match goal with IH : ∀ k n, _ → ?f ?X ≤ n → _ |- _ ?k ?X => apply IH; auto;
      lia end).
  destruct a; simpl in *; auto.
Qed.
Lemma rsu_su_all (g1 g2 : nat → anc → rwvl) :
  (∀ X : rvl, ∀ k, rsu g2 k (rsu g1 k X) = rsu (fun k a => rsu_w g2 k (g1 k a)) k X) ∧
  (∀ X : renv, ∀ k, rsu_env g2 k (rsu_env g1 k X) = rsu_env (fun k a =>
    rsu_w g2 k (g1 k a)) k X) ∧
  (∀ X : rwvl, ∀ k, rsu_w g2 k (rsu_w g1 k X) = rsu_w (fun k a => rsu_w g2 k (g1 k a)) k
    X) ∧
  (∀ X : rvls, ∀ k, rsu_vls g2 k (rsu_vls g1 k X) = rsu_vls (fun k a =>
    rsu_w g2 k (g1 k a)) k X).
Proof. apply rvl_mutind; simpl; intros; f_equal; auto. Qed.
Lemma rsu_ext_all (Q : loc → Prop) (g g' : nat → anc → rwvl) i j j'
  (E : ∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) :
  (∀ X : rvl, ∀ k, rwf Q (k + i) X → rsu g (k + j) X = rsu g' (k + j') X) ∧
  (∀ X : renv, ∀ k, rwf_env Q (k + i) X → rsu_env g (k + j) X = rsu_env g' (k + j') X) ∧
  (∀ X : rwvl, ∀ k, rwf_w Q (k + i) X → rsu_w g (k + j) X = rsu_w g' (k + j') X) ∧
  (∀ X : rvls, ∀ k, rwf_vls Q (k + i) X → rsu_vls g (k + j) X = rsu_vls g' (k + j') X).
Proof.
  apply rvl_mutind; simpl; intros; sp; auto; f_equal; auto. apply (H (S k)); auto.
Qed.
Lemma rsu_an_all :
  (∀ X : rvl, ∀ k, rsu (fun _ a => rw_an a) k X = X) ∧
  (∀ X : renv, ∀ k, rsu_env (fun _ a => rw_an a) k X = X) ∧
  (∀ X : rwvl, ∀ k, rsu_w (fun _ a => rw_an a) k X = X) ∧
  (∀ X : rvls, ∀ k, rsu_vls (fun _ a => rw_an a) k X = X).
Proof. apply rvl_mutind; simpl; intros; f_equal; auto. Qed.
Lemma rwf_su_all (Q Q' : loc → Prop) (g : nat → anc → rwvl) i j d
  (E : ∀ k a, ok Q (k + i) a → rwf_w Q' (k + j) (g (k + d) a)) :
  (∀ X : rvl, ∀ k, rwf Q (k + i) X → rwf Q' (k + j) (rsu g (k + d) X)) ∧
  (∀ X : renv, ∀ k, rwf_env Q (k + i) X → rwf_env Q' (k + j) (rsu_env g (k + d) X)) ∧
  (∀ X : rwvl, ∀ k, rwf_w Q (k + i) X → rwf_w Q' (k + j) (rsu_w g (k + d) X)) ∧
  (∀ X : rvls, ∀ k, rwf_vls Q (k + i) X → rwf_vls Q' (k + j) (rsu_vls g (k + d) X)).
Proof. apply rvl_mutind; simpl; intros; sp; auto. apply (H (S k)); auto. Qed.
Lemma rwf_su_inv_all (Q Q' : loc → Prop) (g : nat → anc → rwvl) i j d
  (E : ∀ k a, rwf_w Q' (k + j) (g (k + d) a) → ok Q (k + i) a) :
  (∀ X : rvl, ∀ k, rwf Q' (k + j) (rsu g (k + d) X) → rwf Q (k + i) X) ∧
  (∀ X : renv, ∀ k, rwf_env Q' (k + j) (rsu_env g (k + d) X) → rwf_env Q (k + i) X) ∧
  (∀ X : rwvl, ∀ k, rwf_w Q' (k + j) (rsu_w g (k + d) X) → rwf_w Q (k + i) X) ∧
  (∀ X : rvls, ∀ k, rwf_vls Q' (k + j) (rsu_vls g (k + d) X) → rwf_vls Q (k + i) X).
Proof. apply rvl_mutind; simpl; intros; sp; eauto. apply (H (S k)); auto. Qed.
Lemma rwf_drop_all Q :
  (∀ X : rvl, ∀ k k', rwf Q k X → rwf anyl k' X → rwf Q k' X) ∧
  (∀ X : renv, ∀ k k', rwf_env Q k X → rwf_env anyl k' X → rwf_env Q k' X) ∧
  (∀ X : rwvl, ∀ k k', rwf_w Q k X → rwf_w anyl k' X → rwf_w Q k' X) ∧
  (∀ X : rvls, ∀ k k', rwf_vls Q k X → rwf_vls anyl k' X → rwf_vls Q k' X).
Proof. apply rvl_mutind; simpl; intros; sp; eauto. destruct a; simpl in *; auto. Qed.
(** The laws for each type of the interpreter. *)
Lemma rwf_mono Q Q' k X : rwf Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → rwf Q' k X.
Proof. intros H HQ. exact ((proj1 (rwf_mono_all Q Q' HQ)) X k k H (le_n k)). Qed.
Lemma rwf_sup Q k X n : rwf Q k X → rsup X ≤ n → rwf (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (rwf_sup_all Q)) X). Qed.
Lemma rsu_su g1 g2 k X : rsu g2 k (rsu g1 k X) = rsu (fun k a => rsu_w g2 k (g1 k a)) k X.
Proof. apply ((proj1 (rsu_su_all g1 g2)) X). Qed.
Lemma rsu_ext Q g g' i j j' X : rwf Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → rsu g j X = rsu g' j' X.
Proof. intros H E. exact ((proj1 (rsu_ext_all Q g g' i j j' E)) X 0 H). Qed.
Lemma rsu_id Q g i j X : rwf Q i X → (∀ k a, ok Q (k + i) a → g (k + j) a = rw_an a) →
  rsu g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 rsu_an_all) X 0) at 2.
  eapply rsu_ext with (j' := 0); eauto.
Qed.
Lemma rwf_su Q Q' g i j d X : rwf Q i X →
  (∀ k a, ok Q (k + i) a → rwf_w Q' (k + j) (g (k + d) a)) → rwf Q' j (rsu g d X).
Proof. intros H E. exact ((proj1 (rwf_su_all Q Q' g i j d E)) X 0 H). Qed.
Lemma rwf_su_inv Q Q' g i j d X : rwf Q' j (rsu g d X) →
  (∀ k a, rwf_w Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → rwf Q i X.
Proof. intros H E. exact ((proj1 (rwf_su_inv_all Q Q' g i j d E)) X 0 H). Qed.
Lemma rwf_mono_env Q Q' k X : rwf_env Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → rwf_env Q' k X.
Proof. intros H HQ. exact ((proj1 (proj2 (rwf_mono_all Q Q' HQ))) X k k H (le_n k)). Qed.
Lemma rwf_sup_env Q k X n : rwf_env Q k X → rsup_env X ≤ n →
  rwf_env (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (rwf_sup_all Q))) X). Qed.
Lemma rsu_su_env g1 g2 k X : rsu_env g2 k (rsu_env g1 k X) = rsu_env
  (fun k a => rsu_w g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (rsu_su_all g1 g2))) X). Qed.
Lemma rsu_ext_env Q g g' i j j' X : rwf_env Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → rsu_env g j X = rsu_env g' j' X.
Proof. intros H E. exact ((proj1 (proj2 (rsu_ext_all Q g g' i j j' E))) X 0 H). Qed.
Lemma rsu_id_env Q g i j X : rwf_env Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = rw_an a) → rsu_env g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 rsu_an_all)) X 0) at 2.
  eapply rsu_ext_env with (j' := 0); eauto.
Qed.
Lemma rwf_su_env Q Q' g i j d X : rwf_env Q i X →
  (∀ k a, ok Q (k + i) a → rwf_w Q' (k + j) (g (k + d) a)) → rwf_env Q' j (rsu_env g d X).
Proof. intros H E. exact ((proj1 (proj2 (rwf_su_all Q Q' g i j d E))) X 0 H). Qed.
Lemma rwf_su_inv_env Q Q' g i j d X : rwf_env Q' j (rsu_env g d X) →
  (∀ k a, rwf_w Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → rwf_env Q i X.
Proof. intros H E. exact ((proj1 (proj2 (rwf_su_inv_all Q Q' g i j d E))) X 0 H). Qed.
Lemma rwf_mono_w Q Q' k X : rwf_w Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → rwf_w Q' k X.
Proof.
  intros H HQ. exact ((proj1 (proj2 (proj2 (rwf_mono_all Q Q' HQ)))) X k k H (le_n k)).
Qed.
Lemma rwf_sup_w Q k X n : rwf_w Q k X → rsup_w X ≤ n → rwf_w (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj1 (proj2 (proj2 (rwf_sup_all Q)))) X). Qed.
Lemma rsu_su_w g1 g2 k X : rsu_w g2 k (rsu_w g1 k X) = rsu_w
  (fun k a => rsu_w g2 k (g1 k a)) k X.
Proof. apply ((proj1 (proj2 (proj2 (rsu_su_all g1 g2)))) X). Qed.
Lemma rsu_ext_w Q g g' i j j' X : rwf_w Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → rsu_w g j X = rsu_w g' j' X.
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (rsu_ext_all Q g g' i j j' E)))) X 0 H).
Qed.
Lemma rsu_id_w Q g i j X : rwf_w Q i X → (∀ k a, ok Q (k + i) a → g (k + j) a = rw_an a) →
  rsu_w g j X = X.
Proof.
  intros H E. rewrite <- ((proj1 (proj2 (proj2 rsu_an_all))) X 0) at 2.
  eapply rsu_ext_w with (j' := 0); eauto.
Qed.
Lemma rwf_su_w Q Q' g i j d X : rwf_w Q i X →
  (∀ k a, ok Q (k + i) a → rwf_w Q' (k + j) (g (k + d) a)) → rwf_w Q' j (rsu_w g d X).
Proof. intros H E. exact ((proj1 (proj2 (proj2 (rwf_su_all Q Q' g i j d E)))) X 0 H). Qed.
Lemma rwf_su_inv_w Q Q' g i j d X : rwf_w Q' j (rsu_w g d X) →
  (∀ k a, rwf_w Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → rwf_w Q i X.
Proof.
  intros H E. exact ((proj1 (proj2 (proj2 (rwf_su_inv_all Q Q' g i j d E)))) X 0 H).
Qed.
Lemma rwf_mono_vls Q Q' k X : rwf_vls Q k X → (∀ ℓ, Q ℓ → Q' ℓ) → rwf_vls Q' k X.
Proof.
  intros H HQ. exact ((proj2 (proj2 (proj2 (rwf_mono_all Q Q' HQ)))) X k k H (le_n k)).
Qed.
Lemma rwf_sup_vls Q k X n : rwf_vls Q k X → rsup_vls X ≤ n →
  rwf_vls (fun ℓ => Q ℓ ∧ ℓ ≤ n) k X.
Proof. apply ((proj2 (proj2 (proj2 (rwf_sup_all Q)))) X). Qed.
Lemma rsu_su_vls g1 g2 k X : rsu_vls g2 k (rsu_vls g1 k X) = rsu_vls
  (fun k a => rsu_w g2 k (g1 k a)) k X.
Proof. apply ((proj2 (proj2 (proj2 (rsu_su_all g1 g2)))) X). Qed.
Lemma rsu_ext_vls Q g g' i j j' X : rwf_vls Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = g' (k + j') a) → rsu_vls g j X = rsu_vls g' j' X.
Proof.
  intros H E. exact ((proj2 (proj2 (proj2 (rsu_ext_all Q g g' i j j' E)))) X 0 H).
Qed.
Lemma rsu_id_vls Q g i j X : rwf_vls Q i X →
  (∀ k a, ok Q (k + i) a → g (k + j) a = rw_an a) → rsu_vls g j X = X.
Proof.
  intros H E. rewrite <- ((proj2 (proj2 (proj2 rsu_an_all))) X 0) at 2.
  eapply rsu_ext_vls with (j' := 0); eauto.
Qed.
Lemma rwf_su_vls Q Q' g i j d X : rwf_vls Q i X →
  (∀ k a, ok Q (k + i) a → rwf_w Q' (k + j) (g (k + d) a)) → rwf_vls Q' j (rsu_vls g d X).
Proof. intros H E. exact ((proj2 (proj2 (proj2 (rwf_su_all Q Q' g i j d E)))) X 0 H). Qed.
Lemma rwf_su_inv_vls Q Q' g i j d X : rwf_vls Q' j (rsu_vls g d X) →
  (∀ k a, rwf_w Q' (k + j) (g (k + d) a) → ok Q (k + i) a) → rwf_vls Q i X.
Proof.
  intros H E. exact ((proj2 (proj2 (proj2 (rwf_su_inv_all Q Q' g i j d E)))) X 0 H).
Qed.

(** Bounds on the names of a value of the interpreter. *)
Lemma rwf_drop Q k k' X : rwf Q k X → rwf anyl k' X → rwf Q k' X.
Proof. apply ((proj1 (rwf_drop_all Q)) X). Qed.
Lemma rwf_lt Q k X n : rwf Q k X → rsup X < n → rwf (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply rwf_mono; [apply (rwf_sup _ _ _ _ H (le_n _))|]. simpl. intros ℓ [].
  split; auto. lia.
Qed.
Lemma rwf_drop_env Q k k' X : rwf_env Q k X → rwf_env anyl k' X → rwf_env Q k' X.
Proof. apply ((proj1 (proj2 (rwf_drop_all Q))) X). Qed.
Lemma rwf_lt_env Q k X n : rwf_env Q k X → rsup_env X < n →
  rwf_env (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply rwf_mono_env; [apply (rwf_sup_env _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma rwf_drop_w Q k k' X : rwf_w Q k X → rwf_w anyl k' X → rwf_w Q k' X.
Proof. apply ((proj1 (proj2 (proj2 (rwf_drop_all Q)))) X). Qed.
Lemma rwf_lt_w Q k X n : rwf_w Q k X → rsup_w X < n → rwf_w (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply rwf_mono_w; [apply (rwf_sup_w _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma rwf_drop_vls Q k k' X : rwf_vls Q k X → rwf_vls anyl k' X → rwf_vls Q k' X.
Proof. apply ((proj2 (proj2 (proj2 (rwf_drop_all Q)))) X). Qed.
Lemma rwf_lt_vls Q k X n : rwf_vls Q k X → rsup_vls X < n →
  rwf_vls (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply rwf_mono_vls; [apply (rwf_sup_vls _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.

(** Bounds on the names of a value of the semantics. *)
Lemma wf_drop_comp Q k k' X : wf_comp Q k X → wf_comp anyl k' X → wf_comp Q k' X.
Proof. apply ((proj1 (wf_drop_all Q)) X). Qed.
Lemma wf_lt_comp Q k X n : wf_comp Q k X → sup_comp X < n →
  wf_comp (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_comp; [apply (wf_sup_comp _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_shdw Q k k' X : wf_shdw Q k X → wf_shdw anyl k' X → wf_shdw Q k' X.
Proof. apply ((proj1 (proj2 (wf_drop_all Q))) X). Qed.
Lemma wf_lt_shdw Q k X n : wf_shdw Q k X → sup_shdw X < n →
  wf_shdw (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_shdw; [apply (wf_sup_shdw _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_nv Q k k' X : wf_nv Q k X → wf_nv anyl k' X → wf_nv Q k' X.
Proof. apply ((proj1 (proj2 (proj2 (wf_drop_all Q)))) X). Qed.
Lemma wf_lt_nv Q k X n : wf_nv Q k X → sup_nv X < n → wf_nv (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_nv; [apply (wf_sup_nv _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_wvl Q k k' X : wf_wvl Q k X → wf_wvl anyl k' X → wf_wvl Q k' X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (wf_drop_all Q))))) X). Qed.
Lemma wf_lt_wvl Q k X n : wf_wvl Q k X → sup_wvl X < n →
  wf_wvl (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_wvl; [apply (wf_sup_wvl _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_vl Q k k' X : wf_vl Q k X → wf_vl anyl k' X → wf_vl Q k' X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (wf_drop_all Q)))))) X). Qed.
Lemma wf_lt_vl Q k X n : wf_vl Q k X → sup_vl X < n → wf_vl (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_vl; [apply (wf_sup_vl _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_vls Q k k' X : wf_vls Q k X → wf_vls anyl k' X → wf_vls Q k' X.
Proof. apply ((proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_drop_all Q))))))) X). Qed.
Lemma wf_lt_vls Q k X n : wf_vls Q k X → sup_vls X < n →
  wf_vls (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_vls; [apply (wf_sup_vls _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
Lemma wf_drop_st Q k k' X : wf_st Q k X → wf_st anyl k' X → wf_st Q k' X.
Proof. apply ((proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (wf_drop_all Q))))))) X). Qed.
Lemma wf_lt_st Q k X n : wf_st Q k X → sup_st X < n → wf_st (fun ℓ => Q ℓ ∧ ℓ < n) k X.
Proof.
  intros H L. eapply wf_mono_st; [apply (wf_sup_st _ _ _ _ H (le_n _))|]. simpl.
  intros ℓ []. split; auto. lia.
Qed.
