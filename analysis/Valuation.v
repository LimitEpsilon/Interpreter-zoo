(** * Valuations

    A branch of a trace asks a question about a shadow. A read of a cell asks if 2
    addresses are equal. A valuation answers these 2 kinds of questions. A world gives
    a valuation, and linking changes a valuation. Thus an analysis with conditions on
    the unknown values needs no world in its proof.

    ** Main definitions

    - [valuation]: the answers [isc] for the shadows and [cmp] for the addresses.
    - [good δ]: the answers agree with each other and with the known comparisons.
    - [pth δ t a]: the leaf of the path that [δ] selects in the trace [t] is [a].
    - [below]: the valuation of the unknown values before linking.
    - [seen J W]: the valuation of the world [W].

    ** Main results

    - [good_below]: linking keeps the class [good].
    - [link_tr_path]: the path of a linked trace is a path of the trace before linking,
      and then the linking of its leaf.
    - [good_seen]: the valuation of a world is in the class [good].

    ** Notes

    - A valuation can have no answer to a question. A world has no answer when the
      shadow stands for no value.
    - The class [good] gives the rules for a read of a cell. The rule for a write is:
      if the 2 addresses are equal, then the answer is the answer for the value of the
      write. If they are different, then it is the answer for the state before the
      write.
    - The empty valuation is not in the class, because a known comparison has an
      answer. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward.
From State Require PreemptRel.
Import ListNotations.

(** ** The class of valuations *)

(** [isc s c n]: the shadow [s] is the constructor [c] with [n] fields. [cmp a b r]:
    the boolean [r] tells if the addresses [a] and [b] are equal. *)
Record valuation := {
  isc : shdw → cstr → nat → Prop;
  cmp : vl → vl → bool → Prop }.
(** The value [v] is the constructor [c] with [n] fields. *)
Definition isv (δ : valuation) (v : vl) (c : cstr) (n : nat) : Prop :=
  match v with
  | vl_cstr c' vs => c' = c ∧ vlen vs = n | vl_sh s => isc δ s c n | _ => False
  end.
(** The cell [a] is the constructor [c] with [n] fields, in the state [m] after a write
    of [v] at the address [b]. *)
Definition cell (δ : valuation) (m : st) (b v a : vl) (c : cstr) (n : nat) : Prop :=
  ∃ r, cmp δ a b r ∧ if r then isv δ v c n else isc δ (Deref m a) c n.
(** The conditions on the answers. The first 6 conditions are about 1 answer for each
    question and about the comparisons. The other conditions are about the reads. *)
Record good (δ : valuation) : Prop := {
  g_fun : ∀ s c n c' n', isc δ s c n → isc δ s c' n' → c = c' ∧ n = n';
  g_det : ∀ a b r r', cmp δ a b r → cmp δ a b r' → r = r';
  g_sym : ∀ a b r, cmp δ a b r → cmp δ b a r;
  g_refl : ∀ a r, cmp δ a a r → r = true;
  g_new : ∀ c i j r, cmp δ (vl_sh (New c i)) (vl_sh (New c j)) r → r = Nat.eqb i j;
  g_known : ∀ a b r, acmp a b = Some r → cmp δ a b r;
  g_mt : ∀ ω a c n, ¬ isc δ (Deref (st_mt ω) a) c n;
  g_ref : ∀ m v a c n, isc δ (Deref (st_ref m v) a) c n → cell δ m (new_at m 0) v a c n;
  g_put : ∀ m b v a c n, isc δ (Deref (st_put m b v) a) c n → cell δ m b v a c n;
  g_flip : ∀ m a c n, isc δ (Deref (st_flip m) a) c n → isc δ (Deref m a) c n;
  g_fork : ∀ m v a c n, isc δ (Deref (st_fork m v) a) c n → isc δ (Deref m a) c n;
  g_next : ∀ m m1 a c n, isc δ (Deref (st_next m m1) a) c n → isc δ (Deref m a) c n }.

(** ** The path of a trace *)

(** The observer that passes each guard, and that uses the answers of [δ] at each
    branch. *)
Definition eye (δ : valuation) : obs :=
  {| Og := fun _ => True; Om := isc δ; Sg := fun _ => False; Sm := fun _ => False |}.
(** The leaf of the path is [a]. *)
Definition pth {A} (δ : valuation) (t : trace A) (a : A) : Prop := wp (eye δ) (eq a) t.

Section path.
  Context (δ : valuation).
  (** An observation is a property of the leaf of the path. *)
  Lemma wp_pth {A} (Q : A → Prop) t : wp (eye δ) Q t ↔ ∃ a, pth δ t a ∧ Q a.
  Proof.
    split.
    - revert t. apply (tree_mutind (fun t => wp (eye δ) Q t → ∃ a, pth δ t a ∧ Q a)
        (fun bs => ∀ c n, wp (eye δ) Q (sel c n bs) → ∃ a, pth δ (sel c n bs) a ∧ Q a)).
      + simpl. tauto.
      + simpl. intros a H. exists a. split; [reflexivity|exact H].
      + intros u t IH [[]|[_ H]]. destruct (IH H) as (a & H1 & H2). exists a.
        split; [right; split; [exact I|exact H1]|exact H2].
      + intros s bs IH H. apply wp_match in H as [[]|(c & n & H1 & H2)].
        destruct (IH c n H2) as (a & H3 & H4). exists a. split; auto.
        apply wp_match. right. eauto.
      + simpl. tauto.
      + intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
    - intros (a & H & HQ). eapply wp_ole; [apply ole_refl| |exact H]. now intros ? <-.
  Qed.
  (** The path of each form of a trace. *)
  Lemma pth_ret {A} (a b : A) : pth δ (Ret a) b ↔ b = a.
  Proof. reflexivity. Qed.
  Lemma pth_bind {A B} (t : trace A) (k : A → trace B) b :
    pth δ (bind t k) b ↔ ∃ a, pth δ t a ∧ pth δ (k a) b.
  Proof. unfold pth at 1. rewrite wp_bind, wp_pth. reflexivity. Qed.
  Lemma pth_match {A} s bs (a : A) :
    pth δ (Match s bs) a ↔ ∃ c n, isc δ s c n ∧ pth δ (sel c n bs) a.
  Proof. unfold pth. rewrite wp_match. simpl. intuition. Qed.
  Lemma pth_guard {A} u (t : trace A) a : pth δ (Guard u t) a ↔ pth δ t a.
  Proof. unfold pth. simpl. intuition. Qed.
  Lemma pth_demand {A} v (t : trace A) a : pth δ (demand v t) a ↔ pth δ t a.
  Proof. unfold demand. destruct (isopen v); [apply pth_guard|reflexivity]. Qed.
  Lemma pth_oret {A} (o : option A) a : pth δ (oret o) a ↔ o = Some a.
  Proof. unfold pth. destruct o; simpl; [|intuition discriminate]. split; congruence. Qed.
  (** A trace has at most 1 path, and a value has at most 1 constructor. *)
  Lemma pth_det {A} (H : good δ) (t : trace A) a b : pth δ t a → pth δ t b → a = b.
  Proof.
    intros H1 H2.
    assert (agree (eye δ) (eye δ)) as G.
    { split; [intros s c n c' n'; apply (g_fun δ H)|]. simpl. tauto. }
    pose proof (wp_up _ _ _ _ G t t (tle_refl t) H1 H2) as X.
    assert (wp (eye δ) (fun x => b = x ∧ a = x) t) as Y.
    { eapply wp_ole; [| |exact X]; [repeat split; simpl; tauto|auto]. }
    apply wp_pth in Y. destruct Y as (x & _ & X1 & X2). congruence.
  Qed.
  Lemma isv_det (H : good δ) v c n c' n' : isv δ v c n → isv δ v c' n' → c = c' ∧ n = n'.
  Proof.
    destruct v; simpl; try tauto; [apply (g_fun δ H)|]. intros [<- <-] [<- <-]. auto.
  Qed.
End path.

(** ** Comparisons *)

(** The 3 forms of a known comparison. *)
Lemma acmp_cases a b r : acmp a b = Some r → (a = b ∧ r = true) ∨
  (∃ c i j, a = vl_sh (New c i) ∧ b = vl_sh (New c j) ∧ r = Nat.eqb i j) ∨
  (∃ i j, a = vl_ad i ∧ b = vl_ad j ∧ r = Nat.eqb i j).
Proof.
  destruct same_sound as (Ec & Es & _).
  destruct a as [|s| | |i], b as [|s'| | |j]; try discriminate;
    try (destruct s; discriminate).
  - destruct s, s'; cbn [acmp]; intros H;
      try (destruct (same_shdw _ _) eqn:E; [|discriminate]; apply Es in E;
        injection H as <-; left; split; congruence).
    destruct (same_comp c c0) eqn:E; [|discriminate]. apply Ec in E. subst.
    injection H as <-. right. left. eauto 10.
  - simpl. intros [= <-]. right. right. eauto 10.
Qed.
(** The comparison is symmetric. *)
Lemma acmp_sym a b r : acmp a b = Some r → acmp b a = Some r.
Proof.
  intros E. apply acmp_cases in E as E'.
  destruct E' as [[<- ->]|[(c & i & j & -> & -> & ->)|(i & j & -> & -> & ->)]]; auto.
  - cbn [acmp] in *. destruct (same_comp c c); [|discriminate]. now rewrite Nat.eqb_sym.
  - simpl. now rewrite Nat.eqb_sym.
Qed.
(** The addresses of the next allocations are consecutive. *)
Lemma new_at_form m : (∃ x, ∀ k, new_at m k = vl_ad (x + k)) ∨
  (∃ c x, ∀ k, new_at m k = vl_sh (New c (x + k))).
Proof.
  induction m using st_ind1; simpl; auto.
  - left. exists 0. auto.
  - right. exists c, 0. auto.
  - destruct IHm as [(x & E)|(c & x & E)]; [left; exists (S x)|right; exists c, (S x)];
      intros k; rewrite E, <- plus_n_Sm; reflexivity.
Qed.
Section compare.
  Context (δ : valuation) (H : good δ).
  (** 2 allocations of 1 state are equal only when their numbers are equal. *)
  Lemma cmp_new m i j r : cmp δ (new_at m i) (new_at m j) r → r = Nat.eqb i j.
  Proof.
    destruct (new_at_form m) as [(x & E)|(c & x & E)]; rewrite !E; intros Q.
    - assert (acmp (vl_ad (x + i)) (vl_ad (x + j)) = Some (Nat.eqb (x + i) (x + j))) as K
        by reflexivity.
      apply (g_known δ H) in K. rewrite (g_det δ H _ _ _ _ Q K).
      destruct (Nat.eqb_spec i j), (Nat.eqb_spec (x + i) (x + j)); auto; lia.
    - apply (g_new δ H) in Q. rewrite Q.
      destruct (Nat.eqb_spec i j), (Nat.eqb_spec (x + i) (x + j)); auto; lia.
  Qed.
End compare.

(** ** The valuation before linking *)

Section below.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  Context (σ : nv) (m0 : st) (δ : valuation) (H : good δ).
  Notation LV := (link_vl en lk σ m0). Notation LS := (link_shdw en lk σ m0).
  Notation LC := (link_comp en lk σ m0). Notation LM := (link_st en lk σ m0).
  (** An unknown value before linking has the answers of its value after linking. A
      known comparison keeps its answer. *)
  Definition below : valuation := {|
    isc s c n := ∃ v, pth δ (LS s) v ∧ isv δ v c n;
    cmp a b r := (∃ a' b', pth δ (LV a) a' ∧ pth δ (LV b) b' ∧ cmp δ a' b' r) ∨
      acmp a b = Some r |}.

  (** Linking keeps the number of fields. *)
  Lemma link_vls_length vs vs' : pth δ (link_vls en lk σ m0 vs) vs' → vlen vs' = vlen vs.
  Proof.
    revert vs'. induction vs as [|v vs IH]; simpl; intros vs' P.
    - apply pth_ret in P. now subst.
    - apply pth_bind in P as (v' & _ & P). apply pth_bind in P as (vs1 & P & Q).
      apply pth_ret in Q. subst. simpl. now rewrite (IH _ P).
  Qed.
  (** An answer for the value after linking is an answer for the value before it. *)
  Lemma isv_below v c n v' : pth δ (LV v) v' → isv δ v' c n → isv below v c n.
  Proof.
    destruct v; simpl; intros P Q.
    - apply pth_bind in P as (σ' & _ & P). apply pth_ret in P. subst. destruct Q.
    - eauto.
    - apply pth_bind in P as (σ' & _ & P). apply pth_ret in P. subst. destruct Q.
    - apply pth_bind in P as (vs' & P & P'). apply pth_ret in P'. subst.
      destruct Q as [<- <-]. split; auto. symmetry. eapply link_vls_length, P.
    - apply pth_ret in P. subst. destruct Q.
  Qed.
  (** Linking keeps the address of the next allocation. *)
  Lemma link_new_at m m' k : pth δ (LM m) m' → pth δ (LV (new_at m k)) (new_at m' k).
  Proof.
    revert m' k. induction m using st_ind1; intros m' k P; cbn [link_st new_at] in *.
    - apply pth_ret in P. subst. reflexivity.
    - apply pth_bind in P as ([r m1] & P & Q). apply pth_ret in Q. subst.
      simpl. apply pth_bind. exists (r, m1). split; [exact P|reflexivity].
    - apply pth_bind in P as (m1 & P & Q). apply pth_bind in Q as (v' & _ & Q).
      apply pth_ret in Q. subst. exact (IHm _ _ P).
    - apply pth_bind in P as (m1 & P & Q). apply pth_bind in Q as (a' & _ & Q).
      apply pth_bind in Q as (v' & _ & Q). apply pth_ret in Q. subst. exact (IHm _ _ P).
    - apply pth_bind in P as (m1 & P & Q). apply pth_ret in Q. subst. exact (IHm _ _ P).
    - apply pth_bind in P as (m1 & P & Q). apply pth_bind in Q as (v' & _ & Q).
      apply pth_ret in Q. subst. exact (IHm _ _ P).
    - apply pth_bind in P as (m1' & P & Q). apply pth_bind in Q as (v' & _ & Q).
      apply pth_ret in Q. subst. exact (IHm1 _ _ P).
  Qed.
  (** A known comparison agrees with the comparison after linking. *)
  Lemma known_path a b r a' b' r' :
    acmp a b = Some r → pth δ (LV a) a' → pth δ (LV b) b' →
    cmp δ a' b' r' → r' = r.
  Proof.
    intros E Pa Pb Q. apply acmp_cases in E as [[<- ->]|[(c & i & j & -> & -> & ->)|
      (i & j & -> & -> & ->)]].
    - rewrite (pth_det δ H _ _ _ Pb Pa) in Q. exact (g_refl δ H _ _ Q).
    - simpl in Pa, Pb. apply pth_bind in Pa as ([r1 m1] & P1 & Pa).
      apply pth_bind in Pb as ([r2 m2] & P2 & Pb).
      injection (pth_det δ H _ _ _ P2 P1) as -> ->.
      apply pth_ret in Pa, Pb. subst. exact (cmp_new δ H _ _ _ _ Q).
    - apply pth_ret in Pa, Pb. subst. symmetry.
      apply (g_det δ H (vl_ad i) (vl_ad j)); auto. now apply (g_known δ H).
  Qed.
  (** The valuation knows the answer to a read, so the read has an answer. *)
  Lemma look_isc m a c n : (∃ i, a = vl_ad i) ∨ (∃ s, a = vl_sh s) →
    isc δ (Deref m a) c n → ∃ w, dr m a = Ret w ∧ isv δ w c n.
  Proof.
    intros A. assert (∀ m, look m a = walk m a) as E.
    { intros m1. destruct A as [(i & ->)|(s & ->)]; reflexivity. }
    unfold dr. rewrite E. induction m using st_ind1; cbn [walk]; intros Q.
    - destruct (g_mt δ H _ _ _ _ Q).
    - eexists. split; [reflexivity|exact Q].
    - pose proof (g_ref δ H _ _ _ _ _ Q) as (r & R & K).
      destruct (acmp a (new_at m 0)) as [r'|] eqn:X;
        [|eexists; split; [reflexivity|exact Q]].
      rewrite (g_det δ H _ _ _ _ R (g_known δ H _ _ _ X)) in K. destruct r'; eauto.
    - pose proof (g_put δ H _ _ _ _ _ _ Q) as (r & R & K).
      destruct (acmp a a0) as [r'|] eqn:X; [|eexists; split; [reflexivity|exact Q]].
      rewrite (g_det δ H _ _ _ _ R (g_known δ H _ _ _ X)) in K. destruct r'; eauto.
    - apply (g_flip δ H) in Q. auto.
    - apply (g_fork δ H) in Q. auto.
    - apply (g_next δ H) in Q. auto.
  Qed.
  (** Only an address or a shadow has a cell. *)
  Lemma dr_addr m a w : pth δ (dr m a) w → (∃ i, a = vl_ad i) ∨ (∃ s, a = vl_sh s).
  Proof. unfold dr. destruct a; simpl; eauto; intros []. Qed.
  (** A read of a cell after a write or after an allocation. *)
  Lemma look_cell (m1 m : st) (b v a w : vl) c n :
    (∀ x, walk m1 x = match acmp x b with
      | Some true => Known v | Some false => walk m x | None => Wait (Deref m1 x) end) →
    (isc δ (Deref m1 a) c n → cell δ m b v a c n) →
    pth δ (dr m1 a) w → isv δ w c n →
    ∃ r, cmp δ a b r ∧ if r then isv δ v c n else ∃ w', pth δ (dr m a) w' ∧ isv δ w' c n.
  Proof.
    intros Hw Hc P Q. pose proof (dr_addr _ _ _ P) as A.
    assert (∀ m, look m a = walk m a) as E.
    { intros m2. destruct A as [(i & ->)|(s & ->)]; reflexivity. }
    unfold dr in P. rewrite E, Hw in P. destruct (acmp a b) as [r|] eqn:X.
    - exists r. split; [now apply (g_known δ H)|]. destruct r.
      + apply pth_ret in P. now subst.
      + exists w. split; auto. unfold dr. now rewrite E.
    - apply pth_ret in P. subst. simpl in Q. destruct (Hc Q) as (r & R & K).
      exists r. split; auto. destruct r; auto.
      destruct (look_isc _ _ _ _ A K) as (w' & -> & K'). exists w'. split; auto.
      reflexivity.
  Qed.

  (** Linking keeps the class of valuations. *)
  Theorem good_below : good below.
  Proof.
    assert (∀ m1 m b v a c n, (∀ x' m', pth δ (LM m1) m' → pth δ (LV a) x' →
        ∃ m0 b' v', pth δ (LM m) m0 ∧ pth δ (LV b) b' ∧ pth δ (LV v) v' ∧
          ∀ w, pth δ (dr m' x') w → isv δ w c n → ∃ r, cmp δ x' b' r ∧
            if r then isv δ v' c n else ∃ w', pth δ (dr m0 x') w' ∧ isv δ w' c n) →
      isc below (Deref m1 a) c n → cell below m b v a c n) as D.
    { intros m1 m b v a c n K (w & P & Q). simpl in P.
      apply pth_bind in P as (m' & Pm & P). apply pth_bind in P as (a' & Pa & P).
      destruct (K a' m' Pm Pa) as (m2 & b' & v' & P2 & Pb & Pv & L).
      destruct (L w P Q) as (r & R & C). exists r. split; [left; eauto|]. destruct r.
      - eapply isv_below; eauto.
      - destruct C as (w' & P' & C). exists w'. split; auto. simpl. apply pth_bind.
        exists m2. split; auto. apply pth_bind. eauto. }
    assert (∀ m1 m a c n, (∀ x m', pth δ (LM m1) m' → ∃ m2, pth δ (LM m) m2 ∧
      look m' x = look m2 x) →
      isc below (Deref m1 a) c n → isc below (Deref m a) c n) as F.
    { intros m1 m a c n K (w & P & Q). exists w. split; auto. simpl in *.
      apply pth_bind in P as (m' & Pm & P). apply pth_bind in P as (a' & Pa & P).
      destruct (K a' m' Pm) as (m2 & P2 & E). apply pth_bind. exists m2. split; auto.
      apply pth_bind. exists a'. split; auto. unfold dr in *. now rewrite <- E. }
    constructor.
    - intros s c n c' n' (v & P & Q) (v' & P' & Q'). simpl in *.
      rewrite (pth_det δ H _ _ _ P' P) in Q'. eapply isv_det; eauto.
    - intros a b r r' [(a' & b' & P & Q & K)|E] [(a1 & b1 & P1 & Q1 & K1)|E1].
      + rewrite (pth_det δ H _ _ _ P1 P), (pth_det δ H _ _ _ Q1 Q) in K1.
        eapply g_det; eauto.
      + eapply known_path; eauto.
      + symmetry. eapply known_path; eauto.
      + congruence.
    - intros a b r [(a' & b' & P & Q & K)|E].
      + left. exists b', a'. repeat split; auto. now apply (g_sym δ H).
      + right. now apply acmp_sym.
    - intros a r [(a' & b' & P & Q & K)|E].
      + rewrite (pth_det δ H _ _ _ Q P) in K. eapply g_refl; eauto.
      + apply acmp_cases in E as [[_ E]|[(c & i & j & -> & [= <-] & ->)|
          (i & j & -> & [= <-] & ->)]]; auto using Nat.eqb_refl.
    - intros c i j r [(a' & b' & P & Q & K)|E].
      + simpl in P, Q. apply pth_bind in P as ([r1 m1] & P1 & P).
        apply pth_bind in Q as ([r2 m2] & P2 & Q).
        injection (pth_det δ H _ _ _ P2 P1) as -> ->.
        apply pth_ret in P, Q. subst. eapply cmp_new; eauto.
      + cbn [acmp] in E. destruct (same_comp c c); congruence.
    - intros a b r E. now right.
    - intros ω a c n (w & P & _). simpl in P. apply pth_bind in P as (a' & _ & P).
      unfold dr in P. destruct a'; destruct P.
    - intros m v a c n. apply D. intros x' m' Pm Pa. simpl in Pm.
      apply pth_bind in Pm as (m2 & Pm & Q). apply pth_bind in Q as (v' & Pv & Q).
      apply pth_ret in Q. subst. exists m2, (new_at m2 0), v'. repeat split; auto.
      + now apply link_new_at.
      + intros w. apply look_cell; [reflexivity|]. apply (g_ref δ H).
    - intros m b v a c n. apply D. intros x' m' Pm Pa. simpl in Pm.
      apply pth_bind in Pm as (m2 & Pm & Q). apply pth_bind in Q as (b' & Pb & Q).
      apply pth_bind in Q as (v' & Pv & Q). apply pth_ret in Q. subst.
      exists m2, b', v'. repeat split; auto.
      intros w. apply look_cell; [reflexivity|]. apply (g_put δ H).
    - intros m a c n. apply F. intros x m' P. simpl in P.
      apply pth_bind in P as (m2 & P & Q). apply pth_ret in Q. subst. exists m2.
      split; auto; destruct x; reflexivity.
    - intros m v a c n. apply F. intros x m' P. simpl in P.
      apply pth_bind in P as (m2 & P & Q). apply pth_bind in Q as (v' & _ & Q).
      apply pth_ret in Q. subst. exists m2. split; auto; destruct x; reflexivity.
    - intros m m1 a c n. apply F. intros x m' P. simpl in P.
      apply pth_bind in P as (m2 & P & Q). apply pth_bind in Q as (v' & _ & Q).
      apply pth_ret in Q. subst. exists m2. split; auto; destruct x; reflexivity.
  Qed.

  (** The path of a linked trace starts with the path of the trace before linking. *)
  Lemma link_tr_path t p' : pth δ (link_tr en lk σ m0 t) p' →
    ∃ p, pth below t p ∧
      pth δ (let* v := LV (fst p) in let* m := LM (snd p) in Ret (v, m)) p'.
  Proof.
    revert t. apply (tree_mutind (fun t => pth δ (link_tr en lk σ m0 t) p' → ∃ p,
        pth below t p ∧
        pth δ (let* v := LV (fst p) in let* m := LM (snd p) in Ret (v, m)) p')
      (fun bs => ∀ c n, pth δ (link_tr en lk σ m0 (sel c n bs)) p' → ∃ p,
        pth below (sel c n bs) p ∧
        pth δ (let* v := LV (fst p) in let* m := LM (snd p) in Ret (v, m)) p')).
    - intros [].
    - intros [v m] P. exists (v, m). split; [reflexivity|exact P].
    - intros u t IH P. cbn [link_tr link_tree] in P. apply pth_bind in P as (u' & _ & P).
      apply pth_demand in P. destruct (IH P) as (p & P1 & P2). exists p.
      split; auto. now apply pth_guard.
    - intros s bs IH P. cbn [link_tr link_tree] in P. apply pth_bind in P as (v & Pv & P).
      assert (∃ c n, isv δ v c n ∧ pth δ (link_tr en lk σ m0 (sel c n bs)) p')
        as (c & n & C & Q).
      { pose proof (fun c n => sel_map (link_tr en lk σ m0) eq_refl c n bs) as E.
        cbv beta in E. destruct v; cbn [branch] in P; try (exfalso; exact P).
        - apply pth_match in P as (c & n & C & P). rewrite E in P. exists c, n. auto.
        - rewrite E in P. exists c, (vlen vs). simpl. auto. }
      destruct (IH c n Q) as (p & P1 & P2). exists p. split; auto.
      apply pth_match. exists c, n. split; auto. exists v. auto.
    - intros c n [].
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
End below.

(** ** The valuation of a world *)

Section world.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J).
  (** The answers are the facts about the values that the shadows stand for. *)
  Definition seen : valuation := {|
    isc s c n := ∃ vs, Rs J W s (r_cstr c vs) ∧ rlen vs = n;
    cmp a b r := (∃ i j, Rv J W a (r_ad i) ∧ Rv J W b (r_ad j) ∧ r = Nat.eqb i j) ∨
      acmp a b = Some r |}.
  (** A value has the constructor of the value that it stands for. *)
  Lemma isv_seen v c vs : Rv J W v (r_cstr c vs) → isv seen v c (rlen vs).
  Proof.
    intros H. inversion H; subst; simpl; [eauto|]. split; auto. eapply R_len; eauto.
  Qed.
  (** A value stands for at most 1 address. *)
  Lemma R_ad a i i' : Rv J W a (r_ad i) → Rv J W a (r_ad i') → i = i'.
  Proof.
    intros A A'.
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (R_det J W HW HE)))))) as D.
    pose proof (D _ _ A _ A') as E. simpl in E. congruence.
  Qed.
  (** The valuation of a world is in the class. *)
  Theorem good_seen : good seen.
  Proof.
    pose proof (R_det J W HW HE) as (Dc & Ds & _).
    assert (∀ a b i j r, Rv J W a (r_ad i) → Rv J W b (r_ad j) → acmp a b = Some r →
      r = Nat.eqb i j) as AR.
    { intros a b i j r A B E. pose proof (acmp_R J W HW HE _ _ _ _ A B) as X.
      rewrite E in X. auto. }
    constructor.
    - intros s c n c' n' (vs & R & <-) (vs' & R' & <-).
      pose proof (Ds _ _ R _ R') as E. simpl in E. injection E as -> E. split; auto.
      now rewrite <- !len_lift, E.
    - intros a b r r' [(i & j & A & B & ->)|E] [(i' & j' & A' & B' & ->)|E'].
      + now rewrite (R_ad _ _ _ A A'), (R_ad _ _ _ B B').
      + symmetry. eauto.
      + eauto.
      + congruence.
    - intros a b r [(i & j & A & B & ->)|E].
      + left. exists j, i. now rewrite Nat.eqb_sym.
      + right. now apply acmp_sym.
    - intros a r [(i & j & A & B & ->)|E].
      + rewrite (R_ad _ _ _ A B). apply Nat.eqb_refl.
      + apply acmp_cases in E as [[_ E]|[(c & i & j & -> & [= <-] & ->)|
          (i & j & -> & [= <-] & ->)]]; auto using Nat.eqb_refl.
    - intros c i j r [(i' & j' & A & B & ->)|E].
      + inversion A as [|? ? A'| | |]; subst. inversion B as [|? ? B'| | |]; subst.
        inversion A' as [| | | |? ? r1 μ1 C1|]; subst.
        inversion B' as [| | | |? ? r2 μ2 C2|]; subst.
        destruct (Dc _ _ _ C1 _ _ C2) as [_ E]. apply meq_len in E. rewrite E.
        destruct (Nat.eqb_spec i j), (Nat.eqb_spec (List.length (cells μ2) + i)
          (List.length (cells μ2) + j)); auto; lia.
      + cbn [acmp] in E. destruct (same_comp c c); congruence.
    - intros a b r E. now right.
    - intros ω a c n (vs & R & _). inversion R as [| | |? ? μ k ? _ Rm1 _ N| |]; subst.
      inversion Rm1; subst. simpl in N. destruct k; discriminate.
    - intros m v a c n (vs & R & <-).
      inversion R as [| | |? ? μ k ? NW Rm1 Ra N| |]; subst.
      inversion Rm1 as [| |? ? μ1 r1 H1 H2| | | |]; subst.
      pose proof (R_new_at J W m μ1 0 H1) as Hn. rewrite Nat.add_0_r in Hn.
      exists (Nat.eqb k (List.length (cells μ1))). split; [left; eauto|]. simpl in N.
      destruct (Nat.eqb_spec k (List.length (cells μ1))) as [->|L].
      + rewrite nth_error_app2, Nat.sub_diag in N; auto. injection N as ->.
        now apply isv_seen.
      + assert (k < List.length (cells μ1)) as L1.
        { assert (k < List.length (cells μ1 ++ [r1])) as L1
            by (apply nth_error_Some; congruence).
          rewrite length_app in L1. simpl in L1. lia. }
        rewrite nth_error_app1 in N; auto. exists vs. split; auto. eauto with real.
    - intros m b v a c n (vs & R & <-).
      inversion R as [| | |? ? μ k ? NW Rm1 Ra N| |]; subst.
      inversion Rm1 as [| | |? ? ? μ1 j r1 H1 H2 H3 H4| | |]; subst.
      exists (Nat.eqb k j). split; [left; eauto|]. simpl in N.
      destruct (Nat.eqb_spec k j) as [->|L].
      + rewrite PreemptRel.upd_eq in N; auto. injection N as ->. now apply isv_seen.
      + rewrite PreemptRel.upd_ne in N by auto. exists vs. split; auto. eauto with real.
    - intros m a c n (vs & R & <-). inversion R as [| | |? ? μ k ? NW Rm1 Ra N| |]; subst.
      inversion Rm1; subst. exists vs. split; auto. eauto with real.
    - intros m v a c n (vs & R & <-).
      inversion R as [| | |? ? μ k ? NW Rm1 Ra N| |]; subst.
      inversion Rm1; subst. exists vs. split; auto. eauto with real.
    - intros m m1 a c n (vs & R & <-).
      inversion R as [| | |? ? μ k ? NW Rm1 Ra N| |]; subst.
      inversion Rm1; subst. exists vs. split; auto. eauto with real.
  Qed.
End world.
