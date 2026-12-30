(** * An analysis with cases

    The abstract trace of this analysis is a list of cases. A case has conditions on
    the unknown values and 1 leaf. There are 2 kinds of conditions: 2 addresses are
    equal or not, and a shadow has a constructor. When the constructors are
    type-states, this is the bottom-up type-state analysis. Linking gives a value to
    each condition, and it removes each case with a false condition.

    ** Main definitions

    - [cnd], [tr δ q]: a condition, and its truth in a valuation.
    - [view]: the relation between a part of the semantics and the same part in a
      condition. The view [weak] permits a difference in the bodies of closures. The view
      [exact] is the equality.
    - [cs A]: a list of cases with leaves of the type [A].
    - [ask k v c n]: the conditions under which [v] is the constructor [c] with [n]
      fields. A read of a cell with an unknown address gives 1 case for each alias.
    - [flat k t]: the cases of the trace [t].
    - [link_c k N]: the abstract linking.
    - [cases k N]: the instance, with the bound [k] on the rank and the fuel [N].
    - [under a b r C]: the cases of [C] under the assumption that [a] and [b] are equal
      ([r = true]) or different ([r = false]).
    - [checked k N σ m a b r]: linking with [σ] and [m] satisfies this assumption.
    - [apart_c k N ω e1 e2]: the abstract result of 2 linked programs with separate
      summaries.

    ** Main results

    - [link_c_ok]: the abstract linking is sound.
    - [cases_ops]: each operation of the instance is sound.
    - [cases_result]: each run with a result has a case with true conditions in the
      world of the run. The leaf of this case tells the result.
    - [under_ok]: linking is sound for the cases under an assumption that it checks.
    - [apart_case]: for a closed program, some case without conditions tells the
      result.

    ** Notes

    - The values, the environments and the states are those of [bounded] in [Bound.v].
      Only the traces are different.
    - The body of a closure keeps a trace of [bounded], because the domain has no place
      for cases in a value. A call splits this trace into cases.
    - A condition on a shadow with a rank above [k] is not in the case. This loses
      precision only.
    - [glue] compares conditions by their syntax. So a case can have conditions that no
      world satisfies.
    - The cases have no demands. So the analysis tells nothing about a thread that stops
      at a yield. The instance [stops] in [Stops.v] adds them. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation.
Import ListNotations.
Local Open Scope list_scope.

(** ** Conditions *)

(** The addresses [a] and [b] are equal or different, or the shadow [s] is the
    constructor [c] with [n] fields. *)
Inductive cnd := Cmp (a b : vl) (r : bool) | Con (s : shdw) (c : cstr) (n : nat).
(** No shadow is the top value. *)
Definition none (_ : shdw) : Prop := False.
(** The relation without a top value implies the 2 other relations. *)
Lemma none_top s : none s → is_top s. Proof. intros []. Qed.
Lemma none_rank s : none s → no_rank s. Proof. intros []. Qed.
Lemma none_su g k s : none s → none (su_shdw g k s). Proof. auto. Qed.
Lemma up_none :
  (∀ v v', co_vl none eq v v' → co_vl no_rank eq v v' ∧ co_vl is_top eq v v') ∧
  (∀ v v', co_shdw none eq v v' → co_shdw no_rank eq v v' ∧ co_shdw is_top eq v v').
Proof.
  destruct (co_mono_all none no_rank eq eq none_rank) as (_ & A & _ & _ & B & _).
  destruct (co_mono_all none is_top eq eq none_top) as (_ & A' & _ & _ & B' & _).
  repeat split; auto.
Qed.

(** 2 parts of the semantics are equal when the analysis finds their abstract parts
    equal. *)
Lemma none_same :
  (∀ x y x0 y0, co_vl none eq x0 x → co_vl none eq y0 y → same_vl x y = true → x0 = y0) ∧
  (∀ x y x0 y0, co_shdw none eq x0 x → co_shdw none eq y0 y → same_shdw x y = true →
    x0 = y0) ∧
  (∀ x y x0 y0, co_st none eq x0 x → co_st none eq y0 y → same_st x y = true → x0 = y0).
Proof.
  destruct (co_mono_all none (late no_rank true) eq eq
    (fun s (H : none s) => match H with end))
    as (_ & Us & _ & _ & Uv & _ & Um).
  destruct (same_co_all true eq eq) as (_ & Ss & _ & _ & Sv & _ & Sm).
  destruct same_sound as (_ & Es & _ & _ & Ev & _ & Em).
  destruct same_rank_l as (_ & Ls & _ & _ & Lv & _ & Lm).
  destruct same_rank_r as (_ & Rs & _ & _ & Rv & _ & Rm).
  repeat split; intros x y x0 y0 Hx Hy Q.
  - apply Ev. rewrite (Sv _ _ (Uv _ _ Hx ltac:(auto)) _ _ (Uv _ _ Hy ltac:(auto))); auto;
      intros _; [exact (Lv _ _ Q)|exact (Rv _ _ Q)].
  - apply Es. rewrite (Ss _ _ (Us _ _ Hx ltac:(auto)) _ _ (Us _ _ Hy ltac:(auto))); auto;
      intros _; [exact (Ls _ _ Q)|exact (Rs _ _ Q)].
  - apply Em. rewrite (Sm _ _ (Um _ _ Hx ltac:(auto)) _ _ (Um _ _ Hy ltac:(auto))); auto;
      intros _; [exact (Lm _ _ Q)|exact (Rm _ _ Q)].
Qed.

(** A view relates a part of the semantics to the same part in a condition. The fields are
    the relations for addresses, for shadows and for states, and the 4 properties that a
    test on conditions needs. *)
Record view := {
  vw_v : vl → vl → Prop; vw_s : shdw → shdw → Prop; vw_m : st → st → Prop;
  vw_same_v : ∀ x y x0 y0, vw_v x0 x → vw_v y0 y → same_vl x y = true → x0 = y0;
  vw_same_s : ∀ x y x0 y0, vw_s x0 x → vw_s y0 y → same_shdw x y = true → x0 = y0;
  vw_same_m : ∀ x y x0 y0, vw_m x0 x → vw_m y0 y → same_st x y = true → x0 = y0;
  vw_deref : ∀ s0 m a, vw_s s0 (Deref m a) → ∃ m0 a0,
    s0 = Deref m0 a0 ∧ vw_m m0 m ∧ vw_v a0 a }.
(** In the view [weak], the 2 parts can differ in the bodies of closures. *)
Definition weak : view.
Proof.
  refine {| vw_v := co_vl none eq; vw_s := co_shdw none eq; vw_m := co_st none eq;
    vw_same_v := proj1 none_same; vw_same_s := proj1 (proj2 none_same);
    vw_same_m := proj2 (proj2 none_same) |}.
  intros s0 m a H. inversion H; subst; eauto.
Defined.
(** In the view [exact], the 2 parts are equal. *)
Definition exact : view.
Proof.
  refine {| vw_v := eq; vw_s := eq; vw_m := eq |}; [..|intros ? m a ->; eauto];
    intros x y ? ? -> ->; apply same_sound.
Defined.
(** The condition is true in the valuation [δ]. *)
Definition tr_in (G : view) (δ : valuation) (q : cnd) : Prop :=
  match q with
  | Cmp a b r => ∃ a0 b0, vw_v G a0 a ∧ vw_v G b0 b ∧ cmp δ a0 b0 r ∧ acmp a0 b0 = None
  | Con s c n => ∃ s0, vw_s G s0 s ∧ isc δ s0 c n
  end.
Notation tr := (tr_in weak).

(** Related states have related addresses of the next allocation. *)
Lemma new_at_none m m' k : co_st none eq m m' → co_vl none eq (new_at m k) (new_at m' k).
Proof.
  intros H. revert k. ind H; intros k; simpl; auto with cov.
Qed.

(** ** Lists of cases *)

(** Each case has a list of conditions and a leaf. *)
Definition cs (A : Type) := list (list cnd * A).
(** The 2 pairs of addresses are the same pair, in 1 of the 2 orders. *)
Definition same2 (a b a' b' : vl) : bool :=
  (same_vl a a' && same_vl b b') || (same_vl a b' && same_vl b a').
(** The 2 conditions cannot both be true. *)
Definition clash (q q' : cnd) : bool :=
  match q, q' with
  | Cmp a b r, Cmp a' b' r' => xorb r r' && same2 a b a' b'
  | Con s c n, Con s' c' n' =>
    same_shdw s s' && negb (String.eqb c c' && Nat.eqb n n')
  | _, _ => false
  end.
(** The 2 conditions are the same. *)
Definition dup (q q' : cnd) : bool :=
  match q, q' with
  | Cmp a b r, Cmp a' b' r' => eqb r r' && same2 a b a' b'
  | Con s c n, Con s' c' n' => same_shdw s s' && (String.eqb c c' && Nat.eqb n n')
  | _, _ => false
  end.
(** The conditions of [K1] and [K2] together, or no case when 2 of them clash. *)
Fixpoint glue (K1 K2 : list cnd) : list (list cnd) :=
  match K2 with
  | [] => [K1]
  | q :: K2 => if existsb (clash q) K1 then []
    else glue (if existsb (dup q) K1 then K1 else K1 ++ [q]) K2
  end.
(** Add 1 of the condition lists [Ks] to each case of [C]. *)
Definition join {A} (Ks : list (list cnd)) (C : cs A) : cs A :=
  flat_map (fun K =>
    flat_map (fun p => map (fun K' => (K', snd p)) (glue K (fst p))) C) Ks.
(** The sequence of 2 lists of cases. *)
Definition cbind {A B} (C : cs A) (f : A → cs B) : cs B :=
  flat_map (fun p => join [fst p] (f (snd p))) C.
(** Cases without a result. *)
Definition units (Ks : list (list cnd)) : cs unit := map (fun K => (K, tt)) Ks.

(** 1 case has true conditions, and its result has the property [P]. *)
Definition has {A} (δ : valuation) (C : cs A) (P : A → Prop) : Prop :=
  ∃ K a, In (K, a) C ∧ Forall (tr δ) K ∧ P a.
(** 1 list of conditions is true. *)
Definition some_in (G : view) (δ : valuation) (Ks : list (list cnd)) : Prop :=
  ∃ K, In K Ks ∧ Forall (tr_in G δ) K.
Notation some_of := (some_in weak).

Section lists.
  Context (δ : valuation) (H : good δ).
  (** The same pair of addresses has the same answer. *)
  Lemma same2_true (G : view) a b a' b' a0 b0 a1 b1 r r' : same2 a b a' b' = true →
    vw_v G a0 a → vw_v G b0 b → vw_v G a1 a' → vw_v G b1 b' →
    cmp δ a0 b0 r → cmp δ a1 b1 r' → r = r'.
  Proof.
    pose proof (vw_same_v G) as X.
    unfold same2. intros Q A B A' B' C C'.
    apply orb_prop in Q as [Q|Q]; apply andb_prop in Q as [Q1 Q2].
    - rewrite (X _ _ _ _ A A' Q1), (X _ _ _ _ B B' Q2) in C. eapply g_det; eauto.
    - rewrite (X _ _ _ _ A B' Q1), (X _ _ _ _ B A' Q2) in C. apply (g_sym δ H) in C.
      eapply g_det; eauto.
  Qed.
  (** Conditions that clash are not both true. *)
  Lemma clash_ok G q q' : clash q q' = true → tr_in G δ q → tr_in G δ q' → False.
  Proof.
    destruct q as [a b r|s c n], q' as [a' b' r'|s' c' n']; simpl; try discriminate.
    - intros [Q1 Q2]%andb_prop (a0 & b0 & A & B & C & _) (a1 & b1 & A' & B' & C' & _).
      rewrite (same2_true G _ _ _ _ _ _ _ _ _ _ Q2 A B A' B' C C') in Q1.
      now destruct r'.
    - intros [Q1 Q2]%andb_prop (s0 & A & C) (s1 & A' & C').
      rewrite (vw_same_s G _ _ _ _ A A' Q1) in C.
      destruct (g_fun δ H _ _ _ _ _ C C') as [-> ->].
      now rewrite String.eqb_refl, Nat.eqb_refl in Q2.
  Qed.
  (** A condition is true when the same condition is true. *)
  Lemma dup_ok G q q' : dup q q' = true → tr_in G δ q' → tr_in G δ q.
  Proof.
    destruct same_sound as (_ & Ss & _ & _ & Sv & _).
    destruct q as [a b r|s c n], q' as [a' b' r'|s' c' n']; simpl; try discriminate.
    - intros [Q1 Q2]%andb_prop. apply eqb_prop in Q1. subst r'.
      apply orb_prop in Q2 as [Q|Q]; apply andb_prop in Q as [Q3 Q4]; apply Sv in Q3, Q4;
        subst; auto. intros (a0 & b0 & A & B & C & E). exists b0, a0.
      repeat split; auto; [now apply g_sym|]. destruct (acmp b0 a0) eqn:X; auto.
      apply acmp_sym in X. congruence.
    - intros [Q1 Q2]%andb_prop. apply andb_prop in Q2 as [Q2 Q3].
      apply Ss in Q1. apply String.eqb_eq in Q2. apply Nat.eqb_eq in Q3. now subst.
  Qed.
  (** Each operation on lists keeps the true case. *)
  Lemma glue_ok K1 K2 : Forall (tr δ) K1 → Forall (tr δ) K2 → some_of δ (glue K1 K2).
  Proof.
    revert K1. induction K2 as [|q K2 IH]; intros K1 F1 F2; simpl.
    - exists K1. simpl. auto.
    - inversion F2 as [|? ? Q F]; subst. destruct (existsb (clash q) K1) eqn:E.
      + apply existsb_exists in E as (q' & I & E). rewrite Forall_forall in F1.
        destruct (clash_ok _ _ _ E Q (F1 _ I)).
      + apply IH; auto. destruct (existsb (dup q) K1); auto. apply Forall_app. auto.
  Qed.
  Lemma join_ok {A} Ks (C : cs A) P : some_of δ Ks → has δ C P → has δ (join Ks C) P.
  Proof.
    intros (K1 & I1 & F1) (K2 & a & I2 & F2 & HP).
    destruct (glue_ok K1 K2 F1 F2) as (K & I & F). exists K, a. repeat split; auto.
    apply in_flat_map. exists K1. split; auto. apply in_flat_map. exists (K2, a).
    split; auto. simpl. apply in_map_iff. exists K. auto.
  Qed.
  Lemma cbind_ok {A B} (C : cs A) (f : A → cs B) P Q : has δ C P →
    (∀ a, P a → has δ (f a) Q) → has δ (cbind C f) Q.
  Proof.
    intros (K & a & I & F & HP) Hf. pose proof (Hf a HP) as X.
    destruct (join_ok [K] (f a) Q) as (K' & b & I' & F' & HQ); auto.
    { exists K. simpl. auto. }
    exists K', b. repeat split; auto. apply in_flat_map. exists (K, a). auto.
  Qed.
  Lemma units_ok Ks : some_of δ Ks → has δ (units Ks) (fun _ => True).
  Proof.
    intros (K & I & F). exists K, tt. repeat split; auto. apply in_map_iff. eauto.
  Qed.
End lists.

(** ** The questions about a value *)

Section ask.
  Context (k : option nat).
  (** The condition on a shadow that has no write in its state. *)
  Definition at_con (s : shdw) (c : cstr) (n : nat) : list (list cnd) :=
    if fits k (rk_shdw s) then [[Con s c n]] else [[]].
  (** The condition on 2 addresses. A known comparison needs no condition. *)
  Definition at_cmp (a b : vl) (r : bool) : list (list cnd) :=
    match acmp a b with
    | Some r' => if eqb r r' then [[]] else []
    | None => if fits k (rk_vl a) && fits k (rk_vl b) then [[Cmp a b r]] else [[]]
    end.
  (** Each combination of 2 lists. *)
  Definition both (Ks Ks' : list (list cnd)) : list (list cnd) :=
    flat_map (fun K => flat_map (glue K) Ks') Ks.
  (** The conditions under which a value, a shadow or the cell [a] of the state [m] is
      the constructor [c] with [n] fields. A write gives 2 cases: the address [a] is
      the address of the write, or it is different. *)
  Fixpoint ask_vl (v : vl) (c : cstr) (n : nat) : list (list cnd) :=
    match v with
    | vl_cstr c' vs => if String.eqb c' c && Nat.eqb (vlen vs) n then [[]] else []
    | vl_sh s => ask_shdw s c n | _ => []
    end
  with ask_shdw s c n :=
    match s with Deref m a => ask_st m a c n | _ => at_con s c n end
  with ask_st m a c n :=
    match m with
    | st_mt _ => [] | st_ans _ => at_con (Deref m a) c n
    | st_ref m v => both (at_cmp a (new_at m 0) true) (ask_vl v c n) ++
        both (at_cmp a (new_at m 0) false) (ask_st m a c n)
    | st_put m b v => both (at_cmp a b true) (ask_vl v c n) ++
        both (at_cmp a b false) (ask_st m a c n)
    | st_flip m | st_fork m _ | st_next m _ => ask_st m a c n
    end.
  (** A value with the top value in it gives no condition. *)
  Definition ask (v : vl) (c : cstr) (n : nat) : list (list cnd) :=
    match rk_vl v with None => [[]] | Some _ => ask_vl v c n end.

  Context (δ : valuation) (H : good δ).
  (** Each function gives a list with true conditions when the answer is true. *)
  Lemma both_ok Ks Ks' : some_of δ Ks → some_of δ Ks' → some_of δ (both Ks Ks').
  Proof.
    intros (K1 & I1 & F1) (K2 & I2 & F2).
    destruct (glue_ok δ H K1 K2 F1 F2) as (K & I & F).
    exists K. split; auto. apply in_flat_map. exists K1. split; auto. apply in_flat_map.
    eauto.
  Qed.
  Lemma nil_ok : some_of δ [[]]. Proof. exists []. simpl. auto. Qed.
  Lemma at_con_ok s0 s c n :
    co_shdw none eq s0 s → isc δ s0 c n → some_of δ (at_con s c n).
  Proof.
    intros A C. unfold at_con. destruct (fits _ _); [|exact nil_ok].
    eexists. split; [now left|]. constructor; auto. exists s0. auto.
  Qed.
  Lemma at_cmp_ok a0 b0 a b r : co_vl no_rank eq a0 a → co_vl no_rank eq b0 b →
    cmp δ a0 b0 r → some_of δ (at_cmp a b r).
  Proof.
    intros A B C. unfold at_cmp. destruct (late_true no_rank eq) as (_ & Tv & _).
    pose proof (acmp_co true eq a0 a b0 b (Tv _ _ A) (Tv _ _ B)) as X.
    destruct (acmp a b) as [r'|] eqn:E.
    - destruct X as [X|(_ & X & _)]; [|discriminate]. symmetry in X.
      rewrite (g_det δ H _ _ _ _ C (g_known δ H _ _ _ X)).
      rewrite eqb_reflx. exact nil_ok.
    - destruct (fits k (rk_vl a) && fits k (rk_vl b))%bool eqn:F; [|exact nil_ok].
      apply andb_prop in F as [F1 F2]. apply fits_some in F1, F2.
      eexists. split; [now left|]. constructor; auto. exists a0, b0.
      repeat split; auto; try (apply strict_all; auto).
      destruct X as [X|(_ & _ & [X|X])]; congruence.
  Qed.
  (** The questions about a value have a list with true conditions. *)
  Lemma ask_all :
    (∀ c : comp, True) ∧
    (∀ s s0 c n, co_shdw none eq s0 s → isc δ s0 c n → some_of δ (ask_shdw s c n)) ∧
    (∀ σ : nv, True) ∧ (∀ w : wvl, True) ∧
    (∀ v v0 c n, co_vl none eq v0 v → isv δ v0 c n → some_of δ (ask_vl v c n)) ∧
    (∀ vs : vls, True) ∧
    (∀ m m0 a0 a c n, co_st none eq m0 m → co_vl none eq a0 a →
      isc δ (Deref m0 a0) c n → some_of δ (ask_st m a c n)).
  Proof.
    destruct up_none as [U _].
    assert (∀ m0 b0 b v0 a0 a c n Ks Ks', co_vl none eq a0 a → co_vl none eq b0 b →
      cell δ m0 b0 v0 a0 c n → (isv δ v0 c n → some_of δ Ks) →
      (isc δ (Deref m0 a0) c n → some_of δ Ks') →
      some_of δ (both (at_cmp a b true) Ks ++ both (at_cmp a b false) Ks')) as X.
    { intros m0 b0 b v0 a0 a c n Ks Ks' A B (r & R & C) K1 K2.
      pose proof (at_cmp_ok a0 b0 a b r (proj1 (U _ _ A)) (proj1 (U _ _ B)) R) as Q.
      destruct r.
      - destruct (both_ok _ _ Q (K1 C)) as (K & I & F). exists K. split; auto.
        apply in_or_app. auto.
      - destruct (both_ok _ _ Q (K2 C)) as (K & I & F). exists K. split; auto.
        apply in_or_app. auto. }
    apply dom_mutind; intros; auto; cbn [ask_shdw ask_vl ask_st];
      try (eapply at_con_ok; eassumption).
    - inversion H2; subst. eauto.
    - inversion H1; subst; destruct H2.
    - inversion H1; subst; [contradiction|]. eauto.
    - inversion H1; subst; destruct H2.
    - inversion H1; subst. destruct H2 as [<- <-].
      match goal with V : co_vls _ _ _ _ |- _ => rewrite (vlen_co _ _ _ _ V) end.
      rewrite String.eqb_refl, Nat.eqb_refl. exact nil_ok.
    - inversion H0; subst; destruct H1.
    - inversion H0; subst. destruct (g_mt δ H _ _ _ _ H2).
    - eapply at_con_ok; [|eassumption]. constructor; auto.
    - inversion H2; subst. apply (g_ref δ H) in H4. eapply X; eauto using new_at_none.
    - inversion H3; subst. apply (g_put δ H) in H5. eapply X; eauto.
    - inversion H1; subst. apply (g_flip δ H) in H3. eauto.
    - inversion H2; subst. apply (g_fork δ H) in H4. eauto.
    - inversion H2; subst. apply (g_next δ H) in H4. eauto.
  Qed.
End ask.

(** ** The cases of a trace *)

Section flat.
  Context (k : option nat).
  (** A branch adds its conditions, and a guard adds nothing. *)
  Fixpoint flat {A} (t : trace A) : cs A :=
    match t with
    | Bot => [] | Ret a => [([], a)] | Guard _ t => flat t
    | Match s bs => flat_map (fun b =>
        join (ask k (vl_sh s) (fst (fst b)) (snd (fst b))) (flat (snd b))) bs
    end.

  Context (δ : valuation) (H : good δ).
  (** A true answer has a list with true conditions. *)
  Lemma ask_ok v0 v c n : co_vl no_rank eq v0 v → isv δ v0 c n → some_of δ (ask k v c n).
  Proof.
    intros A C. unfold ask. destruct (rk_vl v) eqn:E; [|exact (nil_ok δ)].
    eapply (ask_all k δ H); [|exact C]. apply strict_all; auto. congruence.
  Qed.
  (** The path of a trace has a case with true conditions. *)
  Lemma flat_ok {A A'} (PA : A → A' → Prop) i t t' a :
    co_loose eq PA i t t' → pth δ t a → has δ (flat t') (PA a).
  Proof.
    intros T. revert i t t' T a.
    apply (co_tree_rule _ _ _ _ (fun _ t t' => ∀ a, pth δ t a → has δ (flat t') (PA a)));
      cbn [flat].
    - intros _ t' a [].
    - intros _ a a' Ha b E. apply pth_ret in E. subst. exists [], a'. simpl. auto.
    - intros _ u u' t t' _ IH a P. apply pth_guard in P. auto.
    - intros _ s s' bs bs' Hs F a P. apply pth_match in P as (c & n & C & P).
      assert (some_of δ (ask k (vl_sh s') c n)) as Q
        by (eapply ask_ok; [apply co_sh; exact Hs|exact C]).
      induction F as [|[[c1 n1] t] [p' t'] bs bs' [E K] _ IH]; simpl in P; [destruct P|].
      simpl in E, K. subst p'. cbn [flat_map fst snd].
      destruct (String.eqb c c1 && Nat.eqb n n1)%bool eqn:B.
      + apply andb_prop in B as [B1 B2]. apply String.eqb_eq in B1.
        apply Nat.eqb_eq in B2.
        subst c1 n1. destruct (join_ok δ H _ _ _ Q (K a P)) as (K1 & a' & I & F1 & HP).
        exists K1, a'. repeat split; auto. apply in_or_app. auto.
      + destruct (IH P) as (K1 & a' & I & F1 & HP). exists K1, a'. repeat split; auto.
        apply in_or_app. auto.
    - intros u t t' IH a P. apply pth_guard in P. auto.
    - intros s bs t' F a P. apply pth_match in P as (c & n & _ & P).
      destruct (sel_in c n bs) as [E|(b & I & E)]; rewrite E in P; [destruct P|].
      rewrite Forall_forall in F. eauto.
    - intros _ u' t t' _ IH a P. auto.
    - intros s' bs' b' t Hs I IH a P.
      assert (some_of δ (ask k (vl_sh s') (fst (fst b')) (snd (fst b')))) as Q.
      { unfold ask. cbn [rk_vl]. rewrite Hs. exact (nil_ok δ). }
      destruct (join_ok δ H _ _ _ Q (IH a P)) as (K1 & a' & I1 & F1 & HP).
      exists K1, a'. repeat split; auto. apply in_flat_map. eauto.
  Qed.
End flat.

(** ** The abstract linking *)

Section cases.
  Context (k : option nat) (N : nat).
  Notation en' := (linkb_t N). Notation lk' := (linkv_t N).
  (** The bound on the rank for the 2 parts of a leaf. *)
  Definition trimp (p : vl * st) : vl * st := (trim_vl k (fst p), trim_st k (snd p)).
  (** The cases of a trace with leaves in the bound. *)
  Definition cases_of (t : trace (vl * st)) : cs (vl * st) :=
    map (fun p => (fst p, trimp (snd p))) (flat k t).
  (** The cases of a condition after linking. *)
  Definition link_cnd (σ : nv) (m : st) (q : cnd) : cs unit :=
    match q with
    | Con s c n => cbind (flat k (link_shdw en' lk' σ m s)) (fun v => units (ask k v c n))
    | Cmp a b r => cbind (flat k (link_vl en' lk' σ m a)) (fun a' =>
        cbind (flat k (link_vl en' lk' σ m b)) (fun b' => units (at_cmp k a' b' r)))
    end.
  (** The linking of a leaf. *)
  Definition link_out (σ : nv) (m : st) (p : vl * st) : trace (vl * st) :=
    let* v := link_vl en' lk' σ m (fst p) in
    let* m1 := link_st en' lk' σ m (snd p) in Ret (v, m1).
  (** Linking of each case: first the conditions, and then the leaf. *)
  Definition link_c (σ : nv) (m : st) (C : cs (vl * st)) : cs (vl * st) :=
    flat_map (fun p => fold_right (fun q C => cbind (link_cnd σ m q) (fun _ => C))
      (cases_of (link_out σ m (snd p))) (fst p)) C.

  (** The relations of [bounded] for values, environments, states and leaves. *)
  Notation gvv := (co_vl is_top eq).
  Notation gee := (co_nv is_top eq).
  Notation gww := (co_wvl is_top eq).
  Notation gmm := (co_st is_top eq).
  Notation goo := (co_out is_top eq).
  (** The relation "sound" on traces. Each path of the trace has a case with true
      conditions, and the leaf of the case is above the leaf of the path. *)
  Definition gcs (t : trace (vl * st)) (C : cs (vl * st)) : Prop :=
    ∀ δ p, good δ → pth δ t p → has δ C (goo p).

  (** The cases of a sound trace are sound. *)
  Lemma cases_ok i t t' : co_loose eq (co_out no_rank eq) i t t' → gcs t (cases_of t').
  Proof.
    intros T δ p H P.
    destruct (flat_ok k δ H _ _ _ _ _ T P) as (K & p' & I & F & [G1 G2]).
    exists K, (trimp p'). repeat split; auto.
    - apply in_map_iff. exists (K, p'). auto.
    - apply (trim_all k eq). exact G1.
    - apply (trim_all k eq). exact G2.
  Qed.
  (** The same for the smaller relation of [bounded]. *)
  Lemma cases_top i t t' : co_tr is_top eq (co_outs is_top eq) i t t' →
    gcs t (cases_of t').
  Proof.
    intros T. apply (cases_ok i). apply (loose is_top) with (3 := T); auto using top_rank.
    destruct up_all as (Uv & _ & Um). intros j p p' [G1 G2].
    split; [apply Uv|apply Um]; now apply (late_all is_top eq j).
  Qed.
  (** The abstract linking of a value, after the change of the relation. *)
  Lemma link_loose n σ m σ' m' i : co_nv (nr i) eq σ σ' → co_st (nr i) eq m m' →
    (∀ s s', co_shdw (late is_top i) eq s s' → co_loose eq (co_vl no_rank eq) i
      (link_shdw (linkb n) (linkv n) σ m s) (link_shdw en' lk' σ' m' s')) ∧
    (∀ v v', co_vl (late is_top i) eq v v' → co_loose eq (co_vl no_rank eq) i
      (link_vl (linkb n) (linkv n) σ m v) (link_vl en' lk' σ' m' v')) ∧
    (∀ p p', co_out (late is_top i) eq p p' → co_loose eq (co_out no_rank eq) i
      (let* v := link_vl (linkb n) (linkv n) σ m (fst p) in
        let* m1 := link_st (linkb n) (linkv n) σ m (snd p) in Ret (v, m1))
      (link_out σ' m' p')).
  Proof.
    intros H1 H2. destruct (linkb_t_co N n) as [L1 L2].
    destruct (link_all _ _ _ _ L1 L2 eq eq_refl _ _ _ _ i H1 H2)
      as (_ & Ls & _ & _ & Lv & _ & Lm).
    assert (∀ {A A' : Type} (PA : bool → A → A' → Prop) PB t t',
      (∀ i a a', PA i a a' → PB a a') → co_tr no_rank eq PA i t t' →
        co_loose eq PB i t t')
      as X by (intros; eapply loose; eauto).
    repeat split; intros; try (eapply X; [|eauto]; intros j a a'; apply late_all).
    destruct H as [G1 G2]. unfold link_out.
    eapply co_bind; [eapply X; [|apply Lv, G1]; intros j a a'; apply late_all|].
    intros j v v' L Hv. eapply co_bind.
    - eapply co_up; [| | |exact L|
        eapply X; [|apply Lm, G2]; intros l a a'; apply late_all];
        intros l a a'; auto.
    - intros l m1 m1' _ Hm. constructor. split; auto.
  Qed.
  (** A true condition has a case after linking. *)
  Lemma link_cnd_ok n σ m σ' m' δ q : gee σ σ' → gmm m m' → good δ →
    tr (below (linkb n) (linkv n) σ m δ) q → has δ (link_cnd σ' m' q) (fun _ => True).
  Proof.
    intros H1 H2 Hδ Q. destruct up_all as (_ & Ue & Um). apply Ue in H1. apply Um in H2.
    apply (late_true no_rank eq) in H1, H2.
    destruct (link_loose n σ m σ' m' true H1 H2) as (Ls & Lv & _).
    assert (∀ v v', co_vl none eq v v' → co_vl (late is_top true) eq v v') as Tv
      by (intros; now apply late_true, up_none).
    assert (∀ s s', co_shdw none eq s s' → co_shdw (late is_top true) eq s s') as Ts
      by (intros; now apply late_true, up_none).
    destruct q as [a b r|s c i]; simpl in Q |- *.
    - destruct Q as (a0 & b0 & A & B & [(a1 & b1 & Pa & Pb & Q)|Q] & E); [|congruence].
      eapply (cbind_ok δ Hδ);
        [exact (flat_ok k δ Hδ _ _ _ _ _ (Lv _ _ (Tv _ _ A)) Pa)|].
      intros a2 A2. eapply (cbind_ok δ Hδ);
        [exact (flat_ok k δ Hδ _ _ _ _ _ (Lv _ _ (Tv _ _ B)) Pb)|].
      intros b2 B2. apply units_ok. eapply at_cmp_ok; eauto.
    - destruct Q as (s0 & A & v & Pv & Q).
      eapply (cbind_ok δ Hδ);
        [exact (flat_ok k δ Hδ _ _ _ _ _ (Ls _ _ (Ts _ _ A)) Pv)|].
      intros v2 V2. apply units_ok. eapply ask_ok; eauto.
  Qed.
  (** A case with true conditions before linking has a case after linking. *)
  Lemma link_case n σ m σ' m' C δ K p1 p p' : gee σ σ' → gmm m m' → good δ →
    In (K, p1) C → Forall (tr (below (linkb n) (linkv n) σ m δ)) K → goo p p1 →
    pth δ (let* v := link_vl (linkb n) (linkv n) σ m (fst p) in
      let* m1 := link_st (linkb n) (linkv n) σ m (snd p) in Ret (v, m1)) p' →
    has δ (link_c σ' m' C) (goo p').
  Proof.
    intros H1 H2 Hδ I F [G1 G2] P2. pose proof (link_cnd_ok n σ m σ' m' δ) as Lq.
    specialize (fun q => Lq q H1 H2 Hδ). destruct up_all as (_ & Ue & Um).
    apply Ue in H1. apply Um in H2. apply (late_true no_rank eq) in H1, H2.
    destruct (link_loose n σ m σ' m' true H1 H2) as (_ & _ & Lo).
    assert (has δ (cases_of (link_out σ' m' p1)) (goo p')) as X.
    { eapply (cases_ok true); [|exact Hδ|exact P2]. apply Lo.
      split; now apply late_true. }
    assert (has δ (fold_right (fun q C => cbind (link_cnd σ' m' q) (fun _ => C))
      (cases_of (link_out σ' m' p1)) K) (goo p')) as (K1 & p2 & I2 & F2 & G).
    { clear I. induction F as [|q K Q F IH]; simpl; auto.
      eapply (cbind_ok δ Hδ); [exact (Lq q Q)|intros; exact IH]. }
    exists K1, p2. repeat split; auto; try apply G.
    apply in_flat_map. exists (K, p1). auto.
  Qed.
  (** The abstract linking is sound. *)
  Theorem link_c_ok : link_sound gee gmm gcs link_c.
  Proof.
    intros n σ m t σ' m' C H1 H2 Ht δ p' Hδ P.
    destruct (link_tr_path _ _ σ m δ t p' P) as (p & P1 & P2).
    destruct (Ht _ _ (good_below (linkb n) (linkv n) σ m δ Hδ) P1)
      as (K & p1 & I & F & G).
    eapply link_case; eauto.
  Qed.

  (** ** An assumption about aliases *)

  (** Remove each case that has the opposite condition. *)
  Definition under (a b : vl) (r : bool) (C : cs (vl * st)) : cs (vl * st) :=
    filter (fun p => negb (existsb (clash (Cmp a b r)) (fst p))) C.
  (** After linking, the opposite condition has no case. *)
  Definition checked (σ : nv) (m : st) (a b : vl) (r : bool) : Prop :=
    link_cnd σ m (Cmp a b (negb r)) = [].
  (** A condition that clashes with the assumption is the opposite condition. *)
  Lemma clash_neg δ a b r q : good δ → clash (Cmp a b r) q = true → tr δ q →
    tr δ (Cmp a b (negb r)).
  Proof.
    intros H. destruct q as [a' b' r'|s c n]; [|discriminate]. simpl.
    intros [Q1 Q2]%andb_prop (a0 & b0 & A & B & C & E).
    assert (r' = negb r) as -> by now destruct r, r'.
    destruct same_sound as (_ & _ & _ & _ & S & _).
    apply orb_prop in Q2 as [Q|Q]; apply andb_prop in Q as [Q3 Q4];
      apply S in Q3, Q4; subst; [exists a0, b0|exists b0, a0]; repeat split; auto.
    - now apply g_sym.
    - destruct (acmp b0 a0) eqn:X; auto. apply acmp_sym in X. congruence.
  Qed.
  (** Linking can use the cases under an assumption that it checks. *)
  Theorem under_ok n σ m t σ' m' C a b r : gee σ σ' → gmm m m' → gcs t C →
    checked σ' m' a b r →
    gcs (link_tr (linkb n) (linkv n) σ m t) (link_c σ' m' (under a b r C)).
  Proof.
    intros H1 H2 Ht Hc δ p' Hδ P.
    destruct (link_tr_path _ _ σ m δ t p' P) as (p & P1 & P2).
    pose proof (good_below (linkb n) (linkv n) σ m δ Hδ) as Hb.
    destruct (Ht _ _ Hb P1) as (K & p1 & I & F & G).
    apply (link_case n σ m σ' m' _ δ K p1 p p'); auto. apply filter_In. split; auto.
    destruct (existsb _ _) eqn:E; auto. exfalso.
    apply existsb_exists in E as (q & Iq & E). simpl in Iq. rewrite Forall_forall in F.
    pose proof (clash_neg _ _ _ _ _ Hb E (F q Iq)) as X.
    destruct (link_cnd_ok n σ m σ' m' δ _ H1 H2 Hδ X) as (K' & u & I' & _).
    unfold checked in Hc. rewrite Hc in I'. destruct I'.
  Qed.

  (** ** The instance *)

  (** Replace the anchor 1 by the dead anchor in a condition. *)
  Definition kill_cnd (q : cnd) : cnd :=
    match q with
    | Cmp a b r => Cmp (su_vl (nm (rn (kap 1))) 0 a) (su_vl (nm (rn (kap 1))) 0 b) r
    | Con s c n => Con (su_shdw (nm (rn (kap 1))) 0 s) c n
    end.
  (** The branch of a known constructor. *)
  Fixpoint pick_c {A B} (c : cstr) (vs : list A)
    (bs : list (cstr * nat * (list A → cs B))) : cs B :=
    match bs with
    | [] => []
    | (c', n, h) :: bs =>
      if String.eqb c c' && Nat.eqb (List.length vs) n then h vs else pick_c c vs bs
    end%bool.
  (** The instance. A read, a call, a write and a yield are the operations of [bounded]
      and then the cases of the trace. A branch on a shadow adds its conditions to the
      cases of each branch. *)
  Definition cases : sig := {|
    V := vl; E := nv; W := wvl; M := st; T := cs (vl * st);
    e0 := E0; m0 := M0; emp := nv_mt; bd := nv_bd; ent := wvl_v; md := vl_exp;
    clos x e _ := let t := den_in (bounded k N) e in vl_clos x (fun _ => t) E0;
    con c vs := vl_cstr c (vls_of vs);
    addr m := trim_vl k (new_at m 0); coin m := trim_vl k (pick_at m 0);
    alloc := st_ref; toss := st_flip; spawn := st_fork;
    ret v m := [([], (v, m))]; seq C h := cbind C (fun p => h (fst p) (snd p));
    run σ m _ C := link_c σ m C;
    rd x := cases_of (rd (bounded k N) x);
    ap f a m := cases_of (ap (bounded k N) f a m);
    enter v h := match to_nv v with Some σ => h σ | None => [] end;
    knot x _ C h :=
      cbind (map (fun p => (map kill_cnd (fst p), snd p))
        (link_c (nv_bd x (wvl_an (F 1)) E0) M0 C)) (fun p =>
          let u := wvl_mu (su_vl (cl 1) 0 (fst p)) in
          h u (su_st (nm (sub 1 u)) 0 (snd p)));
    sw v bs :=
      match v with
      | vl_cstr c vs => pick_c c (of_vls vs) bs
      | vl_sh s => flat_map (fun '(c, i, h) =>
          join (ask k v c i) (h (map (trim_vl k) (fields s c i)))) bs
      | _ => []
      end;
    get a m := cases_of (get (bounded k N) a m);
    put a v m := cases_of (put (bounded k N) a v m);
    yld := cases_of (yld (bounded k N)) |}.

  (** ** The instance is sound *)

  (** The valuation before the anchor 1 is dead. *)
  Notation kl := (nm (rn (kap 1))).
  Definition alive (δ : valuation) : valuation := {|
    isc s c n := isc δ (su_shdw kl 0 s) c n;
    cmp a b r := cmp δ (su_vl kl 0 a) (su_vl kl 0 b) r |}.
  (** This valuation is in the class. *)
  Lemma isv_alive δ v c n : isv (alive δ) v c n ↔ isv δ (su_vl kl 0 v) c n.
  Proof. destruct v; simpl; try reflexivity. now rewrite vlen_su. Qed.
  Lemma good_alive δ : good δ → good (alive δ).
  Proof.
    intros H. assert (∀ m b v a c n, cell δ (su_st kl 0 m) (su_vl kl 0 b) (su_vl kl 0 v)
      (su_vl kl 0 a) c n → cell (alive δ) m b v a c n) as X.
    { intros m b v a c n (r & R & C). exists r. split; auto. destruct r; auto.
      now apply isv_alive. }
    constructor; simpl; intros.
    - eapply g_fun; eauto.
    - eapply g_det; eauto.
    - now apply g_sym.
    - eapply g_refl; eauto.
    - eapply g_new; eauto.
    - apply g_known; auto. now rewrite acmp_su.
    - now apply g_mt.
    - apply X. rewrite <- new_at_su. now apply g_ref.
    - apply X. now apply g_put.
    - eapply g_flip; eauto.
    - eapply g_fork; eauto.
    - eapply g_next; eauto.
  Qed.
  (** The path and the conditions before the replacement. *)
  Lemma pth_killg {A} δ (t : trace A) a : pth δ (killg 1 t) a → pth (alive δ) t a.
  Proof.
    revert t. unfold killg.
    set (f := tmap (su_vl kl 0) (su_shdw kl 0) (fun a : A => a)).
    apply (tree_mutind (fun t => pth δ (f t) a → pth (alive δ) t a)
      (fun bs => ∀ c n, pth δ (f (sel c n bs)) a → pth (alive δ) (sel c n bs) a)); auto;
      subst f; cbv beta.
    - intros u t IH P. cbn [tmap] in P. apply pth_guard in P. apply pth_guard. auto.
    - intros s bs IH P. cbn [tmap] in P. apply pth_match in P as (c & n & C & P).
      apply pth_match. exists c, n. split; auto. apply IH.
      pose proof (sel_map (tmap (su_vl kl 0) (su_shdw kl 0) (fun a : A => a))
        eq_refl c n bs) as E.
      cbv beta in E. now rewrite <- E.
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
  Lemma tr_kill δ q : tr (alive δ) q → tr δ (kill_cnd q).
  Proof.
    destruct (co_su_all none none_su eq eq kl kl) as (_ & Ks & _ & _ & Kv & _);
      [intros j i; constructor|intros j a a' <-; constructor; reflexivity|].
    destruct q as [a b r|s c n]; simpl.
    - intros (a0 & b0 & A & B & C & E). exists (su_vl kl 0 a0), (su_vl kl 0 b0).
      repeat split; auto. now rewrite acmp_su.
    - intros (s0 & A & C). exists (su_shdw kl 0 s0). auto.
  Qed.
  (** The branch of a known constructor is sound. *)
  Lemma pick_ok (vs vs' : list vl) c bs bs' : Forall2 gvv vs vs' →
    Forall2 (fun (b : cstr * nat * (list vl → trace (vl * st)))
      (b' : cstr * nat * (list vl → cs (vl * st))) => fst b = fst b' ∧
      ∀ vs vs', Forall2 gvv vs vs' → gcs (snd b vs) (snd b' vs')) bs bs' →
    gcs (pick_br c vs bs) (pick_c c vs' bs').
  Proof.
    intros Hv F. induction F as [|[[c1 i] h] [p h'] bs bs' [E K] _ IH]; simpl;
      [intros δ p H []|]. simpl in E, K. subst p.
    rewrite <- (Forall2_length Hv). destruct (_ && _)%bool; auto.
  Qed.

  (** Each operation is sound. *)
  Theorem cases_ops : ops_sound cases gvv gee gww gmm gcs.
  Proof.
    pose proof (bounded_ok k N) as Bk. destruct up_all as (Uv & Ue & Um).
    assert (∀ a, gcs Bot a) as Hb by (intros a δ p H []).
    constructor; try (simpl; auto with cov; fail).
    - intros x e t' _. exact (o_clos _ _ _ _ _ _ Bk x e _ (fun n =>
        denote_sound _ _ _ _ _ _ Bk e n)).
    - exact (o_con _ _ _ _ _ _ Bk).
    - exact (o_addr _ _ _ _ _ _ Bk).
    - exact (o_coin _ _ _ _ _ _ Bk).
    - intros v m v' m' H1 H2 δ p H P. apply pth_ret in P. subst. exists [], (v', m').
      simpl. repeat split; auto.
    - intros n t C h h' Ht K δ p H P. apply pth_bind in P as ([v m] & P1 & P2).
      eapply (cbind_ok δ H); [exact (Ht δ _ H P1)|]. intros [v' m'] [G1 G2].
      exact (K v m v' m' G1 G2 δ p H P2).
    - apply (run_link gee gmm gcs link_c); [exact Hb|exact link_c_ok].
    - intros n x. apply (cases_top false). exact (o_rd _ _ _ _ _ _ Bk n x).
    - intros n f f' a a' m m' Hf Ha Hm. apply (cases_top false).
      exact (o_ap _ _ _ _ _ _ Bk n f f' a a' m m' Hf Ha Hm).
    - intros n v v' h h' Hv K δ p H P. cbn [enter free] in P.
      pose proof (to_nv_co _ _ _ _ Hv) as X.
      apply pth_bind in P as (σ & P1 & P2). apply pth_oret in P1. rewrite P1 in X.
      cbn [enter cases]. destruct (to_nv v') as [σ'|]; [|destruct X].
      apply pth_demand in P2. exact (K σ σ' X δ p H P2).
    - intros n x e t C h h' Ht K δ p H P. cbn [knot free] in P.
      apply pth_bind in P as ([v m] & P1 & P2). apply pth_killg in P1.
      assert (gcs (linkb n (nv_bd x (wvl_an (F 1)) E0) M0 (den e))
        (link_c (nv_bd x (wvl_an (F 1)) E0) M0 C)) as L.
      { apply (run_link gee gmm gcs link_c) with (t := t);
          [exact Hb|exact link_c_ok| | |exact Ht]; auto 7 with cov. }
      destruct (L _ _ (good_alive δ H) P1) as (K1 & [v' m'] & I & F1 & [G1 G2]).
      simpl in G1, G2.
      assert (gvv (su_vl (cl 1) 0 v) (su_vl (cl 1) 0 v')) as Q.
      { eapply (co_su_all is_top top_su eq eq); [| |exact G1]; simpl; [constructor|].
        intros j a a' <-. destruct (Nat.eqb a 1); now constructor. }
      cbn [knot cases].
      eapply (cbind_ok δ H _ _ (fun p => p = (v', m'))).
      + exists (map kill_cnd K1), (v', m'). repeat split.
        * apply in_map_iff. exists (K1, (v', m')). auto.
        * apply Forall_map. eapply Forall_impl; [|exact F1]. intros q. apply tr_kill.
      + intros ? ->. cbn [fst snd]. eapply K; [| |exact H|exact P2]; [now constructor|].
        eapply (co_su_all is_top top_su eq eq); [| |exact G2]; simpl; [constructor|].
        intros j a a' <-. unfold sub. destruct (Nat.eqb a 1); now constructor.
    - intros n v v' bs bs' Hv F.
      assert (∀ s', v' = vl_sh s' → ∀ δ p c vs, good δ → isv δ v c (List.length vs) →
        pth δ (pick_br c vs bs) p →
        (∀ i, i = List.length vs →
          Forall2 gvv vs (map (trim_vl k) (fields s' c i))) →
        has δ (sw cases v' bs') (goo p)) as X.
      { intros s' -> δ p c vs H C P Hf. cbn [sw cases].
        assert (some_of δ (ask k (vl_sh s') c (List.length vs))) as Q
          by (eapply ask_ok; eauto).
        induction F as [|[[c1 i] h] [q h'] bs bs' [E K] _ IH]; simpl in P; [destruct P|].
        simpl in E, K. subst q. cbn [flat_map].
        destruct (String.eqb c c1 && Nat.eqb (List.length vs) i)%bool eqn:B.
        - apply andb_prop in B as [B1 B2]. apply String.eqb_eq in B1.
          apply Nat.eqb_eq in B2. subst c1 i.
          destruct (join_ok δ H _ _ _ Q (K _ _ (Hf _ eq_refl) δ p H P))
            as (K1 & a' & I & F1 & HP).
          exists K1, a'. repeat split; auto; try apply HP. apply in_or_app. auto.
        - destruct (IH P) as (K1 & a' & I & F1 & HP). exists K1, a'.
          repeat split; auto; try apply HP. apply in_or_app. auto. }
      destruct v as [σ|s|x b σ|c vs|i]; try (intros δ p H []; fail).
      + inversion Hv as [? s' Hs| |? s' Hs| | |]; subst.
        all: intros δ p H P; cbn [sw free] in P;
          apply pth_match in P as (c & n1 & C & P).
        all: assert (∃ vs, vs = fields s c n1 ∧ List.length vs = n1 ∧
          pth δ (pick_br c vs bs) p) as (vs & Ev & El & P').
        1,3: exists (fields s c n1); split; auto; split;
          [unfold fields; now rewrite length_map, length_seq|].
        1,2: clear - P; induction bs as [|[[c1 i] h] bs IH]; simpl in *; [exact P|];
          unfold fields at 1; rewrite length_map, length_seq;
          destruct (String.eqb c c1 && Nat.eqb n1 i)%bool eqn:B; auto;
          apply andb_prop in B as [B1 B2]; apply String.eqb_eq in B1;
          apply Nat.eqb_eq in B2; subst; exact P.
        all: apply (X s' eq_refl δ p c vs H); auto; [now rewrite El|].
        * intros i ->. apply fields_top; auto. now apply top_rank.
        * intros i ->. rewrite El. subst vs. apply fields_co. apply Uv. now apply co_sh.
      + inversion Hv as [? s' Hs| | | |? vs1 vs' Hs|]; subst.
        * intros δ p H P. cbn [sw free] in P.
          apply (X s' eq_refl δ p c (of_vls vs) H); auto.
          -- simpl. split; auto. now rewrite of_len.
          -- intros i ->. apply fields_top; auto. now apply top_rank.
        * cbn [sw free cases]. apply pick_ok; auto. now apply of_co.
    - intros n a m a' m' Ha Hm. apply (cases_top false).
      exact (o_get _ _ _ _ _ _ Bk n a m a' m' Ha Hm).
    - intros n a a' v v' m m' Ha Hv Hm. apply (cases_top false).
      exact (o_put _ _ _ _ _ _ Bk n a a' v v' m m' Ha Hv Hm).
    - intros n. apply (cases_top false). exact (o_yld _ _ _ _ _ _ Bk n).
  Qed.
End cases.

(** ** The result of a term *)

Section result.
  Context (k : option nat) (N : nat).
  (** When a trace gives a result in the world [W], some case of the summary has true
      conditions and tells this result. *)
  Lemma case_at J W r μ' C t : wfw W → gcs t C →
    wp (world J W (ends (Done r μ'))) (leafo J W (Done r μ')) t →
    ∃ K p', In (K, p') C ∧ Forall (tr (seen J W)) K ∧
      ∃ p, leaf J W r μ' p ∧ co_out is_top eq p p'.
  Proof.
    intros HW G F.
    assert (wp (eye (seen J W)) (leafo J W (Done r μ')) t) as F1.
    { eapply wp_ole; [| |exact F]; auto. repeat split; simpl; auto.
      intros u (c & μ & _ & _ & []). }
    apply wp_pth in F1. destruct F1 as (p & P & L).
    destruct (G _ _ (good_seen J W HW (or_intror (ev_lift J))) P) as (K & p' & I & T & O).
    exists K, p'. repeat split; auto. exists p. auto.
  Qed.
  (** A sound list of cases has a case that tells the result of a run. *)
  Lemma shows_case W r μ' C : wfw W → shows gcs W (Done r μ') C →
    ∃ J K p', In (K, p') C ∧ Forall (tr (seen J W)) K ∧ tells W r μ' p'.
  Proof.
    intros HW (t & G & J & F).
    destruct (case_at J W r μ' C t HW G F) as (K & p' & I & T & p & L & O).
    exists J, K, p'. repeat split; auto. exists J, p. auto.
  Qed.
  (** For each run of [e], some case of the summary has true conditions and tells the
      result. *)
  Theorem cases_result e ρ μ j r μ' : rwf_env anyl 0 ρ → rwf_st anyl μ →
    ev j e ρ μ = Some (Done r μ') → ∃ J K p', In (K, p') (den_in (cases k N) e) ∧
      Forall (tr (seen J (Some (ρ, μ)))) K ∧ tells (Some (ρ, μ)) r μ' p'.
  Proof.
    intros H1 H2 E. apply shows_case; [split; auto|].
    exact (denote_shows (cases k N) _ _ _ _ _ (cases_ops k N) ρ μ j e _ H1 H2 E).
  Qed.
  (** A condition about the start state or about 2 variables gives a fact about the
      inputs of the run. *)
  Lemma run_con J ρ μ x c n :
    isc (seen J (Some (ρ, μ))) (Deref (st_ans Init) (vl_sh (Read (Ans Init) x))) c n →
    ∃ i vs, rread x ρ = Some (r_ad i) ∧ nth_error (cells μ) i = Some (r_cstr c vs).
  Proof.
    intros (vs & R & _). inversion R as [| | |? ? μ0 i ? _ Rm1 Ra Nc| |]; subst.
    inversion Rm1 as [|? ? ? Rc1| | | | |]; subst.
    inversion Rc1 as [? ? E1| | | |]; subst. injection E1 as <- <-.
    inversion Ra as [|? ? Rs1| | |]; subst.
    inversion Rs1 as [|? ? ρ1 ? Rs2 E2| | | |]; subst.
    inversion Rs2 as [? ? ? Rc2| | | | |]; subst. inversion Rc2 as [? ? E3| | | |]; subst.
    injection E3 as <- <-. eauto.
  Qed.
  Lemma run_cmp J ρ μ x y r : cmp (seen J (Some (ρ, μ)))
      (vl_sh (Read (Ans Init) x)) (vl_sh (Read (Ans Init) y)) r → x ≠ y →
    ∃ i j, rread x ρ = Some (r_ad i) ∧ rread y ρ = Some (r_ad j) ∧ r = Nat.eqb i j.
  Proof.
    assert (∀ z i, Rv J (Some (ρ, μ)) (vl_sh (Read (Ans Init) z)) (r_ad i) →
      rread z ρ = Some (r_ad i)) as X.
    { intros z i A. inversion A as [|? ? Rs1| | |]; subst.
      inversion Rs1 as [|? ? ρ1 ? Rs2 E2| | | |]; subst.
      inversion Rs2 as [? ? ? Rc2| | | | |]; subst.
      inversion Rc2 as [? ? E3| | | |]; subst. now injection E3 as <- <-. }
    intros [(i & j & A & B & E)|E] D; [exists i, j; auto|].
    simpl in E. destruct (String.eqb_spec x y); [easy|discriminate].
  Qed.
  (** No condition is true in the empty world. *)
  Lemma tr_empty J q : ¬ tr (seen J None) q.
  Proof.
    destruct (R_empty J) as (_ & Es & _).
    destruct q as [a b r|s c n]; simpl.
    - intros (a0 & b0 & _ & _ & [(i & l & A & B & _)|E] & E'); [|congruence].
      inversion A; subst; [eapply Es; eauto|]. inversion B; subst; [eapply Es; eauto|].
      discriminate.
    - intros (s0 & _ & vs & R & _). eapply Es; eauto.
  Qed.

  (** The abstract result of the program that links [e1] and [e2]. *)
  Definition apart_c (ω : nat → bool) (e1 e2 : tm) : cs (vl * st) :=
    cbind (link_c k N nv_mt (st_mt ω) (den_in (cases k N) e1)) (fun p =>
      enter (cases k N) (fst p) (fun σ => link_c k N σ (snd p) (den_in (cases k N) e2))).
  (** For a closed program, a case without conditions tells the result. *)
  Theorem apart_case ω e1 e2 j r μ' :
    ev j (Link e1 e2) rnil (mk [] 0 ω [] None) = Some (Done r μ') →
    ∃ p', In ([], p') (apart_c ω e1 e2) ∧ tells None r μ' p'.
  Proof.
    intros E.
    destruct (shows_case None r μ' (apart_c ω e1 e2) I) as (J & K & p' & A & F & T).
    - apply (linked (cases k N) _ _ _ _ _ (link_c k N) (cases_ops k N) (link_c_ok k N)
        None nv_mt (st_mt ω) rnil (mk [] 0 ω [] None) nv_mt (st_mt ω) j e1 e2);
        auto with cov.
      + exact I.
      + exists 0. split; constructor.
    - destruct F as [|q K Q F]; [eauto|]. destruct (tr_empty J q Q).
  Qed.
End result.
