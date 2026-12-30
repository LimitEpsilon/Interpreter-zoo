(** * The step of a statement is 1 turn

    The threads of a source statement are its active parts. This file gives the relation
    between a statement and its threads. It proves that the turn of the thread of an
    active part does the step of this active part.

    ** Main definitions

    - [fin e ρ μ μ' w]: a turn runs [e] and ends in the state [μ']. The thread is done, or
      it waits with the code [w].
    - [ids n L]: the threads [L] with their numbers, from the number [n]. The last thread
      is first, because a parallel composition starts its right branch before it runs its
      left branch.
    - [nopar s]: the statement [s] has no parallel composition.
    - [at_leaf c s ρ]: the code [c] leads to the code of the active part [s].
    - [next θ f1 s f]: the function [f1] runs the statement [s], and then it runs [f].
    - [R θ cs s f I J]: the threads [I] run the statement [s], and then the last of them
      runs [f]. The list [I] has the order of the active parts. The cells [J] are the join
      cells.
    - [goes θ e ρ μ μ1 J i I1 I2 s f]: the turn of the thread [i] ends, and then the
      threads run the statement [s].

    ** Main results

    - [launch]: the term for a statement starts the threads of its active parts.
    - [leaf_step]: the step of an active part.
    - [step_R]: the turn of a thread does the step that [lval] gives.

    ** Notes

    - A parallel composition with 1 branch that is done is the other branch. Its join cell
      has the value false (rule [R_one]). So the relation has 1 more join cell than the
      statement shows. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel.
From Lagc Require Import Source Translate Run Expr Methods Relate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The run up to the end of the turn. The thread is done, or it waits with the code [w].
    *)
Definition fin (e : tm) (ρ : renv) (μ μ' : rst) (w : option cd) : Prop :=
  match w with
  | None => ∃ v, val e ρ μ v μ' | Some c => waits e ρ μ μ' (fst c) (up (snd c))
  end.
(** A run can go to a different term before the turn ends. *)
Lemma red_fin e ρ μ e1 ρ1 μ1 μ2 w : red e ρ μ e1 ρ1 μ1 → fin e1 ρ1 μ1 μ2 w →
  fin e ρ μ μ2 w.
Proof.
  intros H. destruct w; simpl; [apply red_waits; exact H|]. intros [v Hv]. exists v.
  eapply red_val; eauto.
Qed.

(** The threads [L] that a turn starts, with their numbers from [n]. The last thread is
    the first in the order of the active parts. *)
Fixpoint ids (n : nat) (L : list cd) : list (nat * cd) :=
  match L with [] => [] | c :: L => ids (S n) L ++ [(n, c)] end.
(** The threads of 2 lists, their numbers, and how many they are. *)
Lemma ids_app L1 : ∀ n L2, ids n (L1 ++ L2) = ids (n + List.length L1) L2 ++ ids n L1.
Proof.
  induction L1 as [|c L1 IH]; intros n L2; simpl; [rewrite Nat.add_0_r, app_nil_r; auto|].
  rewrite IH, app_assoc. do 2 f_equal. f_equal. lia.
Qed.
Lemma ids_fst L : ∀ n, map fst (ids n L) = rev (seq n (List.length L)).
Proof.
  induction L as [|c L IH]; intros n; simpl; auto. rewrite map_app, IH. reflexivity.
Qed.
Lemma ids_len L n : List.length (ids n L) = List.length L.
Proof. rewrite <- (length_map fst), ids_fst, length_rev, length_seq. reflexivity. Qed.
(** The thread that continues. *)
Definition self_ (i : nat) (w : option cd) : list (nat * cd) := map (pair i) (olist w).

(** 2 lists without duplicates and without a common element. *)
Lemma nodup_app {A} (l l' : list A) : NoDup (l ++ l') → NoDup l ∧ NoDup l' ∧
  ∀ a, In a l → ¬ In a l'.
Proof.
  intros H. split; [eapply NoDup_app_remove_r; eauto|].
  split; [eapply NoDup_app_remove_l; eauto|]. induction l as [|b l IH]; [intros ? []|].
  inversion H as [|? ? Hb Hl]; subst. intros a [<-|Ha]; [|apply IH; auto].
  intros X. apply Hb, in_or_app. auto.
Qed.

(** The statement has no parallel composition. So it always has 1 thread. *)
Fixpoint nopar (s : stmt) : Prop :=
  match s with
  | Co _ _ => False | Semi r s => nopar r ∧ nopar s
  | If _ s | While _ s | Await _ s | Atomic s => nopar s
  | Skip | Asgn _ _ | Call _ _ => True
  end.
Lemma nopar_ren δ s : nopar (ren δ s) → nopar s.
Proof. induction s; simpl; tauto. Qed.
Lemma nopar_leaves s : nopar s → leaves s = 1.
Proof. induction s; simpl; tauto. Qed.

(** A name of the translation is not a variable and not the module of the methods. *)
Ltac loc := split; [discriminate|intros; discriminate].

Section step.
  Context (M : table) (vM : rvl).
  Notation env := (env vM).

  (** The code of the thread leads to the code of the active part [s0]. *)
  Definition at_leaf (c : cd) (s0 : stmt) (ρ : renv) : Prop :=
    ∀ μ, clean μ → red (fst c) (up (snd c)) μ (ecode s0) (eenv s0 ρ) μ.
  (** The function [f1] continues with the statement [s] and then with [f]. *)
  Inductive next (θ : names) : cd → stmt → cd → Prop :=
    | next_semi X δ s0 ρ f : okS M X s0 → env θ X δ ρ → rread "k" ρ = Some (clo f) →
      next θ (tr true s0, ρ) (ren δ s0) f
    | next_loop X δ s0 ρ f ρw : leaf s0 → okS M X s0 → env θ X δ ρ →
      rread "k" ρ = Some (clo f) → at_leaf (App (Var "w") unit_, up ρw) s0 ρ →
      next θ (again, ρw) (ren δ s0) f.
  (** The threads [I] run the statement [s] and continue with [f]. The cells [J] are the
      join cells. *)
  Inductive R (θ : names) (cs : list rvl) :
    stmt → cd → list (nat * cd) → list nat → Prop :=
    | R_leaf X δ s0 ρ f i c : leaf s0 → okS M X s0 → env θ X δ ρ →
      rread "k" ρ = Some (clo f) → at_leaf c s0 ρ → R θ cs (ren δ s0) f [(i, c)] []
    | R_semi r s f f1 I J : R θ cs r f1 I J → next θ f1 s f → R θ cs (Semi r s) f I J
    | R_co r s f j ρj Ir Is Jr Js : R θ cs r (join, ρj) Ir Jr →
      R θ cs s (join, ρj) Is Js →
      rread "j" ρj = Some (r_ad j) → rread "k" ρj = Some (clo f) → cl ρj →
      nth_error cs j = Some (rbool true) → R θ cs (Co r s) f (Ir ++ Is) (j :: Jr ++ Js)
    | R_one s f j ρj I J : R θ cs s (join, ρj) I J → rread "j" ρj = Some (r_ad j) →
      rread "k" ρj = Some (clo f) → cl ρj → nth_error cs j = Some (rbool false) →
      R θ cs s f I (j :: J).

  (** The relations stay true when a source state gets more names. *)
  Lemma next_mono θ θ' f1 s f : next θ f1 s f → (∀ x a, θ x = Some a → θ' x = Some a) →
    next θ' f1 s f.
  Proof.
    intros H Hθ. destruct H; [eapply next_semi|eapply next_loop]; eauto;
      eapply env_mono; eauto.
  Qed.
  (** The relation needs only the names and the join cells. *)
  Lemma R_frame θ θ' cs cs' s f I J : R θ cs s f I J →
    (∀ x a, θ x = Some a → θ' x = Some a) →
    (∀ j, In j J → nth_error cs' j = nth_error cs j) → R θ' cs' s f I J.
  Proof.
    intros H Hθ. induction H as [X δ s0 ρ f i c H1 H2 H3 H4 H5|r s f f1 I J H IH N|
      r s f j ρj Ir Is Jr Js H1 IH1 H2 IH2 E1 E2 C E3|s f j ρj I J H IH E1 E2 C E3];
        intros F.
    - eapply R_leaf; eauto. eapply env_mono; eauto.
    - eapply R_semi; [apply IH; auto|eapply next_mono; eauto].
    - eapply R_co; eauto.
      + apply IH1. intros. apply F. right. apply in_or_app. auto.
      + apply IH2. intros. apply F. right. apply in_or_app. auto.
      + rewrite F; [exact E3|left; auto].
    - eapply R_one; eauto; [apply IH; intros; apply F; right; auto|].
      rewrite F; [exact E3|left; auto].
  Qed.
  (** The join cells are in the store. *)
  Lemma R_join θ cs s f I J : R θ cs s f I J → ∀ j, In j J → j < List.length cs.
  Proof.
    intros H. induction H as [| |r s f j ρj Ir Is Jr Js H1 IH1 H2 IH2 E1 E2 C E3|
      s f j ρj I J H IH E1 E2 C E3]; intros j' Hj; auto; [contradiction| |].
    - destruct Hj as [<-|Hj]; [apply nth_error_Some; congruence|].
      apply in_app_or in Hj as []; auto.
    - destruct Hj as [<-|Hj]; [apply nth_error_Some; congruence|auto].
  Qed.
  (** An active part is 1 active part. The threads are as many as the active parts. *)
  Lemma leaf_leaves s δ : leaf s → leaves (ren δ s) = 1.
  Proof. destruct s; try contradiction; reflexivity. Qed.
  Lemma R_leaves θ cs s f I J : R θ cs s f I J → List.length I = leaves s.
  Proof.
    intros H. induction H; simpl; auto.
    - rewrite leaf_leaves; auto. - rewrite length_app. congruence.
  Qed.

  (** ** The start of a statement *)
  Lemma run_leaf X δ s0 ρ θ : leaf s0 → env θ X δ ρ → at_leaf (run s0, ρ) s0 (up ρ).
  Proof.
    intros L H μ C. apply enter_ok; auto. split; [exact I|apply H].
  Qed.
  (** The term for a statement starts the threads of its active parts. When [c] is true,
      the thread [i] runs the first active part. A statement without a parallel
      composition makes no join cell. *)
  Lemma launch s : ∀ (c : bool) X δ θ ρ f μ i, okS M X s → env θ X δ ρ →
    rread "k" ρ = Some (clo f) → clean μ →
      (∀ x a, θ x = Some a → a < List.length (cells μ)) →
    ∃ w L J μ' cs, fin (tr c s) ρ μ μ' w ∧
      (if c then w ≠ None else w = None ∧ val (tr c s) ρ μ runit μ') ∧
      clean μ' ∧ forks μ' = forks μ ++ map clo L ∧ cells μ' = cells μ ++ cs ∧
      NoDup J ∧ (∀ j, In j J → List.length (cells μ) ≤ j) ∧ (nopar s → J = []) ∧
      R θ (cells μ') (ren δ s) f (self_ i w ++ ids (List.length (forks μ)) L) J.
  Proof.
    assert (∀ s, leaf s → ∀ (c : bool) X δ θ ρ f μ i, okS M X s → env θ X δ ρ →
      rread "k" ρ = Some (clo f) → clean μ →
      ∃ w L J μ' cs, fin (tr c s) ρ μ μ' w ∧
        (if c then w ≠ None else w = None ∧ val (tr c s) ρ μ runit μ') ∧
        clean μ' ∧ forks μ' = forks μ ++ map clo L ∧ cells μ' = cells μ ++ cs ∧
        NoDup J ∧ (∀ j, In j J → List.length (cells μ) ≤ j) ∧ (nopar s → J = []) ∧
        R θ (cells μ') (ren δ s) f (self_ i w ++ ids (List.length (forks μ)) L) J)
          as Leaf.
    { intros s0 Hl c X δ θ ρ f μ i K H Hk C. rewrite leaf_tr by exact Hl.
      assert (env θ X δ (up ρ)) as H' by (apply env_add; [exact H|loc|exact I]).
      destruct c; cbn [wait].
      - exists (Some (run s0, ρ)), [], [], μ, []. split; [apply waits_yield|].
        split; [discriminate|]. split; [exact C|]. simpl. rewrite !app_nil_r.
        split; auto. split; auto. split; [constructor|]. split; [contradiction|].
        split; [auto|]. eapply R_leaf; eauto. eapply run_leaf; eauto.
      - exists None, [(run s0, ρ)], [], (rfork μ (clo (run s0, ρ))), [].
        assert (val (Fork (Fn "_" (run s0))) ρ μ runit (rfork μ (clo (run s0, ρ)))) as V
          by apply val_fork, val_fn.
        split; [exists runit; exact V|]. split; [split; [reflexivity|]|].
        { exact V. }
        split; [apply clean_fork; [exact C|apply H]|]. split; [reflexivity|].
        simpl. rewrite !app_nil_r. split; auto. split; [constructor|].
        split; [contradiction|]. split; [auto|]. eapply R_leaf; eauto.
        eapply run_leaf; eauto. }
    induction s as [|x a|b s IH|r IHr s IHs|b s IH|r IHr s IHs|s IH|m a|b s IH];
      try (intros; eapply Leaf; [exact I|eauto..]; fail); clear Leaf;
      intros c X δ θ ρ f μ i [K1 K2] H Hk C Hθ.
    - (* a sequence *)
      set (ρ1 := rcons "k" (rw_v (clo (tr true s, ρ))) ρ).
      assert (env θ X δ ρ1)
        as H1 by (apply env_add; [exact H|loc|exact (en_cl _ _ _ _ _ H)]).
      destruct (IHr c X δ θ ρ1 (tr true s, ρ) μ i K1 H1 eq_refl C Hθ)
        as (w & L & J & μ' & cs & F & W & C' & Fk & Cs & Nd & Lj & Np & HR).
      exists w, L, J, μ', cs. split; [eapply red_fin; [apply red_let, val_fn|exact F]|].
      split.
      { destruct c; [exact W|]. destruct W as [W V]. split; [exact W|].
        eapply red_val; [apply red_let, val_fn|exact V]. }
      do 5 (split; [assumption|]). split; [intros [N _]; auto|]. cbn [ren].
      eapply R_semi; [exact HR|].
      eapply next_semi; eauto.
    - (* a parallel composition *)
      set (j := List.length (cells μ)). set (μ0 := ralloc μ (rbool true)).
      set (ρj := rcons "j" (rw_v (r_ad j)) ρ).
      assert (env θ X δ ρj) as Hj by (apply env_add; [exact H|loc|exact I]).
      set (ρ1 := rcons "k" (rw_v (clo (join, ρj))) ρj).
      assert (env θ X δ ρ1) as H1
        by (apply env_add; [exact Hj|loc|exact (en_cl _ _ _ _ _ Hj)]).
      assert (clean μ0) as C0 by (apply clean_alloc; [exact C|exact I]).
      assert (∀ x a, θ x = Some a → a < List.length (cells μ0)) as Hθ0.
      { intros x a E. simpl. rewrite length_app. specialize (Hθ x a E). lia. }
      destruct (IHs false X δ θ ρ1 (join, ρj) μ0 0 K2 H1 eq_refl C0 Hθ0)
        as (ws & Ls & Js & μ1 & cs1 & F1 & [-> V1] & C1 & Fk1 & Cs1 & Nd1 & Lj1 & _ &
          HR1).
      clear F1.
      assert (cl ρj) as Cj by apply Hj.
      set (ρ2 := rcons "_" (rw_v runit) ρ1).
      destruct (IHr c X δ θ ρ2 (join, ρj) μ1 i K1) as
        (w & Lr & Jr & μ2 & cs2 & F2 & W & C2 & Fk2 & Cs2 & Nd2 & Lj2 & _ & HR2).
      { apply env_add; [exact H1|loc|exact I]. }
      { reflexivity. } { exact C1. }
      { intros x a E. rewrite Cs1, length_app. specialize (Hθ0 x a E). lia. }
      exists w, (Ls ++ Lr), (j :: Jr ++ Js), μ2, ((rbool true :: cs1) ++ cs2).
      assert (cells μ0 = cells μ ++ [rbool true]) as E0 by reflexivity.
      assert (red (tr c (Co r s)) ρ μ (tr c r) ρ2 μ1) as Rd.
      { eapply red_trans; [apply red_let, val_ref, val_c0|].
        eapply red_trans; [apply red_let, val_fn|]. apply red_seq. exact V1. }
      split; [eapply red_fin; [exact Rd|exact F2]|]. split.
      { destruct c; [exact W|]. destruct W as [W V]. split; [exact W|].
        eapply red_val; [exact Rd|exact V]. } split; [exact C2|].
      split; [rewrite Fk2, Fk1, map_app, app_assoc; reflexivity|].
      split; [rewrite Cs2, Cs1, E0, <- !app_assoc; reflexivity|].
      assert (∀ j', In j' Js → j' < List.length (cells μ1))
        as Lj1' by (eapply R_join; eauto).
      assert (List.length (cells μ0) = S j) as Lc by (rewrite E0, length_app; simpl; lia).
      assert (List.length (cells μ0) ≤ List.length (cells μ1)) as Lc1
        by (rewrite Cs1, length_app; lia).
      split.
      { constructor; [|apply NoDup_app; auto; intros j' A B].
        - intros A. apply in_app_or in A as [A|A];
            [specialize (Lj2 _ A)|specialize (Lj1 _ A)]; lia.
        - specialize (Lj2 _ A). specialize (Lj1' _ B). lia. }
      split.
      { intros j' [<-|A]; [auto|]. apply in_app_or in A as [A|A];
          [specialize (Lj2 _ A)|specialize (Lj1 _ A)]; lia. }
      split; [intros []|]. cbn [ren]. rewrite ids_app, app_assoc.
      replace (List.length (forks μ) + List.length Ls) with (List.length (forks μ1))
        by (rewrite Fk1, length_app, length_map; reflexivity).
      eapply R_co; eauto; try reflexivity.
      + eapply R_frame; [exact HR1|auto|]. intros j' A. rewrite Cs2.
        apply nth_error_app1. auto.
      + rewrite Cs2, Cs1, E0, <- !app_assoc. rewrite nth_error_app2 by (unfold j; lia).
        unfold j. rewrite Nat.sub_diag. reflexivity.
  Qed.

  (** ** The end of a turn *)
  (** From the state [μ1] the turn of the thread [i] ends in [μ'], and the statement [s]
      goes on. The turn changes only the join cells [J] and the cells that it makes. A
      statement without a parallel composition gets no join cell. *)
  Definition goes (θ : names) (e : tm) (ρ : renv) (μ μ1 : rst) (J : list nat) (i : nat)
    (I1 I2 : list (nat * cd)) (s : stmt) (f : cd) : Prop :=
    ∃ w L J' μ', fin e ρ μ μ' w ∧ (w = None → L = []) ∧ clean μ' ∧
      forks μ' = forks μ1 ++ map clo L ∧ List.length (cells μ1) ≤ List.length (cells μ') ∧
      (∀ a, a < List.length (cells μ1) → ¬ In a J →
        nth_error (cells μ') a = nth_error (cells μ1) a) ∧
      NoDup J' ∧ (∀ j, In j J' → In j J ∨ List.length (cells μ1) ≤ j) ∧
      (J = [] → nopar s → J' = []) ∧
      R θ (cells μ') s f (I1 ++ (self_ i w ++ ids (List.length (forks μ1)) L) ++ I2) J'.
  (** A run can go to a different term first. *)
  Lemma goes_red θ e ρ μ e1 ρ1 μ0 μ1 J i I1 I2 s f : red e ρ μ e1 ρ1 μ0 →
    goes θ e1 ρ1 μ0 μ1 J i I1 I2 s f → goes θ e ρ μ μ1 J i I1 I2 s f.
  Proof.
    intros H (w & L & J' & μ' & F & G). exists w, L, J', μ'. split; auto.
    eapply red_fin; eauto.
  Qed.
  (** The turn starts the statement [s]. *)
  Lemma goes_tr X δ θ ρ f μ i s σ : okS M X s → env θ X δ ρ → rread "k" ρ = Some (clo f) →
    clean μ → agree θ σ μ → goes θ (tr true s) ρ μ μ [] i [] [] (ren δ s) f.
  Proof.
    intros K H Hk C A.
    destruct (launch s true X δ θ ρ f μ i K H Hk C (fun x a => agree_lt θ σ μ x a A))
      as (w & L & J & μ' & cs & F & W & C' & Fk & Cs & Nd & Lj & Np & HR).
    exists w, L, J, μ'. split; [exact F|]. split; [contradiction|]. split; [exact C'|].
    split; [exact Fk|]. split; [rewrite Cs, length_app; lia|].
    split; [intros a La _; rewrite Cs; apply nth_error_app1, La|]. split; [exact Nd|].
    split; [auto|]. split; [intros _ N; apply Np, (nopar_ren δ), N|].
    simpl. rewrite app_nil_r. exact HR.
  Qed.
  (** The continuation goes on with its statement. *)
  Lemma goes_next θ f1 s f μ i σ : next θ f1 s f → clean μ → agree θ σ μ →
    goes θ (fst f1) (up (snd f1)) μ μ [] i [] [] s f.
  Proof.
    intros N C A. destruct N as [X δ s0 ρ f K H Hk|X δ s0 ρ f ρw Hl K H Hk E].
    - eapply goes_tr; eauto. apply env_add; [exact H|loc|exact I].
    - exists (Some (App (Var "w") unit_, up ρw)), [], [], μ.
      split; [apply waits_yield|]. split; [auto|]. split; [exact C|].
      split; [simpl; rewrite app_nil_r; auto|]. split; [auto|]. split; [auto|].
      split; [constructor|]. split; [contradiction|]. split; [auto|].
      eapply R_leaf; eauto.
  Qed.

  (** The call of the continuation. *)
  Lemma go_ok ρ f μ : rread "k" ρ = Some (clo f) → red go ρ μ (fst f) (up (snd f)) μ.
  Proof. intros H. eapply red_app; [apply val_var, H|apply val_c0]. Qed.

  (** The step of an active part. *)
  Lemma leaf_step X δ θ ρ f σ μ i s : leaf s → okS M X s → env θ X δ ρ →
    rread "k" ρ = Some (clo f) → agree θ σ μ → clean μ →
    ∃ τ k μ1 Lc, lval 0 σ (ren δ s) = Some (τ, k) ∧ eff M vM θ σ μ τ μ1 Lc ∧
      match k with
      | None => red (ecode s) (eenv s ρ) μ (fst f) (up (snd f)) μ1
      | Some s' => goes θ (ecode s) (eenv s ρ) μ μ1 [] i [] [] s' f
      end.
  Proof.
    intros Hl K H Hk A C.
    assert (∀ b, incl (bvars b) X → ∀ ρ', env θ X δ ρ' →
      val (trb b) ρ' μ (rbool (bval σ (bren δ b))) μ) as B.
    { intros b Hb ρ' H'. apply trb_ok; [apply H'|exact C|].
      eapply holds_incl; [eapply env_holds; eauto|exact Hb]. }
    destruct s as [|x a|b s| |b s| |s|m a|b s]; try contradiction; cbn [okS] in K;
      cbn [ecode eenv]; unfold run; cbn [tr wait ren lval lval1].
    - do 4 eexists. split; [reflexivity|]. split; [apply eff_id; auto|]. apply go_ok, Hk.
    - destruct K as [Hx Ha].
      destruct (eff_put M vM θ σ μ X δ ρ x (aval σ (aren δ a)) A C H Hx)
        as (l & E1 & L1 & Ef).
      do 4 eexists. split; [reflexivity|]. split; [exact Ef|].
      eapply red_trans; [apply red_seq|apply go_ok; exact Hk].
      eapply val_put; [apply val_var, E1| |exact L1].
      apply tra_ok; [apply H|exact C|].
      eapply holds_incl; [eapply env_holds; eauto|auto].
    - destruct K as [Hb K]. do 4 eexists. split; [reflexivity|].
      split; [apply eff_id; auto|].
      pose proof (red_cond _ (tr true s) go _ _ _ _ (B b Hb ρ H)) as Rd.
      destruct (bval σ (bren δ b)).
      + eapply goes_red; [exact Rd|eapply goes_tr; eauto].
      + eapply red_trans; [exact Rd|apply go_ok, Hk].
    - destruct K as [Hb K]. do 4 eexists. split; [reflexivity|].
      split; [apply eff_id; auto|].
      set (ρw := rcons "w" (knot "w" "_" (loop_w b s) ρ) ρ).
      assert (env θ X δ (up ρw)) as H'.
      { apply env_add; [apply env_add; [exact H|loc|apply knot_cl, H]|loc|exact I]. }
      pose proof (red_cond _ (Let "k" (Fn "_" again) (tr true s)) go _ _ _ _
        (B b Hb _ H'))
        as Rd.
      destruct (bval σ (bren δ b)); [|eapply red_trans; [exact Rd|apply go_ok, Hk]].
      eapply goes_red; [eapply red_trans; [exact Rd|apply red_let, val_fn]|].
      destruct (goes_tr X δ θ (rcons "k" (rw_v (clo (again, up ρw))) (up ρw))
        (again, up ρw)
        μ i s σ K) as (w & L & J & μ' & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Np & F9);
        auto.
      { apply env_add; [exact H'|loc|apply H']. }
      exists w, L, J, μ'. do 8 (split; [assumption|]).
      split; [intros E [N _]; auto|]. eapply R_semi; [exact F9|].
      apply (next_loop θ X δ (While b s) ρ); auto; [split; auto|].
      intros μ2 C2. eapply red_app; [|apply val_c0]. apply val_var.
      cbn [snd up rread String.eqb Ascii.eqb Bool.eqb ρw]. apply knot_read, cl_any, H.
    - destruct K as [Hb K].
      destruct (atom_ok M vM θ X δ s Hb K ρ σ μ H A C)
        as (τ & v & μ1 & L & E1 & E2 & _ & E3).
      rewrite E1. do 4 eexists. split; [reflexivity|]. split; [exact E3|].
      eapply red_trans; [apply red_seq, E2|apply go_ok, Hk].
    - destruct K as [Hm Ha].
      destruct (eff_call M vM θ σ μ X δ ρ m a A C H Hm Ha) as (L & V & Ef).
      do 4 eexists. split; [reflexivity|]. split; [exact Ef|].
      eapply red_trans; [apply red_seq, V|apply go_ok, Hk].
    - destruct K as [Hb K]. do 4 eexists. split; [reflexivity|].
      split; [apply eff_id; auto|].
      set (ρw := rcons "w" (knot "w" "_" (loop_a b s) ρ) ρ).
      assert (env θ X δ (up ρw)) as H'.
      { apply env_add; [apply env_add; [exact H|loc|apply knot_cl, H]|loc|exact I]. }
      pose proof (red_cond _ (tr true s) again _ _ _ _ (B b Hb _ H')) as Rd.
      eapply goes_red; [exact Rd|].
      destruct (bval σ (bren δ b)); [eapply goes_tr; eauto|].
      exists (Some (App (Var "w") unit_, up ρw)), [], [], μ.
      split; [apply waits_yield|]. split; [auto|]. split; [exact C|].
      split; [simpl; rewrite app_nil_r; auto|]. split; [auto|]. split; [auto|].
      split; [constructor|]. split; [contradiction|]. split; [auto|].
      apply (R_leaf θ _ X δ (Await b s) ρ); auto; [split; auto|].
      intros μ2 C2. eapply red_app; [|apply val_c0]. apply val_var.
      cbn [snd up rread String.eqb Ascii.eqb Bool.eqb ρw]. apply knot_read, cl_any, H.
  Qed.

  (** ** The end of a branch *)

  (** The branch that ends last runs the rest. *)
  Lemma join_last ρj j f μ : rread "j" ρj = Some (r_ad j) → rread "k" ρj = Some (clo f) →
    nth_error (cells μ) j = Some (rbool false) →
      red join (up ρj) μ (fst f) (up (snd f)) μ.
  Proof.
    intros Ej Ek E. eapply red_trans; [|apply (go_ok (up ρj)), Ek].
    refine (red_cond _ _ _ _ _ false _ _). eapply val_get; [|exact E]. apply val_var, Ej.
  Qed.
  (** The branch that ends first writes false and stops. *)
  Lemma join_first ρj j μ : rread "j" ρj = Some (r_ad j) →
    nth_error (cells μ) j = Some (rbool true) →
    val join (up ρj) μ (rbool false) (rupd μ j (rbool false)).
  Proof.
    intros Ej E. eapply red_val.
    - refine (red_cond _ _ _ _ _ true _ _). eapply val_get; [|exact E]. apply val_var, Ej.
    - eapply val_put; [apply val_var, Ej|apply val_c0|]. apply nth_error_Some. congruence.
  Qed.

  (** The turn can also change more join cells. *)
  Lemma goes_weak θ e ρ μ μ1 J J1 i I1 I2 s f : goes θ e ρ μ μ1 J i I1 I2 s f →
    incl J J1 →
    goes θ e ρ μ μ1 J1 i I1 I2 s f.
  Proof.
    intros (w & L & J' & μ' & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & Np & F9) H.
    exists w, L, J', μ'. do 5 (split; [assumption|]). split; [auto|]. split; [exact F7|].
    split; [intros j Hj; destruct (F8 j Hj); auto|]. split; [|exact F9].
    intros ->. apply Np. destruct J as [|j J]; [auto|destruct (H j (or_introl eq_refl))].
  Qed.
  (** An element of 2 lists is in the first list or in the second list. *)
  Lemma split_app {A} (I1 I2 Ir Is : list A) p : Ir ++ Is = I1 ++ p :: I2 →
    (∃ I, Ir = I1 ++ p :: I ∧ I2 = I ++ Is) ∨ (∃ I, I1 = Ir ++ I ∧ Is = I ++ p :: I2).
  Proof.
    intros E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    - destruct l as [|q l]; simpl in E2.
      + right. exists []. rewrite app_nil_r in *. subst. auto.
      + injection E2 as <- ->. left. exists l. auto.
    - right. exists l. auto.
  Qed.

  (** The turn of a thread does the step of its active part. When the statement is done,
      the thread goes on with [f]. *)
  Lemma step_R θ σ μ i c : agree θ σ μ → clean μ → ∀ s f I J, R θ (cells μ) s f I J →
    (∀ j x, In j J → θ x ≠ Some j) → NoDup J → ∀ I1 I2, I = I1 ++ (i, c) :: I2 →
    ∃ τ k μ1 Lc, lval (List.length I1) σ s = Some (τ, k) ∧ eff M vM θ σ μ τ μ1 Lc ∧
      match k with
      | None => I1 = [] ∧ I2 = [] ∧ red (fst c) (up (snd c)) μ (fst f) (up (snd f)) μ1
      | Some s' => goes θ (fst c) (up (snd c)) μ μ1 J i I1 I2 s' f
      end.
  Proof.
    intros A C s f I J H. induction H as [X δ s0 ρ f i' c' H1 H2 H3 H4 H5|
      r s f f1 I J H IH N|r s f j ρj Ir Is Jr Js H1 IH1 H2 IH2 E1 E2 Cj E3|
      s f j ρj I J H IH E1 E2 Cj E3]; intros Dj Nd I1 I2 E.
    - destruct I1 as [|? [|]]; try discriminate. injection E as -> -> <-.
      destruct (leaf_step X δ θ ρ f σ μ i s0 H1 H2 H3 H4 A C)
        as (τ & k & μ1 & Lc & F1 & F2 & F3).
      exists τ, k, μ1, Lc. split; [exact F1|]. split; [exact F2|]. destruct k as [s'|].
      + eapply goes_red; [apply H5, C|exact F3].
      + split; auto. split; auto. eapply red_trans; [apply H5, C|exact F3].
    - destruct (IH Dj Nd I1 I2 E) as (τ & k & μ1 & Lc & F1 & F2 & F3).
      exists τ, (Some (semi k s)), μ1, Lc. cbn [lval]. rewrite F1. split; [reflexivity|].
      split; [exact F2|]. destruct k as [r'|]; cbn [semi].
      + destruct F3 as (w & L & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & Np &
                        G9).
        exists w, L, J', μ'. do 8 (split; [assumption|]).
        split; [intros E' [N' _]; auto|]. eapply R_semi; eauto.
      + destruct F3 as (-> & -> & F3). eapply goes_red; [exact F3|].
        eapply goes_weak; [eapply goes_next; [exact N|apply F2|apply F2]|].
        intros ? [].
    - inversion Nd as [|? ? Nj Nd']; subst. apply nodup_app in Nd' as (Nr & Ns & Nrs).
      assert (∀ j' x, In j' Jr → θ x ≠ Some j') as Dr
        by (intros; apply Dj; right; apply in_or_app; auto).
      assert (∀ j' x, In j' Js → θ x ≠ Some j') as Ds
        by (intros; apply Dj; right; apply in_or_app; auto).
      pose proof (R_leaves _ _ _ _ _ _ H1) as Lr.
      pose proof (R_join _ _ _ _ _ _ H1) as Jl.
      pose proof (R_join _ _ _ _ _ _ H2) as Js_l.
      assert (j < List.length (cells μ)) as Lj by (apply nth_error_Some; congruence).
      cbn [lval]. destruct (split_app _ _ _ _ _ E) as [(I & -> & ->)|(I & -> & ->)].
      + destruct (IH1 Dr Nr I1 I eq_refl) as (τ & k & μ1 & Lc & F1 & F2 & F3).
        rewrite length_app in Lr. simpl in Lr.
        rewrite (proj2 (Nat.ltb_lt _ _)) by lia. rewrite F1.
        exists τ, (co k (Some s)), μ1, Lc. split; [reflexivity|]. split; [exact F2|].
        assert (nth_error (cells μ1) j = Some (rbool true)) as E3'.
        { rewrite (ef_out _ _ _ _ _ _ _ _ F2); [exact E3|]. intros x. apply Dj. left.
        auto. }
        assert (∀ j', In j' Js → nth_error (cells μ1) j' = nth_error (cells μ) j') as Fs.
        { intros j' Hj'. apply (ef_out _ _ _ _ _ _ _ _ F2). intros x. apply Ds, Hj'. }
        pose proof (ef_len _ _ _ _ _ _ _ _ F2) as Ll.
        destruct k as [r'|]; cbn [co].
        * destruct F3 as (w & L & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & Np &
                          G9).
          exists w, L, (j :: J' ++ Js), μ'. do 5 (split; [assumption|]). split.
          { intros a La Na. apply G6; auto. intros Ha. apply Na. right.
            apply in_or_app. auto. }
          split.
          { constructor.
            - intros Ha. apply in_app_or in Ha as [Ha|Ha].
              + apply G8 in Ha as [Ha|Ha]; [apply Nj, in_or_app; auto|lia].
              + apply Nj, in_or_app. auto.
            - apply NoDup_app; auto. intros a Ha Hb. apply G8 in Ha as [Ha|Ha].
              + eapply Nrs; eauto. + specialize (Js_l _ Hb). lia. }
          split.
          { intros a [<-|Ha]; [left; left; auto|]. apply in_app_or in Ha as [Ha|Ha].
            - apply G8 in Ha as [Ha|Ha]; [|auto]. left. right. apply in_or_app. auto.
            - left. right. apply in_or_app. auto. }
          split; [discriminate|].
          assert (∀ a, a < List.length (cells μ1) → ¬ In a Jr →
            nth_error (cells μ') a = nth_error (cells μ1) a) as G6' by exact G6.
          rewrite !app_assoc. eapply R_co; eauto.
          { rewrite <- !app_assoc in *. exact G9. }
          { eapply R_frame; [exact H2|auto|]. intros a Ha. rewrite G6'; [auto| |].
            - specialize (Js_l _ Ha). lia. - intros Hb. eapply Nrs; eauto. }
          { rewrite G6'; [exact E3'|lia|]. intros Ha. apply Nj, in_or_app. auto. }
        * destruct F3 as (-> & -> & F3).
          exists None, [], (j :: Js), (rupd μ1 j (rbool false)).
          split; [eexists; eapply red_val; [exact F3|eapply join_first; eauto]|].
          split; [auto|]. split; [apply clean_upd; [apply F2|exact I]|].
          split; [simpl; rewrite app_nil_r; auto|]. split; [cbn; rewrite upd_len; auto|].
          split.
          { intros a La Na. cbn. apply upd_ne. intros ->. apply Na. left. auto. }
          split; [constructor; [intros Ha; apply Nj, in_or_app; auto|auto]|].
          split.
          { intros a [<-|Ha]; left; [left; auto|right; apply in_or_app; auto]. }
          split; [discriminate|]. simpl. eapply R_one; eauto.
          { eapply R_frame; [exact H2|auto|]. intros a Ha. cbn. rewrite upd_ne; [auto|].
            intros ->. apply Nj, in_or_app. auto. }
          { cbn. apply upd_eq. lia. }
      + destruct (IH2 Ds Ns I I2 eq_refl) as (τ & k & μ1 & Lc & F1 & F2 & F3).
        rewrite length_app.
        rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
        replace (List.length Ir + List.length I - leaves r) with (List.length I) by lia.
        rewrite F1.
        exists τ, (co (Some r) k), μ1, Lc. split; [reflexivity|]. split; [exact F2|].
        assert (nth_error (cells μ1) j = Some (rbool true)) as E3'.
        { rewrite (ef_out _ _ _ _ _ _ _ _ F2); [exact E3|]. intros x. apply Dj. left.
        auto. }
        assert (∀ j', In j' Jr → nth_error (cells μ1) j' = nth_error (cells μ) j') as Fs.
        { intros j' Hj'. apply (ef_out _ _ _ _ _ _ _ _ F2). intros x. apply Dr, Hj'. }
        pose proof (ef_len _ _ _ _ _ _ _ _ F2) as Ll.
        destruct k as [r'|]; cbn [co].
        * destruct F3 as (w & L & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & Np &
                          G9).
          exists w, L, (j :: Jr ++ J'), μ'. do 5 (split; [assumption|]). split.
          { intros a La Na. apply G6; auto. intros Ha. apply Na. right.
            apply in_or_app. auto. }
          split.
          { constructor.
            - intros Ha. apply in_app_or in Ha as [Ha|Ha].
              + apply Nj, in_or_app. auto.
              + apply G8 in Ha as [Ha|Ha]; [apply Nj, in_or_app; auto|lia].
            - apply NoDup_app; auto. intros a Ha Hb. apply G8 in Hb as [Hb|Hb].
              + eapply Nrs; eauto. + specialize (Jl _ Ha). lia. }
          split.
          { intros a [<-|Ha]; [left; left; auto|]. apply in_app_or in Ha as [Ha|Ha].
            - left. right. apply in_or_app. auto.
            - apply G8 in Ha as [Ha|Ha]; [|auto]. left. right. apply in_or_app. auto. }
          split; [discriminate|]. rewrite <- app_assoc. eapply R_co; eauto.
          { eapply R_frame; [exact H1|auto|]. intros a Ha. rewrite G6; [auto| |].
            - specialize (Jl _ Ha). lia. - intros Hb. eapply Nrs; eauto. }
          { rewrite G6; [exact E3'|lia|]. intros Ha. apply Nj, in_or_app. auto. }
        * destruct F3 as (-> & -> & F3).
          exists None, [], (j :: Jr), (rupd μ1 j (rbool false)).
          split; [eexists; eapply red_val; [exact F3|eapply join_first; eauto]|].
          split; [auto|]. split; [apply clean_upd; [apply F2|exact I]|].
          split; [simpl; rewrite app_nil_r; auto|]. split; [cbn; rewrite upd_len; auto|].
          split.
          { intros a La Na. cbn. apply upd_ne. intros ->. apply Na. left. auto. }
          split; [constructor; [intros Ha; apply Nj, in_or_app; auto|auto]|].
          split.
          { intros a [<-|Ha]; left; [left; auto|right; apply in_or_app; auto]. }
          split; [discriminate|]. simpl. rewrite !app_nil_r. eapply R_one; eauto.
          { eapply R_frame; [exact H1|auto|]. intros a Ha. cbn. rewrite upd_ne; [auto|].
            intros ->. apply Nj, in_or_app. auto. }
          { cbn. apply upd_eq. lia. }
    - inversion Nd as [|? ? Nj Nd']; subst.
      assert (∀ j' x, In j' J → θ x ≠ Some j') as Ds by (intros; apply Dj; right; auto).
      assert (j < List.length (cells μ)) as Lj by (apply nth_error_Some; congruence).
      destruct (IH Ds Nd' I1 I2 eq_refl) as (τ & k & μ1 & Lc & F1 & F2 & F3).
      exists τ, k, μ1, Lc. split; [exact F1|]. split; [exact F2|].
      assert (nth_error (cells μ1) j = Some (rbool false)) as E3'.
      { rewrite (ef_out _ _ _ _ _ _ _ _ F2); [exact E3|]. intros x. apply Dj. left. auto.
      }
      pose proof (ef_len _ _ _ _ _ _ _ _ F2) as Ll. destruct k as [r'|].
      + destruct F3 as (w & L & J' & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & Np &
                        G9).
        exists w, L, (j :: J'), μ'. do 5 (split; [assumption|]). split.
        { intros a La Na. apply G6; auto. intros Ha. apply Na. right. auto. }
        split.
        { constructor; auto. intros Ha. apply G8 in Ha as [Ha|Ha]; [auto|lia]. }
        split.
        { intros a [<-|Ha]; [left; left; auto|].
          apply G8 in Ha as [Ha|Ha]; [left; right|right]; auto. }
        split; [discriminate|]. eapply R_one; eauto. rewrite G6; [exact E3'|lia|auto].
      + destruct F3 as (-> & -> & F3). split; auto. split; auto.
        eapply red_trans; [exact F3|]. eapply join_last; eauto.
  Qed.
End step.
