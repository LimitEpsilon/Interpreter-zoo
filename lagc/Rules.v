(** * The source semantics as rules

    This file gives the semantics of [Source.v] as relations, with 1 rule for each case of
    a statement. It proves that the functions of [Source.v] have the results of the rules,
    and no other results. So the comparison is about the semantics with rules.

    ** Main definitions

    - [local_ σ s τ k]: the local level. The statement [s] makes 1 step in the state [σ],
      with the trace [τ] and the rest [k].
    - [wf sh]: each start of a method in the trace has a call before it.
    - [global M c c']: the global level.
    - [reach P n c]: the program can be in the configuration [c] after [n] steps.

    ** Main results

    - [lval_local]: the function [lval] agrees with the local rules.
    - [gstep_global]: the function [gstep] agrees with the rules of the global level.
    - [rules_run]: [reach P n c] is true exactly when the run of some labels has the
      configuration [c] after [n] steps.

    ** Notes

    - A path condition is true or false in a concrete state. So a rule with a condition
      has the condition as an assumption, and the trace has no path condition.
    - The rule for an atomic statement joins the traces of its steps. The rules give no
      result when the body does not end. The conditions on a program exclude loops in the
      body.
    - An infinite run of the rules has a label for each step. The selection of these
      labels as 1 sequence needs an axiom of choice. For this reason the theorems of
      [Compare.v] start from the labels. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From Lagc Require Import Source.
Import ListNotations.
Local Open Scope list_scope.

(** The local evaluation. *)
Inductive local_ (σ : state) : stmt → trace → option stmt → Prop :=
  | l_skip : local_ σ Skip [St σ] None
  | l_asgn x a : local_ σ (Asgn x a) [St σ; St (put σ x (aval σ a))] None
  | l_if_t b s : bval σ b = true → local_ σ (If b s) [St σ] (Some s)
  | l_if_f b s : bval σ b = false → local_ σ (If b s) [St σ] None
  | l_semi r s τ k : local_ σ r τ k → local_ σ (Semi r s) τ (Some (semi k s))
  | l_while_t b s : bval σ b = true →
      local_ σ (While b s) [St σ] (Some (Semi s (While b s)))
  | l_while_f b s : bval σ b = false → local_ σ (While b s) [St σ] None
  | l_co_l r s τ k : local_ σ r τ k → local_ σ (Co r s) τ (co k (Some s))
  | l_co_r r s τ k : local_ σ s τ k → local_ σ (Co r s) τ (co (Some r) k)
  | l_atomic s τ : local_ σ s τ None → local_ σ (Atomic s) τ None
  | l_atomic_more s τ1 s' τ2 : local_ σ s τ1 (Some s') →
      local_ (last_st σ τ1) (Atomic s') τ2 None → local_ σ (Atomic s) (chop τ1 τ2) None
  | l_call m a : local_ σ (Call m a) [St σ; InvE m (aval σ a); St σ] None
  | l_await_t b s : bval σ b = true → local_ σ (Await b s) [St σ] (Some s)
  | l_await_f b s : bval σ b = false → local_ σ (Await b s) [St σ] (Some (Await b s)).
(** Each activation of a method has a call before it. *)
Inductive wf : trace → Prop :=
  | wf_nil : wf [] | wf_st sh σ : wf sh → wf (sh ++ [St σ])
  | wf_inv sh m v : wf sh → wf (sh ++ [InvE m v])
  | wf_react sh m v : wf sh → number (m, v) (acts sh) < number (m, v) (calls sh) →
      wf (sh ++ [InvR m v]).
(** The composition of traces. *)
Inductive global (M : table) : config → config → Prop :=
  | g_run sh q1 s q2 τ k : local_ (cur sh) s τ k →
      global M (sh, q1 ++ s :: q2) (chop sh τ, q1 ++ olist k ++ q2)
  | g_start sh q m x s v y : meth M m = Some (x, s) →
      wf (chop sh [St (cur sh); InvR m v; St (cur sh)]) → cur sh y = None →
      global M (sh, q)
        (chop sh [St (cur sh); InvR m v; St (cur sh); St (put (cur sh) y v)],
        q ++ [ren (rn x y) s]).
(** The program can be in the configuration [c] after [n] steps. *)
Fixpoint reach (P : prog) (n : nat) (c : config) : Prop :=
  match n with
  | 0 => c = lstart P | S n => ∃ c0, reach P n c0 ∧ global (methods P) c0 c
  end.

(** ** Atomic statements *)
(** The composition of 3 traces. *)
Lemma chop_assoc τ1 τ2 τ3 : τ2 ≠ [] → chop (chop τ1 τ2) τ3 = chop τ1 (chop τ2 τ3).
Proof. destruct τ2; [contradiction|]. unfold chop. simpl. rewrite <- app_assoc. auto. Qed.
(** The trace of an atomic statement starts with the state. *)
Lemma atom_hd s : ∀ σ τ, atom σ s = Some τ → τ = St σ :: tl τ.
Proof.
  induction s; intros σ τ; cbn [atom]; try discriminate; try (intros [= <-]; reflexivity).
  - destruct (bval σ b); [apply IHs|intros [= <-]; reflexivity].
  - destruct (atom σ s1) as [τ1|] eqn:E1; [|discriminate].
    destruct (atom _ s2) as [τ2|]; [|discriminate]. intros [= <-].
    rewrite (IHs1 _ _ E1). reflexivity.
  - apply IHs.
Qed.
(** 1 step of an atomic body. *)
Lemma atom_step σ s τ k : local_ σ s τ k → okB s → atom σ s = match k with
  | None => Some τ | Some s' => option_map (chop τ) (atom (last_st σ τ) s') end ∧
  match k with None => True | Some s' => okB s' end.
Proof.
  induction 1 as [σ|σ x a|σ b s E|σ b s E|σ r s τ k H IH|σ b s E|σ b s E|σ r s τ k H IH|
    σ r s τ k H IH|σ s τ H IH|σ s τ1 s' τ2 H IH H' IH'|σ m a|σ b s E|σ b s E];
    cbn [okB atom]; intros K; try contradiction; try (split; auto; fail).
  - rewrite E. split; [|auto].
    destruct (atom σ s) as [τ|] eqn:F; simpl; rewrite F; [|auto].
    simpl. rewrite (atom_hd _ _ _ F) at 1. reflexivity.
  - rewrite E. auto.
  - destruct K as [K1 K2]. destruct (IH K1) as [E Kk]. rewrite E.
    destruct k as [r'|]; cbn [semi]; [|auto]. split; [|cbn; auto]. cbn [atom].
    destruct (atom _ r') as [τ1|] eqn:F; [|reflexivity]. simpl.
    rewrite last_chop by (apply (atom_hd _ _ _ F)).
    destruct (atom _ s) as [τ2|]; [|reflexivity]. simpl.
    rewrite chop_assoc; [reflexivity|].
    rewrite (atom_hd _ _ _ F). discriminate.
  - destruct (IH K). auto.
  - destruct (IH K) as [E Kk]. destruct (IH' Kk) as [E' _]. cbn [atom] in E'.
    rewrite E, E'. auto.
Qed.
(** The size of an atomic body. *)
Fixpoint size (s : stmt) : nat :=
  match s with
  | If _ s | Atomic s => S (size s) | Semi r s => S (size r + size s) | _ => 1
  end.
(** The body of an atomic statement can make a step, and all its steps give 1 trace. *)
Lemma atom_next n : ∀ s, size s ≤ n → okB s → ∀ σ,
  (∃ τ k, local_ σ s τ k ∧ match k with None => True | Some s' => size s' < size s end) ∧
  ∃ τ, local_ σ (Atomic s) τ None.
Proof.
  induction n as [|n IH]; intros s Ls K; [destruct s; simpl in Ls; lia|].
  assert (∀ σ, ∃ τ k, local_ σ s τ k ∧
    match k with None => True | Some s' => size s' < size s end) as A.
  { clear -IH Ls K. induction s; intros σ; cbn [okB size] in *; try contradiction.
    - do 2 eexists. split; [constructor|exact I].
    - do 2 eexists. split; [constructor|exact I].
    - destruct (bval σ b) eqn:E.
      + do 2 eexists. split; [apply l_if_t, E|simpl; lia].
      + do 2 eexists. split; [apply l_if_f, E|exact I].
    - destruct K as [K1 K2]. destruct (IHs1 ltac:(lia) K1 σ) as (τ & k & H & L).
      do 2 eexists. split; [apply l_semi, H|]. destruct k; simpl; lia.
    - destruct (proj2 (IH s ltac:(lia) K σ)) as (τ & H). do 2 eexists.
      split; [exact H|exact I].
    - do 2 eexists. split; [constructor|exact I]. }
  intros σ. split; [apply A|]. destruct (A σ) as (τ & k & H & L). destruct k as [s'|].
  - pose proof (proj2 (atom_step _ _ _ _ H K)) as K'.
    destruct (proj2 (IH s' ltac:(lia) K' (last_st σ τ))) as (τ2 & H2).
    eexists. eapply l_atomic_more; eauto.
  - eexists. apply l_atomic, H.
Qed.
(** The function [atom] is the evaluation of an atomic statement. *)
Lemma atom_local σ s τ k : okB s → local_ σ (Atomic s) τ k ↔ atom σ s = Some τ ∧ k = None.
Proof.
  intros K. split.
  - intros H. pose proof (atom_step _ _ _ _ H K) as [E _]. cbn [atom] in E.
    destruct k; [inversion H|auto].
  - intros [E ->]. destruct (proj2 (atom_next _ s (le_n _) K σ)) as (τ' & H).
    pose proof (atom_step _ _ _ _ H K) as [E' _]. cbn [atom] in E'. congruence.
Qed.

(** ** The step functions *)
(** Each atomic body has no loop, no [Co] and no [Await]. *)
Fixpoint okA (s : stmt) : Prop :=
  match s with
  | Atomic s => okB s | Semi r s | Co r s => okA r ∧ okA s
  | If _ s | While _ s | Await _ s => okA s | Skip | Asgn _ _ | Call _ _ => True
  end.
(** The conditions on a program include this condition, and a change of the names keeps
    it. *)
Lemma okS_okA M X s : okS M X s → okA s.
Proof. revert X. induction s; intros X; cbn [okS okA]; intuition eauto. Qed.
Lemma okB_ren δ s : okB s → okB (ren δ s).
Proof. induction s; cbn [okB ren]; tauto. Qed.
Lemma okA_ren δ s : okA s → okA (ren δ s).
Proof. induction s; cbn [okA ren]; intuition. apply okB_ren. auto. Qed.
(** The rest of a statement keeps the condition. *)
Definition okK (k : option stmt) : Prop :=
  match k with
  | None => True | Some s => okA s
  end.
Lemma okA_step σ s τ k : local_ σ s τ k → okA s → okK k.
Proof.
  induction 1; cbn [okA okK semi co]; intros K; try exact I; try tauto.
  - destruct k; cbn in *; tauto.
  - destruct k; cbn in *; tauto.
  - destruct k; cbn in *; tauto.
Qed.
(** The function [lval] has the result of each local rule, and no other result. *)
Lemma lval_local σ s : ∀ τ k, okA s → local_ σ s τ k ↔ ∃ j, lval j σ s = Some (τ, k).
Proof.
  assert (∀ s p, (∀ j, lval (S j) σ s = None) → lval 0 σ s = lval1 σ s →
    (∃ j, lval j σ s = Some p) ↔ lval1 σ s = Some p) as Z.
  { intros s0 p H H0. split; [intros [[|j] E]|intros E; exists 0]; congruence. }
  induction s; intros τ k K;
    try (rewrite Z by reflexivity; cbn [lval1]; split;
      [intros H; inversion H; subst;
        repeat match goal with E : bval _ _ = _ |- _ => rewrite E end; reflexivity|]);
    try (intros [= <- <-]; try destruct (bval σ b) eqn:E; constructor; auto; fail).
  - destruct K as [K1 K2]. cbn [lval]. split.
    + intros H. inversion H as [| | | |r0 s0 τ0 k0 H0| | | | | | | | |]; subst.
      apply IHs1 in H0 as [j E]; [|auto]. exists j. rewrite E. reflexivity.
    + intros [j E]. destruct (lval j σ s1) as [[τ1 k1]|] eqn:E1; [|discriminate].
      injection E as <- <-. constructor. apply IHs1; eauto.
  - destruct K as [K1 K2]. cbn [lval]. split.
    + intros H.
      inversion H as [| | | | | | |r0 s0 τ0 k0 H0|r0 s0 τ0 k0 H0| | | | |]; subst.
      * apply IHs1 in H0 as [j E]; [|auto]. exists j. pose proof (lval_lt _ _ _ _ E) as L.
        rewrite (proj2 (Nat.ltb_lt _ _) L), E. reflexivity.
      * apply IHs2 in H0 as [j E]; [|auto]. exists (leaves s1 + j).
        rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
        replace (leaves s1 + j - leaves s1) with j by lia. rewrite E. reflexivity.
    + intros [j E]. destruct (j <? leaves s1).
      * destruct (lval j σ s1) as [[τ1 k1]|] eqn:E1; [|discriminate].
        injection E as <- <-. apply l_co_l. apply IHs1; eauto.
      * destruct (lval _ σ s2) as [[τ1 k1]|] eqn:E1; [|discriminate].
        injection E as <- <-. apply l_co_r. apply IHs2; eauto.
  - rewrite Z by reflexivity. cbn [lval1 okA] in *. rewrite (atom_local σ s τ k K).
    destruct (atom σ s) as [τ1|]; simpl; [|split; [intros [[=] _]|discriminate]].
    split; [intros [[= ->] ->]; reflexivity|intros [= -> <-]; auto].
Qed.

(** ** The composition *)
(** The steps of a pool are the steps of its statements. *)
Lemma pick_app σ q1 q j : pick (width q1 + j) σ (q1 ++ q) =
  option_map (fun p => (fst p, q1 ++ snd p)) (pick j σ q).
Proof.
  induction q1 as [|s q1 IH]; simpl; [destruct (pick j σ q) as [[]|]; auto|].
  rewrite (proj2 (Nat.ltb_ge _ _)) by lia.
  replace (leaves s + width q1 + j - leaves s) with (width q1 + j) by lia. rewrite IH.
  destruct (pick j σ q); reflexivity.
Qed.
Lemma pick_some σ q : ∀ j τ q', pick j σ q = Some (τ, q') → ∃ q1 s q2 k i,
  q = q1 ++ s :: q2 ∧ lval i σ s = Some (τ, k) ∧ q' = q1 ++ olist k ++ q2.
Proof.
  induction q as [|s q IH]; intros j τ q'; cbn [pick]; [discriminate|].
  destruct (j <? leaves s).
  - destruct (lval j σ s) as [[τ1 k]|] eqn:E; [|discriminate]. intros [= <- <-].
    exists [], s, q, k, j. auto.
  - destruct (pick _ σ q) as [[τ1 q1]|] eqn:E; [|discriminate]. intros [= <- <-].
    destruct (IH _ _ _ E) as (q2 & s1 & q3 & k & i & -> & E1 & ->).
    exists (s :: q2), s1, q3, k, i. auto.
Qed.
(** The trace of a local rule starts with the state, and it starts no method. *)
Lemma local_trace σ s τ k : local_ σ s τ k → τ = St σ :: tl τ ∧ acts τ = [].
Proof.
  induction 1 as [| | | | | | | | | |σ s τ1 s' τ2 H [IH1 IH2] H' [IH3 IH4]| | |]; auto.
  split; [rewrite IH1; reflexivity|]. rewrite (acts_chop _ _ _ IH3), IH2, IH4.
  reflexivity.
Qed.
(** A trace that starts no method keeps the condition [wf]. *)
Lemma wf_app sh τ : wf sh → acts τ = [] → wf (sh ++ τ).
Proof.
  revert sh. induction τ as [|i τ IH]; intros sh H E; [rewrite app_nil_r; exact H|].
  change (i :: τ) with ([i] ++ τ). rewrite app_assoc. destruct i as [σ|m v|m v];
    [| |discriminate]; (apply IH; [constructor; exact H|exact E]).
Qed.
(** A method can start only when a call has no start. *)
Lemma wf_last sh m v σ : wf (sh ++ [InvR m v; St σ]) →
  number (m, v) (acts sh) < number (m, v) (calls sh).
Proof.
  change [InvR m v; St σ] with ([InvR m v] ++ [St σ]). rewrite app_assoc. intros H.
  inversion H as [E|sh' σ' H' E|sh' m' v' H' E|sh' m' v' H' L E];
    [destruct (sh ++ _); discriminate| |apply app_inj_tail in E as [_ [=]]..].
  apply app_inj_tail in E as [-> _].
  inversion H' as [E|sh' σ1 H1 E|sh' m' v' H1 E|sh' m' v' H1 L E];
    [destruct sh; discriminate|apply app_inj_tail in E as [_ [=]]..|].
  apply app_inj_tail in E as [-> [= -> ->]]. exact L.
Qed.
Lemma wf_start sh m v σ : wf sh → wf (chop sh [St σ; InvR m v; St σ]) ↔
  number (m, v) (acts sh) < number (m, v) (calls sh).
Proof.
  intros H. split; [apply wf_last|]. intros L.
  change (chop sh _) with (sh ++ ([InvR m v] ++ [St σ])). rewrite app_assoc.
  constructor. constructor; auto.
Qed.
(** A configuration that comes from a program. *)
Definition fine (c : config) : Prop := wf (fst c) ∧ Forall okA (snd c).
(** The function [gstep] has the result of each composition rule, and no other result. *)
Lemma gstep_global M c c' : fine c → global M c c' ↔ ∃ l, gstep M l c = Some c'.
Proof.
  destruct c as [sh q]. intros [W K]. cbn [fst snd] in *. split.
  - intros H. inversion H as [? q1 s q2 τ k L|? ? m x s v y E Wf F]; subst.
    + apply Forall_app in K as [_ K]. inversion K; subst.
      apply lval_local in L as [j L]; [|auto]. exists (Run (width q1 + j)). cbn [gstep].
      rewrite pick_app. cbn [pick].
      rewrite (proj2 (Nat.ltb_lt _ _) (lval_lt _ _ _ _ L)), L.
      reflexivity.
    + exists (Start m v y). cbn [gstep]. apply wf_start in Wf; [|exact W].
      rewrite E, F, (proj2 (Nat.ltb_lt _ _) Wf). reflexivity.
  - intros [[j|m v y] E]; cbn [gstep] in E.
    + destruct (pick j (cur sh) q) as [[τ q']|] eqn:P; [|discriminate]. injection E as <-.
      apply pick_some in P as (q1 & s & q2 & k & i & -> & L & ->).
      apply Forall_app in K as [_ K]. inversion K; subst. constructor.
      apply lval_local; eauto.
    + destruct (meth M m) as [[x s]|] eqn:Em; [|discriminate].
      destruct (cur sh y) eqn:F; [discriminate|].
      destruct (Nat.ltb_spec (number (m, v) (acts sh)) (number (m, v) (calls sh)));
        [|discriminate]. injection E as <-. constructor; auto. apply wf_start; auto.
Qed.
(** A step keeps the 2 properties. *)
Lemma global_fine M c c' : (∀ m x s, meth M m = Some (x, s) → okA s) → fine c →
  global M c c' → fine c'.
Proof.
  intros HM [W K] H. inversion H as [sh q1 s q2 τ k L|sh q m x s v y E Wf F]; subst;
    cbn [fst snd] in *; split; cbn [fst snd].
  - destruct (local_trace _ _ _ _ L) as [E1 E2]. apply wf_app; [exact W|].
    rewrite E1 in E2. exact E2.
  - apply Forall_app in K as [K1 K2]. inversion K2 as [|? ? Ks K3]; subst.
    apply Forall_app. split; [exact K1|]. apply Forall_app. split; [|exact K3].
    pose proof (okA_step _ _ _ _ L Ks). destruct k; repeat constructor. auto.
  - change (chop sh _) with (sh ++ ([InvR m v; St (cur sh)] ++ [St (put (cur sh) y v)])).
    rewrite app_assoc. constructor. exact Wf.
  - apply Forall_app. split; [exact K|]. repeat constructor. apply okA_ren. eauto.
Qed.

(** ** Runs *)

(** A run uses only its first labels. *)
Lemma lrun_ext P ls ls' n : (∀ k, k < n → ls k = ls' k) → lrun P ls n = lrun P ls' n.
Proof.
  induction n as [|n IH]; intros H; [reflexivity|]. cbn [lrun]. rewrite IH by auto.
  rewrite H by lia. reflexivity.
Qed.
(** The rules and the functions have the same configurations after each number of steps.
    *)
Theorem rules_run P n c : okP P → reach P n c ↔ ∃ ls, lrun P ls n = Some c.
Proof.
  intros [_ Km Ks].
  assert (∀ m x s, meth (methods P) m = Some (x, s) → okA s) as HM
    by (intros; eapply okS_okA; eauto).
  revert c. induction n as [|n IH]; intros c; cbn [reach lrun].
  - split; [intros ->; exists (fun _ => Run 0); reflexivity|intros [_ [= <-]];
      reflexivity].
  - assert (∀ n c, reach P n c → fine c) as F.
    { clear n IH c. induction n as [|n IH]; intros c; cbn [reach].
      - intros ->. split; [apply (wf_st []); constructor|]. repeat constructor. cbn.
        eapply okS_okA; eauto.
      - intros (c0 & R & G). eapply global_fine; eauto. }
    split.
    + intros (c0 & R & G). apply (gstep_global _ _ _ (F _ _ R)) in G as [l G].
      apply IH in R as [ls R]. exists (fun k => if k =? n then l else ls k).
      rewrite (lrun_ext P _ ls), R.
      * rewrite Nat.eqb_refl. exact G.
      * intros k Lk. destruct (Nat.eqb_spec k n); [lia|reflexivity].
    + intros [ls E]. destruct (lrun P ls n) as [c0|] eqn:E0; [|discriminate].
      assert (reach P n c0) as R by (apply IH; eauto). exists c0. split; [exact R|].
      apply gstep_global; eauto.
Qed.
