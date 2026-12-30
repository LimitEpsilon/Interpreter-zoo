(** * The local level in a symbolic state

    The local level of LAGC runs a statement in a state with unknown values. The result is
    a set of traces. Each trace has a path condition, that is a list of conditions on the
    unknown values. This file gives these rules. It proves that a run in a symbolic state
    gives each run in a concrete state.

    ** Main definitions

    - [sstate]: a symbolic state. It gives an arithmetic term to some variables, and the
      variables of these terms are the symbolic variables.
    - [slocal σ j s pc τ k]: the active part number [j] of the statement [s] makes 1 step
      in the symbolic state [σ]. The trace is [τ] with the path condition [pc], and the
      rest is [k].
    - [conc ρ σ]: the concretisation of [σ]. The state [ρ] gives the values of the
      symbolic variables.
    - [srun s σs pc τ k]: the statement [s] and its rests make 1 step in each state of the
      list [σs]. The path condition [pc] and the trace [τ] are those of all steps. The
      rest [k] is that of the last step.

    ** Main results

    - [slocal_conc], [conc_slocal]: the traces in a concrete state are the concretisations
      of the traces in the symbolic state whose path condition is true.
    - [slocal_lval]: the same for each active part.
    - [slocal_total]: for each active part and each concretisation, a step has a true path
      condition.
    - [srun_total]: for each list of states and each concretisation, a run has a true path
      condition. It uses all states, or it ends before.

    ** Notes

    - In LAGC a state gives the value [*] to a symbolic variable. Here the symbolic
      variables are not in the state, and [ρ] gives their values.
    - 2 states are functions, so the theorems compare their values and not the functions
      ([same_tr]). *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From Lagc Require Import Source Rules.
Import ListNotations.
Local Open Scope list_scope.

(** ** The rules *)

(** A symbolic state. *)
Definition sstate := var → option aexp.
Definition sput (σ : sstate) (x : var) (e : aexp) : sstate :=
  fun y => if String.eqb x y then Some e else σ y.
(** The value of a term and of a condition is a term and a condition on the symbolic
    variables. *)
Fixpoint seval (σ : sstate) (a : aexp) : aexp :=
  match a with
  | AVar x => match σ x with Some e => e | None => ANum 0 end | ANum n => ANum n
  | AAdd a b => AAdd (seval σ a) (seval σ b) | ASub a b => ASub (seval σ a) (seval σ b)
  end.
Fixpoint sbval (σ : sstate) (b : bexp) : bexp :=
  match b with
  | BLe a b => BLe (seval σ a) (seval σ b) | BNot b => BNot (sbval σ b)
  | BAnd b c => BAnd (sbval σ b) (sbval σ c)
  end.
(** An element of a symbolic trace, that is a state or a call of a method. *)
Inductive sitem := SSt (σ : sstate) | SInv (m : mname) (a : aexp).
Definition slast (σ : sstate) (τ : list sitem) : sstate :=
  fold_left (fun σ i => match i with SSt σ => σ | _ => σ end) τ σ.

(** The local level in a symbolic state. The active part number [j] makes the step. *)
Inductive slocal (σ : sstate) :
  nat → stmt → list bexp → list sitem → option stmt → Prop :=
  | s_skip : slocal σ 0 Skip [] [SSt σ] None
  | s_asgn x a : slocal σ 0 (Asgn x a) [] [SSt σ; SSt (sput σ x (seval σ a))] None
  | s_if_t b s : slocal σ 0 (If b s) [sbval σ b] [SSt σ] (Some s)
  | s_if_f b s : slocal σ 0 (If b s) [BNot (sbval σ b)] [SSt σ] None
  | s_semi j r s pc τ k : slocal σ j r pc τ k →
      slocal σ j (Semi r s) pc τ (Some (semi k s))
  | s_while_t b s : slocal σ 0 (While b s) [sbval σ b] [SSt σ]
      (Some (Semi s (While b s)))
  | s_while_f b s : slocal σ 0 (While b s) [BNot (sbval σ b)] [SSt σ] None
  | s_co_l j r s pc τ k : slocal σ j r pc τ k → slocal σ j (Co r s) pc τ (co k (Some s))
  | s_co_r j r s pc τ k : slocal σ j s pc τ k →
      slocal σ (leaves r + j) (Co r s) pc τ (co (Some r) k)
  | s_atomic j s pc τ : slocal σ j s pc τ None → slocal σ 0 (Atomic s) pc τ None
  | s_atomic_more j s pc1 τ1 s' pc2 τ2 : slocal σ j s pc1 τ1 (Some s') →
      slocal (slast σ τ1) 0 (Atomic s') pc2 τ2 None →
      slocal σ 0 (Atomic s) (pc1 ++ pc2) (τ1 ++ tl τ2) None
  | s_call m a : slocal σ 0 (Call m a) [] [SSt σ; SInv m (seval σ a); SSt σ] None
  | s_await_t b s : slocal σ 0 (Await b s) [sbval σ b] [SSt σ] (Some s)
  | s_await_f b s : slocal σ 0 (Await b s) [BNot (sbval σ b)] [SSt σ]
      (Some (Await b s)).
(** The number of the active part is not larger than the number of active parts. *)
Lemma slocal_lt σ j s pc τ k : slocal σ j s pc τ k → j < leaves s.
Proof. induction 1; simpl; lia. Qed.
(** The rest of a statement keeps the condition on atomic bodies. *)
Lemma slocal_okA σ j s pc τ k : slocal σ j s pc τ k → okA s → okK k.
Proof.
  induction 1; cbn [okA okK semi co]; intros K; try exact I; try tauto;
    destruct k; cbn in *; tauto.
Qed.

(** ** Concretisation *)

(** The values of a symbolic state, for the values [ρ] of the symbolic variables. *)
Definition conc (ρ : state) (σ : sstate) : state := fun x => option_map (aval ρ) (σ x).
(** The path condition is true. *)
Definition true_in (ρ : state) (pc : list bexp) : Prop :=
  Forall (fun b => bval ρ b = true) pc.
(** The concrete state has the values of the symbolic state. *)
Definition same_st (ρ : state) (σs : sstate) (σ : state) : Prop :=
  ∀ x, σ x = conc ρ σs x.
(** The concrete trace is the concretisation of the symbolic trace. *)
Definition same_item (ρ : state) (i : sitem) (j : item) : Prop :=
  match i, j with
  | SSt σs, St σ => same_st ρ σs σ | SInv m a, InvE m' v => m = m' ∧ v = aval ρ a
  | _, _ => False
  end.
Definition same_tr (ρ : state) : list sitem → trace → Prop := Forall2 (same_item ρ).

(** The values of terms and of conditions. *)
Lemma seval_ok ρ σs σ a : same_st ρ σs σ → aval ρ (seval σs a) = aval σ a.
Proof.
  intros H. induction a; simpl; auto. unfold look at 1. rewrite H. unfold conc.
  destruct (σs x); reflexivity.
Qed.
Lemma sbval_ok ρ σs σ b : same_st ρ σs σ → bval ρ (sbval σs b) = bval σ b.
Proof.
  intros H. induction b; simpl; rewrite ?(seval_ok ρ σs σ), ?IHb, ?IHb1, ?IHb2; auto.
Qed.
Lemma sput_ok ρ σs σ x a : same_st ρ σs σ →
  same_st ρ (sput σs x (seval σs a)) (put σ x (aval σ a)).
Proof.
  intros H y. unfold put, sput, conc. destruct (String.eqb x y); [|apply H].
  simpl. rewrite (seval_ok ρ σs σ); auto.
Qed.
Lemma slast_ok ρ τs τ : same_tr ρ τs τ → ∀ σs σ, same_st ρ σs σ →
  same_st ρ (slast σs τs) (last_st σ τ).
Proof.
  induction 1 as [|i j τs τ H _ IH]; intros σs σ E; [exact E|]. simpl. apply IH.
  destruct i, j; try contradiction; auto.
Qed.
Lemma tl_ok ρ τs τ : same_tr ρ τs τ → same_tr ρ (tl τs) (tl τ).
Proof. destruct 1; [constructor|auto]. Qed.

(** The first element of a trace is the state. *)
Lemma slocal_hd σ j s pc τ k : slocal σ j s pc τ k → τ = SSt σ :: tl τ.
Proof. induction 1; try reflexivity; auto. rewrite IHslocal1. reflexivity. Qed.
(** The calls of a symbolic trace, with their values. *)
Definition scalls (ρ : state) (τ : list sitem) : list (mname * nat) :=
  flat_map (fun i => match i with SInv m a => [(m, aval ρ a)] | _ => [] end) τ.
Lemma scalls_ok ρ τs τ : same_tr ρ τs τ → scalls ρ τs = calls τ.
Proof.
  induction 1 as [|i j τs τ H _ IH]; [reflexivity|]. simpl. rewrite IH.
  destruct i, j; try contradiction; auto. destruct H as [-> ->]. reflexivity.
Qed.

(** A trace whose path condition is true gives a trace in the concrete state. *)
Theorem slocal_conc ρ σs j s pc τs k : slocal σs j s pc τs k → true_in ρ pc →
  ∀ σ, same_st ρ σs σ → ∃ τ, local_ σ s τ k ∧ same_tr ρ τs τ.
Proof.
  unfold true_in, same_tr.
  induction 1 as [σs|σs x a|σs b s|σs b s|σs j r s pc τs k H IH|σs b s|σs b s|
    σs j r s pc τs k H IH|σs j r s pc τs k H IH|σs j s pc τs H IH|
    σs j s pc1 τ1 s' pc2 τ2 H1 IH1 H2 IH2|σs m a|σs b s|σs b s]; intros T σ E;
    try (destruct (IH T σ E) as (τ & L & S); eauto using local_; fail);
    try (inversion T as [|? ? B _]; subst; simpl in B; rewrite (sbval_ok ρ σs σ) in B
      by exact E; try apply negb_true_iff in B);
    try (eexists; split; [constructor; eauto|repeat constructor; exact E]; fail).
  - eexists. split; [constructor|]. constructor; [exact E|].
    constructor; [apply sput_ok, E|constructor].
  - apply Forall_app in T as [T1 T2]. destruct (IH1 T1 σ E) as (τ & L1 & S1).
    destruct (IH2 T2 (last_st σ τ)) as (τ' & L2 & S2); [eapply slast_ok; eauto|].
    exists (chop τ τ'). split; [eapply l_atomic_more; eauto|]. unfold chop.
    apply Forall2_app; [exact S1|apply tl_ok, S2].
  - eexists. split; [constructor|]. constructor; [exact E|].
    constructor; [split; [auto|symmetry; apply seval_ok, E]|].
    constructor; [exact E|constructor].
Qed.
(** Each trace in the concrete state comes from a trace whose path condition is true. *)
Theorem conc_slocal ρ σ s τ k : local_ σ s τ k → ∀ σs, same_st ρ σs σ →
  ∃ j pc τs, slocal σs j s pc τs k ∧ true_in ρ pc ∧ same_tr ρ τs τ.
Proof.
  unfold true_in, same_tr.
  induction 1 as [σ|σ x a|σ b s B|σ b s B|σ r s τ k H IH|σ b s B|σ b s B|
    σ r s τ k H IH|σ r s τ k H IH|σ s τ H IH|σ s τ1 s' τ2 H1 IH1 H2 IH2|σ m a|
    σ b s B|σ b s B]; intros σs E;
    try (destruct (IH σs E) as (j & pc & τs & L & T & S); do 3 eexists;
      split; [econstructor; exact L|auto]; fail);
    try (rewrite <- (sbval_ok ρ σs σ) in B by exact E);
    try (do 3 eexists; split; [constructor|]; split;
      [repeat constructor; simpl; rewrite B; reflexivity|repeat constructor; exact E];
      fail).
  - do 3 eexists. split; [constructor|]. split; [constructor|]. constructor; [exact E|].
    constructor; [apply sput_ok, E|constructor].
  - destruct (IH1 σs E) as (j1 & pc1 & τs1 & L1 & T1 & S1).
    destruct (IH2 (slast σs τs1)) as (j2 & pc2 & τs2 & L2 & T2 & S2);
      [eapply slast_ok; eauto|].
    pose proof (slocal_lt _ _ _ _ _ _ L2). simpl in H. replace j2 with 0 in L2 by lia.
    exists 0, (pc1 ++ pc2), (τs1 ++ tl τs2).
    split; [eapply s_atomic_more; eauto|].
    split; [apply Forall_app; auto|]. apply Forall2_app; [exact S1|apply tl_ok, S2].
  - do 3 eexists. split; [constructor|]. split; [constructor|]. constructor; [exact E|].
    constructor; [split; [auto|symmetry; apply seval_ok, E]|].
    constructor; [exact E|constructor].
Qed.
(** The same 2 facts for each active part. *)
Theorem slocal_lval ρ s : okA s → ∀ σs σ j, same_st ρ σs σ →
  (∀ pc τs k, slocal σs j s pc τs k → true_in ρ pc →
    ∃ τ, lval j σ s = Some (τ, k) ∧ same_tr ρ τs τ) ∧
  (∀ τ k, lval j σ s = Some (τ, k) →
    ∃ pc τs, slocal σs j s pc τs k ∧ true_in ρ pc ∧ same_tr ρ τs τ).
Proof.
  assert (∀ s, okA s → leaves s = 1 → ∀ σs σ j, same_st ρ σs σ →
    (∀ pc τs k, slocal σs j s pc τs k → true_in ρ pc →
      ∃ τ, lval j σ s = Some (τ, k) ∧ same_tr ρ τs τ) ∧
    (∀ τ k, lval j σ s = Some (τ, k) →
      ∃ pc τs, slocal σs j s pc τs k ∧ true_in ρ pc ∧ same_tr ρ τs τ)) as One.
  { intros s0 K W σs σ j E. split.
    - intros pc τs k L T. destruct (slocal_conc _ _ _ _ _ _ _ L T σ E) as (τ & L' & S).
      apply lval_local in L' as [j' E']; [|exact K]. exists τ. split; [|exact S].
      apply slocal_lt in L. pose proof (lval_lt _ _ _ _ E').
      replace j with j' by lia. exact E'.
    - intros τ k E'. pose proof (lval_lt _ _ _ _ E') as Lt.
      assert (local_ σ s0 τ k) as L by (apply lval_local; eauto).
      destruct (conc_slocal ρ _ _ _ _ L σs E) as (j' & pc & τs & L' & T & S).
      pose proof (slocal_lt _ _ _ _ _ _ L'). replace j with j' by lia. eauto. }
  induction s as [| | |r IHr s IHs| |r IHr s IHs| | |]; intros K;
    try (apply One; [exact K|reflexivity]); destruct K as [Kr Ks]; intros σs σ j E;
      cbn [lval]; split.
  - intros pc τs k L T. inversion L; subst.
    destruct (proj1 (IHr Kr σs σ j E) _ _ _ ltac:(eassumption) T) as (τ & -> & S).
    simpl. eauto.
  - intros τ k E'. destruct (lval j σ r) as [[τ1 k1]|] eqn:E1; [|discriminate].
    injection E' as <- <-.
    destruct (proj2 (IHr Kr σs σ j E) _ _ E1) as (pc & τs & L & T & S).
    exists pc, τs. split; [constructor; exact L|auto].
  - intros pc τs k L T. inversion L; subst.
    + pose proof (slocal_lt _ _ _ _ _ _ ltac:(eassumption)) as Lt.
      rewrite (proj2 (Nat.ltb_lt _ _) Lt).
      destruct (proj1 (IHr Kr σs σ j E) _ _ _ ltac:(eassumption) T) as (τ & -> & S).
      simpl. eauto.
    + match goal with H : slocal _ ?i s _ _ _ |- _ =>
        rewrite (proj2 (Nat.ltb_ge (leaves r + i) _)) by lia;
        replace (leaves r + i - leaves r) with i by lia;
        destruct (proj1 (IHs Ks σs σ i E) _ _ _ H T) as (τ & -> & S) end.
      simpl. eauto.
  - intros τ k E'. destruct (j <? leaves r) eqn:Lt.
    + destruct (lval j σ r) as [[τ1 k1]|] eqn:E1; [|discriminate].
      injection E' as <- <-.
      destruct (proj2 (IHr Kr σs σ j E) _ _ E1) as (pc & τs & L & T & S).
      exists pc, τs. split; [apply s_co_l; exact L|auto].
    + apply Nat.ltb_ge in Lt.
      destruct (lval (j - leaves r) σ s) as [[τ1 k1]|] eqn:E1; [|discriminate].
      injection E' as <- <-.
      destruct (proj2 (IHs Ks σs σ _ E) _ _ E1) as (pc & τs & L & T & S).
      exists pc, τs. split; [|auto].
      replace j with (leaves r + (j - leaves r)) by lia. apply s_co_r. exact L.
Qed.

(** ** The steps of a statement and of its rests *)

(** Each step has its own state. The states can be different, because other threads can
    run between 2 steps. *)
Inductive srun : stmt → list sstate → list bexp → list sitem → option stmt → Prop :=
  | sr_one s σ j pc τ k : slocal σ j s pc τ k → srun s [σ] pc τ k
  | sr_more s σ j pc τ s' σs pc' τ' k : slocal σ j s pc τ (Some s') →
      srun s' σs pc' τ' k → srun s (σ :: σs) (pc ++ pc') (τ ++ τ') k.

(** ** Each list of states has a run *)

(** Each active part has a step. *)
Lemma lval_total s : okA s → ∀ σ j, j < leaves s → ∃ τ k, lval j σ s = Some (τ, k).
Proof.
  assert (∀ s, okB s → ∀ σ, ∃ τ, atom σ s = Some τ) as A.
  { clear. induction s; simpl; intros B σ; try contradiction; eauto.
    - destruct (bval σ b); eauto.
    - destruct B as [B1 B2]. destruct (IHs1 B1 σ) as [τ1 ->].
      destruct (IHs2 B2 (last_st σ τ1)) as [τ2 ->]. simpl. eauto. }
  induction s; cbn [okA leaves]; intros K σ j L;
    try (replace j with 0 by lia; do 2 eexists; reflexivity).
  - destruct K as [K1 _]. destruct (IHs1 K1 σ j L) as (τ & k & E). cbn [lval].
    rewrite E. do 2 eexists. reflexivity.
  - destruct K as [K1 K2]. cbn [lval]. destruct (Nat.ltb_spec j (leaves s1)) as [L1|L1].
    + destruct (IHs1 K1 σ j L1) as (τ & k & E). rewrite E. do 2 eexists. reflexivity.
    + destruct (IHs2 K2 σ (j - leaves s1) ltac:(lia)) as (τ & k & E). rewrite E.
      do 2 eexists. reflexivity.
  - replace j with 0 by lia. cbn [lval lval1]. destruct (A s K σ) as [τ ->].
    do 2 eexists. reflexivity.
Qed.
(** For each active part and each concretisation, a step has a true path condition. *)
Theorem slocal_total ρ σ s j : okA s → j < leaves s →
  ∃ pc τ k, slocal σ j s pc τ k ∧ true_in ρ pc.
Proof.
  intros K L. destruct (lval_total s K (conc ρ σ) j L) as (τ & k & E).
  destruct (proj2 (slocal_lval ρ s K σ _ j (fun _ => eq_refl)) _ _ E)
    as (pc & τs & H & T & _).
  exists pc, τs, k. auto.
Qed.
(** For each concretisation, a run has a true path condition. It uses all states, or it
    ends before. *)
Theorem srun_total ρ σs : σs ≠ [] → ∀ s, okA s →
  ∃ σs1 σs2 pc τ k, σs = σs1 ++ σs2 ∧ srun s σs1 pc τ k ∧ true_in ρ pc ∧
    (k = None ∨ σs2 = []).
Proof.
  induction σs as [|σ σs IH]; [contradiction|]. intros _ s K.
  destruct (slocal_total ρ σ s 0 K (leaves_pos s)) as (pc & τ & k & L & T).
  pose proof (slocal_okA _ _ _ _ _ _ L K) as H.
  destruct k as [s'|]; [destruct σs as [|σ' σs]|].
  - exists [σ], [], pc, τ, (Some s'). repeat split; auto. econstructor. exact L.
  - destruct (IH ltac:(discriminate) s' H)
      as (σs1 & σs2 & pc' & τ' & k' & -> & R & T' & D).
    exists (σ :: σs1), σs2, (pc ++ pc'), (τ ++ τ'), k'. split; [reflexivity|].
    split; [econstructor; eauto|]. split; [apply Forall_app; auto|exact D].
  - exists [σ], σs, pc, τ, None. repeat split; auto. econstructor. exact L.
Qed.
