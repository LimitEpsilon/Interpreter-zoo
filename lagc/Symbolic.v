(** * The local level in a symbolic state

    The local level of LAGC runs a statement in a state with unknown values. The result is
    a set of traces. Each trace has a path condition, that is a list of conditions on the
    unknown values. This file gives these rules. It proves that a run in a symbolic state
    gives each run in a concrete state.

    ** Main definitions

    - [sstate]: a symbolic state. It gives an arithmetic term to some variables, and the
      variables of these terms are the symbolic variables.
    - [slocal σ s pc τ k]: the statement [s] makes 1 step in the symbolic state [σ]. The
      trace is [τ] with the path condition [pc], and the rest is [k].
    - [conc ρ σ]: the concretisation of [σ]. The state [ρ] gives the values of the
      symbolic variables.
    - [srun s σs pc τ k]: the statement [s] and its rests make 1 step in each state of the
      list [σs]. The path condition is for all steps. The trace [τ] and the rest [k] are
      those of the last step.

    ** Main results

    - [slocal_conc], [conc_slocal]: the traces in a concrete state are the concretisations
      of the traces in the symbolic state whose path condition is true.
    - [srun_total]: for each list of states and each concretisation, a run has a true path
      condition. It uses all states, or it ends before.

    ** Notes

    - In LAGC a state gives the value [*] to a symbolic variable. Here the symbolic
      variables are not in the state, and [ρ] gives their values.
    - 2 states are functions, so the theorems compare their values and not the functions
      ([same_tr]). *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From Lagc Require Import Source Rules Step.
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

(** The local level in a symbolic state. *)
Inductive slocal (σ : sstate) : stmt → list bexp → list sitem → option stmt → Prop :=
  | s_skip : slocal σ Skip [] [SSt σ] None
  | s_asgn x a : slocal σ (Asgn x a) [] [SSt σ; SSt (sput σ x (seval σ a))] None
  | s_if_t b s : slocal σ (If b s) [sbval σ b] [SSt σ] (Some s)
  | s_if_f b s : slocal σ (If b s) [BNot (sbval σ b)] [SSt σ] None
  | s_semi r s pc τ k : slocal σ r pc τ k → slocal σ (Semi r s) pc τ (Some (semi k s))
  | s_while_t b s : slocal σ (While b s) [sbval σ b] [SSt σ] (Some (Semi s (While b s)))
  | s_while_f b s : slocal σ (While b s) [BNot (sbval σ b)] [SSt σ] None
  | s_co_l r s pc τ k : slocal σ r pc τ k → slocal σ (Co r s) pc τ (co k (Some s))
  | s_co_r r s pc τ k : slocal σ s pc τ k → slocal σ (Co r s) pc τ (co (Some r) k)
  | s_atomic s pc τ : slocal σ s pc τ None → slocal σ (Atomic s) pc τ None
  | s_atomic_more s pc1 τ1 s' pc2 τ2 : slocal σ s pc1 τ1 (Some s') →
      slocal (slast σ τ1) (Atomic s') pc2 τ2 None →
      slocal σ (Atomic s) (pc1 ++ pc2) (τ1 ++ tl τ2) None
  | s_call m a : slocal σ (Call m a) [] [SSt σ; SInv m (seval σ a); SSt σ] None
  | s_await_t b s : slocal σ (Await b s) [sbval σ b] [SSt σ] (Some s)
  | s_await_f b s : slocal σ (Await b s) [BNot (sbval σ b)] [SSt σ] (Some (Await b s)).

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
Lemma slocal_hd σ s pc τ k : slocal σ s pc τ k → τ = SSt σ :: tl τ.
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
Theorem slocal_conc ρ σs s pc τs k : slocal σs s pc τs k → true_in ρ pc →
  ∀ σ, same_st ρ σs σ → ∃ τ, local_ σ s τ k ∧ same_tr ρ τs τ.
Proof.
  unfold true_in, same_tr.
  induction 1 as [σs|σs x a|σs b s|σs b s|σs r s pc τs k H IH|σs b s|σs b s|
    σs r s pc τs k H IH|σs r s pc τs k H IH|σs s pc τs H IH|
    σs s pc1 τ1 s' pc2 τ2 H1 IH1 H2 IH2|σs m a|σs b s|σs b s]; intros T σ E;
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
  ∃ pc τs, slocal σs s pc τs k ∧ true_in ρ pc ∧ same_tr ρ τs τ.
Proof.
  unfold true_in, same_tr.
  induction 1 as [σ|σ x a|σ b s B|σ b s B|σ r s τ k H IH|σ b s B|σ b s B|
    σ r s τ k H IH|σ r s τ k H IH|σ s τ H IH|σ s τ1 s' τ2 H1 IH1 H2 IH2|σ m a|
    σ b s B|σ b s B]; intros σs E;
    try (destruct (IH σs E) as (pc & τs & L & T & S); exists pc, τs;
      split; [constructor; exact L|auto]; fail);
    try (rewrite <- (sbval_ok ρ σs σ) in B by exact E);
    try (do 2 eexists; split; [constructor|]; split;
      [repeat constructor; simpl; rewrite B; reflexivity|repeat constructor; exact E];
      fail).
  - do 2 eexists. split; [constructor|]. split; [constructor|]. constructor; [exact E|].
    constructor; [apply sput_ok, E|constructor].
  - destruct (IH1 σs E) as (pc1 & τs1 & L1 & T1 & S1).
    destruct (IH2 (slast σs τs1)) as (pc2 & τs2 & L2 & T2 & S2);
      [eapply slast_ok; eauto|].
    exists (pc1 ++ pc2), (τs1 ++ tl τs2).
    split; [eapply s_atomic_more; eauto|].
    split; [apply Forall_app; auto|]. apply Forall2_app; [exact S1|apply tl_ok, S2].
  - do 2 eexists. split; [constructor|]. split; [constructor|]. constructor; [exact E|].
    constructor; [split; [auto|symmetry; apply seval_ok, E]|].
    constructor; [exact E|constructor].
Qed.

(** ** The steps of a statement and of its rests *)

(** Each step has its own state. The states can be different, because other threads can
    run between 2 steps. *)
Inductive srun : stmt → list sstate → list bexp → list sitem → option stmt → Prop :=
  | sr_one s σ pc τ k : slocal σ s pc τ k → srun s [σ] pc τ k
  | sr_more s σ pc τ s' σs pc' τ' k : slocal σ s pc τ (Some s') → srun s' σs pc' τ' k →
      srun s (σ :: σs) (pc ++ pc') τ' k.

(** ** Each list of states has a run *)

(** An active part always has a step, and its rest has the conditions of a program. *)
Lemma seq_step M X σ s : okS M X s → nopar s → ∃ τ k, lval 0 σ s = Some (τ, k) ∧
  match k with Some s' => okS M X s' ∧ nopar s' | None => True end.
Proof.
  assert (∀ s, okB s → ∀ σ, ∃ τ, atom σ s = Some τ) as A.
  { clear. induction s; simpl; intros B σ; try contradiction; eauto.
    - destruct (bval σ b); eauto.
    - destruct B as [B1 B2]. destruct (IHs1 B1 σ) as [τ1 ->].
      destruct (IHs2 B2 (last_st σ τ1)) as [τ2 ->]. simpl. eauto. }
  induction s; cbn [okS nopar lval lval1]; intros K N; try contradiction;
    try (do 2 eexists; split; [reflexivity|exact I]; fail).
  - do 2 eexists. split; [reflexivity|]. destruct (bval σ b); tauto.
  - destruct K as [K1 K2], N as [N1 N2]. destruct (IHs1 K1 N1) as (τ & k & -> & H).
    do 2 eexists. split; [reflexivity|]. destruct k; simpl; tauto.
  - do 2 eexists. split; [reflexivity|]. destruct (bval σ b); simpl; tauto.
  - destruct K as [B K]. destruct (A s B σ) as [τ ->].
    do 2 eexists. split; [reflexivity|exact I].
  - do 2 eexists. split; [reflexivity|]. destruct (bval σ b); simpl; tauto.
Qed.
(** A step of such a statement is the step that [lval] gives. *)
Lemma seq_lval M X σ s τ k : okS M X s → nopar s → local_ σ s τ k →
  lval 0 σ s = Some (τ, k).
Proof.
  intros K N L. apply lval_local in L as [j E]; [|eapply okS_okA; eauto].
  pose proof (lval_lt _ _ _ _ E). rewrite nopar_leaves in H by exact N.
  replace 0 with j by lia. exact E.
Qed.

(** For each concretisation, a run has a true path condition. It uses all states, or it
    ends before. *)
Theorem srun_total M X ρ σs : σs ≠ [] → ∀ s, okS M X s → nopar s →
  ∃ σs1 σs2 pc τ k, σs = σs1 ++ σs2 ∧ srun s σs1 pc τ k ∧ true_in ρ pc ∧
    (k = None ∨ σs2 = []).
Proof.
  induction σs as [|σ σs IH]; [contradiction|]. intros _ s K N.
  destruct (seq_step M X (conc ρ σ) s K N) as (τ & k & E & H).
  assert (local_ (conc ρ σ) s τ k) as L.
  { apply lval_local; [eapply okS_okA; eauto|eauto]. }
  destruct (conc_slocal ρ _ _ _ _ L σ (fun _ => eq_refl)) as (pc & τs & L' & T & _).
  destruct k as [s'|]; [destruct σs as [|σ' σs]|].
  - exists [σ], [], pc, τs, (Some s'). repeat split; auto. constructor. exact L'.
  - destruct H as [K' N']. destruct (IH ltac:(discriminate) s' K' N')
      as (σs1 & σs2 & pc' & τ' & k' & -> & R & T' & D).
    exists (σ :: σs1), σs2, (pc ++ pc'), τ', k'. split; [reflexivity|].
    split; [econstructor; eauto|]. split; [apply Forall_app; auto|exact D].
  - exists [σ], σs, pc, τs, None. repeat split; auto. constructor. exact L'.
Qed.
