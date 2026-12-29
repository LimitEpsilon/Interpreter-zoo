(** * Runs without fuel

    The interpreter of [Resume.v] in [state/] has fuel. This file gives 3 relations
    without fuel. Each relation says that a fact holds for each sufficient fuel. The other
    files use the relations to run the translated terms.

    ** Main definitions

    - [val e ρ μ v μ']: the run of [e] ends with the value [v] and the state [μ'].
    - [red e ρ μ e' ρ' μ']: the run of [e] continues as the run of [e'].
    - [waits e ρ μ μ' e' ρ']: the run of [e] stops at a yield in the state [μ'], and it
      continues as [e'] in the state of the next turn.
    - [knot f x e ρ]: the recursive function [f] as a value of an environment.

    ** Notes

    - An environment is closed when it has no anchor other than the dead anchor. The
      states of a run are clean, as in [Schedule.v] of [state/]. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule.
From Lagc Require Import Source Translate.
Import ListNotations.
Local Open Scope string_scope.

(** The run of [e] ends with the value [v]. *)
Definition val (e : tm) (ρ : renv) (μ : rst) (v : rvl) (μ' : rst) : Prop :=
  ∃ d, ∀ n, d ≤ n → rv n e ρ μ = Ok v μ'.
(** The run of [e] continues as the run of [e'], and it uses at most [d] units of fuel for
    this part. *)
Definition red (e : tm) (ρ : renv) (μ : rst) (e' : tm) (ρ' : renv) (μ' : rst) : Prop :=
  ∃ d, ∀ n, d ≤ n → ∃ n', n ≤ n' + d ∧ rv n e ρ μ = rv n' e' ρ' μ'.
(** The run of [e] stops at a yield. After the yield it continues as the run of [e']. *)
Definition waits (e : tm) (ρ : renv) (μ μ' : rst) (e' : tm) (ρ' : renv) : Prop :=
  ∃ d, ∀ n, d ≤ n → ∃ n' k, n ≤ n' + d ∧ rv n e ρ μ = Pause μ' k ∧
    ∀ μ1, k μ1 = rv n' e' ρ' μ1.

(** The parts of a run. *)
Lemma red_refl e ρ μ : red e ρ μ e ρ μ.
Proof. exists 0. intros n _. exists n. split; [lia|auto]. Qed.
Lemma red_trans e ρ μ e1 ρ1 μ1 e2 ρ2 μ2 : red e ρ μ e1 ρ1 μ1 → red e1 ρ1 μ1 e2 ρ2 μ2 →
  red e ρ μ e2 ρ2 μ2.
Proof.
  intros [d H] [d' H']. exists (d + d'). intros n L.
  destruct (H n) as (n1 & L1 & ->); [lia|]. destruct (H' n1) as (n2 & L2 & ->); [lia|].
  exists n2. split; [lia|auto].
Qed.
Lemma red_val e ρ μ e1 ρ1 μ1 v μ2 : red e ρ μ e1 ρ1 μ1 → val e1 ρ1 μ1 v μ2 →
  val e ρ μ v μ2.
Proof.
  intros [d H] [d' H']. exists (d + d'). intros n L.
  destruct (H n) as (n1 & L1 & ->); [lia|]. apply H'. lia.
Qed.
Lemma red_waits e ρ μ e1 ρ1 μ1 μ2 e2 ρ2 : red e ρ μ e1 ρ1 μ1 →
  waits e1 ρ1 μ1 μ2 e2 ρ2 → waits e ρ μ μ2 e2 ρ2.
Proof.
  intros [d H] [d' H']. exists (d + d'). intros n L.
  destruct (H n) as (n1 & L1 & ->); [lia|].
  destruct (H' n1) as (n2 & k & L2 & E & K); [lia|]. exists n2, k. split; [lia|auto].
Qed.

(** Take 1 unit of fuel. *)
Ltac fuel := match goal with L : S _ ≤ ?n |- _ => destruct n as [|n];
  [lia|apply le_S_n in L] end.

(** A rule for each term. *)
Lemma val_var x ρ μ v : rread x ρ = Some v → val (Var x) ρ μ v μ.
Proof. intros E. exists 1. intros n L. fuel. cbn [rv]. rewrite E. reflexivity. Qed.
Lemma val_fn x e ρ μ : val (Fn x e) ρ μ (r_clos x e ρ) μ.
Proof. exists 1. intros n L. fuel. reflexivity. Qed.
Lemma val_c0 c ρ μ : val (C0 c) ρ μ (r_cstr c rvnil) μ.
Proof. exists 1. intros n L. fuel. reflexivity. Qed.
Lemma val_c1 c e ρ μ v μ' : val e ρ μ v μ' →
  val (Cstr c (tcons e tnil)) ρ μ (r_cstr c (rvcons v rvnil)) μ'.
Proof.
  intros [d H]. exists (S d). intros n L. fuel. cbn [rv rvs]. rewrite H by lia.
  reflexivity.
Qed.
Lemma red_app e1 e2 ρ μ x e ρ' μ1 a μ2 : val e1 ρ μ (r_clos x e ρ') μ1 →
  val e2 ρ μ1 a μ2 → red (App e1 e2) ρ μ e (rcons x (rw_v a) ρ') μ2.
Proof.
  intros [d H] [d' H']. exists (S (d + d')). intros n L. fuel. exists n. split; [lia|].
  cbn [rv]. rewrite H by lia. cbn [rbind]. rewrite H' by lia. reflexivity.
Qed.
Lemma red_let x e1 e2 ρ μ v μ1 : val e1 ρ μ v μ1 →
  red (Let x e1 e2) ρ μ e2 (rcons x (rw_v v) ρ) μ1.
Proof. intros H. eapply red_app; [apply val_fn|exact H]. Qed.
Lemma red_seq e1 e2 ρ μ v μ1 : val e1 ρ μ v μ1 →
  red (Seq e1 e2) ρ μ e2 (rcons "_" (rw_v v) ρ) μ1.
Proof. apply red_let. Qed.
Lemma red_case e bs ρ μ c vs μ1 xs e' : val e ρ μ (r_cstr c vs) μ1 →
  rsel c (rlen vs) bs = Some (xs, e') → red (Case e bs) ρ μ e' (rbindV xs vs ρ) μ1.
Proof.
  intros [d H] E. exists (S d). intros n L. fuel. exists n. split; [lia|].
  cbn [rv]. rewrite H by lia. cbn [rbind]. rewrite E. reflexivity.
Qed.
Lemma red_cond e e1 e2 ρ μ b μ1 : val e ρ μ (rbool b) μ1 →
  red (Cond e e1 e2) ρ μ (if b then e1 else e2) ρ μ1.
Proof.
  intros H. destruct b; refine (red_case _ _ _ _ _ rvnil _ [] _ H _); reflexivity.
Qed.
Lemma red_link e1 e2 ρ μ ρ1 μ1 : val e1 ρ μ (r_exp ρ1) μ1 → red (Link e1 e2) ρ μ e2 ρ1 μ1.
Proof.
  intros [d H]. exists (S d). intros n L. fuel. exists n. split; [lia|].
  cbn [rv]. rewrite H by lia. reflexivity.
Qed.
Lemma val_ref e ρ μ v μ1 : val e ρ μ v μ1 →
  val (Ref e) ρ μ (r_ad (List.length (cells μ1))) (ralloc μ1 v).
Proof.
  intros [d H]. exists (S d). intros n L. fuel. cbn [rv]. rewrite H by lia. reflexivity.
Qed.
Lemma val_get e ρ μ a μ1 v : val e ρ μ (r_ad a) μ1 → nth_error (cells μ1) a = Some v →
  val (Get e) ρ μ v μ1.
Proof.
  intros [d H] E. exists (S d). intros n L. fuel. cbn [rv]. rewrite H by lia. cbn [rbind].
  rewrite E. reflexivity.
Qed.
Lemma val_put e1 e2 ρ μ a μ1 v μ2 : val e1 ρ μ (r_ad a) μ1 → val e2 ρ μ1 v μ2 →
  a < List.length (cells μ2) → val (Put e1 e2) ρ μ v (rupd μ2 a v).
Proof.
  intros [d H] [d' H'] La. exists (S (d + d')). intros n L. fuel. cbn [rv].
  rewrite H by lia. cbn [rbind]. rewrite H' by lia. cbn [rbind].
  destruct (nth_error (cells μ2) a) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.
Lemma val_fork e ρ μ v μ1 : val e ρ μ v μ1 → val (Fork e) ρ μ runit (rfork μ1 v).
Proof.
  intros [d H]. exists (S d). intros n L. fuel. cbn [rv]. rewrite H by lia. reflexivity.
Qed.
Lemma waits_yield e ρ μ : waits (Seq Yield e) ρ μ μ e (rcons "_" (rw_v runit) ρ).
Proof.
  exists 2. intros n L. fuel. fuel. exists (S n). eexists. split; [lia|].
  split; reflexivity.
Qed.

(** ** Closed environments *)

(** The environment has no anchor other than the dead anchor. *)
Definition cl (ρ : renv) : Prop := rwf_env dead 0 ρ.
(** The same condition for a value. *)
Definition clv (v : rvl) : Prop := rwf dead 0 v.

(** The operations keep a clean state. *)
Lemma clean_alloc μ v : clean μ → clv v → clean (ralloc μ v).
Proof. intros [H Hn] Hv. split; [apply rwf_alloc; auto|exact Hn]. Qed.
Lemma clean_fork μ v : clean μ → clv v → clean (rfork μ v).
Proof. intros [H Hn] Hv. split; [apply rwf_fork; auto|exact Hn]. Qed.
Lemma clean_upd μ a v : clean μ → clv v → clean (rupd μ a v).
Proof. intros [H Hn] Hv. split; [apply rwf_upd; auto|exact Hn]. Qed.

(** An environment without the name [ℓ] does not change when a binding of [ℓ] closes, or
    when [ℓ] gets a value. *)
Lemma close_id ℓ j ρ : rwf_env anyl 0 ρ → rsup_env ρ < ℓ → rsu_env (rcl ℓ) j ρ = ρ.
Proof.
  intros H L. eapply rsu_id_env; [exact (rwf_sup_env _ _ _ _ H (le_n _))|].
  intros k [i|ℓ'] Ha; simpl in *; [reflexivity|]. destruct (Nat.eqb_spec ℓ' ℓ); auto. lia.
Qed.
Lemma sub_id ℓ w j ρ : rwf_env anyl 0 ρ → rsup_env ρ < ℓ →
  rsu_env (rnm (rsub ℓ w)) j ρ = ρ.
Proof.
  intros H L. eapply rsu_id_env; [exact (rwf_sup_env _ _ _ _ H (le_n _))|].
  intros k [i|ℓ'] Ha; simpl in *; [reflexivity|]. unfold rsub.
  destruct (Nat.eqb_spec ℓ' ℓ); auto. lia.
Qed.
(** An environment without bound anchors does not change when a binding opens. *)
Lemma open_id v j ρ : rwf_env anyl 0 ρ → rsu_env (run_ v) j ρ = ρ.
Proof.
  intros H. eapply rsu_id_env; [exact H|].
  intros k [i|ℓ'] Ha; simpl in *; [|reflexivity]. destruct (Nat.eqb_spec i (k + j)); auto.
  lia.
Qed.
(** A closed environment is well-formed. *)
Lemma cl_any ρ : cl ρ → rwf_env anyl 0 ρ.
Proof. intros H. eapply rwf_mono_env; eauto. Qed.

(** A clean state does not have the fresh name [ℓ]. *)
Lemma clean_new ℓ w μ : clean μ → 0 < ℓ → rsu_st (rnm (rsub ℓ w)) μ = μ.
Proof.
  intros [H _] L. apply clean_su; auto. unfold rsub.
  destruct (Nat.eqb_spec 0 ℓ); [lia|auto].
Qed.

(** The recursive function [f] with the variable [x] and the body [e]. *)
Definition knot (f x : string) (e : tm) (ρ : renv) : rwvl :=
  rw_mu (r_clos x e (rcons f (rw_an (B 0)) ρ)).
(** A read of the recursive function gives a closure. Its environment has the function
    again. *)
Lemma knot_read f x e ρ : rwf_env anyl 0 ρ →
  rforce (knot f x e ρ) = Some (r_clos x e (rcons f (knot f x e ρ) ρ)).
Proof.
  intros H. simpl. unfold runroll. simpl. rewrite open_id by auto. reflexivity.
Qed.
(** The recursive function is well-formed, and it is closed in a closed environment. *)
Lemma knot_wf f x e ρ : rwf_env anyl 0 ρ → rwf_w anyl 0 (knot f x e ρ).
Proof.
  intros H. simpl. split; [lia|].
  exact (proj1 (proj2 (rwf_mono_all anyl anyl (fun _ H => H))) _ _ _ H
    (le_S _ _ (le_n _))).
Qed.
Lemma knot_cl f x e ρ : cl ρ → rwf_w dead 0 (knot f x e ρ).
Proof.
  intros H. simpl. split; [lia|].
  exact (proj1 (proj2 (rwf_mono_all dead dead (fun _ H => H))) _ _ _ H
    (le_S _ _ (le_n _))).
Qed.

(** A binding of a function. *)
Lemma bind_fn f x e e2 ρ μ ρ2 μ2 : rwf_env anyl 0 ρ → clean μ →
  val e2 (rcons f (knot f x e ρ) ρ) μ (r_exp ρ2) μ2 →
  val (Bind f (Fn x e) e2) ρ μ (r_exp (rcons f (knot f x e ρ) ρ2)) μ2.
Proof.
  intros H Hμ [d H2]. exists (S (S d)). intros n L. fuel. fuel. cbn [rv].
  set (ℓ := rfresh ρ μ). cbn [rhide rbind rsu rsu_env rsu_w]. cbn [rcl].
  rewrite Nat.eqb_refl. rewrite close_id; [|exact H|unfold ℓ, rfresh; lia].
  rewrite clean_new by (auto; unfold ℓ, rfresh; lia).
  change (rw_mu (r_clos x e (rcons f (rw_an (B 0)) ρ))) with (knot f x e ρ).
  specialize (H2 (S n) ltac:(lia)). cbn [rv] in H2. rewrite H2. reflexivity.
Qed.
(** The value of a recursive function. *)
Lemma val_rec f x e ρ μ : cl ρ → clean μ →
  val (Rec f x e) ρ μ (r_clos x e (rcons f (knot f x e ρ) ρ)) μ.
Proof.
  intros H Hμ. eapply red_val.
  - eapply red_link. apply bind_fn; [apply cl_any; auto|auto|].
    exists 1. intros n L. fuel. reflexivity.
  - apply val_var. cbn [rread]. rewrite String.eqb_refl. apply knot_read, cl_any, H.
Qed.
