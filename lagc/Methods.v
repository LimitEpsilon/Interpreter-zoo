(** * The module of the methods

    The translation puts the methods in a module, and it binds the module to the variable
    ["M"] recursively. So each method can call each method. This file gives the value of
    the module.

    ** Main definitions

    - [is_table ms ρ vM]: the value [vM] is a module with a function for each method of
      [ms]. The environment of each function has [vM] and the global variables of [ρ].

    ** Main results

    - [table_ok]: the term for the methods has such a value. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule.
From Lagc Require Import Source Translate Run.
Import ListNotations.
Local Open Scope string_scope.

(** The module of the methods [ms] in the environment [ρ]. *)
Fixpoint exports (ms : table) (ρ : renv) : renv :=
  match ms with
  | [] => rnil
  | (m, (x, s)) :: ms =>
    let u := knot (mv m) "v" (body x s) ρ in rcons (mv m) u
      (exports ms (rcons (mv m) u ρ))
  end.
(** The value of the module, when the variable ["M"] has a value. *)
Lemma tab_val ms : ∀ ρ μ, rwf_env anyl 0 ρ → clean μ →
  val (tab ms) ρ μ (r_exp (exports ms ρ)) μ.
Proof.
  induction ms as [|[m [x s]] ms IH]; intros ρ μ H C; cbn [tab exports].
  - exists 1. intros n L. fuel. reflexivity.
  - apply bind_fn; auto. apply IH; auto. split; [apply knot_wf|]; auto.
Qed.
(** The module is well-formed. *)
Lemma exports_wf Q ms : ∀ ρ, rwf_env Q 0 ρ → rwf_env Q 0 (exports ms ρ).
Proof.
  induction ms as [|[m [x s]] ms IH]; intros ρ H; cbn [exports]; [exact I|].
  assert (rwf_w Q 0 (knot (mv m) "v" (body x s) ρ)) as W.
  { simpl. split; [lia|].
    exact (proj1 (proj2 (rwf_mono_all Q Q (fun _ H => H))) _ _ _ H (le_S _ _ (le_n _))). }
  split; [exact W|]. apply IH. split; auto.
Qed.
(** A replacement of names goes into the table. *)
Lemma exports_su h ms : ∀ ρ, rwf_env anyl 0 ρ → rwf_env anyl 0 (rsu_env (rnm h) 0 ρ) →
  rsu_env (rnm h) 0 (exports ms ρ) = exports ms (rsu_env (rnm h) 0 ρ).
Proof.
  induction ms as [|[m [x s]] ms IH]; intros ρ H H'; cbn [exports]; [reflexivity|].
  cbn [rsu_env].
  assert (rsu_w (rnm h) 0 (knot (mv m) "v" (body x s) ρ) =
    knot (mv m) "v" (body x s) (rsu_env (rnm h) 0 ρ)) as E.
  { unfold knot. cbn [rsu_w rsu rsu_env rnm]. do 3 f_equal.
    apply (rsu_ext_env anyl _ _ 0 1 0); auto. }
  rewrite E, IH; cbn [rsu_env]; [rewrite E; reflexivity| |rewrite E]; split; auto;
    apply knot_wf; auto.
Qed.
(** Different methods have different names. *)
Lemma mv_eqb m m' : String.eqb (mv m) (mv m') = String.eqb m m'.
Proof. reflexivity. Qed.
(** The variables of the module are the methods. *)
Lemma exports_read ms m x s : meth ms m = Some (x, s) → ∀ ρ, rwf_env anyl 0 ρ →
  ∃ ρ', rread (mv m) (exports ms ρ) = Some (r_clos "v" (body x s) ρ') ∧
    (∀ Q, rwf_env Q 0 ρ → rwf_env Q 0 ρ') ∧
    ∀ y, (∀ m, y ≠ mv m) → rread y ρ' = rread y ρ.
Proof.
  induction ms as [|[m' [x' s']] ms IH]; [discriminate|]. cbn [meth exports rread].
  intros E ρ H. rewrite mv_eqb.
  assert (∀ Q, rwf_env Q 0 ρ →
    rwf_env Q 0 (rcons (mv m') (knot (mv m') "v" (body x' s') ρ) ρ))
    as W.
  { intros Q HQ. split; [|exact HQ]. simpl. split; [lia|].
    exact (proj1 (proj2 (rwf_mono_all Q Q (fun _ H => H))) _ _ _ HQ (le_S _ _ (le_n _))).
    }
  destruct (String.eqb_spec m m') as [->|N].
  - injection E as -> ->. eexists. split; [apply knot_read; exact H|]. split; [exact W|].
    intros y Hy. cbn [rread]. rewrite (proj2 (String.eqb_neq _ _) (Hy m')). reflexivity.
  - destruct (IH E _ (W _ H)) as (ρ' & E1 & W1 & R1). exists ρ'. split; [exact E1|].
    split; [intros Q HQ; apply W1, W, HQ|]. intros y Hy. rewrite R1 by exact Hy.
    cbn [rread]. rewrite (proj2 (String.eqb_neq _ _) (Hy m')). reflexivity.
Qed.

(** The value [vM] is the table [ms] for the globals of the environment [ρ]. *)
Definition is_table (ms : table) (ρ : renv) (vM : rvl) : Prop :=
  ∃ ρM, vM = r_exp ρM ∧ cl ρM ∧
  ∀ m x s, meth ms m = Some (x, s) →
    ∃ ρ', rread (mv m) ρM = Some (r_clos "v" (body x s) ρ') ∧
    cl ρ' ∧ rread "M" ρ' = Some vM ∧
    ∀ y, (∀ m, y ≠ mv m) → y ≠ "M" → rread y ρ' = rread y ρ.
(** The term for the methods has a value that is a table. *)
Lemma table_ok ms ρ μ : cl ρ → clean μ → ∃ vM,
  val (Link (Bind "M" (tab ms) Mt) (Var "M")) ρ μ vM μ ∧ is_table ms ρ vM.
Proof.
  intros C D. set (ℓ := rfresh ρ μ). set (ρ1 := rcons "M" (rw_an (F ℓ)) ρ).
  set (w := rsu (rcl ℓ) 0 (r_exp (exports ms ρ1))).
  pose proof (cl_any _ C) as A.
  assert (0 < ℓ) as Hℓ by (unfold ℓ, rfresh; lia).
  assert (rsup_env ρ < ℓ) as Lℓ by (unfold ℓ, rfresh; lia).
  assert (rwf_env (fun k => k = 0 ∨ k = ℓ) 0 (exports ms ρ1)) as W1.
  { apply exports_wf. split; [simpl; auto|]. eapply rwf_mono_env; [exact C|]. auto. }
  assert (rwf dead 1 w) as Ww.
  { eapply (rwf_su (fun k => k = 0 ∨ k = ℓ) dead _ 0 1 0); [exact W1|].
    intros k [i|ℓ'] Ha; simpl in Ha |- *; [lia|].
    destruct (Nat.eqb_spec ℓ' ℓ); simpl; [lia|]. unfold dead. tauto. }
  exists (runroll w).
  assert (runroll w = r_exp (exports ms (rcons "M" (rw_mu w) ρ))) as E.
  { unfold runroll, w at 2. rewrite rsu_su. cbn [rsu]. f_equal.
    transitivity (rsu_env (rnm (rsub ℓ (rw_mu w))) 0 (exports ms ρ1)).
    - eapply (rsu_ext_env _ _ _ 0 0 0); [exact W1|].
      intros k [i|ℓ'] Ha; simpl in Ha |- *; unfold rsub.
      + destruct (Nat.eqb_spec i (k + 0)); [lia|auto].
      + destruct (Nat.eqb_spec ℓ' ℓ); simpl; auto. rewrite Nat.eqb_refl. auto.
    - assert (rsu_env (rnm (rsub ℓ (rw_mu w))) 0 ρ1 = rcons "M" (rw_mu w) ρ) as E.
      { unfold ρ1. cbn [rsu_env rsu_w rnm]. unfold rsub at 1. rewrite Nat.eqb_refl.
        rewrite sub_id; auto. }
      rewrite exports_su; rewrite ?E; auto.
      + split; simpl; auto. + split; [exact (rwf_mono _ _ _ _ Ww (fun _ _ => I))|exact A].
        }
  split.
  - eapply red_val.
    + eapply red_link with (ρ1 := rcons "M" (rw_mu w) rnil).
      destruct (tab_val ms ρ1 μ) as [d H]; [split; simpl; auto|exact D|].
      exists (S (S d)). intros n L. fuel. fuel. cbn [rv]. fold ℓ. fold ρ1.
      specialize (H (S n) ltac:(lia)). cbn [rv] in H. rewrite H. cbn [rhide rbind].
      rewrite clean_new by auto. reflexivity.
    + apply val_var. reflexivity.
  - eexists. split; [exact E|]. rewrite E.
    assert (cl (rcons "M" (rw_mu w) ρ)) as W2 by (split; auto).
    split; [apply exports_wf; exact W2|]. intros m x s Hm.
    destruct (exports_read ms m x s Hm _ (cl_any _ W2)) as (ρ' & E1 & E2 & E3).
    exists ρ'. split; [exact E1|]. split; [apply E2, W2|]. split.
    + rewrite E3 by discriminate. cbn [rread String.eqb Ascii.eqb Bool.eqb rforce].
      rewrite E. reflexivity.
    + intros y Hy N. rewrite E3 by exact Hy. cbn [rread].
      rewrite (proj2 (String.eqb_neq _ _) N). reflexivity.
Qed.
