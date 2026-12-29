(** * The terms for arithmetic and for conditions

    The runs of [tra a] and of [trb b] give the values of [a] and [b] in the source
    program. They do not change the state.

    ** Main definitions

    - [rnum n]: the value of the number [n].
    - [holds δ σ ρ μ X]: for each variable of [X], the cell of the variable has its value
      in the source state [σ]. The function [δ] gives the name in [σ].

    ** Main results

    - [tra_ok], [trb_ok]: the values of the terms. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule.
From Lagc Require Import Source Translate Run.
Import ListNotations.
Local Open Scope string_scope.

(** The value of a number. *)
Fixpoint rnum (n : nat) : rvl :=
  match n with 0 => r_cstr "Z" rvnil | S n => r_cstr "S" (rvcons (rnum n) rvnil) end.
(** The value of a number is closed. *)
Lemma rnum_cl n : clv (rnum n).
Proof. induction n; unfold clv in *; simpl; auto. Qed.
(** The term for a number has its value. *)
Lemma val_num n ρ μ : val (num n) ρ μ (rnum n) μ.
Proof. induction n; [apply val_c0|apply val_c1; auto]. Qed.

(** Read a variable of a known environment. *)
Ltac var := apply val_var; reflexivity.
(** The cases of a number. *)
Lemma red_caseN e e0 x e1 ρ μ n μ1 : val e ρ μ (rnum n) μ1 →
  red (CaseN e e0 x e1) ρ μ (match n with 0 => e0 | S _ => e1 end)
    (match n with 0 => ρ | S n => rcons x (rw_v (rnum n)) ρ end) μ1.
Proof.
  intros H. destruct n.
  - refine (red_case _ _ _ _ _ rvnil _ [] _ H _); reflexivity.
  - refine (red_case _ _ _ _ _ (rvcons _ rvnil) _ [x] _ H _); reflexivity.
Qed.

(** A call of a recursive function with 2 arguments. *)
Definition fn2 (f : string) (e : tm) (ρ : renv) : rvl :=
  r_clos "a" (Fn "b" e) (rcons f (knot f "a" (Fn "b" e) ρ) ρ).
(** The run of such a call goes to the body of the function. *)
Lemma red_call2 f e ρ0 e1 e2 e3 ρ μ μ1 v2 μ2 v3 μ3 : val e1 ρ μ (fn2 f e ρ0) μ1 →
  val e2 ρ μ1 v2 μ2 → val e3 ρ μ2 v3 μ3 →
  red (call2 e1 e2 e3) ρ μ e (rcons "b" (rw_v v3) (rcons "a" (rw_v v2)
    (rcons f (knot f "a" (Fn "b" e) ρ0) ρ0))) μ3.
Proof.
  intros H1 H2 H3. eapply red_app; [|exact H3]. eapply red_val; [|apply val_fn].
  eapply red_app; [exact H1|exact H2].
Qed.
(** The recursive function reads itself. *)
Ltac self := apply val_var; cbn [rread rforce String.eqb Ascii.eqb Bool.eqb];
  apply knot_read; apply cl_any; assumption.

Section ops.
  Context (ρ0 : renv) (C : cl ρ0).
  (** The body of a recursive function with 2 parameters. *)
  Notation body t := (match t with Link (Bind _ (Fn _ (Fn _ e)) _) _ => e | _ => Mt end).
  (** Select the case of the number [n]. *)
  Ltac cs n := eapply red_val; [apply (red_caseN _ _ _ _ _ _ n _); var|];
    cbn -[knot rnum Nat.sub Nat.leb Nat.add].
  (** Go to the body of the function. *)
  Ltac enter := eapply red_val; [eapply red_call2; eauto|]; cbn -[knot rnum].
  (** The results of the 3 functions. *)
  Lemma add_ok a : ∀ b e1 e2 e3 ρ μ μ1 μ2 μ3, val e1 ρ μ (fn2 "f" (body add) ρ0) μ1 →
    val e2 ρ μ1 (rnum a) μ2 → val e3 ρ μ2 (rnum b) μ3 →
    val (call2 e1 e2 e3) ρ μ (rnum (a + b)) μ3.
  Proof.
    induction a as [|a IH]; intros b e1 e2 e3 ρ μ μ1 μ2 μ3 H1 H2 H3; enter.
    - cs 0. var.
    - cs (S a). apply (val_c1 "S"). eapply IH; [self|var|var].
  Qed.
  Lemma sub_ok b : ∀ a e1 e2 e3 ρ μ μ1 μ2 μ3, val e1 ρ μ (fn2 "f" (body sub) ρ0) μ1 →
    val e2 ρ μ1 (rnum a) μ2 → val e3 ρ μ2 (rnum b) μ3 →
    val (call2 e1 e2 e3) ρ μ (rnum (a - b)) μ3.
  Proof.
    induction b as [|b IH]; intros a e1 e2 e3 ρ μ μ1 μ2 μ3 H1 H2 H3; enter.
    - cs 0. rewrite Nat.sub_0_r. var.
    - cs (S b). destruct a as [|a]; [cs 0; apply val_c0|cs (S a)].
      eapply IH; [self|var|var].
  Qed.
  Lemma leb_ok a : ∀ b e1 e2 e3 ρ μ μ1 μ2 μ3, val e1 ρ μ (fn2 "f" (body leb) ρ0) μ1 →
    val e2 ρ μ1 (rnum a) μ2 → val e3 ρ μ2 (rnum b) μ3 →
    val (call2 e1 e2 e3) ρ μ (rbool (Nat.leb a b)) μ3.
  Proof.
    induction a as [|a IH]; intros b e1 e2 e3 ρ μ μ1 μ2 μ3 H1 H2 H3; enter.
    - cs 0. apply val_c0.
    - cs (S a). destruct b as [|b]; [cs 0; apply val_c0|cs (S b)].
      eapply IH; [self|var|var].
  Qed.
End ops.

(** ** Terms with variables *)
Definition holds (δ : var → var) (σ : state) (ρ : renv) (μ : rst) (X : list var) : Prop :=
  ∀ x, In x X → ∃ a, rread (pv x) ρ = Some (r_ad a) ∧
    nth_error (cells μ) a = Some (rnum (look σ (δ x))).
(** The variables of 2 lists. *)
Lemma holds_app δ σ ρ μ X Y : holds δ σ ρ μ (X ++ Y) → holds δ σ ρ μ X ∧ holds δ σ ρ μ Y.
Proof. intros H. split; intros x Hx; apply H, in_or_app; auto. Qed.

(** The value of an arithmetic term. *)
Lemma tra_ok δ σ ρ μ a : cl ρ → clean μ → holds δ σ ρ μ (avars a) →
  val (tra a) ρ μ (rnum (aval σ (aren δ a))) μ.
Proof.
  intros C D. induction a as [x|n|a IHa b IHb|a IHa b IHb]; intros H; cbn [tra aval aren].
  - destruct (H x (or_introl eq_refl)) as (l & E & F). eapply val_get; [|exact F].
    apply val_var, E.
  - apply val_num.
  - apply holds_app in H as [Ha Hb].
    eapply add_ok; [exact C|apply val_rec; auto|auto|auto].
  - apply holds_app in H as [Ha Hb].
    eapply sub_ok; [exact C|apply val_rec; auto|auto|auto].
Qed.
(** The value of a condition. *)
Lemma trb_ok δ σ ρ μ b : cl ρ → clean μ → holds δ σ ρ μ (bvars b) →
  val (trb b) ρ μ (rbool (bval σ (bren δ b))) μ.
Proof.
  intros C D. induction b as [a b|b IH|b IHb c IHc]; intros H; cbn [trb bval bren].
  - apply holds_app in H as [Ha Hb].
    eapply leb_ok; [exact C|apply val_rec; auto|apply tra_ok; auto|apply tra_ok; auto].
  - eapply red_val; [apply red_cond; apply IH; auto|].
    destruct (bval σ (bren δ b)); apply val_c0.
  - apply holds_app in H as [Hb Hc]. eapply red_val; [apply red_cond; apply IHb; auto|].
    destruct (bval σ (bren δ b)); [apply IHc; auto|apply val_c0].
Qed.

