(** * The leaves of a trace

    This file defines a property of all leaves of a trace. An analysis that describes
    the result of a term, and not its guards, needs only this property.

    ** Main definitions

    - [leaves P t]: each leaf of the trace [t] has the property [P].

    ** Main results

    - [leaves_ind]: the induction on a trace whose leaves have a property.
    - [leaves_bind], [leaves_tmap], [leaves_demand]: the rules for the operations on
      traces.
    - [done_leaf]: a run that is done selects 1 leaf. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
Import ListNotations.

(** ** The leaves of a trace *)

(** Each leaf satisfies [P]. *)
Fixpoint leaves {A} (P : A → Prop) (t : trace A) : Prop :=
  match t with
  | Bot => True | Ret a => P a | Guard _ t => leaves P t
  | Match _ bs =>
    (fix go bs := match bs with [] => True | b :: bs => leaves P (snd b) ∧ go bs end) bs
  end.
(** The rule for a branch node, and the induction. *)
Lemma leaves_match {A} (P : A → Prop) s bs :
  leaves P (Match s bs) ↔ Forall (fun b => leaves P (snd b)) bs.
Proof.
  simpl. induction bs as [|b bs IH]; [split; auto|]. rewrite IH. split.
  - intros []. auto.
  - intros F. inversion F. auto.
Qed.
Lemma leaves_ind {A} (P : A → Prop) (Q : trace A → Prop) :
  Q Bot → (∀ a, P a → Q (Ret a)) → (∀ u t, Q t → Q (Guard u t)) →
  (∀ s bs, Forall (fun b => Q (snd b)) bs → Q (Match s bs)) → ∀ t, leaves P t → Q t.
Proof.
  intros H1 H2 H3 H4. fix IH 1. intros t. destruct t as [|a|u t|s bs]; intros H.
  - exact H1.
  - apply H2, H.
  - apply H3, IH, H.
  - apply H4. apply leaves_match in H. revert bs H. fix IHb 1.
    intros [|b bs] H; [constructor|]. constructor.
    + apply IH. inversion H. auto.
    + apply IHb. inversion H. auto.
Qed.
(** The rules for the operations on traces. *)
Lemma leaves_bind {A B} (P : A → Prop) (Q : B → Prop) (k : A → trace B) t :
  leaves P t → (∀ a, P a → leaves Q (k a)) → leaves Q (bind t k).
Proof.
  intros H K. revert t H.
  apply (leaves_ind P (fun t => leaves Q (bind t k))); simpl; auto.
  intros s bs F. apply (leaves_match Q s (map _ bs)). apply Forall_map. exact F.
Qed.
Lemma leaves_all {A} (P : A → Prop) (H : ∀ a, P a) t : leaves P t.
Proof.
  revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto. induction bs; auto.
Qed.
Lemma any {A} (t : trace A) : leaves (fun _ => True) t.
Proof. apply leaves_all. auto. Qed.
Lemma leaves_tmap {A B} (P : A → Prop) (Q : B → Prop) g gs (h : A → B) t :
  leaves P t → (∀ a, P a → Q (h a)) → leaves Q (tmap g gs h t).
Proof.
  intros H K. revert t H. apply (leaves_ind P (fun t => leaves Q (tmap g gs h t)));
    simpl; auto.
  intros s bs F.
  apply (leaves_match Q (gs s) (map (fun b => (fst b, tmap g gs h (snd b))) bs)).
  apply Forall_map. exact F.
Qed.
Lemma leaves_demand {A} (P : A → Prop) v t : leaves P t → leaves P (demand v t).
Proof. unfold demand. destruct (isopen v); auto. Qed.
(** An observer without a stop selects 1 leaf. *)
Lemma wp_leaves {A} O (P Q : A → Prop) t : (∀ u, ¬ Sg O u) → (∀ s, ¬ Sm O s) →
  wp O P t → leaves Q t → ∃ a, P a ∧ Q a.
Proof.
  intros Z1 Z2 H L. revert t L H.
  apply (leaves_ind Q (fun t => wp O P t → ∃ a, P a ∧ Q a)); simpl; eauto; try tauto.
  - intros u t IH [X|[_ X]]; [destruct (Z1 _ X)|auto].
  - intros s bs F X. apply (wp_match O P s bs) in X as [X|(c & n & _ & X)];
      [destruct (Z2 _ X)|]. induction F as [|[[c' n'] t] bs H _ IH]; simpl in X; [tauto|].
    destruct (_ && _); auto.
Qed.

(** The run is done, so 1 leaf stands for its result. *)
Lemma done_leaf J W r μ (Q : vl * st → Prop) t :
  wp (world J W (ends (Done r μ))) (leafo J W (Done r μ)) t → leaves Q t →
  ∃ p, leafo J W (Done r μ) p ∧ Q p.
Proof.
  intros F G. eapply wp_leaves; [| |exact F|exact G]; simpl; auto.
  intros u (c & μ1 & _ & _ & []).
Qed.
