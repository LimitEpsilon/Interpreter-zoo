(** * Observations of a trace

    This file says when a trace has a result. An observer decides which guards
    pass and which guards stop the thread. It also selects the branch of each
    branch node.

    ** Main definitions

    - [obs]: an observer.
    - [wp O P t]: the guards of [t] pass on the path that [O] selects. The path
      ends at a leaf with [P], or the thread stops.
    - [quiet O]: the observer [O] without its stops.
    - [from O P t]: the chain of traces [t] satisfies [P] from some fuel.
    - [world J W Z]: the observer of the world [W]. A guard passes when its
      value stands for a value in [W]. The thread stops at a guard for a
      computation that stops at a state in the set [Z].
    - [leaf J W r μ]: a leaf that stands for the value [r] and the state [μ].
    - [halts J W μ]: the answer of a computation that stops at the state [μ].

    ** Main results

    - [wp_le]: a trace that extends [t] has the same path and the same leaf.
    - [wp_up]: a leaf that a larger fuel gives is the leaf of a smaller fuel.
    - [from_bind]: the rule for 1 step of linking or of a denotation.
    - [from_cut]: the rule for the end of a turn. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique.
Import ListNotations.

(** An observer has 4 parts. [Og u]: the guard with the value [u] passes.
    [Om s c n]: the scrutinee [s] has the constructor name [c] and [n] fields.
    [Sg u] and [Sm s]: the thread stops at this guard or at this scrutinee. *)
Record obs := { Og : vl → Prop; Om : shdw → cstr → nat → Prop; Sg : vl → Prop;
  Sm : shdw → Prop }.

(** The guards pass on the path that the observer selects. The path ends at a
    leaf that satisfies [P], or the thread stops on it. *)
Fixpoint wp {A} (O : obs) (P : A → Prop) (t : trace A) : Prop :=
  match t with
  | Bot => False | Ret a => P a | Guard u t => Sg O u ∨ (Og O u ∧ wp O P t)
  | Match s bs => Sm O s ∨ ∃ c n, Om O s c n ∧
      (fix go bs := match bs with [] => False | b :: bs =>
        if String.eqb c (fst (fst b)) && Nat.eqb n (snd (fst b)) then wp O P (snd b)
        else go bs end) bs
  end.

(** The rule for a branch node. *)
Lemma wp_match {A} O (P : A → Prop) s bs : wp O P (Match s bs) ↔ Sm O s ∨ ∃ c n,
  Om O s c n ∧ wp O P (sel c n bs).
Proof.
  simpl. split; (intros [H|(c & n & H & E)]; [auto|right; exists c, n; split; auto]);
    revert E; induction bs as [|[[c1 n1] t] bs IH]; simpl; auto; destruct (_ && _); auto.
Qed.

(** The observer [O'] accepts more than the observer [O]. *)
Definition ole (O O' : obs) : Prop := (∀ u, Og O u → Og O' u) ∧
  (∀ s c n, Om O s c n → Om O' s c n) ∧ (∀ u, Sg O u → Sg O' u) ∧ (∀ s, Sm O s → Sm O' s).

(** A weaker property of the leaf, and an observer that accepts more. *)
Lemma wp_ole {A} O O' (P P' : A → Prop) (HO : ole O O') (H : ∀ a, P a → P' a) :
  ∀ t, wp O P t → wp O' P' t.
Proof.
  destruct HO as (Hg & Hm & Zg & Zm).
  apply (tree_mutind (fun t => wp O P t → wp O' P' t)
    (fun bs => ∀ c n, wp O P (sel c n bs) → wp O' P' (sel c n bs))); auto.
  - intros u t IH [?|[]]; [left|right; split]; auto.
  - intros s bs IH. rewrite !wp_match.
    intros [?|(c & n & ? & ?)]; [auto|right; exists c, n; split; auto].
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** An observer accepts more than itself. *)
Lemma ole_refl O : ole O O. Proof. repeat split; auto. Qed.

(** A weaker property of the leaf. *)
Lemma wp_imp {A} O (P P' : A → Prop) (H : ∀ a, P a → P' a) t : wp O P t → wp O P' t.
Proof. apply wp_ole; auto using ole_refl. Qed.

(** The observer [O] without a stop. *)
Definition quiet (O : obs) : obs :=
  {| Og := Og O; Om := Om O; Sg := fun _ => False; Sm := fun _ => False |}.
Lemma ole_quiet O : ole (quiet O) O.
Proof. repeat split; simpl; tauto. Qed.

(** The path ends at a leaf with [P], or it ends at a leaf with [Q], or the
    thread stops. *)
Lemma wp_or {A} O (P Q : A → Prop) : ∀ t, wp O (fun a => P a ∨ Q a) t →
  wp (quiet O) P t ∨ wp O Q t.
Proof.
  apply (tree_mutind (fun t => wp O (fun a => P a ∨ Q a) t → wp (quiet O) P t ∨ wp O Q t)
    (fun bs => ∀ c n, wp O (fun a => P a ∨ Q a) (sel c n bs) →
      wp (quiet O) P (sel c n bs) ∨ wp O Q (sel c n bs))); auto.
  - simpl. tauto.
  - intros s bs IH. rewrite !wp_match. intros [H|(c & n & H1 & H2)]; [auto|].
    destruct (IH _ _ H2); [left|right]; right; eauto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** The selection of a branch commutes with a function on traces. *)
Lemma sel_map {A B} (f : trace A → trace B) (Hf : f Bot = Bot) c n bs : sel c n
  (map (fun b => (fst b, f (snd b))) bs) = f (sel c n bs).
Proof. induction bs as [|[[c' n'] t] bs IH]; simpl; auto. destruct (_ && _); auto. Qed.
(** The rule for [bind]. *)
Lemma wp_bind {A B} O (P : B → Prop) (k : A → trace B) : ∀ t, wp O P (bind t k) ↔
  wp O (fun a => wp O P (k a)) t.
Proof.
  apply (tree_mutind (fun t => wp O P (bind t k) ↔ wp O (fun a => wp O P (k a)) t)
    (fun bs => ∀ c n, wp O P (bind (sel c n bs) k) ↔
    wp O (fun a => wp O P (k a)) (sel c n bs))); try (simpl; tauto).
  - intros s bs IH.
    change (bind (Match s bs) k)
      with (Match s (map (fun b => (fst b, bind (snd b) k)) bs)). rewrite !wp_match.
    split; (intros [?|(c & n & ? & H)]; [auto|right; exists c, n; split; auto]);
      pose proof (sel_map (fun t => bind t k) eq_refl c n bs) as E; cbv beta in E;
      [rewrite E in H|rewrite E]; apply IH; auto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** The rule for [demand]. *)
Lemma wp_demand {A} O (P : A → Prop) v t : wp O P (demand v t) ↔
  (isopen v = true ∧ Sg O v) ∨ ((isopen v = true → Og O v) ∧ wp O P t).
Proof. unfold demand. destruct (isopen v); simpl; intuition discriminate. Qed.
(** 2 observers agree when they never select 2 different branches, and when 1
    observer does not continue where the other observer stops. *)
Definition agree (O O' : obs) : Prop :=
  (∀ s c n c' n', Om O s c n → Om O' s c' n' → c = c' ∧ n = n') ∧
  (∀ u, Sg O u → Og O' u → False) ∧ (∀ u, Og O u → Sg O' u → False) ∧
  (∀ s c n, Sm O s → Om O' s c n → False) ∧ (∀ s c n, Om O s c n → Sm O' s → False).

(** The observer [O'], with the stops of the 2 observers. *)
Definition both (O O' : obs) : obs :=
  {| Og := Og O'; Om := Om O'; Sg := fun u => Sg O u ∧ Sg O' u;
     Sm := fun s => Sm O s ∧ Sm O' s |}.

(** A selected branch keeps the order. *)
Lemma all2_sel {A} c n (bs bs' : brs vl shdw A) : all2 tle bs bs' →
  tle (sel c n bs) (sel c n bs').
Proof. apply tle_sel. Qed.
(** A trace that extends [t] has the same path and the same leaf. *)
Lemma wp_le {A} O (P : A → Prop) : ∀ t t', tle t t' → wp O P t → wp O P t'.
Proof.
  apply (tree_mutind (fun t => ∀ t', tle t t' → wp O P t → wp O P t')
    (fun bs => ∀ bs' c n, all2 tle bs bs' → wp O P (sel c n bs) → wp O P (sel c n bs'))).
  - simpl. tauto.
  - intros a t' ->. auto.
  - intros u t IH t' (t1 & -> & H) [?|[]]; [left|right; split]; eauto.
  - intros s bs IH t' (b1 & -> & H). rewrite !wp_match.
    intros [?|(c & n & ? & ?)]; [auto|right; eauto].
  - simpl. tauto.
  - intros c' n' t bs IH1 IH2 [|[[c1 n1] t1] bs'] c n; simpl; [tauto|].
    intros (E & ? & ?). simpl in E. injection E as -> ->. destruct (_ && _); eauto.
Qed.

(** Let [t'] extend [t], and let 2 observers that agree accept the 2 traces.
    Then the leaf of [t] satisfies the 2 properties, or the 2 observers stop at
    the same node. *)
Lemma wp_up {A} O O' (P Q : A → Prop) (HO : agree O O') : ∀ t t', tle t t' → wp O' Q t →
  wp O P t' → wp (both O O') (fun a => P a ∧ Q a) t.
Proof.
  destruct HO as (A1 & A2 & A3 & A4 & A5).
  apply (tree_mutind (fun t => ∀ t', tle t t' → wp O' Q t → wp O P t' →
    wp (both O O') (fun a => P a ∧ Q a) t)
    (fun bs => ∀ bs' c n, all2 tle bs bs' → wp O' Q (sel c n bs) → wp O P (sel c n bs') →
      wp (both O O') (fun a => P a ∧ Q a) (sel c n bs))).
  - simpl. tauto.
  - intros a t' ->. simpl. auto.
  - intros u t IH t' (t1 & -> & H) [H1|[H1 H2]] [H3|[H3 H4]]; simpl;
      [auto|exfalso; eauto..|].
    right. split; eauto.
  - intros s bs IH t' (b1 & -> & H). rewrite !wp_match.
    intros [H1|(c & n & M & ?)] [H2|(c' & n' & M' & ?)]; [left; split; auto|exfalso;
      eauto..|]. right. destruct (A1 _ _ _ _ _ M' M) as [-> ->]. eauto.
  - simpl. tauto.
  - intros c' n' t bs IH1 IH2 [|[[c1 n1] t1] bs'] c n; simpl; [tauto|].
    intros (E & ? & ?). simpl in E. injection E as -> ->. destruct (_ && _); eauto.
Qed.

(** The path is unique. Thus 1 number is sufficient for its leaf. *)
Lemma wp_ex {A} O (P : nat → A → Prop) (Hm : ∀ n n' a, n ≤ n' → P n a → P n' a) : ∀ t, wp
  O (fun a => ∃ n, P n a) t → ∃ n, wp O (P n) t.
Proof.
  apply (tree_mutind (fun t => wp O (fun a => ∃ n, P n a) t → ∃ n, wp O (P n) t)
    (fun bs => ∀ c n0, wp O (fun a => ∃ n, P n a) (sel c n0 bs) →
    ∃ n, wp O (P n) (sel c n0 bs))); auto.
  - simpl. tauto.
  - intros u t IH [H|[H1 H2]]; [exists 0; left; auto|]. destruct (IH H2) as (n & ?).
    exists n. right. split; auto.
  - intros s bs IH H. apply wp_match in H as [H|(c & n0 & M & H)];
      [exists 0; left; auto|]. destruct (IH _ _ H) as (n & ?). exists n. apply wp_match.
    eauto.
  - simpl. tauto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** Traces that extend each other when the fuel increases. *)
Definition chain {A} (t : nat → trace A) : Prop := ∀ n n', n ≤ n' → tle (t n) (t n').

(** The traces satisfy [P] from some fuel. *)
Definition from {A} (O : obs) (P : A → Prop) (t : nat → trace A) : Prop :=
  ∃ n0, ∀ n, n0 ≤ n → wp O P (t n).

(** 1 trace of a chain is sufficient. *)
Lemma from_chain {A} O (P : A → Prop) t n : chain t → wp O P (t n) → from O P t.
Proof. intros C H. exists n. intros n' L. eapply wp_le; [apply C; exact L|exact H]. Qed.
(** The rule for a leaf. *)
Lemma from_ret {A} O (P : A → Prop) a : P a → from O P (fun _ => Ret a).
Proof. intros H. exists 0. auto. Qed.
(** The rule for [bind]. *)
Lemma from_bind {A B} O (P : A → Prop) (P' : B → Prop) t (k : nat → A → trace B) : chain
  t → from O P t → (∀ a, P a → from O P' (fun n => k n a)) →
  from O P' (fun n => bind (t n) (k n)).
Proof.
  intros C (n0 & H) Hk.
  destruct (wp_ex O (fun m a => ∀ n, m ≤ n → wp O P' (k n a)) ltac:(cbv beta;
    intros ? ? ? L1 H1 ? L2; apply H1; lia) (t n0)) as (m & Hm).
  - eapply wp_imp; [|apply (H n0 (le_n _))]. exact Hk.
  - exists (Nat.max n0 m). intros n L. apply wp_bind. eapply wp_le; [apply (C n0); lia|].
    eapply wp_imp; [|exact Hm]. intros a Ha. apply Ha. lia.
Qed.

(** A weaker property of the leaf, and an observer that accepts more. *)
Lemma from_ole {A} O O' (P P' : A → Prop) t : ole O O' → (∀ a, P a → P' a) → from O P t →
  from O' P' t.
Proof. intros HO H (n & E). exists n. intros. eapply wp_ole; eauto. Qed.
(** The thread stops before [bind] uses the continuation. *)
Lemma from_stop {A B} O (P : B → Prop) (t : nat → trace A) k :
  from O (fun _ => False) t → from O P (fun n => bind (t n) (k n)).
Proof.
  intros (n & E). exists n. intros. apply wp_bind. eapply wp_imp; [|eauto]. simpl. tauto.
Qed.
(** The thread stops at a guard. *)
Lemma from_halt {A} O (P : A → Prop) v t : isopen v = true → Sg O v →
  from O P (fun n => demand v (t n)).
Proof. intros H1 H2. exists 0. intros. apply wp_demand. auto. Qed.
(** A weaker property of the leaf. *)
Lemma from_imp {A} O (P P' : A → Prop) t : (∀ a, P a → P' a) → from O P t → from O P' t.
Proof. intros H (n & E). exists n. intros. eapply wp_imp; eauto. Qed.
(** The rule for [demand]. *)
Lemma from_demand {A} O (P : A → Prop) v t : (isopen v = true → Og O v) → from O P t →
  from O P (fun n => demand v (t n)).
Proof. intros H (n & E). exists n. intros. apply wp_demand. auto. Qed.
(** 1 unit of fuel does not matter. *)
Lemma from_S {A} O (P : A → Prop) (t : nat → trace A) : from O P (fun n => t (S n)) →
  from O P t.
Proof. intros (n0 & H). exists (S n0). intros [|n] L; [lia|]. apply H. lia. Qed.
(** The rule for [tmap]. The second observer must accept each image that the
    first observer accepts. *)
Lemma wp_tmap {A B} O O' (P : B → Prop) g gs (h : A → B) (Hg : ∀ u, Og O u → Og O' (g u))
  (Hs : ∀ s c n, Om O s c n → Om O' (gs s) c n) (Zg : ∀ u, Sg O u → Sg O' (g u))
  (Zs : ∀ s, Sm O s → Sm O' (gs s)) :
  ∀ t, wp O (fun a => P (h a)) t → wp O' P (tmap g gs h t).
Proof.
  apply (tree_mutind (fun t => wp O (fun a => P (h a)) t → wp O' P (tmap g gs h t))
    (fun bs => ∀ c n, wp O (fun a => P (h a)) (sel c n bs) →
    wp O' P (tmap g gs h (sel c n bs)))); auto.
  - intros u t IH [|[]]; [left|right; split]; auto.
  - intros s bs IH H. apply wp_match in H as [H|(c & n & M & H)]; [left; auto|].
    change (tmap g gs h (Match s bs))
      with (Match (gs s) (map (fun b => (fst b, tmap g gs h (snd b))) bs)).
    apply wp_match. right. exists c, n. split; auto.
    pose proof (sel_map (tmap g gs h) eq_refl c n bs) as E. cbv beta in E. rewrite E.
    auto.
  - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
Qed.

(** A map keeps a chain. *)
Lemma chain_tmap {A B} g gs (h : A → B) (t : nat → trace A) : chain t →
  chain (fun n => tmap g gs h (t n)).
Proof. intros C n n' L. apply tle_tmap_all. auto. Qed.

(** ** The observer of a world *)

(** The observer of the world [W]. A guard passes when its value stands for a
    value. A scrutinee has the constructor name of the value that it stands
    for. The thread stops at a guard when the computation of the guard stops in
    a state in [Z]. *)
Definition world (J : nat) (W : option (renv * rst)) (Z : rst → Prop) : obs :=
  {| Og := fun u => isopen u = true ∧ ∃ r, Rv J W u r;
     Om := fun s c n => ∃ vs, Rs J W s (r_cstr c vs) ∧ rlen vs = n;
     Sg := fun u => ∃ c μ, u = vl_sh (Ans c) ∧ Rz J W c μ ∧ Z μ; Sm := fun _ => False |}.

(** The states at which a run with the outcome [o] stops. *)
Definition ends {A} (o : out A) (μ : rst) : Prop :=
  match o with Done _ _ => False | Stop μ' => μ' = μ end.

(** An observer with more stops. *)
Lemma ole_world J W (Z Z' : rst → Prop) : (∀ μ, Z μ → Z' μ) → ole (world J W Z)
  (world J W Z').
Proof.
  intros H. split; [auto|split; [auto|split; [|auto]]]. intros u (c & μ & ? & ? & ?).
  exists c, μ. auto.
Qed.

(** In the empty world no guard passes. A trace with a result is a leaf, or it
    is a guard for a yield that has no answer. *)
Lemma wp_empty {A} J Z (P : A → Prop) t : wp (world J None Z) P t →
  (∃ a, t = Ret a ∧ P a) ∨ ∃ m μ t', t = Guard (vl_sh (Ans (Others m))) t' ∧
    Rm J None m μ ∧ nx μ = None ∧ Z μ.
Proof.
  destruct (R_empty J) as (_ & Es & Ee & _).
  destruct t as [|a|u t|s bs]; simpl; eauto; [tauto| |].
  - intros [(c & μ & -> & H & HZ)|[[H (r & R)] _]].
    + right. destruct H as [s v m x e ρ a μ μ' Hs|m μ Hm E]; [destruct (Es _ _ Hs)|].
      eauto 10.
    + exfalso. inversion R as [? ? R'|? ? R'| | |]; subst; simpl in H; try discriminate.
      * inversion R'; subst; try discriminate. eauto.
      * eauto.
  - intros [[]|(c & n & (vs & R & _) & _)]. destruct (Es _ _ R).
Qed.

(** No state. An observer with this set never stops. *)
Definition none (_ : rst) : Prop := False.

(** ** The end of a turn *)

(** A leaf that stands for the value [r] and the state [μ]. *)
Definition leaf (J : nat) (W : option (renv * rst)) (r : rvl) (μ : rst) (p : vl * st) :
  Prop := Rv J W (fst p) r ∧ Rm J W (snd p) μ.

(** The answer of a computation that stops in the state [μ]. *)
Definition halts (J : nat) (W : option (renv * rst)) (μ : rst) (p : vl * st) : Prop :=
  ∃ c, p = answer c ∧ Rz J W c μ.

(** A state without a state for a yield. *)
Lemma spent_R J W m μ : Rm J W m μ → spent m = true → nx μ = None.
Proof. intros H. induction H; simpl; intros E; auto; discriminate. Qed.
(** In the empty world, [spent] finds each state without an answer. *)
Lemma spent_empty J m μ : Rm J None m μ → nx μ = None → spent m = true.
Proof.
  revert μ. induction m using st_ind1; intros μ H; inversion H; subst; simpl; eauto;
    try discriminate. exfalso. eapply (proj1 (R_empty J)); eauto.
Qed.
Section turn.
  Context (J : nat) (W : option (renv * rst)).
  (** The computation of a run that is done does not stop. *)
  Lemma at_stop_done c r μ : Rc J W c r μ → at_stop c = false.
  Proof.
    intros H. destruct (at_stop c) eqn:E; [|auto]. destruct c; try discriminate.
    inversion H; subst. rewrite (spent_R _ _ _ _ H2 E) in H3. discriminate.
  Qed.
  (** The state of a computation that stops. *)
  Lemma stop_st_R c μ : Rz J W c μ → Rm J W (stop_st c) μ ∧
    (at_stop c = true ∨ Rc J W (Turn c) rstop μ).
  Proof.
    intros H. assert (W ≠ None → Rc J W (Turn c) rstop μ) as T by (constructor; auto).
    destruct H as [s v m x e ρ a μ μ' Hs Hv Hm E|m μ Hm E]; simpl.
    - assert (W ≠ None) as N by (intros ->; exact (proj1 (proj2 (R_empty J)) _ _ Hs)).
      split; [eapply Rm_ans|]; auto.
    - split; [exact Hm|]. destruct W; [right; apply T; discriminate|left].
      eapply spent_empty; eauto.
  Qed.

  (** The outcome of a leaf. *)
  Lemma leaf_of_done p r μ : leaf J W r μ p → leaf J W rdone rvoid (leaf_of p).
  Proof.
    destruct p as [v m]. intros [Hv Hm]. simpl in Hv, Hm.
    assert (leaf J W rdone rvoid (vdone, void)) as D by (split; repeat constructor).
    destruct v as [|[c| | | | |]| | |]; try exact D.
    destruct m as [|c'| | | | |]; try exact D. simpl.
    inversion Hv as [|? ? Hs| | |]; subst. inversion Hs as [? ? μ1 Hc| | | | |]; subst.
    inversion Hm as [|? ? ? Hc'| | | | |]; subst.
    rewrite (at_stop_done _ _ _ Hc), (at_stop_done _ _ _ Hc').
    split; simpl; eauto with real.
  Qed.
  Lemma leaf_of_stop p μ : halts J W μ p → leaf J W rstop μ (leaf_of p).
  Proof.
    intros (c & -> & H). apply stop_st_R in H as [Hm Ht]. simpl.
    destruct (at_stop c); split; simpl; auto; try (repeat constructor; fail);
      destruct Ht as [Ht|Ht]; try discriminate; eauto with real.
  Qed.

  (** The rule for [cut]. The result does not stop. *)
  Lemma wp_cut {B} (Z : rst → Prop) (fd : vl * st → B) (fs : st → B) (Q : vl * st → Prop)
    (P : B → Prop) (Hd : ∀ p, Q p → P (fd p)) (Hs : ∀ m μ, Z μ → Rm J W m μ → P (fs m)) :
    (∀ t, wp (world J W Z) Q t → wp (world J W none) P (cut fd fs t)) ∧
    (∀ bs c n, wp (world J W Z) Q (sel c n bs) →
      wp (world J W none) P (cut fd fs (sel c n bs))).
  Proof.
    apply tree_mutind; try (simpl; auto; fail).
    - intros u t IH H. cbn [cut].
      assert ((∀ c, u ≠ vl_sh (Ans c)) → wp (world J W none) P (Guard u (cut fd fs t)))
        as K.
      { intros N. destruct H as [(c & ? & E & _)|[G H]]; [destruct (N _ E)|right; auto]. }
      destruct u as [|[c| | | | |]| | |]; try (apply K; discriminate). clear K.
      destruct H as [(c' & μ & [= <-] & Hz & HZ)|[[_ (r & Hr)] H]].
      + apply stop_st_R in Hz as [Hm Ht]. destruct (at_stop c); [simpl; eauto|].
        destruct Ht as [Ht|Ht]; [discriminate|]. apply wp_match. right.
        exists "stop"%string, 0. split; [exists rvnil; split; eauto with real|].
        simpl. eauto.
      + inversion Hr as [|? ? Hs'| | |]; subst.
        inversion Hs' as [? ? μ Hc| | | | |]; subst.
        rewrite (at_stop_done _ _ _ Hc). apply wp_match. right.
        exists "done"%string, 0. split; [exists rvnil; split; eauto with real|].
        simpl. auto.
    - intros s bs IH H. apply wp_match in H as [[]|(c & k & M & H)]. cbn [cut].
      apply wp_match. right. exists c, k. split; [exact M|].
      rewrite (sel_map (cut fd fs) eq_refl). auto.
    - intros c' n' t bs IH1 IH2 c n. simpl. destruct (_ && _); auto.
  Qed.
  Lemma from_cut {B} (Z : rst → Prop) (fd : vl * st → B) (fs : st → B) Q (P : B → Prop)
    t :
    (∀ p, Q p → P (fd p)) → (∀ m μ, Z μ → Rm J W m μ → P (fs m)) →
    from (world J W Z) Q t → from (world J W none) P (fun n => cut fd fs (t n)).
  Proof.
    intros Hd Hs (n & E). exists n. intros n' L.
    apply (proj1 (wp_cut Z fd fs Q P Hd Hs)), E, L.
  Qed.
End turn.
