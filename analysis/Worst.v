(** * The worst-case analysis

    This file gives an instance of the framework. The analysis says nothing about an
    unknown value, and its linking does nothing. It knows only the name and the
    number of fields of a constructor value. The file shows that the conditions of
    the framework are possible to satisfy.

    ** Main definitions

    - [leaves P t]: each leaf of the trace [t] satisfies [P].
    - [av]: an abstract value, that is [top] or a constructor name with its number
      of fields.
    - [gv], [gt]: the relation "sound" for values and for traces.
    - [worst]: the instance.

    ** Main results

    - [worst_ok]: each operation of the instance is sound.
    - [worst_link]: the linking of the instance is sound.
    - [worst_result]: when the abstract denotation of an open term is a constructor
      name, the interpreter gives this constructor in each environment and state.
    - [worst_none]: when it is empty, the term has no result.

    ** Notes

    - An abstract trace is an abstract value or [None]. [None] says that the trace
      has no leaf. The analysis says nothing about a thread that stops. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework.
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

(** ** The instance *)

(** The abstract values. *)
Inductive av := top | cs (c : cstr) (n : nat).
(** The smallest abstract trace above 2 abstract traces. *)
Definition jn (a b : option av) : option av :=
  match a, b with
  | None, x | x, None => x
  | Some (cs c n), Some (cs c' n') =>
    if (String.eqb c c' && Nat.eqb n n')%bool then Some (cs c n) else Some top
  | _, _ => Some top
  end.
(** The relation "sound". *)
Definition gv (v : vl) (a : av) : Prop :=
  match a with top => True | cs c n => ∃ vs, v = vl_cstr c vs ∧ vlen vs = n end.
Definition gt (t : trace (vl * st)) (a : option av) : Prop :=
  match a with
  | None => leaves (fun _ => False) t | Some a => leaves (fun p => gv (fst p) a) t
  end.

(** Select the branch with the constructor name [c]. The fields are [top]. *)
Fixpoint pick' (c : cstr) (n : nat) (bs : list (cstr * nat * (list av → option av))) :=
  match bs with
  | [] => None
  | (c', n', k) :: bs =>
    if (String.eqb c c' && Nat.eqb n n')%bool then k (repeat top n) else pick' c n bs
  end.
(** The instance. A known constructor selects 1 branch, and [top] joins all
    branches. *)
Definition worst : sig := {|
  V := av; E := unit; W := unit; M := unit; T := option av;
  e0 := tt; m0 := tt; emp := tt; bd _ _ _ := tt; ent _ := tt; md _ := top;
  clos _ _ _ := top; con c vs := cs c (List.length vs); addr _ := top; coin _ := top;
  alloc _ _ := tt; toss _ := tt; spawn _ _ := tt; ret v _ := Some v;
  seq t k := match t with Some v => k v tt | None => None end;
  run _ _ _ t := t; rd _ := Some top; ap _ _ _ := Some top; enter _ k := k tt;
  knot _ _ t k := match t with Some _ => k tt tt | None => None end;
  sw v bs := match v with
    | cs c n => pick' c n bs
    | top => fold_right jn None (map (fun '(_, n, k) => k (repeat top n)) bs)
    end;
  get _ _ := Some top; put _ v _ := Some v; yld := Some top |}.

(** ** The analysis is sound *)

(** The order of the abstract traces. *)
Lemma gt_top t : gt t (Some top). Proof. apply leaves_all. simpl. auto. Qed.
Lemma gt_none t b : gt t None → gt t b.
Proof.
  destruct b as [b|]; auto. unfold gt. revert t. apply leaves_ind; simpl; auto; [tauto|].
  intros s bs F. apply (leaves_match _ s bs). exact F.
Qed.
Lemma gt_jn t a b : (gt t a → gt t (jn a b)) ∧ (gt t b → gt t (jn a b)).
Proof.
  assert (∀ x, gt t None → gt t x) as N by (intros; apply gt_none; auto).
  destruct a as [[|c n]|], b as [[|c' n']|]; cbn [jn]; split; intros H;
    try exact H; try apply gt_top; try (apply N; exact H);
    destruct (String.eqb_spec c c') as [->|], (Nat.eqb_spec n n') as [->|];
    cbn [andb]; try exact H; apply gt_top.
Qed.

(** Linking keeps the abstract value. *)
Lemma link_vls_len en lk σ m vs :
  leaves (fun vs' => vlen vs' = vlen vs) (link_vls en lk σ m vs).
Proof.
  induction vs as [|v vs IH]; simpl; auto. eapply leaves_bind; [apply any|].
  intros v' _. eapply leaves_bind; [exact IH|]. simpl. auto.
Qed.
Lemma link_gv en lk σ m v a : gv v a → leaves (fun v' => gv v' a) (link_vl en lk σ m v).
Proof.
  destruct a as [|c n]; [intros; apply leaves_all; simpl; auto|]. intros (vs & -> & <-).
  simpl. eapply leaves_bind; [apply link_vls_len|]. simpl. eauto.
Qed.
(** Linking keeps a property of the leaves that it keeps for values. *)
Lemma link_leaves en lk σ m (P : vl → Prop) t :
  (∀ v, P v → leaves P (link_vl en lk σ m v)) →
  leaves (fun p => P (fst p)) t → leaves (fun p => P (fst p)) (link_tr en lk σ m t).
Proof.
  intros K. revert t. apply leaves_ind; simpl; auto.
  - intros [v m1] H. eapply leaves_bind; [apply (K v H)|]. intros v' Hv.
    eapply leaves_bind; [apply any|]. simpl. auto.
  - intros u t0 IH. eapply leaves_bind; [apply any|]. intros. apply leaves_demand.
    exact IH.
  - intros s bs F. eapply leaves_bind; [apply any|]. intros v _. destruct v; simpl; auto.
    + apply (leaves_match _ s0 (map (fun b => (fst b, link_tr en lk σ m (snd b))) bs)).
      apply Forall_map. exact F.
    + induction F as [|[[c' n'] t0] bs Ht _ IH]; simpl; auto.
      destruct (_ && _)%bool; auto.
Qed.
Lemma link_gt en lk σ m t a : gt t a → gt (link_tr en lk σ m t) a.
Proof.
  destruct a as [a|]; simpl.
  - apply (link_leaves en lk σ m (fun v => gv v a)). intros. apply link_gv; auto.
  - apply (link_leaves en lk σ m (fun _ => False)). tauto.
Qed.

(** The facts about lists of values. *)
Lemma vls_len vs : vlen (vls_of vs) = List.length vs.
Proof. induction vs; simpl; auto. Qed.
Lemma tops vs : Forall2 gv vs (repeat top (List.length vs)).
Proof. induction vs; simpl; constructor; simpl; auto. Qed.
Lemma F2_len {A B} (R : A → B → Prop) l l' :
  Forall2 R l l' → List.length l = List.length l'.
Proof. induction 1; simpl; auto. Qed.

(** The linking of the analysis does nothing, and it is sound. *)
Lemma worst_link :
  link_sound (fun _ (_ : unit) => True) (fun _ (_ : unit) => True) gt (fun _ _ t => t).
Proof. intros n σ m t σ' m' t' _ _ G. apply link_gt. exact G. Qed.
Lemma gt_bot a : gt Bot a.
Proof. destruct a; exact I. Qed.

(** Each operation of the instance is sound. *)
Theorem worst_ok :
  ops_sound worst gv (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) gt.
Proof.
  constructor; try (simpl; auto; fail).
  - intros c vs vs' F. exists (vls_of vs). split; auto. rewrite vls_len.
    apply (F2_len _ _ _ F).
  - intros v m v' m' Hv _. simpl. exact Hv.
  - intros n t [a|] k k' Ht K; simpl in *.
    + destruct (k' a tt) as [b|] eqn:E.
      * eapply (leaves_bind _ (fun p => gv (fst p) b)); [exact Ht|]. intros [v m] Hv.
        pose proof (K v m a tt Hv I) as G. rewrite E in G. exact G.
      * eapply (leaves_bind _ (fun _ => False)); [exact Ht|]. intros [v m] Hv.
        pose proof (K v m a tt Hv I) as G. rewrite E in G. exact G.
    + eapply (leaves_bind (fun _ => False)); [exact Ht|]. intros a Fa. destruct Fa.
  - apply (run_link _ _ gt (fun _ _ t => t)); [exact gt_bot|exact worst_link].
  - intros. exact (gt_top _).
  - intros n v v' k k' _ K. cbn. destruct (to_nv v) as [σ|]; simpl.
    + pose proof (K σ tt I) as G. destruct (k' tt); apply leaves_demand; exact G.
    + destruct (k' tt); exact I.
  - intros n x e t t' k k' Ht K. cbn. destruct t' as [a|].
    + assert (∀ w m, gt (k w m) (k' tt tt)) as G by (intros; apply K; auto).
      destruct (k' tt tt); eapply leaves_bind; try apply any; intros [v m] _; apply G.
    + eapply (leaves_bind (fun _ => False)); [|intros a Fa; destruct Fa]. unfold killg.
      apply (leaves_tmap (fun _ => False) (fun _ => False)); [|auto].
      destruct n as [|n]; [rewrite linkb_0; exact I|].
      rewrite linkb_S. exact (link_gt _ _ _ _ _ None (Ht n)).
  - intros n v v' bs bs' Hv F. destruct v' as [|c i]; simpl in Hv.
    + assert (∀ c vs, gt (pick_br c vs bs) (sw worst top bs')) as G1.
      { intros c vs. simpl. induction F as [|[[c1 n1] k] [[c2 n2] k'] bs bs' [E K] _ IH].
        - exact I.
        - simpl in E, K. injection E as <- <-. simpl.
          destruct (String.eqb c c1 && Nat.eqb (List.length vs) n1)%bool eqn:B; [|].
          + apply (proj1 (gt_jn _ _ _)). apply andb_prop in B as [_ B].
            apply Nat.eqb_eq in B. subst n1.
            apply K, tops.
          + apply (proj2 (gt_jn _ _ _)). exact IH. }
      destruct v; try (cbn; destruct (fold_right _ _ _); exact I); [|apply G1].
      cbn [sw free]. clear G1.
      assert (∀ b, In b (map (fun '(c, i, k) => ((c, i), k (fields s c i))) bs) →
        gt (snd b) (sw worst top bs')) as G2.
      { simpl.
        induction F as [|[[c1 n1] k] [[c2 n2] k'] bs bs' [E K] _ IH]; [intros b []|].
        simpl in E, K. injection E as <- <-. intros b [<-|B]; simpl.
        - apply (proj1 (gt_jn _ _ _)). apply K.
          pose proof (tops (fields s c1 n1)) as Q. unfold fields in *.
          rewrite length_map, length_seq in Q. exact Q.
        - apply (proj2 (gt_jn _ _ _)). apply IH. exact B. }
      destruct (sw worst top bs') as [b|]; apply leaves_match, Forall_forall; exact G2.
    + destruct Hv as (vs & -> & <-). simpl.
      induction F as [|[[c1 n1] k] [[c2 n2] k'] bs bs' [E K] _ IH]; simpl; [exact I|].
      simpl in E, K. injection E as <- <-. rewrite of_len.
      destruct (_ && _)%bool; [|exact IH]. apply K. rewrite <- of_len. apply tops.
  - intros n v m v' m' Hv Hm. exact (gt_top _).
  - intros n a a' v v' m m' _ Hv _. cbn. eapply leaves_bind; [apply any|]. intros v1 _.
    destruct (look m a); try apply leaves_demand; exact Hv.
Qed.

(** The run is done, so 1 leaf stands for its result. *)
Lemma done_leaf J W r μ (Q : vl * st → Prop) t :
  wp (world J W (ends (Done r μ))) (leafo J W (Done r μ)) t → leaves Q t →
  ∃ p, leafo J W (Done r μ) p ∧ Q p.
Proof.
  intros F G. eapply wp_leaves; [| |exact F|exact G]; simpl; auto.
  intros u (c & μ1 & _ & _ & []).
Qed.
(** The abstract denotation of an open term gives the constructor of the result
    in each environment and in each state. *)
Theorem worst_result e c n ρ μ k r μ' : den_in worst e = Some (cs c n) →
  rwf_env anyl 0 ρ → rwf_st anyl μ → ev k e ρ μ = Some (Done r μ') →
  ∃ rs, r = r_cstr c rs.
Proof.
  intros D H1 H2 E.
  destruct (denote_shows worst gv _ _ _ gt worst_ok ρ μ k e _ H1 H2 E) as (t & G & J & F).
  rewrite D in G. simpl in G.
  destruct (done_leaf _ _ _ _ _ _ F G) as ([v m] & [L _] & vs & Ev & _).
  simpl in L, Ev. subst v. inversion L; subst. eauto.
Qed.
(** An empty abstract denotation says that the term has no result. *)
Theorem worst_none e ρ μ k r μ' : den_in worst e = None →
  rwf_env anyl 0 ρ → rwf_st anyl μ → ev k e ρ μ ≠ Some (Done r μ').
Proof.
  intros D H1 H2 E.
  destruct (denote_shows worst gv _ _ _ gt worst_ok ρ μ k e _ H1 H2 E) as (t & G & J & F).
  rewrite D in G. simpl in G.
  destruct (done_leaf _ _ _ _ _ _ F G) as (? & _ & []).
Qed.
(** ** Examples *)
Local Open Scope string_scope.

(** The scrutinee is the result of an unknown call. The 2 branches give the same
    constructor. So the term has this constructor in each environment and state. *)
Example known_result :
  den_in worst (Case (App (Var "g") (Var "y"))
    (brcons "a" ["z"] (Cstr "ok" (tcons (Var "z") tnil))
      (brcons "b" [] (Cstr "ok" (tcons Yield tnil)) brnil))) = Some (cs "ok" 1).
Proof. reflexivity. Qed.

(** No branch has the name of the scrutinee, so the term has no result. *)
Example no_result :
  den_in worst (Case (Cstr "a" tnil) (brcons "b" [] Yield brnil)) = None.
Proof. reflexivity. Qed.

(** The 2 branches give different constructors, so the analysis gives [top]. *)
Example unknown_result :
  den_in worst (Case (Var "x") (brcons "a" [] (Cstr "p" tnil)
    (brcons "b" [] (Cstr "q" tnil) brnil))) = Some top.
Proof. reflexivity. Qed.
