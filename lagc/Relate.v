(** * The code of an active part, and the effect of a step

    An active part of the source program is the code of a thread that waits. This file
    gives this code. It also relates the source state to the cells, and it says what a
    step does to the state.

    ** Main definitions

    - [cd]: the code of a thread, that is a term with its environment. [clo c]: the
      function that runs [c].
    - [leaf s]: the statement [s] is an active part. [run s]: the code of [s] after the
      wait.
    - [env θ X δ ρ]: the environment [ρ] has the variables [X]. The variable [x] has the
      name [δ x] in the source state, and [θ] gives the address of each name.
    - [agree θ σ μ]: the cells of [μ] have the values of the source state [σ].
    - [pend p c]: the code [c] starts a method for the call [p].
    - [eff θ σ μ τ μ' L]: the effect of a step with the trace [τ]. The state goes from [μ]
      to [μ'], and the threads [L] start for the calls of [τ].

    ** Main results

    - [enter_ok]: a loop first makes its recursive function.
    - [atom_ok]: the body of an atomic statement has the effect of its trace. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel.
From Lagc Require Import Source Translate Run Expr Methods.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The code of a thread. *)
Definition cd := (tm * renv)%type.
(** The function that runs the code, and its environment after the call. *)
Definition clo (c : cd) : rvl := r_clos "_" (fst c) (snd c).
Definition up (ρ : renv) : renv := rcons "_" (rw_v runit) ρ.
(** The addresses of the variables of a source state. *)
Definition names := var → option nat.

(** The statement is an active part. *)
Definition leaf (s : stmt) : Prop :=
  match s with
  | Semi _ _ | Co _ _ => False | _ => True
  end.

(** ** The code of an active part *)

(** The bodies of the recursive functions for a loop and for a guard. *)
Definition loop_w (b : bexp) (s : stmt) : tm :=
  Cond (trb b) (Let "k" (Fn "_" again) (tr true s)) go.
Definition loop_a (b : bexp) (s : stmt) : tm := Cond (trb b) (tr true s) again.
(** The code of an active part, after the wait. *)
Definition run (s : stmt) : tm := match tr false s with Fork (Fn _ e) => e | _ => Mt end.
(** The term for an active part waits, and then it runs the code. *)
Lemma leaf_tr s c : leaf s → tr c s = wait c (run s).
Proof. destruct s; try contradiction; destruct c; reflexivity. Qed.
(** The code of an active part, after the recursive function of a loop has its value. *)
Definition ecode (s : stmt) : tm :=
  match s with While b s => loop_w b s | Await b s => loop_a b s | _ => run s end.
Definition eenv (s : stmt) (ρ : renv) : renv :=
  match s with
  | While b s => up (rcons "w" (knot "w" "_" (loop_w b s) ρ) ρ)
  | Await b s => up (rcons "w" (knot "w" "_" (loop_a b s) ρ) ρ) | _ => ρ
  end.
(** The code goes to [ecode]. *)
Lemma enter_ok s ρ μ : leaf s → cl ρ → clean μ → red (run s) ρ μ (ecode s) (eenv s ρ) μ.
Proof.
  intros H C D. destruct s; try contradiction; try apply red_refl; cbn [ecode eenv];
    (eapply red_app; [apply (val_rec "w" "_"); auto|apply val_c0]).
Qed.

Section relate.
  Context (M : table) (vM : rvl).

  (** The environment has the methods and the variables [X]. *)
  Record env (θ : names) (X : list var) (δ : var → var) (ρ : renv) : Prop := {
    en_cl : cl ρ; en_M : rread "M" ρ = Some vM;
    en_var : ∀ x, In x X → ∃ a, rread (pv x) ρ = Some (r_ad a) ∧ θ (δ x) = Some a }.
  (** The cells have the values of the source state. Different names have different
      addresses. *)
  Record agree (θ : names) (σ : state) (μ : rst) : Prop := {
    ag_val : ∀ x v, σ x = Some v → ∃ a, θ x = Some a ∧
      nth_error (cells μ) a = Some (rnum v);
    ag_dom : ∀ x a, θ x = Some a → ∃ v, σ x = Some v;
    ag_inj : ∀ x y a, θ x = Some a → θ y = Some a → x = y }.

  (** The names that the translation adds. *)
  Definition local (y : string) : Prop := y ≠ "M" ∧ ∀ x, y ≠ pv x.
  (** A name of the translation does not hide a variable. *)
  Lemma env_add θ X δ ρ y w : env θ X δ ρ → local y → rwf_w dead 0 w →
    env θ X δ (rcons y w ρ).
  Proof.
    intros [C E V] [L1 L2] W. split; [split; auto| |].
    - cbn [rread]. rewrite (proj2 (String.eqb_neq _ _)); auto.
    - intros x Hx. cbn [rread]. rewrite (proj2 (String.eqb_neq _ _)); auto.
  Qed.
  (** The variables of the environment have their values. *)
  Lemma env_holds θ X δ ρ σ μ : env θ X δ ρ → agree θ σ μ → holds δ σ ρ μ X.
  Proof.
    intros H A x Hx. destruct (en_var _ _ _ _ H x Hx) as (a & E1 & E2). exists a.
    split; auto. destruct (ag_dom _ _ _ A _ _ E2) as [v Ev].
    destruct (ag_val _ _ _ A _ _ Ev) as (a' & E3 & E4). unfold look. rewrite Ev.
    congruence.
  Qed.
  (** The values of fewer variables. *)
  Lemma holds_incl δ σ ρ μ X Y : holds δ σ ρ μ X → incl Y X → holds δ σ ρ μ Y.
  Proof. intros H I x Hx. apply H, I, Hx. Qed.
  (** The relation stays true when a source state gets more names. *)
  Lemma env_mono θ θ' X δ ρ : env θ X δ ρ → (∀ x a, θ x = Some a → θ' x = Some a) →
    env θ' X δ ρ.
  Proof.
    intros [C E V] H. split; auto. intros x Hx. destruct (V x Hx) as (a & ? & ?). eauto.
  Qed.
  (** The relation needs only the cells of the variables. *)
  Lemma agree_eq θ σ μ μ' : agree θ σ μ → (∀ x a, θ x = Some a →
    nth_error (cells μ') a = nth_error (cells μ) a) → agree θ σ μ'.
  Proof.
    intros [V D I] H. split; auto. intros x v Hx. destruct (V x v Hx) as (a & E1 & E2).
    exists a. split; auto. rewrite (H _ _ E1). auto.
  Qed.
  (** The address of a variable is in the store. *)
  Lemma agree_lt θ σ μ x a : agree θ σ μ → θ x = Some a → a < List.length (cells μ).
  Proof.
    intros A E. destruct (ag_dom _ _ _ A _ _ E) as [v Ev].
    destruct (ag_val _ _ _ A _ _ Ev) as (a' & E3 & E4).
    apply nth_error_Some. replace a with a' by congruence. congruence.
  Qed.
  (** A write changes 1 variable in the source state and in the store. *)
  Lemma agree_put θ σ μ x a v : agree θ σ μ → θ x = Some a →
    agree θ (put σ x v) (rupd μ a (rnum v)).
  Proof.
    intros A E. pose proof (agree_lt _ _ _ _ _ A E) as L. destruct A as [V D I].
    split; auto.
    - intros y w. unfold put. destruct (String.eqb_spec x y) as [->|N].
      + intros [= <-]. exists a. split; auto. apply upd_eq. exact L.
      + intros Hy. destruct (V y w Hy) as (a' & E1 & E2). exists a'. split; auto.
        unfold rupd. simpl. rewrite upd_ne; auto. intros <-. apply N. eapply I; eauto.
    - intros y a' Hy. unfold put. destruct (String.eqb x y); eauto.
  Qed.

  (** ** The effect of a step *)
  (** The code that a call gives to its thread. *)
  Definition pend (p : mname * nat) (c : cd) : Prop :=
    fst c = App (Link (Var "M") (Var (mv (fst p)))) (Var "v") ∧ cl (snd c) ∧
    rread "M" (snd c) = Some vM ∧ rread "v" (snd c) = Some (rnum (snd p)) ∧
    meth M (fst p) ≠ None.
  (** The effect of a step with the trace [τ]. *)
  Record eff (θ : names) (σ : state) (μ : rst) (τ : trace) (μ' : rst) (L : list cd) :
    Prop := {
    ef_hd : τ = St σ :: tl τ;
    ef_ag : agree θ (last_st σ τ) μ';
    ef_cl : clean μ';
    ef_len : List.length (cells μ') = List.length (cells μ);
    ef_out : ∀ a, (∀ x, θ x ≠ Some a) → nth_error (cells μ') a = nth_error (cells μ) a;
    ef_fk : forks μ' = forks μ ++ map clo L;
    ef_ev : Forall2 pend (calls τ) L;
    ef_act : acts τ = [] }.
  (** A step that keeps the state. *)
  Lemma eff_id θ σ μ : agree θ σ μ → clean μ → eff θ σ μ [St σ] μ [].
  Proof. intros A C. split; auto; try constructor. simpl. rewrite app_nil_r. auto. Qed.
  (** The effect of 2 steps. *)
  Lemma eff_chop θ σ μ τ1 μ1 L1 τ2 μ2 L2 : eff θ σ μ τ1 μ1 L1 →
    eff θ (last_st σ τ1) μ1 τ2 μ2 L2 → eff θ σ μ (chop τ1 τ2) μ2 (L1 ++ L2).
  Proof.
    intros [H1 A1 C1 N1 O1 F1 E1 R1] [H2 A2 C2 N2 O2 F2 E2 R2].
    split; auto.
    - rewrite H1. reflexivity.
    - rewrite last_chop; auto.
    - congruence.
    - intros a Ha. rewrite O2, O1; auto.
    - rewrite F2, F1, map_app, app_assoc. reflexivity.
    - rewrite (calls_chop _ _ _ H2). apply Forall2_app; auto.
    - rewrite (acts_chop _ _ _ H2), R1, R2. reflexivity.
  Qed.
  (** The effect of an assignment. *)
  Lemma eff_put θ σ μ X δ ρ x v : agree θ σ μ → clean μ → env θ X δ ρ → In x X →
    ∃ a, rread (pv x) ρ = Some (r_ad a) ∧ a < List.length (cells μ) ∧
      eff θ σ μ [St σ; St (put σ (δ x) v)] (rupd μ a (rnum v)) [].
  Proof.
    intros A C H Hx. destruct (en_var _ _ _ _ H x Hx) as (a & E1 & E2). exists a.
    split; auto. split; [eapply agree_lt; eauto|]. split.
    - reflexivity.
    - apply agree_put; auto.
    - apply clean_upd; [exact C|apply rnum_cl].
    - apply upd_len.
    - intros a' Ha. unfold rupd. simpl. apply upd_ne. intros ->. exact (Ha _ E2).
    - simpl. rewrite app_nil_r. reflexivity.
    - constructor.
    - reflexivity.
  Qed.
  (** The effect of a call. *)
  Lemma eff_call θ σ μ X δ ρ m a : agree θ σ μ → clean μ → env θ X δ ρ → meth M m ≠ None →
    incl (avars a) X → ∃ L, val (call_ m a) ρ μ runit (rfork μ (clo L)) ∧
      eff θ σ μ [St σ; InvE m (aval σ (aren δ a)); St σ] (rfork μ (clo L)) [L].
  Proof.
    intros A C H Hm Ha. set (v := aval σ (aren δ a)).
    assert (cl (rcons "v" (rw_v (rnum v)) ρ)) as W by (split; [apply rnum_cl|apply H]).
    exists (App (Link (Var "M") (Var (mv m))) (Var "v"), rcons "v" (rw_v (rnum v)) ρ).
    split.
    - eapply red_val; [apply red_let; apply (tra_ok δ σ)|].
      + apply H. + exact C.
      + eapply holds_incl; [eapply env_holds; eauto|exact Ha].
      + apply val_fork, val_fn.
    - split; auto.
      + apply (agree_eq _ _ _ _ A). reflexivity.
      + apply clean_fork; [exact C|exact W].
      + constructor; [|constructor]. split; [reflexivity|]. split; [exact W|].
        split; [apply H|]. split; [reflexivity|exact Hm].
  Qed.

  (** The effect of the body of an atomic statement. *)
  Lemma atom_ok θ X δ s : okB s → okS M X s → ∀ ρ σ μ, env θ X δ ρ → agree θ σ μ →
    clean μ → ∃ τ v μ' L, atom σ (ren δ s) = Some τ ∧ val (blk s) ρ μ v μ' ∧
      clv v ∧ eff θ σ μ τ μ' L.
  Proof.
    induction s as [|x a|b s IH|r IHr s IHs|b s IH|r IHr s IHs|s IH|m a|b s IH];
      intros B K ρ σ μ H A C; try contradiction; cbn [okB okS] in B, K;
        cbn [atom ren blk].
    - do 4 eexists. split; [reflexivity|]. split; [apply val_c0|].
      split; [exact I|]. apply eff_id; auto.
    - destruct K as [Hx Ha].
      destruct (eff_put θ σ μ X δ ρ x (aval σ (aren δ a)) A C H Hx) as (l & E1 & L1 & Ef).
      do 4 eexists. split; [reflexivity|]. split; [|split; [apply rnum_cl|exact Ef]].
      eapply val_put; [| |exact L1].
      + apply val_var, E1.
      + apply tra_ok; [apply H|exact C|].
        eapply holds_incl; [eapply env_holds; eauto|auto].
    - destruct K as [Hb K].
      assert (val (trb b) ρ μ (rbool (bval σ (bren δ b))) μ) as V.
      { apply trb_ok; [apply H|exact C|].
      eapply holds_incl; [eapply env_holds; eauto|auto]. }
      destruct (bval σ (bren δ b)).
      + destruct (IH B K ρ σ μ H A C) as (τ & v & μ' & L & E1 & E2 & E3).
        exists τ, v, μ', L. split; auto. split; auto.
        eapply red_val; [apply red_cond, V|exact E2].
      + exists [St σ], runit, μ, []. split; [reflexivity|].
        split; [|split; [exact I|apply eff_id; auto]].
        eapply red_val; [apply red_cond, V|apply val_c0].
    - destruct B as [B1 B2], K as [K1 K2].
      destruct (IHr B1 K1 ρ σ μ H A C) as (τ1 & v1 & μ1 & L1 & E1 & E2 & Ev & E3).
      destruct (IHs B2 K2 (rcons "_" (rw_v v1) ρ) (last_st σ τ1) μ1)
        as (τ2 & v2 & μ2 & L2 & F1 & F2 & Fv & F3); [|apply E3|apply E3|].
      { apply env_add; auto. split; [discriminate|intros; discriminate]. }
      rewrite E1. cbn. rewrite F1. do 4 eexists. split; [reflexivity|].
      split; [|split; [exact Fv|eapply eff_chop; eauto]].
      eapply red_val; [apply red_seq, E2|exact F2].
    - destruct K as [_ K]. apply IH; auto.
    - destruct K as [Hm Ha].
      destruct (eff_call θ σ μ X δ ρ m a A C H Hm Ha) as (L & V & Ef).
      do 4 eexists. split; [reflexivity|]. split; [exact V|].
      split; [exact I|exact Ef].
  Qed.
End relate.
