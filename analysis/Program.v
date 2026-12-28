(** * The functions of a program

    This file is about the functions of a program with distinct numbers. The tables of
    the analysis have only these functions, and the interpreter calls only these
    functions.

    ** Main definitions

    - [fns e]: the numbers and the bodies of the functions of [e]. The bodies are in the
      empty context.
    - [uses code l]: the program [code] has the functions of the list [l].
    - [closed code]: the program has each function in the body of a function.
    - [cv code v], [ce code ρ], [cm code μ]: the closures of a value, an environment and
      a state are functions of the program.

    ** Main results

    - [closed_assoc]: modules with distinct numbers give a closed program.
    - [owns_den], [owns_link]: the smallest tables have only functions of the program.
    - [ev_code]: the interpreter keeps the closures in the program.
    - [call_reach]: each call of the interpreter is a step of [reach]. So the theorem
      [points] is about each call of a run. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Reference Interp.
From Analysis Require Import Label Table Points.
Import ListNotations.

(** ** The functions of a term *)

(** The functions of a term, of a list of terms and of a list of branches. A function has
    a number, and its body is in the empty context. *)
Fixpoint fns (e : ltm) : list (nat * ltm) :=
  match e with
  | LVar _ _ | LMt _ | LFlip _ | LYield _ => []
  | LFn ℓ e => (pt ℓ, inn [] e) :: fns e
  | LApp _ e1 e2 | LLink _ e1 e2 | LBind _ _ e1 e2 | LPut _ e1 e2 => fns e1 ++ fns e2
  | LCstr _ _ es => fnss es | LCase _ e bs => fns e ++ fnsb bs
  | LRef _ e | LGet _ e | LFork _ e => fns e
  end
with fnss (es : ltms) := match es with lnil => [] | lcons e es => fns e ++ fnss es end
with fnsb (bs : lbrs) := match bs with lbnil => [] | lbcons _ _ e bs =>
  fns e ++ fnsb bs end.

(** A change of the labels changes the functions. A context has no effect on them. *)
Definition fl (s : change) (p : nat * ltm) : nat * ltm :=
  (onp s (fst p), inn [] (rl s (snd p))).
Lemma fns_rl s : (∀ e, fns (rl s e) = map (fl s) (fns e)) ∧
  (∀ es, fnss (rls s es) = map (fl s) (fnss es)) ∧
  (∀ bs, fnsb (rlb s bs) = map (fl s) (fnsb bs)).
Proof.
  apply ltm_mutind; simpl; intros; rewrite ?map_app; f_equal; auto. unfold fl. simpl.
  rewrite rl_inn, inn_inn. reflexivity.
Qed.
Lemma fns_clean : (∀ e i b, In (i, b) (fns e) → inn [] b = b) ∧
  (∀ es i b, In (i, b) (fnss es) → inn [] b = b) ∧
  (∀ bs i b, In (i, b) (fnsb bs) → inn [] b = b).
Proof.
  apply ltm_mutind; simpl; try tauto; intros;
    repeat match goal with H : _ ∨ _ |- _ => destruct H as [H|H]
      | H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H] end; eauto.
  injection H0 as <- <-. apply inn_inn.
Qed.
Lemma fns_inn γ e : fns (inn γ e) = fns e.
Proof.
  unfold inn. rewrite (proj1 (fns_rl _)). rewrite <- map_id. apply map_ext_in.
  intros [i b] H. unfold fl. simpl. f_equal. apply fns_clean in H.
  change (inn [] (inn γ b) = b). rewrite inn_inn. exact H.
Qed.

(** The first function with the number [i]. *)
Fixpoint assoc (l : list (nat * ltm)) (i : nat) : option ltm :=
  match l with [] => None | (j, b) :: l => if Nat.eqb i j then Some b else assoc l i end.

Section code.
  Context `{dp : depth} (code : nat → option ltm).
  (** The program has the functions of a list. *)
  Definition uses (l : list (nat * ltm)) : Prop := ∀ i b, In (i, b) l → code i = Some b.
  (** The program has the functions of each body. *)
  Definition closed : Prop := ∀ i b, code i = Some b → uses (fns b).
  (** The rules for [uses]. *)
  Lemma uses_app l1 l2 : uses (l1 ++ l2) ↔ uses l1 ∧ uses l2.
  Proof.
    unfold uses. split; [intros H; split; intros; apply H, in_or_app; auto|].
    intros [H1 H2] i b H. apply in_app_or in H as []; auto.
  Qed.
  Lemma uses_cons i b l : uses ((i, b) :: l) ↔ code i = Some b ∧ uses l.
  Proof.
    unfold uses. simpl. split; [auto|]. intros [H1 H2] j c [H|H]; auto. congruence.
  Qed.
  Lemma uses_es es : uses (fnss es) → ∀ e, In e (ltms_list es) → uses (fns e).
  Proof.
    induction es; simpl; [tauto|]. rewrite uses_app. intros [H1 H2] e' [<-|H]; auto.
  Qed.
  Lemma uses_bs bs : uses (fnsb bs) → ∀ c xs e, In (c, xs, e) (lbrs_list bs) →
    uses (fns e).
  Proof.
    induction bs as [|c xs e bs IH]; simpl; [tauto|]. rewrite uses_app.
    intros [H1 H2] c' xs' e' [H|H]; [injection H as <- <- <-; auto|eauto].
  Qed.

  (** The table with all facts, but only with the functions of the program. *)
  Definition full : tab :=
    {| at_ _ a := match a with
         | a_clos ℓ b => code (pt ℓ) = Some (inn [] b) | _ => True end;
       base _ := True; go e := uses (fns e); pad _ := True |}.
  Context (Cl : closed).
  (** This table obeys the rules, and it resolves each table of the program. *)
  Lemma full_flows p q : flows full p q. Proof. intros a H. exact H. Qed.
  Lemma full_moves X p q : moves full X p q.
  Proof. intros a H. destruct a; simpl; auto. Qed.
  Lemma full_gets c r : gets full c r.
  Proof.
    intros a H. destruct c as [[]| | | | |]; simpl in H;
      repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧ _ |- _ => destruct H
        | H : ∃ _, _ |- _ => destruct H end; subst; simpl; auto.
  Qed.
  Lemma full_enters γ p q : enters full γ p q.
  Proof.
    split; simpl; auto. intros ℓ b H. rewrite fns_inn.
    split; [rewrite <- (fns_inn []); exact (Cl _ _ H)|]. split; auto. apply full_moves.
  Qed.
  Lemma full_here X E e : uses (fns e) → here full X E e.
  Proof. intros H. split; [exact H|apply full_moves]. Qed.
  Local Hint Resolve full_flows full_moves full_gets full_enters : core.
  Lemma full_obeys : obeys full.
  Proof.
    split; [|split; simpl; auto]. intros E G.
    destruct E; cbn [full go fns] in G; try rewrite uses_app in G;
      try rewrite uses_cons in G; cbn [step];
      repeat match goal with |- _ ∧ _ => split | |- here _ _ _ _ => apply full_here
        | |- gets _ _ _ => apply full_gets | |- flows _ _ _ => apply full_flows
        | |- moves _ _ _ _ => apply full_moves | |- enters _ _ _ _ => apply full_enters
        | |- ∀ _, _ => intro end; simpl; auto; try exact I; try tauto; try apply G;
      try (eapply uses_es; eassumption).
    all: destruct G as [_ G]; eapply uses_bs; eassumption.
  Qed.
  Lemma full_resolves t r0 : owns code t → resolves t full r0.
  Proof.
    intros O. split; [|split]; simpl; auto.
    - intros p a H. destruct a as [i b| | | | |c X]; simpl; auto; [exact (O _ _ _ H)|].
      intros b V. assert (at_ full p b) as K.
      { destruct c as [[]| | | | |]; [exact V|..]; match goal with
          V : vals _ _ ?c _ |- _ => exact (full_gets c p b V) end. }
      destruct b; simpl; auto.
    - intros [|γ p q|] _; simpl; auto.
  Qed.
  Lemma full_incl t : owns code t → incl t full.
  Proof.
    intros O. repeat split; simpl; auto. intros p [] H; simpl; auto. eapply O, H.
  Qed.
  Lemma owns_incl t : incl t full → owns code t.
  Proof. intros (H & _) p ℓ b K. exact (H _ _ K). Qed.
  (** The abstract denotation has only functions of the program. *)
  Theorem owns_den e : uses (fns e) → owns code (fst (cfa_den e)).
  Proof.
    intros H. apply owns_incl, lfp_incl.
    split; [exact H|split; [exact I|split; [exact I|exact full_obeys]]].
  Qed.
  (** The abstract linking has only functions of the program. *)
  Theorem owns_link σ m t : owns code (fst σ) → owns code m → owns code (fst t) →
    owns code (fst (cfa_link σ m t)).
  Proof.
    intros H1 H2 H3. apply owns_incl, lfp_incl.
    split; [apply full_incl, H1|split; [apply full_incl, H2|]].
    split; [apply full_resolves, H3|apply full_obeys].
  Qed.

  (** ** The interpreter calls only functions of the program *)
  (** The closures of a value are functions of the program. *)
  Fixpoint cv (v : rvl) : Prop :=
    match v with
    | r_exp ρ => ce ρ
    | r_clos x e ρ => (∃ i b, (x = par i ∧ e = er b) ∧ code i = Some b) ∧ ce ρ
    | r_cstr _ vs => cl vs | r_ad _ => True
    end
  with ce (ρ : renv) : Prop := match ρ with rnil => True | rcons _ w ρ => cw w ∧ ce ρ end
  with cw (w : rwvl) : Prop :=
    match w with rw_v v => cv v | rw_mu v => cv v | rw_an _ => True end
  with cl (vs : rvls) : Prop := match vs with rvnil => True | rvcons v vs => cv v ∧
    cl vs end.
  (** The closures of a state are functions of the program. *)
  Fixpoint cm (μ : rst) : Prop :=
    match μ with
    | mk cs _ _ fs μ1 => Forall cv cs ∧ Forall cv fs ∧
        match μ1 with Some μ1 => cm μ1 | None => True end
    end.
  (** The operations of the interpreter keep the closures in the program. *)
  Lemma c_su g (H : ∀ k a, cw (g k a)) : (∀ v k, cv v → cv (rsu g k v)) ∧
    (∀ ρ k, ce ρ → ce (rsu_env g k ρ)) ∧ (∀ w k, cw w → cw (rsu_w g k w)) ∧
    (∀ vs k, cl vs → cl (rsu_vls g k vs)).
  Proof. apply rvl_mutind; simpl; intuition auto. Qed.
  Lemma cm_su g (H : ∀ k a, cw (g k a)) : ∀ μ, cm μ → cm (rsu_st g μ).
  Proof.
    fix IH 1. intros [cs n ω fs μ1]. simpl. intros (H1 & H2 & H3).
    assert (∀ l, Forall cv l → Forall cv (map (rsu g 0) l)) as K.
    { intros l Hl. apply Forall_map. eapply Forall_impl; [|exact Hl]. intros v.
      apply (c_su g H). }
    split; [auto|split; [auto|]]. destruct μ1 as [μ1|]; auto.
  Qed.
  Lemma cw_cl ℓ k a : cw (rcl ℓ k a).
  Proof. destruct a; simpl; auto. destruct (Nat.eqb _ _); simpl; auto. Qed.
  Lemma cw_un v k a : cv v → cw (run_ v k a).
  Proof. intros H. destruct a; simpl; auto. destruct (Nat.eqb _ _); simpl; auto. Qed.
  Lemma cw_sub ℓ w k a : cw w → cw (rnm (rsub ℓ w) k a).
  Proof.
    intros H. destruct a; simpl; auto. unfold rsub. destruct (Nat.eqb _ _); simpl; auto.
  Qed.
  Lemma c_read x ρ v : ce ρ → rread x ρ = Some v → cv v.
  Proof.
    induction ρ as [|y w ρ IH]; simpl; [discriminate|]. intros [Hw Hρ].
    destruct (String.eqb x y); auto. destruct w; simpl in *; intros [= <-]; auto.
    apply c_su; auto. intros. apply cw_un, Hw.
  Qed.
  Lemma c_bindV xs : ∀ vs ρ, cl vs → ce ρ → ce (rbindV xs vs ρ).
  Proof. induction xs; intros [|v vs]; simpl; auto. intros ρ [] ?. auto. Qed.
  Lemma c_cell μ k v : cm μ → nth_error (cells μ) k = Some v → cv v.
  Proof.
    destruct μ. simpl. intros [H _] E. eapply Forall_forall in H; [exact H|].
    eapply nth_error_In; eauto.
  Qed.
  Lemma c_alloc μ v : cm μ → cv v → cm (ralloc μ v).
  Proof. destruct μ. simpl. intros [] ?. split; auto. apply Forall_app. auto. Qed.
  Lemma c_fork μ v : cm μ → cv v → cm (rfork μ v).
  Proof. destruct μ. simpl. intros (? & ? & ?) ?. rewrite Forall_app. auto. Qed.
  Lemma c_upd μ k v : cm μ → cv v → cm (rupd μ k v).
  Proof.
    destruct μ. simpl. intros [H ?] Hv. split; auto. clear -H Hv. revert k.
    induction H; intros [|k]; simpl; constructor; auto.
  Qed.
  Lemma c_flip μ : cm μ → cm (rflip μ). Proof. destruct μ. auto. Qed.
  Lemma c_nx μ μ1 : cm μ → nx μ = Some μ1 → cm μ1.
  Proof. destruct μ. simpl. intros (_ & _ & H) ->. exact H. Qed.
  (** The interpreter selects the branch that [lsel] selects. *)
  Lemma sel_er c n bs : rsel c n (erb bs) = option_map (fun p => (fst p, er (snd p)))
    (lsel c n bs).
  Proof. induction bs; simpl; auto. destruct (_ && _); auto. Qed.
  Lemma lsel_uses c n bs xs e : uses (fnsb bs) → lsel c n bs = Some (xs, e) →
    uses (fns e).
  Proof. intros H E. apply lsel_in in E as [E _]. eapply uses_bs; eauto. Qed.

  (** The closures of an outcome are functions of the program. *)
  Definition co {A} (P : A → Prop) (o : out A) : Prop :=
    match o with Done a μ => P a ∧ cm μ | Stop μ => cm μ end.
  (** The evaluation of a list keeps the closures in the program. *)
  Lemma evs_code f es : (∀ e μ o, In e (ltms_list es) → cm μ → f (er e) μ = Some o →
    co cv o) →
    ∀ μ o, cm μ → evs f (ers es) μ = Some o → co cl o.
  Proof.
    induction es as [|e es IH]; simpl; intros H μ o Hm.
    - intros [= <-]. simpl. auto.
    - destruct (f (er e) μ) as [[v μ1|μ1]|] eqn:E; [| |discriminate].
      2:{ intros [= <-]. exact (H e _ _ (or_introl eq_refl) Hm E). }
      destruct (H e _ _ (or_introl eq_refl) Hm E) as [K1 K2].
      destruct (evs f (ers es) μ1) as [[vs μ2|μ2]|] eqn:E2; [| |discriminate];
        intros [= <-]; apply IH in E2; simpl in *; try tauto; intros; eapply H; eauto.
  Qed.
  (** The interpreter keeps the closures in the program. *)
  Theorem ev_code k : ∀ e ρ μ o, uses (fns e) → ce ρ → cm μ → ev k (er e) ρ μ = Some o →
    co cv o.
  Proof.
    induction k as [|k IH]; [discriminate|]. intros e ρ μ o U Hρ Hm.
    (** Split a run of a subterm. *)
    Ltac sb IH e ρ μ := let E := fresh "E" in
      destruct (ev _ (er e) ρ μ) as [[? ?|?]|] eqn:E; [| |discriminate];
      apply IH in E; simpl; auto; [destruct E|intros [= <-]; exact E].
    destruct e; cbn [er ev]; cbn [fns] in U; try rewrite uses_app in U;
      try rewrite uses_cons in U; try destruct U as [U1 U2].
    - destruct (rread x ρ) as [v|] eqn:E; [|discriminate]. intros [= <-].
      split; auto. eapply c_read; eauto.
    - intros [= <-]. split; [split; [|exact Hρ]|exact Hm].
      exists (pt ℓ), (inn [] e). rewrite er_inn. auto.
    - sb IH e1 ρ μ. sb IH e2 ρ μ0. destruct a as [|x b ρ'| |]; try discriminate.
      simpl in H. destruct H as [(i & b' & [-> ->] & X) Y]. intros E.
      eapply IH; [| | |exact E]; simpl; auto. apply (Cl _ _ X).
    - sb IH e1 ρ μ. destruct a; try discriminate. intros E.
      eapply IH; [| | |exact E]; auto.
    - intros [= <-]. simpl. auto.
    - cbv zeta. destruct (ev k (er e1) _ μ) as [[v μ1|μ1]|] eqn:E; cbn [Reference.hide];
        [| |discriminate]; apply IH in E; simpl; auto.
      2:{ intros [= <-]. apply cm_su; [|exact E]. intros j []; simpl; auto. }
      destruct E as [E1 E2].
      assert (cv (rsu (rcl (rfresh ρ μ)) 0 v))
        as Hu by (apply c_su; auto; intros; apply cw_cl).
      destruct (ev k (er e2) _ _) as [[v2 μ2|μ2]|] eqn:E; [| |discriminate];
        apply IH in E; simpl; auto; try (apply cm_su; auto; intros; apply cw_sub; auto).
      + destruct v2; try discriminate. intros [= <-]. simpl in *. tauto.
      + intros [= <-]. exact E.
    - destruct (evs _ _ _) as [o1|] eqn:E; [|discriminate].
      apply evs_code in E; auto; [destruct o1; intros [= <-]; exact E|].
      intros e μ1 o2 Hi Hm1. apply IH; auto. eapply uses_es; eauto.
    - sb IH e ρ μ. destruct a; try discriminate. rewrite sel_er.
      destruct (lsel c (rlen vs) bs) as [[xs b]|] eqn:E; [|discriminate]. simpl.
      intros E1.
      eapply IH; [| | |exact E1]; auto; [eapply lsel_uses; eauto|apply c_bindV; auto].
    - sb IH e ρ μ. intros [= <-]. split; simpl; auto. apply c_alloc; auto.
    - sb IH e ρ μ. destruct a; try discriminate.
      destruct (nth_error _ _) as [v|] eqn:E; [|discriminate]. intros [= <-].
      split; auto. eapply c_cell; eauto.
    - sb IH e1 ρ μ. sb IH e2 ρ μ0. destruct a; try discriminate.
      destruct (nth_error _ _) as [v|] eqn:E; [|discriminate]. intros [= <-].
      split; auto. apply c_upd; auto.
    - intros [= <-]. split; [destruct (orc μ (cnt μ)); simpl; auto|apply c_flip, Hm].
    - sb IH e ρ μ. intros [= <-]. split; simpl; auto. apply c_fork; auto.
    - destruct (nx μ) as [μ1|] eqn:E; intros [= <-]; simpl; auto. split; auto.
      eapply c_nx; eauto.
  Qed.
End code.

(** ** Distinct numbers *)
(** Distinct numbers give the function for each number. *)
Lemma assoc_in l i b : NoDup (map fst l) → In (i, b) l → assoc l i = Some b.
Proof.
  induction l as [|[j c] l IH]; simpl; [tauto|]. intros N [E|H].
  - injection E as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - inversion N as [|? ? N1 N2]; subst. destruct (Nat.eqb_spec i j) as [->|]; auto.
    destruct N1. exact (in_map fst _ _ H).
Qed.
Lemma in_assoc l i b : assoc l i = Some b → In (i, b) l.
Proof.
  induction l as [|[j c] l IH]; simpl; [discriminate|].
  destruct (Nat.eqb_spec i j) as [->|]; auto. intros [= <-]. auto.
Qed.
(** The functions of a body are functions of the term. *)
Lemma fns_in : (∀ e i b, In (i, b) (fns e) → List.incl (fns b) (fns e)) ∧
  (∀ es i b, In (i, b) (fnss es) → List.incl (fns b) (fnss es)) ∧
  (∀ bs i b, In (i, b) (fnsb bs) → List.incl (fns b) (fnsb bs)).
Proof.
  apply ltm_mutind; simpl; try tauto; intros;
    try match goal with H : _ ∨ _ |- _ => destruct H as [H|H];
      [injection H as <- <-; rewrite fns_inn; apply List.incl_tl, List.incl_refl|
       apply List.incl_tl; eauto] end;
    match goal with H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H];
      [apply List.incl_appl|apply List.incl_appr]; eauto end.
Qed.
(** Terms with distinct numbers give a program. *)
Lemma closed_assoc es (l := flat_map fns es) : NoDup (map fst l) → closed (assoc l) ∧
  ∀ e, In e es → uses (assoc l) (fns e).
Proof.
  intros N. split.
  - intros i b H j c K. apply assoc_in; auto. apply in_assoc in H.
    apply in_flat_map in H as (e & H1 & H2). apply in_flat_map. exists e. split; auto.
    exact (proj1 fns_in _ _ _ H2 _ K).
  - intros e H i b K. apply assoc_in; auto. apply in_flat_map. eauto.
Qed.

(** ** Each call of the interpreter is a step into a subterm *)
Section calls.
  Context `{dp : depth} (code : nat → option ltm) (Cl : closed code).
  (** The term, its environment and its state are parts of the program. *)
  Definition ours (e : ltm) (ρ : renv) (μ : rst) : Prop :=
    uses code (fns e) ∧ ce code ρ ∧ cm code μ.
  (** The steps of a run stay in the program. *)
  Lemma sees_ours e ρ μ e' ρ' μ' : ours e ρ μ → sees code e ρ μ e' ρ' μ' → ours e' ρ' μ'.
  Proof.
    intros (U & Hρ & Hm) H.
    assert (∀ k e r μ1, uses code (fns e) → ev k (er e) ρ μ = Some (Done r μ1) →
      cv code r ∧ cm code μ1) as K.
    { intros k e0 r μ1 U0 E. exact (ev_code code Cl k e0 ρ μ _ U0 Hρ Hm E). }
    destruct H; cbn [fns] in U; try rewrite uses_app in U; try destruct U as [U1 U2];
      try (split; [|split]; simpl; auto; fail).
    - apply K in H as [_ ?]; auto. split; auto.
    - apply K in H as [[_ H3] H4]; auto.
      destruct (ev_code code Cl k e2 ρ μ1 _ U2 Hρ H4 H0) as [H5 H6].
      split; [rewrite fns_inn; exact (Cl _ _ H1)|split; simpl; auto].
    - apply K in H as [? ?]; auto. split; auto.
    - destruct (ev_code code Cl k e1 _ μ _ U1
        (conj I Hρ : ce code (rcons x (rw_an (F i)) ρ))
        Hm H) as [H1 H2].
      assert (cw code u) as Hu by (simpl; apply c_su; auto; intros; apply cw_cl).
      split; [auto|split; [split; auto|]]. apply cm_su; auto. intros. apply cw_sub, Hu.
    - assert (uses code (fns e) ∧ cm code μ') as [? ?]; [|split; auto]. clear K.
      induction H as [|k e0 es μ r μ1 e μ' E H IH]; cbn [fnss] in U; apply uses_app in U
        as [U1 U2];
        auto.
      apply IH; auto. exact (proj2 (ev_code code Cl k e0 ρ μ _ U1 Hρ Hm E)).
    - apply K in H as [H1 H2]; auto. split; [|split; auto].
      + eapply lsel_uses; eauto.
      + apply c_bindV; auto.
    - apply K in H as [_ ?]; auto. split; auto.
  Qed.
  Lemma reach_ours e ρ μ e' ρ' μ' : ours e ρ μ → reach code e ρ μ e' ρ' μ' →
    ours e' ρ' μ'.
  Proof. intros H R. induction R; auto. eapply sees_ours; eauto. Qed.
  (** A call of the interpreter is a step into the body of a function of the program.
      *)
  Theorem call_reach e ρ μ ℓ e1 e2 ρ0 μ0 k x b ρ1 μ1 a μ2 : ours e ρ μ →
    reach code e ρ μ (LApp ℓ e1 e2) ρ0 μ0 →
    ev k (er e1) ρ0 μ0 = Some (Done (r_clos x b ρ1) μ1) →
    ev k (er e2) ρ0 μ1 = Some (Done a μ2) →
    ∃ i b', (x = par i ∧ b = er b') ∧ code i = Some b' ∧
      reach code e ρ μ (inn (call ℓ) b') (rcons x (rw_v a) ρ1) μ2.
  Proof.
    intros H R E1 E2. pose proof (reach_ours _ _ _ _ _ _ H R) as (U & Hρ & Hm).
    cbn [fns] in U. apply uses_app in U as [U _].
    destruct (ev_code code Cl k e1 ρ0 μ0 _ U Hρ Hm E1) as [[(i & b' & [-> ->] & X) _] _].
    exists i, b'. split; [auto|split; [auto|]]. eapply r_step; [exact R|].
    eapply s_call; eauto.
  Qed.
End calls.
