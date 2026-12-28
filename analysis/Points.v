(** * The subterms that a run enters

    [Closure.v] is about the result of a term. This file is about each subterm that a run
    of the interpreter enters. The linked table covers the environment and the result of
    each of these subterms.

    ** Main definitions

    - [code]: a program. It gives the body of the function with a given number.
    - [sees], [reach]: 1 step, and a number of steps, from a term into a subterm that
      its run enters. A call is a step into the body of the function.
    - [owns t]: the functions of the table [t] are functions of the program.
    - [known t W e ρ μ]: the table [t] describes the environment [ρ] of [e] in the world
      [W].
    - [late t W b ρ μ]: the body [b] is the body of a call that is unknown in [t].

    ** Main results

    - [sees_ok]: 1 step from a known subterm gives a known subterm or an unknown call.
    - [late_link]: linking resolves an unknown call, or the call stays unknown.
    - [points]: the linked table covers each subterm that a run enters.

    ** Notes

    - The run can fail or have no end. [reach] needs only the runs before the subterm.
    - The proof uses 2 worlds. The table of the open term describes the subterms that
      the run enters without an unknown call. The linked table describes the others.
    - [Program.v] proves that [sees] has each call of the interpreter. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table Closure.
Import ListNotations.

(** ** The subterms that a run enters *)

(** The variables and the term of the branch with the constructor name [c] and [n]
    fields. *)
Fixpoint lsel (c : cstr) (n : nat) (bs : lbrs) : option (list var * ltm) :=
  match bs with
  | lbnil => None
  | lbcons c' xs e bs =>
    if String.eqb c c' && Nat.eqb n (List.length xs) then Some (xs, e) else lsel c n bs
  end.

Section run.
  Context `{dp : depth} (code : nat → option ltm).
  (** The evaluation of the list of terms gets to a term in a state. *)
  Inductive elem (ρ : renv) : ltms → rst → ltm → rst → Prop :=
    | el_here e es μ : elem ρ (lcons e es) μ e μ
    | el_next k e es μ r μ1 e' μ' : ev k (er e) ρ μ = Some (Done r μ1) →
        elem ρ es μ1 e' μ' → elem ρ (lcons e es) μ e' μ'.
  (** The run of a term enters a subterm. The constructors follow the cases of the
      interpreter [ev]. *)
  Inductive sees : ltm → renv → rst → ltm → renv → rst → Prop :=
    | s_app1 ℓ e1 e2 ρ μ : sees (LApp ℓ e1 e2) ρ μ e1 ρ μ
    | s_app2 k ℓ e1 e2 ρ μ r μ1 : ev k (er e1) ρ μ = Some (Done r μ1) →
        sees (LApp ℓ e1 e2) ρ μ e2 ρ μ1
    | s_call k ℓ e1 e2 ρ μ i b ρ1 μ1 a μ2 :
        ev k (er e1) ρ μ = Some (Done (r_clos (par i) (er b) ρ1) μ1) →
        ev k (er e2) ρ μ1 = Some (Done a μ2) → code i = Some b →
        sees (LApp ℓ e1 e2) ρ μ (inn (call ℓ) b) (rcons (par i) (rw_v a) ρ1) μ2
    | s_link1 ℓ e1 e2 ρ μ : sees (LLink ℓ e1 e2) ρ μ e1 ρ μ
    | s_link2 k ℓ e1 e2 ρ μ ρ1 μ1 : ev k (er e1) ρ μ = Some (Done (r_exp ρ1) μ1) →
        sees (LLink ℓ e1 e2) ρ μ e2 ρ1 μ1
    | s_bind1 ℓ x e1 e2 ρ μ :
        sees (LBind ℓ x e1 e2) ρ μ e1 (rcons x (rw_an (F (rfresh ρ μ))) ρ) μ
    | s_bind2 k ℓ x e1 e2 ρ μ v μ1 (i := rfresh ρ μ) (u := rw_mu (rsu (rcl i) 0 v)) :
        ev k (er e1) (rcons x (rw_an (F i)) ρ) μ = Some (Done v μ1) →
        sees (LBind ℓ x e1 e2) ρ μ e2 (rcons x u ρ) (rsu_st (rnm (rsub i u)) μ1)
    | s_cstr ℓ c es ρ μ e μ' : elem ρ es μ e μ' → sees (LCstr ℓ c es) ρ μ e ρ μ'
    | s_case1 ℓ e bs ρ μ : sees (LCase ℓ e bs) ρ μ e ρ μ
    | s_case2 k ℓ e bs ρ μ c vs μ1 xs e' :
        ev k (er e) ρ μ = Some (Done (r_cstr c vs) μ1) →
        lsel c (rlen vs) bs = Some (xs, e') →
        sees (LCase ℓ e bs) ρ μ e' (rbindV xs vs ρ) μ1
    | s_ref ℓ e ρ μ : sees (LRef ℓ e) ρ μ e ρ μ
    | s_get ℓ e ρ μ : sees (LGet ℓ e) ρ μ e ρ μ
    | s_put1 ℓ e1 e2 ρ μ : sees (LPut ℓ e1 e2) ρ μ e1 ρ μ
    | s_put2 k ℓ e1 e2 ρ μ r μ1 : ev k (er e1) ρ μ = Some (Done r μ1) →
        sees (LPut ℓ e1 e2) ρ μ e2 ρ μ1
    | s_fork ℓ e ρ μ : sees (LFork ℓ e) ρ μ e ρ μ.
  (** The run gets to a subterm in a number of steps. *)
  Inductive reach (e : ltm) (ρ : renv) (μ : rst) : ltm → renv → rst → Prop :=
    | r_here : reach e ρ μ e ρ μ
    | r_step e1 ρ1 μ1 e2 ρ2 μ2 : reach e ρ μ e1 ρ1 μ1 → sees e1 ρ1 μ1 e2 ρ2 μ2 →
        reach e ρ μ e2 ρ2 μ2.
End run.

(** ** A leaf that stands for a result and that the table describes *)

(** A trace has a leaf that stands for the result. A property of all leaves holds for
    this leaf. *)
Lemma pick {A} J W (P Q : A → Prop) t : from (world J W none) P t →
  (∀ n, leaves Q (t n)) → ∃ a, P a ∧ Q a.
Proof.
  intros (n & F) L. eapply wp_leaves; [| |exact (F n (le_n _))|exact (L n)]; simpl; auto.
  intros u (c & μ1 & _ & _ & []).
Qed.

Section step.
  Context `{dp : depth} (code : nat → option ltm).
  (** The functions of the table are functions of the program. The program has each body
      in the empty context. *)
  Definition owns (t : tab) : Prop := ∀ p ℓ b, at_ t p (a_clos ℓ b) →
    code (pt ℓ) = Some (inn [] b).
  (** The table describes the environment and the state of the term. *)
  Definition known (t : tab) W (e : ltm) (ρ : renv) (μ : rst) : Prop :=
    ∃ J Φ σ m, Re J W σ ρ ∧ Rm J W m μ ∧
      de t Φ [] σ (at_ t (p_env (lab e))) ∧ dm t Φ [] m.
  (** The term is the body of a function that an unknown call reaches. *)
  Definition late (t : tab) W (e : ltm) (ρ : renv) (μ : rst) : Prop :=
    ∃ J Φ s v m γ p q i b ρ1 a, (base t (c_call γ p q) ∧ code i = Some b ∧
      e = inn γ b ∧ ρ = rcons (par i) (rw_v a) ρ1) ∧
      (ds t Φ [] s (at_ t p) ∧ dv t Φ [] v (at_ t q) ∧ dm t Φ [] m) ∧
      Rs J W s (r_clos (par i) (er b) ρ1) ∧ Rv J W v a ∧ Rm J W m μ.

  Section inner.
    Context (t : tab) (C : steps t) (B : base t c_init) (O : owns t).
    Context (ρ : renv) (μ : rst) (HW : wfw (Some (ρ, μ))).
    Notation W := (Some (ρ, μ)).
    (** The unknown environment and the unknown state stand for the inputs. *)
    Lemma RE J : Re J W E0 ρ. Proof. repeat econstructor. Qed.
    Lemma RM J : Rm J W M0 μ. Proof. repeat econstructor. Qed.
    (** The leaf of a denotation, and the leaf of a linking. *)
    Lemma leaf_den k e r μ1 : starts t e → ev k (er e) ρ μ = Some (Done r μ1) →
      ∃ v m, (Rv k W v r ∧ Rm k W m μ1) ∧ dv t no [] v (at_ t (p_out (lab e))) ∧
        dm t no [] m.
    Proof.
      intros St E. destruct (pick k W (leaf k W r μ1) (good t no (at_ t (p_out (lab e))))
        (fun n => denote n (er e))) as ([v m] & [H1 H2] & [H3 H4]).
      - exact (proj2 (forward k) k ρ μ (er e) (Done r μ1) HW (ev_lift k)
          (Nat.le_succ_diag_r k) E).
      - intros n. exact (proj1 (d_denote n (run_ok_all n) t C B) e St).
      - exists v, m. auto.
    Qed.
    Lemma leaf_run k Φ σ m ρ1 μ1 e r μ2 : go t e → Re k W σ ρ1 → Rm k W m μ1 →
      de t Φ [] σ (at_ t (p_env (lab e))) → dm t Φ [] m →
        ev k (er e) ρ1 μ1 = Some (Done r μ2) →
      ∃ v m', (Rv k W v r ∧ Rm k W m' μ2) ∧
        dv t Φ [] v (at_ t (p_out (lab e))) ∧ dm t Φ [] m'.
    Proof.
      intros G H1 H2 D1 D2 E.
      destruct (pick k W (leaf k W r μ2) (good t Φ (at_ t (p_out (lab e))))
        (fun n => linkb n σ m (den (er e)))) as ([v m'] & [H3 H4] & [H5 H6]).
      - exact (proj1 (forward k) k W σ m ρ1 μ1 (er e) (Done r μ2) HW
          (or_intror (ev_lift k))
          (le_n _) H1 H2 E).
      - intros n. apply (run_ok_all n t C); auto.
      - exists v, m'. auto.
    Qed.
    (** The leaf of the right side of a binding. *)
    Lemma leaf_right k x e v μ1 (i := rfresh ρ μ) (u := rw_mu (rsu (rcl i) 0 v)) :
      go t e → (∀ Φ, de t Φ [] E0 (under [x] (at_ t (p_env (lab e))))) →
      at_ t (p_env (lab e)) (a_bd x (p_out (lab e))) →
      ev k (er e) (rcons x (rw_an (F i)) ρ) μ = Some (Done v μ1) →
      ∃ w m, (Rw k W w u ∧ Rm k W m (rsu_st (rnm (rsub i u)) μ1)) ∧
        dw t no [] w (p_out (lab e)) ∧ dm t no [] m.
    Proof.
      intros G0 D0 A E.
      destruct (pick k W (fun p => Rw k W (fst p) u ∧
        Rm k W (snd p) (rsu_st (rnm (rsub i u)) μ1))
        (fun p => dw t no [] (fst p) (p_out (lab e)) ∧ dm t no [] (snd p))
        (fun n => right_side n 1 x (er e))) as ([w m] & [H1 H2] & [H3 H4]).
      - exact (right_fwd k k (proj1 (forward k)) ρ μ HW (ev_lift k) (le_n _) x (er e)
          (Done v μ1) E).
      - intros n. unfold right_side, tmapR.
        set (Φ := fun (j : nat) q => j = 1 ∧ q = p_out (lab e)).
        eapply leaves_tmap with (P := good t Φ (at_ t (p_out (lab e)))).
        + apply (run_ok_all n t C); [exact G0| |apply d_M0, B]. split.
          * exists (p_out (lab e)). split; [right; split; auto|exact A].
          * apply D0.
        + intros [v1 m1] [H1 H2]. simpl in H1, H2. cbn [tie fst snd].
          assert (dw t no [] (wvl_mu (su_vl (cl 1) 0 v1)) (p_out (lab e))) as Hu.
          { simpl.
          eapply d_close; [| | |exact H1]; [discriminate|intros q [_ X]; exact X|].
            intros j q X [Y _]. tauto. }
          split; [exact Hu|].
          eapply d_plug; [|discriminate|exact Hu|exact H2]. intros j q X. exact X.
      - exists w, m. auto.
    Qed.

    (** The table describes a subterm that starts in the unknown environment. *)
    Lemma known_E0 J e μ1 m : starts t e → Rm J W m μ1 → dm t no [] m →
      go t e ∧ known t W e ρ μ1.
    Proof.
      intros St H1 H2. split; [apply St|]. exists J, no, E0, m.
      split; [apply RE|split; [auto|split; [apply d_E0; auto|auto]]].
    Qed.
    (** The unknown environment has a description for each table of names. *)
    Lemma d_nil Φ' e : starts t e → de t Φ' [] E0 (at_ t (p_env (lab e))).
    Proof. intros St. apply d_E0; auto. Qed.

    (** The terms of a list. *)
    Lemma sees_elem es μ1 e' μ' : elem ρ es μ1 e' μ' → ∀ J m,
      (∀ e, In e (ltms_list es) → starts t e) → Rm J W m μ1 → dm t no [] m →
      go t e' ∧ known t W e' ρ μ'.
    Proof.
      induction 1 as [e es μ1|k e es μ1 r μ2 e' μ' E H IH]; intros J m H1 H2 H3.
      - apply (known_E0 J _ _ m); auto. apply H1. left. auto.
      - assert (starts t e) as St by (apply H1; left; auto).
        destruct (leaf_run (Nat.max J k) no E0 m ρ μ1 e r μ2)
          as (v & m' & [_ K1] & _ & K2);
          auto; [apply St|apply RE|eapply Rm_up; [|exact H2]; lia|apply d_nil, St|
            eapply ev_mono; [|exact E]; lia|].
        apply (IH (Nat.max J k) m'); auto. intros e0 He. apply H1. right. auto.
    Qed.
    (** The selected branch is a branch of the match. *)
    Lemma lsel_in c n bs xs e : lsel c n bs = Some (xs, e) →
      In (c, xs, e) (lbrs_list bs) ∧ n = List.length xs.
    Proof.
      induction bs as [|c' xs' e' bs IH]; simpl; [discriminate|].
      destruct (String.eqb_spec c c') as [->|]; [|intros H; destruct (IH H); auto].
      destruct (Nat.eqb_spec n (List.length xs')); [|intros H; destruct (IH H); auto].
      intros H. injection H as <- <-. auto.
    Qed.

    (** 1 step into a subterm, from the unknown environment. *)
    Theorem sees_inner e e' ρ' μ' : starts t e → sees code e ρ μ e' ρ' μ' →
      (go t e' ∧ known t W e' ρ' μ') ∨ late t W e' ρ' μ'.
    Proof.
      intros St H. remember ρ as ρa eqn:Eρ in H. remember μ as μa eqn:Eμ in H.
      pose proof (C _ (proj1 St)) as S.
      assert (∀ e1, here t [] e e1 → go t e1 ∧ known t W e1 ρ μ) as K0.
      { intros e1 H1. apply (known_E0 0 _ _ M0); [eapply here_starts; eauto|apply RM|
          apply d_M0, B]. }
      destruct H; match type of Eρ with ?x = _ => subst x end;
        match type of Eμ with ?x = _ => subst x end; simpl in S;
        try (left; apply K0; tauto).
      - destruct S as (S1 & S2 & _).
        destruct (leaf_den k e1 r μ1) as (v & m & [_ H1] & _ & H2);
          [eapply here_starts; eauto|auto|].
        left. apply (known_E0 k _ _ m); auto. eapply here_starts; eauto.
      - destruct S as (S1 & S2 & [S3 S3'] & _).
        destruct (leaf_den k e1 _ _ (here_starts _ _ _ St S1) H)
          as (f & m1 & [H2 H3] & H4 & H5).
        destruct (leaf_run k no E0 m1 ρ μ1 e2 a μ2) as (v & m2 & [H6 H7] & H8 & H9);
          auto; [apply S2|apply RE|apply d_nil, (here_starts _ _ _ St S2)|].
        inversion H2 as [|s ? Hs|x ? σ ? Hσ| |]; subst.
        + right. exists k, no, s, v, m2, (call ℓ), (p_out (lab e1)), (p_out (lab e2)).
          exists i, b, ρ1, a. split; [split; [|auto]|auto]. apply S3'. eapply ds_unk, H4.
        + destruct H4 as (j & b' & [X1 X2] & A & D). apply par_inj in X1 as ->.
          pose proof (O _ _ _ A) as X3. rewrite H1 in X3. injection X3 as ->.
          destruct (S3 _ _ A) as (G & FL & BD). rewrite inn_inn.
          left. split; [exact G|]. exists k, no, (nv_bd (par (pt j)) (wvl_v v) σ), m2.
          split; [constructor; [constructor|]; auto|split; [auto|split; [|auto]]].
          split; [eauto|]. eapply de_sub; [exact FL|exact D].
      - destruct S as (S1 & S2 & S3 & _).
        destruct (leaf_den k e1 _ _ (here_starts _ _ _ St S1) H)
          as (f & m1 & [H2 H3] & H4 & H5).
        left. split; [exact S2|].
        inversion H2 as [σ ? Hσ|s ? Hs| | |]; subst.
        + exists k, no, σ, m1. split; [auto|split; [auto|split; [|auto]]].
          eapply de_sub; [exact S3|exact H4].
        + exists k, no, (nv_sh s), m1.
          split; [constructor; auto|split; [auto|split; [|auto]]].
          eapply ds_sub; [exact S3|exact H4].
      - destruct S as (S1 & S2 & S3 & S4 & _). left. split; [apply S1|].
        exists 0, (fun j q => j = rfresh ρ μ ∧ q = p_out (lab e1)),
          (nv_bd x (wvl_an (F (rfresh ρ μ))) E0), M0.
        split; [constructor; [constructor|apply RE]|split;
          [apply RM|split; [|apply d_M0, B]]].
        split; [exists (p_out (lab e1)); split; [right; auto|exact S3]|].
        apply (d_below t B _ [x] _ _ St S1).
      - destruct S as (S1 & S2 & S3 & S4 & _).
        destruct (leaf_right k x e1 v μ1) as (w & m & [H1 H2] & H3 & H4); auto;
          [apply S1|intros Φ; apply (d_below t B Φ [x] _ _ St S1)|].
        left. split; [apply S2|]. exists k, no, (nv_bd x w E0), m.
        split; [constructor; [exact H1|apply RE]|split; [exact H2|split; [|exact H4]]].
        split; [exists (p_out (lab e1)); auto|]. apply (d_below t B _ [x] _ _ St S2).
      - destruct S as (S1 & _). left.
        apply (sees_elem _ _ _ _ H 0 M0); [|apply RM|apply d_M0, B].
        intros e0 He. eapply here_starts; eauto.
      - destruct S as (S1 & S2).
        destruct (leaf_den k e _ _ (here_starts _ _ _ St S1) H)
          as (f & m1 & [H2 H3] & H4 & H5).
        apply lsel_in in H0 as [Hi Hn]. destruct (S2 _ _ _ Hi) as (S3 & S4 & S5).
        left. split; [apply S3|]. inversion H2 as [|s ? Hs| |? vs' ? Hvs|]; subst.
        + exists k, no, (bindD xs s c 0 E0), m1.
          split; [eapply R_bindD; eauto; apply RE|split; [auto|split; [|auto]]].
          apply (d_bindD t B _ e c xs e' s St S3 H4 S5).
        + exists k, no, (bindV xs vs' E0), m1.
          split; [apply R_bindV; auto; apply RE|split; [auto|split; [|auto]]].
          destruct H4 as (ps & A & D).
          apply (d_bindV t B _ e c xs e' ps vs' St S3); auto.
          * rewrite (dl_len t _ _ _ D), (R_len k W _ _ Hvs). auto.
          * intros j y N. destruct (S5 j y N) as [A' FL]. split; auto.
            intros q Nq b K. apply FL. left. eauto.
      - destruct S as (S1 & S2 & _).
        destruct (leaf_den k e1 r μ1) as (v & m & [_ H1] & _ & H2);
          [eapply here_starts; eauto|auto|].
        left. apply (known_E0 k _ _ m); auto. eapply here_starts; eauto.
    Qed.
  End inner.

  (** ** Linking keeps the facts *)
  Section outer.
    Context (t u : tab) (r0 : place) (L : resolves t u r0) (C : steps u) (O : owns u).
    Context (W : option (renv * rst)) (HW : wfw W).
    Context (J0 : nat) (Φ0 : nat → place → Prop) (σ0 : nv) (m0 : st) (ρ0 : renv)
      (μ0 : rst).
    Context (H1 : Re J0 W σ0 ρ0) (H2 : Rm J0 W m0 μ0).
    Context (H3 : de u Φ0 [] σ0 (at_ u r0)) (H4 : dm u Φ0 [] m0).
    Notation Wi := (Some (ρ0, μ0)).

    (** The linked objects stand for the same objects, at the same places. *)
    Lemma link_keeps K Φ (J := Nat.max J0 K) (Ψ := fun i q => Φ i q ∨ Φ0 i q) :
      (∀ s r p, Rs K Wi s r → ds t Φ [] s (at_ t p) →
        ∃ v, Rv J W v r ∧ dv u Ψ [] v (at_ u p)) ∧
      (∀ σ ρ p, Re K Wi σ ρ → de t Φ [] σ (at_ t p) →
        ∃ σ', Re J W σ' ρ ∧ de u Ψ [] σ' (at_ u p)) ∧
      (∀ v r p, Rv K Wi v r → dv t Φ [] v (at_ t p) →
        ∃ v', Rv J W v' r ∧ dv u Ψ [] v' (at_ u p)) ∧
      (∀ m μ, Rm K Wi m μ → dm t Φ [] m → ∃ m', Rm J W m' μ ∧ dm u Ψ [] m').
    Proof.
      assert (∀ (X Y : nat → place → Prop) n, (∀ i p, X i p → Y i p) → nle X Y n) as N.
      { intros X Y n H i p _. auto. }
      destruct (transfer K J W HW (or_intror (ev_lift J)) (Nat.le_max_r _ _)
        (proj1 (forward K)) σ0 m0 ρ0 μ0 (Re_up _ _ _ _ _ (Nat.le_max_l _ _) H1)
        (Rm_up _ _ _ _ _ (Nat.le_max_l _ _) H2)) as (_ & Ts & Te & _ & Tv & _ & Tm).
      assert (de u Ψ [] σ0 (at_ u r0)) as D1.
      { eapply de_mono; [apply incl_refl|apply N| | |exact H3];
        [unfold Ψ; auto|apply dle_refl|apply sub_refl]. }
      assert (dm u Ψ [] m0) as D2.
      { eapply dm_mono; [apply incl_refl|apply N| |exact H4];
        [unfold Ψ; auto|apply dle_refl]. }
      assert (∀ n, _) as D by (intros n; exact (d_link (linkb n) (linkv n) t u r0 L
        (fun Φ σ m e G => run_ok_all n u C Φ σ m e G)
        (lk_ok n t u r0 L (fun k _ => run_ok_all k u C)) Ψ σ0 m0 D1 D2)).
      destruct (d_mono t t Φ Ψ (incl_refl t)) as (_ & Ms & Me & _ & Mv & _ & Mm).
      split; [|split; [|split]].
      - intros s r p R X. apply (pick J W _ _ _ (Ts s r R)). intros n.
        eapply (D n); [|intros a; apply L].
        eapply Ms; [apply N; unfold Ψ; auto|apply dle_refl|apply sub_refl|exact X].
      - intros σ ρ p R X. apply (pick J W _ _ _ (Te σ ρ R)). intros n.
        eapply (D n); [|intros a; apply L].
        eapply Me; [apply N; unfold Ψ; auto|apply dle_refl|apply sub_refl|exact X].
      - intros v r p R X. apply (pick J W _ _ _ (Tv v r R)). intros n.
        eapply (D n); [|intros a; apply L].
        eapply Mv; [apply N; unfold Ψ; auto|apply dle_refl|apply sub_refl|exact X].
      - intros m μ R X. apply (pick J W _ _ _ (Tm m μ R)). intros n. apply (D n).
        eapply Mm; [apply N; unfold Ψ; auto|apply dle_refl|exact X].
    Qed.
    (** Linking keeps a known subterm known. *)
    Lemma known_link e ρ μ : known t Wi e ρ μ → known u W e ρ μ.
    Proof.
      intros (K & Φ & σ & m & R1 & R2 & D1 & D2).
      destruct (link_keeps K Φ) as (_ & Te & _ & Tm).
      destruct (Te _ _ _ R1 D1) as (σ' & R1' & D1').
      destruct (Tm _ _ R2 D2) as (m' & R2' & D2').
      eexists _, _, σ', m'. eauto.
    Qed.
    (** Linking resolves the call, or the call stays unknown. *)
    Lemma late_link e ρ μ : late t Wi e ρ μ → (go u e ∧ known u W e ρ μ) ∨ late u W e ρ μ.
    Proof.
      intros (K & Φ & s & v & m & γ & p & q & i & b & ρ1 & a & (B & Ci & -> & ->) &
        (D1 & D2 & D3) & R1 & R2 & R3).
      destruct (link_keeps K Φ) as (Ts & _ & Tv & Tm).
      destruct (Ts _ _ _ R1 D1) as (f & R1' & D1').
      destruct (Tv _ _ _ R2 D2) as (v' & R2' & D2').
      destruct (Tm _ _ R3 D3) as (m' & R3' & D3').
      destruct (proj1 (proj2 L) _ B) as [E1 E2].
      inversion R1' as [|s' ? Hs|x ? σ ? Hσ| |]; subst.
      - right. eexists _, _, s', v', m', γ, p, q, i, b, ρ1, a.
        split; [split; [|auto]|split; [eauto|eauto]]. apply E2. eapply ds_unk, D1'.
      - left. destruct D1' as (j & b' & [X1 X2] & A & D). apply par_inj in X1 as ->.
        pose proof (O _ _ _ A) as X3. rewrite Ci in X3. injection X3 as ->.
        destruct (E1 _ _ A) as (G & FL & BD). rewrite inn_inn. split; [exact G|].
        eexists _, _, (nv_bd (par (pt j)) (wvl_v v') σ), m'.
        split; [constructor; [constructor|]; eauto|split; [eauto|split; [|eauto]]].
        split; [eauto|]. eapply de_sub; [exact FL|exact D].
    Qed.
  End outer.

  (** 1 step into a subterm, in each world. *)
  Theorem sees_ok t W e ρ μ e' ρ' μ' : steps t → owns t → wfw W → go t e →
    known t W e ρ μ → sees code e ρ μ e' ρ' μ' →
    (go t e' ∧ known t W e' ρ' μ') ∨ late t W e' ρ' μ'.
  Proof.
    intros C O HW G (J & Φ & σ & m & R1 & R2 & D1 & D2) H.
    set (T := largest t (p_env (lab e))).
    assert (starts T e) as St by (split; [exact G|intros a K; apply under_nil, K]).
    pose proof (resolves_largest t (p_env (lab e))) as L.
    destruct (sees_inner T (steps_largest _ _ C) I O ρ μ (wf_inner W HW J σ m ρ μ R1 R2)
      e e' ρ' μ' St H) as [[G' K]|K].
    - left. split; [exact G'|]. eapply (known_link T t (p_env (lab e))); eauto.
    - eapply (late_link T t (p_env (lab e))); eauto.
  Qed.

  (** No unknown call stays in the closed world. *)
  Lemma late_empty t e ρ μ : late t None e ρ μ → False.
  Proof.
    intros (J & Φ & s & v & m & γ & p & q & i & b & ρ1 & a & _ & _ & R & _).
    exact (proj1 (proj2 (R_empty J)) _ _ R).
  Qed.

  (** ** The theorem for each subterm *)

  (** The table [t] describes the open term, and the table [u] resolves it. *)
  Theorem reach_ok t u r0 Φ σ m ρ μ e e' ρ' μ' : is_den e t → resolves t u r0 → steps u →
    owns t → owns u → means None σ m ρ μ → de u Φ [] σ (at_ u r0) → dm u Φ [] m →
    reach code e ρ μ e' ρ' μ' →
    (go t e' ∧ known t (Some (ρ, μ)) e' ρ' μ') ∨ (go u e' ∧ known u None e' ρ' μ').
  Proof.
    intros (G & S & B & [C _]) L Cu Ot Ou (J & R1 & R2) D1 D2 H.
    assert (wfw (Some (ρ, μ))) as Wi by exact (wf_inner None I J σ m ρ μ R1 R2).
    induction H as [|e1 ρ1 μ1 e2 ρ2 μ2 H IH H'].
    - left. split; [exact G|]. exists 0, no, E0, M0.
      split; [apply RE|split; [apply RM|split; [apply d_E0; [exact B|split; auto]|
        apply d_M0, B]]].
    - destruct IH as [[G1 K1]|[G1 K1]].
      + destruct (sees_ok t _ _ _ _ _ _ _ C Ot Wi G1 K1 H') as [K|K]; [left; exact K|].
        destruct (late_link t u r0 L Cu Ou None I J Φ σ m ρ μ R1 R2 D1 D2 _ _ _ K)
          as [K2|K2];
          [right; exact K2|destruct (late_empty _ _ _ _ K2)].
      + destruct (sees_ok u None _ _ _ _ _ _ Cu Ou I G1 K1 H') as [K|K];
          [right; exact K|].
        destruct (late_empty _ _ _ _ K).
  Qed.

  (** The result of a term that the table describes. *)
  Lemma known_result t W e ρ μ k r μ' : steps t → wfw W → go t e → known t W e ρ μ →
    ev k (er e) ρ μ = Some (Done r μ') →
    ∃ J Φ v, Rv J W v r ∧ dv t Φ [] v (at_ t (p_out (lab e))).
  Proof.
    intros C HW G (J & Φ & σ & m & R1 & R2 & D1 & D2) E. set (K := Nat.max J k).
    destruct (pick K W (leaf K W r μ') (good t Φ (at_ t (p_out (lab e))))
      (fun n => linkb n σ m (den (er e)))) as ([v m'] & [H3 _] & [H5 _]).
    - exact (proj1 (forward k) K W σ m ρ μ (er e) (Done r μ') HW (or_intror (ev_lift K))
        (Nat.le_max_r _ _) (Re_up _ _ _ _ _ (Nat.le_max_l _ _) R1)
        (Rm_up _ _ _ _ _ (Nat.le_max_l _ _) R2) E).
    - intros n. apply (run_ok_all n t C); auto.
    - exists K, Φ, v. auto.
  Qed.

  (** Each variable of the environment is at its place. *)
  Lemma known_env t e ρ μ : known t None e ρ μ → ∀ x v, rread x ρ = Some v →
    ∃ q, at_ t (p_env (lab e)) (a_bd x q) ∧ covers t q v.
  Proof.
    intros (J & Φ & σ & m & R & _ & D & _). generalize dependent (at_ t (p_env (lab e))).
    induction R as [|s ρ Hs|y w w' σ ρ Hw Hσ IH]; intros S D x v; simpl.
    - discriminate.
    - destruct (proj1 (proj2 (R_empty J)) _ _ Hs).
    - destruct D as [(q & D1 & A) D2]. destruct (String.eqb_spec x y) as [->|N].
      + intros E. destruct (R_force J None I w w' v Hw E) as (v' & E1 & E2). exists q.
        split; auto.
        assert (dv t Φ [] v' (at_ t q)) as D3.
        { destruct w; simpl in E1; try discriminate; injection E1 as <-; [exact D1|].
          apply d_unroll, D1. }
        destruct (dv_covers J None t Φ v' v q E2 D3) as [K|[_ K]]; [exact K|congruence].
      + intros E. destruct (IH _ D2 x v E) as (q' & A' & K). exists q'. split; auto.
        apply A'. simpl. intros [|[]]. auto.
  Qed.

  (** The main theorem: the linked table covers each subterm that a run enters. *)
  Theorem points t u σ' m' σ m ρ μ e e' ρ' μ' : is_den e t → is_link σ' m' t u →
    owns t → owns u → means None σ m ρ μ → cge σ σ' → cgm m m' →
    reach code e ρ μ e' ρ' μ' →
    (∀ x v, rread x ρ' = Some v →
      ∃ q, at_ u (p_env (lab e')) (a_bd x q) ∧ covers u q v) ∧
    (∀ k v μ2, ev k (er e') ρ' μ' = Some (Done v μ2) → covers u (p_out (lab e')) v).
  Proof.
    intros Dn (I1 & I2 & L & Cu & _) Ot Ou M G1 G2 H.
    assert (de u no [] σ (at_ u (snd σ'))) as D1.
    { eapply de_mono; [exact I1|apply nle_refl|apply dle_refl| |exact G1].
      intros a. apply I1. }
    assert (dm u no [] m) as D2.
    { eapply dm_mono; [exact I2|apply nle_refl|apply dle_refl|exact G2]. }
    destruct (reach_ok t u _ no σ m ρ μ e e' ρ' μ' Dn L Cu Ot Ou M D1 D2 H)
      as [[G K]|[G K]];
      destruct M as (J & R1 & R2).
    - split.
      + eapply known_env, (known_link t u (snd σ')); eauto. exact I.
      + intros k v μ2 E. destruct Dn as (_ & _ & _ & C & _).
        destruct (known_result t _ _ _ _ _ _ _ C (wf_inner None I J σ m ρ μ R1 R2) G K E)
          as (K0 & Φ & v1 & R & D).
        destruct (link_keeps t u (snd σ') L Cu None I J no σ m ρ μ R1 R2 D1 D2 K0 Φ)
          as (_ & _ & Tv & _).
        destruct (Tv _ _ _ R D) as (v2 & R' & D').
        destruct (dv_covers _ _ _ _ _ _ _ R' D') as [X|[_ X]]; [exact X|congruence].
    - split; [apply (known_env _ _ _ _ K)|].
      intros k v μ2 E.
      destruct (known_result u None _ _ _ _ _ _ Cu I G K E) as (K0 & Φ & v1 & R & D).
      destruct (dv_covers _ _ _ _ _ _ _ R D) as [X|[_ X]]; [exact X|congruence].
  Qed.
End step.
