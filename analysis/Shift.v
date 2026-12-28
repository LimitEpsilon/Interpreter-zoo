(** * A change of the labels in a table

    2 modules with a separate analysis can have the same labels. This file changes the
    labels of a stored table, so the import of a table needs no second analysis.

    ** Main definitions

    - [rt s t]: the table [t] with the change [s] applied to each label.
    - [ur s u]: the largest table whose relabelled facts are in [u].

    ** Main results

    - [den_relabel_in], [den_relabel]: the relabelled table is the table of the relabelled
      term, for an injective change of the labels.
    - [link_relabel_in], [link_relabel]: the abstract linking has the same property.

    ** Notes

    - The proof has 2 parts. [ur s u] obeys the rules when [u] obeys them. [rt s t] obeys
      the rules when [t] obeys them. The smallest tables then agree.
    - The 2 parts need an injective change. If 2 parameters get the same name, then 1
      parameter hides the other parameter. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain.
From Analysis Require Import Label Table.
Import ListNotations.

Section relabel.
  Context (s : change).
  (** Change the labels of a place, of a computation, of a shadow and of an atom. *)
  Definition rp (p : place) : place :=
    match p with
    | p_out ℓ => p_out (rb s ℓ) | p_env ℓ => p_env (rb s ℓ)
    | p_fld ℓ c i => p_fld (rb s ℓ) c i
    | p_cell => p_cell | p_thr => p_thr | p_unit => p_unit
    end.
  Definition rc (c : acomp) : acomp :=
    match c with c_call γ p q => c_call (ons s γ) (rp p) (rp q) | _ => c end.
  Definition rs (a : ashd) : ashd :=
    match a with
    | s_ans c => s_ans (rc c) | s_read p x => s_read (rp p) (rv s x)
    | s_fld p c i => s_fld (rp p) c i | s_deref p => s_deref (rp p) | _ => a
    end.
  Definition ra (a : atom) : atom :=
    match a with
    | a_clos ℓ e => a_clos (rb s ℓ) (rl s e) | a_con c ps => a_con c (map rp ps)
    | a_bd x p => a_bd (rv s x) (rp p) | a_sh a X => a_sh (rs a) (map (rv s) X) | _ => a
    end.
  (** The relabelled table. *)
  Definition rt (t : tab) : tab :=
    {| at_ p a := ∃ p0 a0, (p = rp p0 ∧ a = ra a0) ∧ at_ t p0 a0;
       base c := ∃ c0, c = rc c0 ∧ base t c0; go e := ∃ e0, e = rl s e0 ∧ go t e0;
       pad p := ∃ p0, p = rp p0 ∧ pad t p0 |}.
  (** The largest table whose relabelled facts are in [u]. *)
  Definition ur (u : tab) : tab :=
    {| at_ p a := at_ u (rp p) (ra a); base c := base u (rc c); go e := go u (rl s e);
       pad p := pad u (rp p) |}.
  (** The parts of a relabelled term. *)
  Lemma rls_list es : ltms_list (rls s es) = map (rl s) (ltms_list es).
  Proof. induction es; simpl; f_equal; auto. Qed.
  Lemma rlb_list bs : lbrs_list (rlb s bs) =
    map (fun '(c, xs, e) => (c, map (rv s) xs, rl s e)) (lbrs_list bs).
  Proof. induction bs; simpl; f_equal; auto. Qed.
  Lemma rout es : map (fun e => p_out (lab e)) (map (rl s) es) =
    map rp (map (fun e => p_out (lab e)) es).
  Proof. rewrite !map_map. apply map_ext. intros e. rewrite lab_rl. reflexivity. Qed.

  Context (Inj : injp s).
  (** 2 different names stay different. *)
  Lemma rv_in x X : In (rv s x) (map (rv s) X) ↔ In x X.
  Proof.
    split; [|apply in_map]. intros H. apply in_map_iff in H as (y & E & H).
    apply (rv_inj s Inj) in E as ->. exact H.
  Qed.
  Lemma rv_add X Y : add (map (rv s) X) (map (rv s) Y) = map (rv s) (add X Y).
  Proof.
    induction X as [|x X IH]; simpl; auto. rewrite IH. generalize (add X Y). intros V.
    unfold ins. destruct (existsb (String.eqb x) V) eqn:E.
    - apply existsb_exists in E as (y & H & E). apply String.eqb_eq in E as <-.
      replace (existsb _ _) with true; auto. symmetry. apply existsb_exists.
      exists (rv s x). rewrite String.eqb_refl. split; auto. apply in_map, H.
    - destruct (existsb (String.eqb (rv s x)) (map (rv s) V)) eqn:E1; auto.
      apply existsb_exists in E1 as (y & H & E1). apply String.eqb_eq in E1 as <-.
      apply (rv_in x V) in H. enough (existsb (String.eqb x) V = true) by congruence.
      apply existsb_exists. exists x. rewrite String.eqb_refl. auto.
  Qed.
  (** The change of the labels commutes with bindings above a set of atoms. *)
  Lemma ra_under X S a : under (map (rv s) X) S (ra a) ↔ under X (fun a => S (ra a)) a.
  Proof. destruct a; simpl; try tauto; [rewrite rv_in; tauto|rewrite rv_add; tauto]. Qed.

  (** The change fits the depths. It commutes with the call string of each call. *)
  Context {d1 d2 : depth}.
  Definition fits : Prop :=
    ∀ ℓ, call (dp := d2) (rb s ℓ) = ons s (call (dp := d1) ℓ).
  Context (Fit : fits).

  (** The change keeps the empty call string. The rule of the threads needs this
      property. *)
  Definition keeps : Prop := ons s [] = [].

  (** ** The table before the change obeys the rules *)
  Section before.
    Context (u : tab).
    Local Notation T := (ur u).
    (** The conditions of the rules, for the largest table before the change. *)
    Lemma u_opn : opn T → opn u.
    Proof.
      intros [[c H]|(q & a & H1 & H2 & H3)]; [left; exists (rc c); exact H|].
      right. exists (rp q), (ra a). split; [exact H1|split; [exact H2|]].
      destruct a; simpl; congruence.
    Qed.
    Lemma u_unk p : unk T p → unk u (rp p).
    Proof. intros (a & X & H). eexists _, _. exact H. Qed.
    Lemma u_unkv p x : unkv T p x → unkv u (rp p) (rv s x).
    Proof.
      intros (a & X & H & N). eexists _, _. split; [exact H|]. rewrite rv_in. exact N.
    Qed.
    Lemma u_vals r0 c a : vals T r0 c a → vals u (rp r0) (rs c) (ra a).
    Proof.
      pose proof u_opn. pose proof u_unk. pose proof u_unkv.
      destruct c as [[]| | | | |]; simpl; intros K; [exact K|..];
        repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧ _ |- _ => destruct H
          | H : ∃ _, _ |- _ => destruct H end; subst; simpl; auto 6.
      - left. eexists _, _. split; [eassumption|]. rewrite <- rl_inn, lab_rl. assumption.
      - left. eauto.
      - left. eexists _, _. split; [eassumption|split; [|eassumption]].
        rewrite nth_error_map, H3. reflexivity.
    Qed.
    Lemma u_gets c r : gets u (rs c) (rp r) → gets T c r.
    Proof. intros H a K. apply (H (ra a)), u_vals, K. Qed.
    Lemma u_flows p q : flows u (rp p) (rp q) → flows T p q.
    Proof. intros H a. apply H. Qed.
    Lemma u_moves X p q : moves u (map (rv s) X) (rp p) (rp q) → moves T X p q.
    Proof. intros H a K. apply ra_under, (H _ K). Qed.
    Lemma u_enters γ p q : enters u (ons s γ) (rp p) (rp q) → enters T γ p q.
    Proof.
      intros [H1 H2]. split; [|intros H; apply H2, u_unk, H]. intros ℓ b H e.
      destruct (H1 _ _ H) as (K1 & K2 & K3). rewrite <- rl_inn in K1, K2, K3.
      rewrite lab_rl in K2, K3. split; [exact K1|split]; simpl.
      - apply (u_moves [par (pt ℓ)]). simpl. rewrite rv_par. exact K2.
      - rewrite rv_par. exact K3.
    Qed.
    Lemma u_here X E e : here u (map (rv s) X) (rl s E) (rl s e) → here T X E e.
    Proof.
      intros [H1 H2]. rewrite !lab_rl in H2. split; [exact H1|apply u_moves, H2].
    Qed.
    (** The rules for the largest table before the change. *)
    Lemma u_step E : step (dp := d2) u (rl s E) → step (dp := d1) T E.
    Proof.
      destruct E; cbn [rl step lab]; rewrite ?lab_rl, ?Fit;
        intros H; repeat match goal with H : _ ∧ _ |- _ => destruct H end;
        repeat match goal with |- _ ∧ _ => split end;
        try assumption; try match goal with
          | |- here _ _ _ _ => apply u_here; assumption
          | |- enters _ _ _ _ => apply u_enters; assumption
          | |- gets _ _ _ => apply u_gets; assumption
          | |- flows _ _ _ => apply u_flows; assumption
          | |- moves _ _ _ _ => apply u_moves; assumption
          | |- at_ _ _ (a_bd _ _) => simpl; assumption end.
      - intros e He. apply u_here, H. rewrite rls_list. apply in_map, He.
      - simpl. rewrite rls_list, rout in H0. exact H0.
      - intros c xs e' Hi. destruct (H0 c (map (rv s) xs) (rl s e')) as (K1 & K2 & K3).
        { rewrite rlb_list.
        apply (in_map (fun '(c, xs, e) => (c, map (rv s) xs, rl s e)) _ _ Hi). }
        rewrite !lab_rl in *. split; [apply u_here; exact K1|split; [apply u_flows, K2|]].
        intros i x N.
        destruct (K3 i (rv s x)) as [K4 K5]; [rewrite nth_error_map, N; auto|].
        split; [exact K4|apply u_gets, K5].
    Qed.
    Lemma u_steps : steps (dp := d2) u → steps (dp := d1) T.
    Proof. intros H E G. apply u_step, H, G. Qed.
    Lemma u_obeys (Nil : keeps) : obeys (dp := d2) u → obeys (dp := d1) T.
    Proof.
      intros (H1 & H2 & H3). split; [apply u_steps, H1|split; [exact H2|]].
      apply u_enters. rewrite Nil. exact H3.
    Qed.
    Lemma u_resolves t r0 : resolves (rt t) u (rp r0) → resolves t T r0.
    Proof.
      intros (H1 & H2 & H3). split; [|split].
      - intros p a A. specialize (H1 (rp p) (ra a) ltac:(simpl; eauto 6)).
        destruct a; try exact H1. intros b V. apply ra_under. apply H1, u_vals, V.
      - intros c A. specialize (H2 (rc c) ltac:(simpl; eauto)).
        destruct c; simpl in *; auto.
        apply u_enters, H2.
      - intros p A. apply H3. simpl. eauto.
    Qed.
    Lemma u_incl t : incl (rt t) u ↔ incl t T.
    Proof.
      split; intros (H1 & H2 & H3); (split; [|split]); simpl in *; eauto 7.
      - intros p a (p0 & a0 & [-> ->] & A). auto.
      - intros c (c0 & -> & A). auto.
      - intros p (p0 & -> & A). auto.
    Qed.
  End before.
  Context (Nil : keeps).

  (** The relabelled table is in the table of the relabelled term. *)
  Theorem den_relabel_in e :
    incl (rt (fst (cfa_den (dp := d1) e))) (fst (cfa_den (dp := d2) (rl s e))).
  Proof.
    apply u_incl, lfp_incl. destruct (least_den (rl s e)) as (H1 & H2 & H3 & H4).
    rewrite lab_rl in H2.
    split; [exact H1|split; [exact H2|split; [exact H3|exact (u_obeys _ Nil H4)]]].
  Qed.
  (** The same fact for the abstract linking. *)
  Theorem link_relabel_in σ m t p : incl (rt (fst (cfa_link (dp := d1) σ m (t, p))))
    (fst (cfa_link (dp := d2) (rt (fst σ), rp (snd σ)) (rt m) (rt t, rp p))).
  Proof.
    apply u_incl, lfp_incl.
    destruct (least_link (rt (fst σ), rp (snd σ)) (rt m) (rt t)) as (H1 & H2 & H3 & H4).
    split; [apply u_incl, H1|split; [apply u_incl, H2|]].
    split; [apply u_resolves, H3|exact (u_obeys _ Nil H4)].
  Qed.

  (** ** The relabelled table obeys the rules *)
  Context (Injs : injs s).
  (** 2 different places stay different. *)
  Lemma rb_inj ℓ ℓ' : rb s ℓ = rb s ℓ' → ℓ = ℓ'.
  Proof.
    destruct ℓ, ℓ'. unfold rb. simpl. intros H. injection H as H1 H2.
    f_equal; [apply Inj, H1|apply Injs, H2].
  Qed.
  Lemma rp_inj p q : rp p = rp q → p = q.
  Proof.
    destruct p, q; cbn [rp]; intros H; try discriminate; auto; injection H; intros;
      f_equal; auto; apply rb_inj; unfold rb; f_equal; auto.
  Qed.
  Section after.
    Context (t : tab).
    Local Notation T := (rt t).
    (** The atoms of a relabelled place are the relabelled atoms. *)
    Lemma t_at p a : at_ T (rp p) a → ∃ a0, a = ra a0 ∧ at_ t p a0.
    Proof. intros (p0 & a0 & [E ->] & A). apply rp_inj in E as <-. eauto. Qed.
    Lemma t_in p a : at_ t p a → at_ T (rp p) (ra a). Proof. simpl. eauto 6. Qed.
    (** The conditions of the rules, for the relabelled table. *)
    Lemma t_opn : opn T → opn t.
    Proof.
      intros [[c (c0 & -> & H)]|(q & a & (q0 & -> & H1) & H2 & H3)]; [left; eauto|].
      apply t_at in H2 as (a0 & -> & A). right. exists q0, a0. split; [auto|split; auto].
      intros ->. apply H3. reflexivity.
    Qed.
    Lemma t_unk p : unk T (rp p) → unk t p.
    Proof.
      intros (a & X & A). apply t_at in A as ([| | | | |b Y] & E & A); try discriminate.
      exists b, Y. exact A.
    Qed.
    Lemma t_unkv p x : unkv T (rp p) (rv s x) → unkv t p x.
    Proof.
      intros (a & X & A & N).
      apply t_at in A as ([| | | | |b Y] & E & A); try discriminate.
      injection E as -> ->. rewrite rv_in in N. exists b, Y. auto.
    Qed.
    Lemma t_vals r0 c b : vals T (rp r0) (rs c) b → ∃ a, b = ra a ∧ vals t r0 c a.
    Proof.
      pose proof t_opn as O. pose proof t_unk as U. pose proof t_unkv as V.
      assert (∀ c, a_sh (rs c) [] = ra (a_sh c [])) as Es by reflexivity.
      destruct c as [[|γ p q|]|p x|p c i| | |]; cbn [rs rc vals].
      - apply t_at.
      - intros [(ℓ & e & K & A)|[K ->] ];
          [|eexists; split; [apply (Es (s_ans (c_call γ p q)))|];
          simpl; auto].
        apply t_at in K as ([ℓ0 e0| | | | |] & E & K); try discriminate.
        injection E as -> ->. rewrite <- rl_inn, lab_rl in A.
        apply (t_at (p_out (lab (inn γ e0)))) in A as (a & -> & A).
        exists a. split; auto. left. eauto.
      - intros [-> | ->];
          [exists (a_con "unit"%string [])|exists (a_sh (s_ans c_others) [])];
          simpl; auto.
      - intros [(q & K & A)|[K ->] ]; [|eexists; split; [apply (Es (s_read p x))|];
          simpl; auto].
        apply t_at in K as ([| |y q0| | |] & E & K); try discriminate.
        injection E as E ->. apply (rv_inj s Inj) in E as <-.
        apply t_at in A as (a & -> & A).
        exists a. split; auto. left. eauto.
      - intros [(ps & q & K & N & A)|[K ->] ];
          [|eexists; split; [apply (Es (s_fld p c i))|]; simpl; auto].
        apply t_at in K as ([|d qs| | | |] & E & K); try discriminate.
        injection E as <- ->. rewrite nth_error_map in N.
        destruct (nth_error qs i) as [q0|] eqn:N0; [|discriminate]. injection N as <-.
        apply t_at in A as (a & -> & A). exists a. split; auto. left. eauto.
      - intros [A|[K ->] ]; [|exists (a_sh (s_deref p) []); simpl; auto].
        apply (t_at p_cell) in A as (a & -> & A). exists a. simpl. auto.
      - intros [->|[K ->] ]; [exists a_ad|exists (a_sh s_new [])]; simpl; auto.
      - intros [->|[->|[K ->] ] ];
          [exists (a_con "true"%string [])|exists (a_con "false"%string [])|
          exists (a_sh s_pick [])]; simpl; auto 7.
    Qed.
    Lemma t_gets c r : gets t c r → gets T (rs c) (rp r).
    Proof. intros H b K. apply t_vals in K as (a & -> & K). apply t_in, H, K. Qed.
    Lemma t_flows p q : flows t p q → flows T (rp p) (rp q).
    Proof. intros H a A. apply t_at in A as (a0 & -> & A). apply t_in, H, A. Qed.
    Lemma t_moves X p q : moves t X p q → moves T (map (rv s) X) (rp p) (rp q).
    Proof.
      intros H a A. apply t_at in A as (a0 & -> & A). apply ra_under.
      eapply under_mono; [|exact (H _ A)]. intros b. apply t_in.
    Qed.
    Lemma t_enters γ p q : enters t γ p q → enters T (ons s γ) (rp p) (rp q).
    Proof.
      intros [H1 H2]. split.
      - intros x e A. apply t_at in A as ([y b| | | | |] & E & A); try discriminate.
        injection E as -> ->. destruct (H1 _ _ A) as (K1 & K2 & K3).
        cbv zeta. rewrite <- rl_inn, lab_rl.
        split; [simpl; eauto|]. cbn [rb pt]. rewrite <- rv_par.
        split; [apply (t_moves _ _ _ K2)|apply (t_in _ _ K3)].
      - intros A. exists (c_call γ p q). split; auto. apply H2, t_unk, A.
    Qed.
    Lemma t_here X E e : here t X E e → here T (map (rv s) X) (rl s E) (rl s e).
    Proof.
      intros [H1 H2]. split; [simpl; eauto|]. rewrite !lab_rl. apply (t_moves _ _ _ H2).
    Qed.
    (** The rules for the relabelled table. *)
    Lemma t_step E : step (dp := d1) t E → step (dp := d2) T (rl s E).
    Proof.
      destruct E; cbn [rl step lab]; rewrite ?lab_rl, ?Fit;
        intros H; repeat match goal with H : _ ∧ _ |- _ => destruct H end;
        repeat match goal with |- _ ∧ _ => split end;
        try match goal with
          | A : here t _ _ _ |- _ => exact (t_here _ _ _ A)
          | A : enters t _ _ _ |- _ => exact (t_enters _ _ _ A)
          | A : gets t _ _ |- _ => exact (t_gets _ _ A)
          | A : flows t _ _ |- _ => exact (t_flows _ _ A)
          | A : moves t _ _ _ |- _ => exact (t_moves _ _ _ A)
          | A : at_ t _ _ |- _ => exact (t_in _ _ A)
          | A : go t ?e |- _ => exists e; auto
          | A : pad t ?p |- _ => exists p; auto
          | A : base t ?p |- _ => exists p; auto end.
      - intros e He. rewrite rls_list in He. apply in_map_iff in He as (e0 & <- & He).
        exact (t_here [] (LCstr ℓ c es) e0 (H e0 He)).
      - rewrite rls_list, rout. exact (t_in _ _ H0).
      - intros c xs e' Hi. rewrite rlb_list in Hi.
        apply in_map_iff in Hi as ([[c0 xs0] e0] & E0 & Hi). injection E0 as <- <- <-.
        destruct (H0 _ _ _ Hi) as (K1 & K2 & K3). rewrite !lab_rl.
        split; [exact (t_here _ (LCase ℓ E bs) e0 K1)|split; [exact (t_flows _ _ K2)|]].
        intros i x N. rewrite nth_error_map in N.
        destruct (nth_error xs0 i) as [x0|] eqn:N0; [|discriminate]. injection N as <-.
        destruct (K3 i x0 N0) as [K4 K5].
        split; [exact (t_in _ _ K4)|exact (t_gets _ _ K5)].
    Qed.
    Lemma t_obeys : obeys (dp := d1) t → obeys (dp := d2) T.
    Proof.
      intros (H1 & H2 & H3). pose proof (t_enters _ _ _ H3) as H4.
      rewrite Nil in H4. split; [|split; [exact (t_in _ _ H2)|exact H4]].
      intros E (E0 & -> & G). apply t_step, H1, G.
    Qed.
    Lemma t_runs c : runs_c t c → runs_c T (rc c).
    Proof.
      destruct c; simpl; auto; [apply t_enters|]. intros H. exists c_others. auto.
    Qed.
    Lemma t_resolves t0 r0 : resolves t0 t r0 → resolves (rt t0) T (rp r0).
    Proof.
      intros (H1 & H2 & H3). split; [|split].
      - intros p a (p0 & a0 & [-> ->] & A). specialize (H1 _ _ A).
        destruct a0; try exact (t_in _ _ H1). intros b V.
        apply t_vals in V as (a & -> & V). apply ra_under.
        eapply under_mono; [|exact (H1 _ V)]. intros b. apply t_in.
      - intros c (c0 & -> & A). apply t_runs; auto.
      - intros p (p0 & -> & A). exists p0. auto.
    Qed.
  End after.
  (** The change of the labels keeps the inclusion of tables. *)
  Lemma t_incl t t' : incl t t' → incl (rt t) (rt t').
  Proof.
    intros (H1 & H2 & H3). split; [|split].
    - intros p a (p0 & a0 & E & A). exists p0, a0. auto.
    - intros c (c0 & -> & A). exists c0. auto.
    - intros p (p0 & -> & A). exists p0. auto.
  Qed.

  (** The table of the relabelled term is in the relabelled table. So a stored result
      needs no second analysis. *)
  Theorem den_relabel e :
    incl (fst (cfa_den (dp := d2) (rl s e))) (rt (fst (cfa_den (dp := d1) e))) ∧
    snd (cfa_den (dp := d2) (rl s e)) = rp (snd (cfa_den (dp := d1) e)).
  Proof.
    split; [|simpl; rewrite lab_rl; reflexivity]. apply lfp_incl.
    destruct (least_den (dp := d1) e) as (H1 & H2 & H3 & H4).
    split; [|split; [|split; [|apply t_obeys, H4]]].
    - exists e. auto.
    - rewrite lab_rl. exact (t_in _ _ _ H2).
    - exists c_init. auto.
  Qed.
  (** The same fact for the abstract linking. *)
  Theorem link_relabel σ m t p :
    incl (fst (cfa_link (dp := d2) (rt (fst σ), rp (snd σ)) (rt m) (rt t, rp p)))
      (rt (fst (cfa_link (dp := d1) σ m (t, p)))).
  Proof.
    apply lfp_incl. destruct (least_link (dp := d1) σ m t) as (H1 & H2 & H3 & H4).
    split; [apply t_incl, H1|split; [apply t_incl, H2|]].
    split; [apply t_resolves, H3|apply t_obeys, H4].
  Qed.
End relabel.
