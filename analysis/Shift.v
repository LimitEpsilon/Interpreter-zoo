(** * A change of the labels in a table

    2 modules with a separate analysis can have the same labels. This file changes the
    labels of a stored table, so the import of a table needs no second analysis.

    ** Main definitions

    - [rt s t]: the table [t] with the function [s] applied to each label.
    - [ur s u]: the largest table whose relabelled facts are in [u].

    ** Main results

    - [den_relabel]: the relabelled table is the table of the relabelled term, for an
      injective change of the labels.
    - [link_relabel]: the abstract linking has the same property.
    - [den_relabel_in], [link_relabel_in]: 1 inclusion holds for each change of the
      labels.

    ** Notes

    - The proof has 2 parts. [ur s u] obeys the rules when [u] obeys them. [rt s t] obeys
      the rules when [t] obeys them and [s] is injective. The smallest tables then
      agree. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain.
From Analysis Require Import Label Table.
Import ListNotations.

Section relabel.
  Context (s : nat → nat).
  (** Change the labels of a place, of a computation, of a shadow and of an atom. *)
  Definition rp (p : place) : place :=
    match p with
    | p_out ℓ => p_out (s ℓ) | p_env ℓ => p_env (s ℓ) | p_fld ℓ c i => p_fld (s ℓ) c i
    | p_cell => p_cell | p_thr => p_thr
    end.
  Definition rc (c : acomp) : acomp :=
    match c with c_call p q => c_call (rp p) (rp q) | _ => c end.
  Definition rs (a : ashd) : ashd :=
    match a with
    | s_ans c => s_ans (rc c) | s_read p x => s_read (rp p) (rv s x)
    | s_fld p c i => s_fld (rp p) c i | _ => a
    end.
  Definition ra (a : atom) : atom :=
    match a with
    | a_clos ℓ e => a_clos (s ℓ) (rl s e) | a_con c ps => a_con c (map rp ps)
    | a_bd x p => a_bd (rv s x) (rp p) | a_sh a => a_sh (rs a) | _ => a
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

  (** ** The table before the change obeys the rules *)
  Section before.
    Context (u : tab).
    Local Notation T := (ur u).
    (** The conditions of the rules, for the largest table before the change. *)
    Lemma u_flows p q : flows u (rp p) (rp q) → flows T p q.
    Proof. intros H a. apply H. Qed.
    Lemma u_unk p : unk T p → unk u (rp p).
    Proof. intros [a H]. exists (rs a). exact H. Qed.
    Lemma u_opn : opn T → opn u.
    Proof.
      intros [[c H]|(q & a & H1 & H2 & H3)]; [left; exists (rc c); exact H|].
      right. exists (rp q), (ra a). split; [exact H1|split; [exact H2|]].
      destruct a; simpl; congruence.
    Qed.
    Local Hint Resolve u_flows u_unk u_opn : core.
    Lemma u_enters p q : enters u (rp p) (rp q) → enters T p q.
    Proof.
      intros [H1 H2]. split; [|intros H; apply H2; auto]. intros x e H.
      destruct (H1 _ _ H) as (K1 & K2 & K3). rewrite lab_rl in K2, K3.
      split; [exact K1|split; [apply u_flows, K2|]]. simpl. rewrite rv_par. exact K3.
    Qed.
    Lemma u_gives p q r : gives u (rp p) (rp q) (rp r) → gives T p q r.
    Proof.
      intros [H1 H2]. split; [|intros H; apply H2; auto]. intros x e H.
      specialize (H1 _ _ H). rewrite lab_rl in H1. apply u_flows, H1.
    Qed.
    Lemma u_reads p x r : reads u (rp p) (rv s x) (rp r) → reads T p x r.
    Proof.
      intros [H1 H2]. split; [|intros H; apply H2; auto]. intros q H.
      apply u_flows, (H1 _ H).
    Qed.
    Lemma u_flds p c i r : flds u (rp p) c i (rp r) → flds T p c i r.
    Proof.
      intros [H1 H2]. split; [|intros H; apply H2; auto]. intros ps q H N.
      apply u_flows, (H1 _ _ H). rewrite nth_error_map, N. reflexivity.
    Qed.
    Lemma u_derefs r : derefs u (rp r) → derefs T r.
    Proof. intros [H1 H2]. split; [apply u_flows, H1|intros H; apply H2; auto]. Qed.
    Lemma u_news r : news u (rp r) → news T r.
    Proof. intros [H1 H2]. split; [exact H1|intros H; apply H2; auto]. Qed.
    Lemma u_picks r : picks u (rp r) → picks T r.
    Proof.
      intros (H1 & H2 & H3). split; [exact H1|split; [exact H2|intros H; apply H3; auto]].
    Qed.
    Lemma u_waits r : waits u (rp r) → waits T r.
    Proof. intros H. exact H. Qed.
    Lemma u_here E e : here u (rl s E) (rl s e) → here T E e.
    Proof.
      intros [H1 H2]. rewrite !lab_rl in H2. split; [exact H1|apply u_flows, H2].
    Qed.
    (** The rules for the largest table before the change. *)
    Lemma u_step E : step u (rl s E) → step T E.
    Proof.
      destruct E; cbn [rl step lab]; rewrite ?lab_rl;
        intros H; repeat match goal with H : _ ∧ _ |- _ => destruct H end;
        repeat match goal with |- _ ∧ _ => split end;
        try assumption; try match goal with
          | |- here _ _ _ => apply u_here; assumption
          | |- enters _ _ _ => apply u_enters; assumption
          | |- gives _ _ _ _ => apply u_gives; assumption
          | |- reads _ _ _ _ => apply u_reads; assumption
          | |- derefs _ _ => apply u_derefs; assumption
          | |- news _ _ => apply u_news; assumption
          | |- picks _ _ => apply u_picks; assumption
          | |- flows _ _ _ => apply u_flows; assumption
          | |- at_ _ _ (a_bd _ _) => simpl; assumption end.
      - intros e He. apply u_here, H. rewrite rls_list. apply in_map, He.
      - simpl. rewrite rls_list, rout in H0. exact H0.
      - intros c xs e' Hi. destruct (H0 c (map (rv s) xs) (rl s e')) as (K1 & K2 & K3).
        { rewrite rlb_list.
        apply (in_map (fun '(c, xs, e) => (c, map (rv s) xs, rl s e)) _ _ Hi). }
        rewrite !lab_rl in *. split; [apply u_here; exact K1|split; [apply u_flows, K2|]].
        intros i x N.
        destruct (K3 i (rv s x)) as [K4 K5]; [rewrite nth_error_map, N; auto|].
        split; [exact K4|apply u_flds, K5].
    Qed.
    Lemma u_obeys : obeys u → obeys T.
    Proof. intros H E G. apply u_step, H, G. Qed.
    Lemma u_resolves t r0 : resolves (rt t) u (rp r0) → resolves t T r0.
    Proof.
      intros (H1 & H2 & H3). split; [|split].
      - intros p a A. specialize (H1 (rp p) (ra a) ltac:(simpl; eauto 6)).
        destruct a as [| | | | |[[]| | | | |]]; simpl in H1 |- *;
          auto using u_gives, u_reads, u_flds, u_derefs, u_news, u_picks, u_waits.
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

  (** The relabelled table is in the table of the relabelled term, for each change of
      the labels. *)
  Theorem den_relabel_in e : incl (rt (fst (cfa_den e))) (fst (cfa_den (rl s e))).
  Proof.
    apply u_incl, lfp_incl. destruct (least_den (rl s e)) as (H1 & H2 & H3 & H4).
    rewrite lab_rl in H2. repeat split; auto using u_obeys.
  Qed.
  (** The same fact for the abstract linking. *)
  Theorem link_relabel_in σ m t p : incl (rt (fst (cfa_link σ m (t, p))))
    (fst (cfa_link (rt (fst σ), rp (snd σ)) (rt m) (rt t, rp p))).
  Proof.
    apply u_incl, lfp_incl.
    destruct (least_link (rt (fst σ), rp (snd σ)) (rt m) (rt t)) as (H1 & H2 & H3 & H4).
    split; [apply u_incl, H1|split; [apply u_incl, H2|]].
    split; [apply u_resolves, H3|apply u_obeys, H4].
  Qed.

  (** ** The relabelled table obeys the rules *)
  Section after.
    Context (Inj : ∀ i j, s i = s j → i = j).
    (** 2 different places stay different. *)
    Lemma rp_inj p q : rp p = rp q → p = q.
    Proof. 
      destruct p, q; simpl; intros H; try discriminate; auto; injection H; intros;
        f_equal;
        auto.
    Qed.
    Context (t : tab).
    Local Notation T := (rt t).
    (** The atoms of a relabelled place are the relabelled atoms. *)
    Lemma t_at p a : at_ T (rp p) a → ∃ a0, a = ra a0 ∧ at_ t p a0.
    Proof. intros (p0 & a0 & [E ->] & A). apply rp_inj in E as <-. eauto. Qed.
    Lemma t_in p a : at_ t p a → at_ T (rp p) (ra a). Proof. simpl. eauto 6. Qed.
    (** The conditions of the rules, for the relabelled table. *)
    Lemma t_flows p q : flows t p q → flows T (rp p) (rp q).
    Proof. intros H a A. apply t_at in A as (a0 & -> & A). apply t_in, H, A. Qed.
    Lemma t_unk p : unk T (rp p) → unk t p.
    Proof.
      intros [a A]. apply t_at in A as ([| | | | |b] & E & A); try discriminate. exists b.
      exact A.
    Qed.
    Lemma t_opn : opn T → opn t.
    Proof.
      intros [[c (c0 & -> & H)]|(q & a & (q0 & -> & H1) & H2 & H3)]; [left; eauto|].
      apply t_at in H2 as (a0 & -> & A). right. exists q0, a0. split; [auto|split; auto].
      intros ->. apply H3. reflexivity.
    Qed.
    Local Hint Resolve t_flows t_unk t_opn t_in : core.
    Lemma t_enters p q : enters t p q → enters T (rp p) (rp q).
    Proof.
      intros [H1 H2]. split.
      - intros x e A. apply t_at in A as ([y b| | | | |] & E & A); try discriminate.
        injection E as -> ->. destruct (H1 _ _ A) as (K1 & K2 & K3). rewrite lab_rl.
        split; [simpl; eauto|split; [apply (t_flows _ _ K2)|]].
        rewrite <- rv_par. apply (t_in _ _ K3).
      - intros A. exists (c_call p q). split; auto.
    Qed.
    Lemma t_gives p q r : gives t p q r → gives T (rp p) (rp q) (rp r).
    Proof.
      intros [H1 H2]. split.
      - intros x e A. apply t_at in A as ([y b| | | | |] & E & A); try discriminate.
        injection E as -> ->. rewrite lab_rl. apply (t_flows _ _ (H1 _ _ A)).
      - intros A. apply (t_in r (a_sh (s_ans (c_call p q)))). auto.
    Qed.
    Lemma t_reads p x r : reads t p x r → reads T (rp p) (rv s x) (rp r).
    Proof.
      intros [H1 H2]. split.
      - intros q A. apply t_at in A as ([| |y b| | |] & E & A); try discriminate.
        injection E as E ->. apply (rv_inj s Inj) in E as <-. auto.
      - intros A. apply (t_in r (a_sh (s_read p x))). auto.
    Qed.
    Lemma t_flds p c i r : flds t p c i r → flds T (rp p) c i (rp r).
    Proof.
      intros [H1 H2]. split.
      - intros ps q A N. apply t_at in A as ([|d qs| | | |] & E & A); try discriminate.
        injection E as <- ->. rewrite nth_error_map in N.
        destruct (nth_error qs i) as [q0|] eqn:N0; [|discriminate]. injection N as <-.
        eauto.
      - intros A. apply (t_in r (a_sh (s_fld p c i))). auto.
    Qed.
    Lemma t_derefs r : derefs t r → derefs T (rp r).
    Proof.
      intros [H1 H2]. split; [apply (t_flows _ _ H1)|]. intros A.
      apply (t_in r (a_sh s_deref)). auto.
    Qed.
    Lemma t_news r : news t r → news T (rp r).
    Proof.
      intros [H1 H2]. split; [apply (t_in _ _ H1)|]. intros A.
      apply (t_in r (a_sh s_new)). auto.
    Qed.
    Lemma t_picks r : picks t r → picks T (rp r).
    Proof.
      intros (H1 & H2 & H3). split; [apply (t_in _ _ H1)|split; [apply (t_in _ _ H2)|]].
      intros A. apply (t_in r (a_sh s_pick)). auto.
    Qed.
    Lemma t_waits r : waits t r → waits T (rp r).
    Proof. intros [H1 H2]. split; [apply (t_in _ _ H1)|apply (t_in _ _ H2)]. Qed.
    Lemma t_here E e : here t E e → here T (rl s E) (rl s e).
    Proof.
      intros [H1 H2]. split; [simpl; eauto|]. rewrite !lab_rl. apply (t_flows _ _ H2).
    Qed.
    (** The rules for the relabelled table. *)
    Lemma t_step E : step t E → step T (rl s E).
    Proof.
      destruct E; cbn [rl step lab]; rewrite ?lab_rl;
        intros H; repeat match goal with H : _ ∧ _ |- _ => destruct H end;
        repeat match goal with |- _ ∧ _ => split end;
        try match goal with
          | A : here t _ _ |- _ => exact (t_here _ _ A)
          | A : enters t _ _ |- _ => exact (t_enters _ _ A)
          | A : gives t _ _ _ |- _ => exact (t_gives _ _ _ A)
          | A : reads t _ _ _ |- _ => exact (t_reads _ _ _ A)
          | A : derefs t _ |- _ => exact (t_derefs _ A)
          | A : news t _ |- _ => exact (t_news _ A)
          | A : picks t _ |- _ => exact (t_picks _ A)
          | A : waits t _ |- _ => exact (t_waits _ A)
          | A : flows t _ _ |- _ => exact (t_flows _ _ A)
          | A : at_ t _ _ |- _ => exact (t_in _ _ A)
          | A : go t ?e |- _ => exists e; auto
          | A : pad t ?p |- _ => exists p; auto
          | A : base t ?p |- _ => exists p; auto end.
      - intros e He. rewrite rls_list in He. apply in_map_iff in He as (e0 & <- & He).
        exact (t_here (LCstr ℓ c es) e0 (H e0 He)).
      - rewrite rls_list, rout. exact (t_in _ _ H0).
      - intros c xs e' Hi. rewrite rlb_list in Hi.
        apply in_map_iff in Hi as ([[c0 xs0] e0] & E0 & Hi). injection E0 as <- <- <-.
        destruct (H0 _ _ _ Hi) as (K1 & K2 & K3). rewrite !lab_rl.
        split; [exact (t_here (LCase ℓ E bs) e0 K1)|split; [exact (t_flows _ _ K2)|]].
        intros i x N. rewrite nth_error_map in N.
        destruct (nth_error xs0 i) as [x0|] eqn:N0; [|discriminate]. injection N as <-.
        destruct (K3 i x0 N0) as [K4 K5].
        split; [exact (t_in _ _ K4)|exact (t_flds _ _ _ _ K5)].
    Qed.
    Lemma t_obeys : obeys t → obeys T.
    Proof. intros H E (E0 & -> & G). apply t_step, H, G. Qed.
    Lemma t_runs c : runs_c t c → runs_c T (rc c).
    Proof.
      destruct c; simpl; auto; [apply t_enters|]. intros H. exists c_others. auto.
    Qed.
    Lemma t_resolve r0 a r : resolve t r0 a r → resolve T (rp r0) (ra a) (rp r).
    Proof.
      destruct a as [| | | | |[[]| | | | |]]; simpl resolve; intros H;
        first [exact (t_flows _ _ H)|exact (t_gives _ _ _ H)|exact (t_reads _ _ _ H)|
          exact (t_flds _ _ _ _ H)|exact (t_derefs _ H)|exact (t_news _ H)|
          exact (t_picks _ H)|exact (t_waits _ H)|exact (t_in _ _ H)].
    Qed.
    Lemma t_resolves t0 r0 : resolves t0 t r0 → resolves (rt t0) T (rp r0).
    Proof.
      intros (H1 & H2 & H3). split; [|split].
      - intros p a (p0 & a0 & [-> ->] & A). apply t_resolve; auto.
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

  (** For an injective change of the labels, the 2 tables are equal. So a stored result
      needs no second analysis. *)
  Theorem den_relabel (Inj : ∀ i j, s i = s j → i = j) e :
    incl (fst (cfa_den (rl s e))) (rt (fst (cfa_den e))) ∧
    snd (cfa_den (rl s e)) = rp (snd (cfa_den e)).
  Proof.
    split; [|simpl; rewrite lab_rl; reflexivity]. apply lfp_incl.
    destruct (least_den e) as (H1 & H2 & H3 & H4). repeat split; auto using t_obeys.
    - exists e. auto.
    - rewrite lab_rl. exact (t_in _ _ _ H2).
    - exists c_init. auto.
  Qed.
  (** The same fact for the abstract linking. *)
  Theorem link_relabel (Inj : ∀ i j, s i = s j → i = j) σ m t p :
    incl (fst (cfa_link (rt (fst σ), rp (snd σ)) (rt m) (rt t, rp p)))
      (rt (fst (cfa_link σ m (t, p)))).
  Proof.
    apply lfp_incl. destruct (least_link σ m t) as (H1 & H2 & H3 & H4).
    split; [apply t_incl, H1|split; [apply t_incl, H2|]].
    split; [apply (t_resolves Inj), H3|apply t_obeys, H4; auto].
  Qed.
End relabel.
