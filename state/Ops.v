(** * Operations on values that stand for a value

    This file proves that each operation of the semantics agrees with the
    operation of the interpreter, on values that stand for each other.

    ** Main results

    - [R_close], [R_tie], [R_unroll]: the operations of a recursive binding.
    - [R_kap]: the dead anchor in the place of a fresh anchor.
    - [R_read], [R_read_none]: the read of a variable, with and without a
      value.
    - [R_bindV], [R_bindD]: the pattern variables of a match.
    - [R_new_at], [R_pick_at]: an allocation and a choice.
    - [R_resume], [R_resume_none]: a yield, with and without a state for it. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Equiv
  StandsFor.
Import ListNotations.

(** ** Bindings *)

(** The name [ℓ] is fresh for the world. *)
Definition frw (ℓ : loc) (W : option (renv * rst)) : Prop :=
  match W with
  | Some (ρ, μ) => rwf_env (fun x => x ≠ ℓ) 0 ρ ∧ rwf_st (fun x => x ≠ ℓ) μ | None => True
  end.

(** A function that changes only a fresh name keeps the names of the world. *)
Lemma fixes_fresh ℓ h W : frw ℓ W → (∀ x, x ≠ ℓ → h x = rw_an (F x)) → fixes h W.
Proof.
  destruct W as [[ρ μ]|]; simpl; auto. intros [H1 H2] E. split.
  - eapply (rsu_id_env _ _ 0 0); [exact H1|]. intros k [i|x] Hx; simpl in *; auto.
  - eapply rsu_st_id; [exact H2|]. intros k [i|x] Hx; simpl in *; auto.
Qed.
Section ops.
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W).
  Notation Rc := (Rc J W).
  Notation Rs := (Rs J W).
  Notation Re := (Re J W).
  Notation Rw := (Rw J W).
  Notation Rv := (Rv J W).
  Notation Rl := (Rl J W).
  Notation Rm := (Rm J W).

  (** The 2 sides of the relation are well formed, for each type. *)
  Lemma Rv_wf v r : Rv v r → wf_vl anyl 0 v ∧ rwf anyl 0 r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Rw_wf v r : Rw v r → wf_wvl anyl 0 v ∧ rwf_w anyl 0 r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Rs_wf v r : Rs v r → wf_shdw anyl 0 v ∧ rwf anyl 0 r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Re_wf v r : Re v r → wf_nv anyl 0 v ∧ rwf_env anyl 0 r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Rm_wf v r : Rm v r → wf_st anyl 0 v ∧ rwf_st anyl r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Rl_wf v r : Rl v r → wf_vls anyl 0 v ∧ rwf_vls anyl 0 r.
  Proof. apply (R_wf J W HW). Qed.
  Lemma Rc_wf c r μ : Rc c r μ → wf_comp anyl 0 c ∧ rwf anyl 0 r ∧ rwf_st anyl μ.
  Proof. apply (R_wf J W HW). Qed.

  (** Replace the anchor [ℓ] in both. *)
  Section one.
    Context (ℓ : loc) (Hℓ : frw ℓ W) (Nℓ : ℓ ≠ 0) (w : wvl) (w' : rwvl) (Hw : Rw w w').
    Let Hgh x : Rw (sub ℓ w x) (rsub ℓ w' x).
    Proof. unfold sub, rsub. beq; auto. constructor. Qed.
    Let H0 : rsub ℓ w' 0 = rw_an (F 0). Proof. unfold rsub. beq; auto. lia. Qed.
    Let Hg x : S ℓ ≤ x → sub ℓ w x = wvl_an (F x). Proof. unfold sub. beq; auto. lia. Qed.
    Let Hh x : S ℓ ≤ x → rsub ℓ w' x = rw_an (F x).
    Proof. unfold rsub. beq; auto. lia. Qed.
    Let Hx : fixes (rsub ℓ w') W.
    Proof. apply (fixes_fresh ℓ); auto. intros x N. unfold rsub. beq; auto. contradiction.
    Qed.

    (** The replacement of 1 anchor keeps the relation. *)
    Definition R1 := R_su J W HW (sub ℓ w) (rsub ℓ w') (S ℓ) Hgh H0 Hg Hh Hx.
  End one.

  (** The replacement of a name is a close and then a replacement of the index. *)
  Lemma sub_open ℓ w v : wf_vl anyl 0 v →
    su_vl (nm (sub ℓ w)) 0 v = su_vl (fun k a => match a with B i => if Nat.eqb i k then
    w else wvl_an a | F _ => wvl_an a end) 0 (su_vl (cl ℓ) 0 v).
  Proof.
    intros H. rewrite su_su_vl. eapply (su_ext_vl _ _ _ 0 0 0); [exact H|].
    intros k [i|x] Hx; simpl in *; rewrite ?Nat.add_0_r.
    - beq; auto. lia.
    - unfold sub. beq; simpl; rewrite ?Nat.eqb_refl; auto.
  Qed.
  Lemma rsub_open ℓ w v : rwf anyl 0 v →
    rsu (rnm (rsub ℓ w)) 0 v = rsu (fun k a => match a with B i => if Nat.eqb i k then
    w else rw_an a | F _ => rw_an a end) 0 (rsu (rcl ℓ) 0 v).
  Proof.
    intros H. rewrite rsu_su. eapply (rsu_ext _ _ _ 0 0 0); [exact H|].
    intros k [i|x] Hx; simpl in *; rewrite ?Nat.add_0_r.
    - beq; auto. lia.
    - unfold rsub. beq; simpl; rewrite ?Nat.eqb_refl; auto.
  Qed.

  (** Close an anchor on the 2 sides. The 2 recursive values are related. *)
  Lemma R_close ℓ v r : frw ℓ W → ℓ ≠ 0 → Rv v r →
    Rw (wvl_mu (su_vl (cl ℓ) 0 v)) (rw_mu (rsu (rcl ℓ) 0 r)).
  Proof.
    intros Hℓ N H. destruct (Rv_wf _ _ H). apply (Rw_mu _ _ 0). intros ℓ' _.
    change (su_vl (op ℓ') 0 (su_vl (cl ℓ) 0 v))
      with (su_vl (fun k a => match a with B i => if Nat.eqb i k then wvl_an (F ℓ')
      else wvl_an a | F _ => wvl_an a end) 0 (su_vl (cl ℓ) 0 v)).
    change (rsu (rop ℓ') 0 (rsu (rcl ℓ) 0 r))
      with (rsu (fun k a => match a with B i => if Nat.eqb i k then rw_an (F ℓ')
      else rw_an a | F _ => rw_an a end) 0 (rsu (rcl ℓ) 0 r)).
    rewrite <- sub_open, <- rsub_open by auto. apply R1; auto. constructor.
  Qed.

  (** The unrollings of 2 related recursive values are related. *)
  Lemma R_unroll v r : Rw (wvl_mu v) (rw_mu r) → Rv (unroll v) (runroll r).
  Proof.
    intros H. destruct (Rw_wf _ _ H) as [H1 H2]. simpl in *.
    inversion H as [|N ? ? HN|]; subst.
    set (ℓ := S (Nat.max N
      (Nat.max (Nat.max (sup_vl v) (rsup r)) (match W with Some (ρ, μ) =>
      Nat.max (rsup_env ρ) (rsup_st μ) | None => 0 end)))).
    assert (frw ℓ W) as Hℓ.
    { destruct W as [[ρ μ]|]; simpl; auto. simpl in HW. destruct HW as [A1 A2]. split.
      - eapply rwf_mono_env; [apply (rwf_lt_env anyl 0 _ ℓ A1); unfold ℓ; lia|]. simpl.
        intros x []. lia.
      - eapply rwf_st_mono; [apply (rwf_st_sup anyl _ _ A2 (le_n _))|]. simpl.
        intros x []. unfold ℓ. lia. }
    assert (wf_vl (fun x => x ≠ ℓ) 1 v) as F1.
    { eapply wf_mono_vl; [apply (wf_lt_vl anyl 1 v ℓ H1); unfold ℓ; lia|]. simpl.
    intros x []. lia. }
    assert (rwf (fun x => x ≠ ℓ) 1 r) as F2.
    { eapply rwf_mono; [apply (rwf_lt anyl 1 r ℓ H2); unfold ℓ; lia|]. simpl. intros x [].
    lia. }
    specialize (HN ℓ ltac:(unfold ℓ; lia)). destruct (Rv_wf _ _ HN) as [H3 H4].
    destruct (R1 ℓ Hℓ ltac:(discriminate) _ _ H) as (_ & _ & _ & _ & Fv & _).
    pose proof (Fv _ _ HN) as E.
    rewrite sub_open, rsub_open, cl_op, rcl_op in E by auto. exact E.
  Qed.

  (** The recursive value and the state of a binding are related to the
      recursive value and the state of the interpreter. *)
  Lemma R_tie ℓ v m r μ : frw ℓ W → ℓ ≠ 0 → Rv v r → Rm m μ →
    Rw (fst (tie ℓ (v, m))) (rw_mu (rsu (rcl ℓ) 0 r)) ∧
      Rm (snd (tie ℓ (v, m))) (rsu_st (rnm (rsub ℓ (rw_mu (rsu (rcl ℓ) 0 r)))) μ).
  Proof.
    intros Hℓ N H1 H2. pose proof (R_close ℓ v r Hℓ N H1) as H. split; [exact H|].
    apply R1; auto.
  Qed.

  (** The dead anchor. *)
  Section kap.
    Context (ℓ : loc) (Hℓ : frw ℓ W).
    Let Hgh x : Rw (rn (kap ℓ) x) (rrn (kap ℓ) x). Proof. constructor. Qed.
    Let H0 : rrn (kap ℓ) 0 = rw_an (F 0). Proof. unfold rrn, kap. beq; auto. Qed.
    Let Hg x : S ℓ ≤ x → rn (kap ℓ) x = wvl_an (F x).
    Proof. unfold rn, kap. beq; auto. lia. Qed.
    Let Hh x : S ℓ ≤ x → rrn (kap ℓ) x = rw_an (F x).
    Proof. unfold rrn, kap. beq; auto. lia. Qed.
    Let Hx : fixes (rrn (kap ℓ)) W.
    Proof. apply (fixes_fresh ℓ); auto. intros x N. unfold rrn, kap. beq; auto.
    contradiction. Qed.

    (** Kill a fresh anchor on the 2 sides. *)
    Definition R_kap := R_su J W HW (rn (kap ℓ)) (rrn (kap ℓ)) (S ℓ) Hgh H0 Hg Hh Hx.
  End kap.

  (** ** Reads *)

  (** The value of a weak value stands for the value of the related weak value. *)
  Lemma R_force w w' r : Rw w w' → rforce w' = Some r → ∃ v, force w = Some v ∧ Rv v r.
  Proof.
    intros H.
    inversion H; subst; simpl; try discriminate; intros [= <-]; eexists; split; eauto.
    apply R_unroll. auto.
  Qed.

  (** A read with a value. *)
  Lemma R_read x σ ρ r : Re σ ρ → rread x ρ = Some r → ∃ v, read x σ = Some v ∧ Rv v r.
  Proof.
    revert ρ. induction σ as [|s|y w σ IH] using nv_ind1; intros ρ H E.
    - inversion H; subst. discriminate.
    - simpl. eexists. split; eauto. inversion H; subst. constructor. econstructor; eauto.
    - inversion H; subst. simpl in *. destruct (String.eqb x y); eauto.
      eapply R_force; eauto.
  Qed.

  (** A read without a value fails at once, or it gives a read shadow of a
      module without the variable. *)
  Lemma R_read_none x σ ρ : Re σ ρ → rread x ρ = None → read x σ = None ∨
    ∃ s ρ', read x σ = Some (vl_sh (Read s x)) ∧ Rs s (r_exp ρ') ∧ rread x ρ' = None.
  Proof.
    revert ρ. induction σ as [|s|y w σ IH] using nv_ind1; intros ρ H E; auto.
    - simpl. right. inversion H; subst. eauto.
    - inversion H; subst. simpl in *. destruct (String.eqb x y); eauto. left.
      destruct H4; simpl in *; auto; discriminate.
  Qed.

  (** A field that exists. *)
  Lemma R_nth i vs rs r : Rl vs rs → rnth i rs = Some r → ∃ v, vnth i vs = Some v ∧
    Rv v r.
  Proof.
    intros H. revert i.
    induction H; intros [|i]; simpl; try discriminate; intros E; eauto. injection E as <-.
    eauto.
  Qed.

  (** A field that does not exist. *)
  Lemma R_nth_none i vs rs : Rl vs rs → rnth i rs = None → vnth i vs = None.
  Proof.
    intros H. revert i.
    induction H; intros [|i]; simpl; try discriminate; intros E; eauto.
  Qed.

  (** Related lists of values have the same length. *)
  Lemma R_len vs rs : Rl vs rs → vlen vs = rlen rs.
  Proof. induction 1; simpl; auto. Qed.
  (** Pattern variables that bind the fields of a constructor value. *)
  Lemma R_bindV xs vs rs σ ρ : Rl vs rs → Re σ ρ → Re (bindV xs vs σ) (rbindV xs rs ρ).
  Proof.
    intros H. revert xs. induction H; intros [|x xs]; simpl; auto. intros.
    constructor; auto. constructor. auto.
  Qed.

  (** Pattern variables that bind the fields of a shadow. *)
  Lemma R_bindD xs s c vs σ ρ : Rs s (r_cstr c vs) → Re σ ρ →
    ∀ pre post, (∀ i, rnth (pre + i) vs = rnth i post) → rlen post = List.length xs →
    Re (bindD xs s c pre σ) (rbindV xs post ρ).
  Proof.
    intros Hs H.
    induction xs as [|x xs IH]; intros pre post Hp L; destruct post as [|r post];
      simpl in *; try discriminate; auto.
    constructor; [|apply IH; auto; intros i; rewrite <- (Hp (S i)); f_equal; lia].
    constructor. constructor. econstructor; [exact Hs|]. rewrite <- (Nat.add_0_r pre), Hp.
    reflexivity.
  Qed.

  (** ** States *)

  (** The address of allocation number [k]. *)
  Lemma R_new_at m μ k : Rm m μ → Rv (new_at m k) (r_ad (List.length (cells μ) + k)).
  Proof.
    revert μ k. induction m using st_ind1; intros μ k H; inversion H; subst; simpl; auto.
    - constructor.
    - constructor. econstructor. eauto.
    - rewrite length_app. simpl. rewrite <- Nat.add_assoc. apply IHm. auto.
    - assert (List.length (upd (cells μ0) k0 r) = List.length (cells μ0)) as ->;
        [|apply IHm; auto].
      clear. revert k0. induction (cells μ0); intros [|k]; simpl; auto.
  Qed.

  (** The state at the end of the next yield. When [next] does not find it, the
      state [m] and the state [μ] of the interpreter agree on this. *)
  Lemma R_next m μ m1 : Rm m μ → next m = Some m1 → ∃ μ1, nx μ = Some μ1 ∧ Rm m1 μ1.
  Proof.
    revert μ. induction m using st_ind1; intros μ H E; inversion H; subst; simpl in *;
      try discriminate; eauto.
    injection E as <-. eauto.
  Qed.

  (** The value and the state after a yield that has an answer. *)
  Lemma R_resume m μ μ1 : Rm m μ → nx μ = Some μ1 →
    Rv (fst (resume m)) runit ∧ Rm (snd (resume m)) μ1.
  Proof.
    intros H E. unfold resume. destruct (next m) as [m1|] eqn:N; simpl.
    - destruct (R_next _ _ _ H N) as (μ2 & E' & H'). split; [|congruence].
      constructor. constructor.
    - assert (W ≠ None) as Hn.
      { intros ->. clear HW. revert μ H E. induction m using st_ind1; intros μ H E;
          inversion H; subst; simpl in *; try discriminate; eauto.
        eapply (proj1 (R_empty J)); eauto. }
      assert (Rc (Others m) runit μ1) by (econstructor; eauto). eauto with real.
  Qed.

  (** A yield without an answer. *)
  Lemma R_resume_none m μ : Rm m μ → nx μ = None → resume m = answer (Others m).
  Proof.
    intros H E. unfold resume. destruct (next m) as [m1|] eqn:N; auto.
    destruct (R_next _ _ _ H N) as (μ2 & E' & _). congruence.
  Qed.

  (** The answer of choice number [k]. *)
  Lemma R_pick_at m μ k : Rm m μ → Rv (pick_at m k) (rbool (orc μ (cnt μ + k))).
  Proof.
    revert μ k. induction m using st_ind1; intros μ k H; inversion H; subst; simpl.
    - unfold vbool, rbool. constructor. constructor.
    - constructor. econstructor. eauto.
    - apply IHm. auto.
    - apply IHm. auto.
    - rewrite <- Nat.add_succ_r. apply IHm. auto.
    - apply IHm. auto.
    - apply IHm1. auto.
  Qed.
End ops.
