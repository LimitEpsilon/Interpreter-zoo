(** * The relation between a run and its translation

    This file relates the values and the states of a run to the values and the states of
    the run of the translated term. The translation is [pre] in [Preempt.v].

    ** Main definitions

    - [layout]: the address of each cell in the translated run, and the content of the
      cells that the translation adds.
    - [Vr], [Er], [Lr], [Wr]: the relations for values, environments, lists of values and
      weak values.
    - [St]: the relation for states.

    ** Main results

    - [su_rel]: the relations are stable under replacement.
    - [close_rel], [sub_rel], [kill_rel]: the relations at the end of a binding, and when
      a thread hides its anchor.
    - [St_cell], [St_fill]: the translated run allocates a cell of its own and writes its
      value to this cell.

    ** Notes

    - The 2 runs keep a recursive variable at different places. The original run has a
      recursive value or an anchor. The translated run can have a cell. So a closure of
      the original run is related to a closure that reads the variable from the cell.
    - The relation for a closure looks only at the variables that occur in the closure. A
      variable that does not occur can have no place in the translated run.
    - A value in a cell of the translation has no live anchor. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Resume Schedule.
From State Require Import Preempt.
Import ListNotations.

(** ** Places *)

(** What the translated run has for a weak value of the original run. It is a weak
    value, or it is a cell with the address [a]. *)
Inductive place := Tw (w : rwvl) | Ta (a : nat).

(** How the translation keeps the variable of a binder. [bs]: a binding, as in the
    original. [bc a]: the cell [a]. [bn]: nothing, because the variable does not occur. *)
Inductive mode := bs | bc (a : nat) | bn.

(** The weak value of the variable [x] in an environment. *)
Fixpoint look (x : var) (ρ : renv) : option rwvl :=
  match ρ with rnil => None | rcons y w ρ => if String.eqb x y then Some w else look x ρ
    end.

(** A read of a variable is [look] and then [rforce]. *)
Lemma rread_look x ρ : rread x ρ = match look x ρ with Some w => rforce w | None => None
  end.
Proof. induction ρ as [|y w ρ IH]; simpl; auto. destruct (String.eqb x y); auto. Qed.

(** The place of the variable [y] in the environment of the translated run. When [y] is
    in a cell, the environment has the address of the cell. *)
Definition tgt (K : knots) (ρ' : renv) (y : var) : option place :=
  match cell_of K y with
  | None => option_map Tw (look y ρ')
  | Some c => match look c ρ' with Some (rw_v (r_ad a)) => Some (Ta a) | _ => None end
  end.

(** Each cell name of [K] is longer than each name of [e]. *)
Definition longer (K : knots) (e : tm) : Prop :=
  ∀ y c, cell_of K y = Some c → width e < String.length c.

(** ** The relation of values *)

(** A layout says where the translated run keeps the cells. [ads] has the new address
    of each cell of the original run. [kn a] is the content of a cell [a] that the
    translation adds: [Some None] before the write and [Some (Some v)] after it. *)
Record layout := { ads : list nat; kn : nat → option (option rvl) }.

(** A value of the original run is related to a value of the translated run. [Φ] gives
    the place of each live anchor. The list of modes is for the binders around the
    value. *)
Inductive Vr (W : layout) (Φ : loc → loc + nat → Prop) : list mode → rvl → rvl → Prop :=
  | v_exp γ ρ ρ' : Er W Φ γ ρ ρ' → Vr W Φ γ (r_exp ρ) (r_exp ρ')
  | v_clos γ K x e ρ ρ' : longer K (Fn x e) →
      (∀ y w, occurs y (Fn x e) = true → look y ρ = Some w → tgt K ρ' y ≠ None) →
      (∀ y w t, occurs y (Fn x e) = true → look y ρ = Some w → tgt K ρ' y = Some t →
        Wr W Φ γ w t) →
      Vr W Φ γ (r_clos x e ρ) (r_clos x (pre (drops [x] K) e) ρ')
  | v_cstr γ c vs vs' : Lr W Φ γ vs vs' → Vr W Φ γ (r_cstr c vs) (r_cstr c vs')
  | v_ad γ k k' : nth_error (ads W) k = Some k' → Vr W Φ γ (r_ad k) (r_ad k')
with Er (W : layout) (Φ : loc → loc + nat → Prop) : list mode → renv → renv → Prop :=
  | e_nil γ : Er W Φ γ rnil rnil
  | e_cons γ x w w' ρ ρ' : Wr W Φ γ w (Tw w') → Er W Φ γ ρ ρ' →
      Er W Φ γ (rcons x w ρ) (rcons x w' ρ')
with Lr (W : layout) (Φ : loc → loc + nat → Prop) : list mode → rvls → rvls → Prop :=
  | l_nil γ : Lr W Φ γ rvnil rvnil
  | l_cons γ v v' vs vs' : Vr W Φ γ v v' → Lr W Φ γ vs vs' →
      Lr W Φ γ (rvcons v vs) (rvcons v' vs')
with Wr (W : layout) (Φ : loc → loc + nat → Prop) : list mode → rwvl → place → Prop :=
  | w_v γ v v' : Vr W Φ γ v v' → Wr W Φ γ (rw_v v) (Tw (rw_v v'))
  | w_mu γ v v' : Vr W Φ (bs :: γ) v v' → Wr W Φ γ (rw_mu v) (Tw (rw_mu v'))
  | w_mn γ v v' : Vr W Φ (bn :: γ) v v' → rwf dead 0 v' →
      Wr W Φ γ (rw_mu v) (Tw (rw_mu v'))
  | w_mk γ a v v' : Vr W Φ (bc a :: γ) v v' → rwf dead 0 v' → kn W a = Some (Some v') →
      Wr W Φ γ (rw_mu v) (Tw (rw_mu v'))
  | w_mc γ a v v' : Vr W Φ (bc a :: γ) v v' → rwf dead 0 v' → kn W a = Some (Some v') →
      Wr W Φ γ (rw_mu v) (Ta a)
  | w_dead γ t : Wr W Φ γ (rw_an (F 0)) t
  | w_fl γ ℓ ℓ' : Φ ℓ (inl ℓ') → Wr W Φ γ (rw_an (F ℓ)) (Tw (rw_an (F ℓ')))
  | w_fc γ ℓ a : Φ ℓ (inr a) → Wr W Φ γ (rw_an (F ℓ)) (Ta a)
  | w_b γ i : nth_error γ i = Some bs → Wr W Φ γ (rw_an (B i)) (Tw (rw_an (B i)))
  | w_bc γ i a : nth_error γ i = Some (bc a) → Wr W Φ γ (rw_an (B i)) (Ta a).

(** Induction for the 4 relations. *)
Scheme Vr_ind' := Minimality for Vr Sort Prop with Er_ind' := Minimality for Er Sort Prop
  with Lr_ind' := Minimality for Lr Sort Prop with Wr_ind' := Minimality for Wr Sort Prop.

(** The same as 1 fact for the 4 relations. *)
Combined Scheme Vr_mutind from Vr_ind', Er_ind', Lr_ind', Wr_ind'.

(** The largest anchor of a place. *)
Definition rsup_t (t : place) : nat := match t with Tw w => rsup_w w | Ta _ => 0 end.

(** The anchors of a weak value of an environment are anchors of the environment. *)
Lemma look_sup x ρ w : look x ρ = Some w → rsup_w w ≤ rsup_env ρ.
Proof.
  induction ρ as [|y w0 ρ IH]; simpl; [discriminate|]. destruct (String.eqb x y).
  - intros [= ->]. lia.
  - intros H. specialize (IH H). lia.
Qed.

(** The same for a place. *)
Lemma tgt_sup K ρ y t : tgt K ρ y = Some t → rsup_t t ≤ rsup_env ρ.
Proof.
  unfold tgt. destruct (cell_of K y).
  - destruct (look _ _) as [[[| | |a]| |]|]; try discriminate. intros [= <-]. simpl. lia.
  - destruct (look y ρ) eqn:E; [|discriminate]. intros [= <-]. eapply look_sup; eauto.
Qed.

(** ** More cells and more binders *)

(** The layout [W2] is later than [W]. It has more cells, and it keeps each value. *)
Definition wle (W W2 : layout) : Prop :=
  (∀ k k', nth_error (ads W) k = Some k' → nth_error (ads W2) k = Some k') ∧
  ∀ a v, kn W a = Some (Some v) → kn W2 a = Some (Some v).

(** The list [γ2] has the modes of [γ] and possibly more. *)
Definition gle (γ γ2 : list mode) : Prop :=
  ∀ i b, nth_error γ i = Some b → nth_error γ2 i = Some b.

(** 1 more binder keeps [gle]. *)
Lemma gle_cons b γ γ2 : gle γ γ2 → gle (b :: γ) (b :: γ2).
Proof. intros H [|i]; simpl; auto. Qed.

(** A later layout, more modes, and a larger relation of anchors keep the relations.
    The relation of anchors must be larger only on the anchors that occur. *)
Section mono.
  Context (W W2 : layout) (Φ Φ2 : loc → loc + nat → Prop) (n n' : nat).
  Context (HW : wle W W2).
  Context (H1 : ∀ ℓ ℓ', ℓ ≤ n → ℓ' ≤ n' → Φ ℓ (inl ℓ') → Φ2 ℓ (inl ℓ')).
  Context (H2 : ∀ ℓ a, ℓ ≤ n → Φ ℓ (inr a) → Φ2 ℓ (inr a)).
  (** The 4 relations are monotone. *)
  Lemma mono_rel :
    (∀ γ v v', Vr W Φ γ v v' → rsup v ≤ n → rsup v' ≤ n' → ∀ γ2, gle γ γ2 →
      Vr W2 Φ2 γ2 v v') ∧
    (∀ γ v v', Er W Φ γ v v' → rsup_env v ≤ n → rsup_env v' ≤ n' → ∀ γ2, gle γ γ2 →
      Er W2 Φ2 γ2 v v') ∧
    (∀ γ v v', Lr W Φ γ v v' → rsup_vls v ≤ n → rsup_vls v' ≤ n' → ∀ γ2, gle γ γ2 →
      Lr W2 Φ2 γ2 v v') ∧
    (∀ γ v v', Wr W Φ γ v v' → rsup_w v ≤ n → rsup_t v' ≤ n' → ∀ γ2, gle γ γ2 →
      Wr W2 Φ2 γ2 v v').
  Proof.
    destruct HW as [HA HC].
    apply (Vr_mutind W Φ (fun γ v v' => rsup v ≤ n → rsup v' ≤ n' → ∀ γ2, gle γ γ2 →
      Vr W2 Φ2 γ2 v v') (fun γ v v' => rsup_env v ≤ n → rsup_env v' ≤ n' → ∀ γ2,
        gle γ γ2 →
      Er W2 Φ2 γ2 v v') (fun γ v v' => rsup_vls v ≤ n → rsup_vls v' ≤ n' → ∀ γ2,
        gle γ γ2 →
      Lr W2 Φ2 γ2 v v') (fun γ v v' => rsup_w v ≤ n → rsup_t v' ≤ n' → ∀ γ2, gle γ γ2 →
      Wr W2 Φ2 γ2 v v')); cbn [rsup rsup_env rsup_vls rsup_w rsup_t].
    - intros γ ρ ρ' _ IH Hn Hn' γ2 G. constructor. auto.
    - intros γ K x e ρ ρ' HL Ht _ IH Hn Hn' γ2 G. constructor; auto. intros y w t O L T.
      eapply IH; eauto.
      + apply look_sup in L. lia. + apply tgt_sup in T. lia.
    - intros γ c vs vs' _ IH Hn Hn' γ2 G. constructor. auto.
    - intros γ k k' H Hn Hn' γ2 G. constructor. auto.
    - constructor.
    - intros γ x w w' ρ ρ' _ IH1 _ IH2 Hn Hn' γ2 G. constructor.
      + apply IH1; auto; lia. + apply IH2; auto; lia.
    - constructor.
    - intros γ v v' vs vs' _ IH1 _ IH2 Hn Hn' γ2 G. constructor.
      + apply IH1; auto; lia. + apply IH2; auto; lia.
    - intros γ v v' _ IH Hn Hn' γ2 G. constructor. auto.
    - intros γ v v' _ IH Hn Hn' γ2 G. apply w_mu. auto using gle_cons.
    - intros γ v v' _ IH D Hn Hn' γ2 G. apply w_mn; auto using gle_cons.
    - intros γ a v v' _ IH D E Hn Hn' γ2 G. apply w_mk with a; auto using gle_cons.
    - intros γ a v v' _ IH D E Hn Hn' γ2 G. apply w_mc with v'; auto.
      apply IH; auto using gle_cons. rewrite (proj1 dead_sup _ _ D). lia.
    - intros. apply w_dead.
    - intros γ ℓ ℓ' H Hn Hn' γ2 G. apply w_fl. auto.
    - intros γ ℓ a H Hn Hn' γ2 G. apply w_fc. auto.
    - intros γ i H Hn Hn' γ2 G. apply w_b. auto.
    - intros γ i a H Hn Hn' γ2 G. apply w_bc. auto.
  Qed.
End mono.

(** ** Replacement *)

(** A replacement in a place. An address does not change. *)
Definition su_t (g : nat → anc → rwvl) (k : nat) (t : place) : place :=
  match t with Tw w => Tw (rsu_w g k w) | Ta a => Ta a end.

(** [look] after a replacement. *)
Lemma look_su g k x ρ : look x (rsu_env g k ρ) = option_map (rsu_w g k) (look x ρ).
Proof. induction ρ as [|y w ρ IH]; simpl; auto. destruct (String.eqb x y); auto. Qed.

(** [tgt] after a replacement. *)
Lemma tgt_su g k K ρ y t : tgt K ρ y = Some t → tgt K (rsu_env g k ρ) y = Some (su_t g k
  t).
Proof.
  unfold tgt. destruct (cell_of K y); rewrite look_su.
  - destruct (look _ _) as [[[| | |a]| |]|]; try discriminate. intros [= <-]. reflexivity.
  - destruct (look y ρ); [|discriminate]. intros [= <-]. reflexivity.
Qed.

(** A replacement in the 2 runs. It must relate the anchors, and it must keep the
    values without an anchor. *)
Section su.
  Context (W : layout) (Φ Φ2 : loc → loc + nat → Prop) (g g' : nat → anc → rwvl)
    (γ γ2 : list mode).
  Context (H1 : ∀ δ a t, Wr W Φ (δ ++ γ) (rw_an a) t →
    Wr W Φ2 (δ ++ γ2) (g (List.length δ) a) (su_t g' (List.length δ) t)).
  Context (H2 : ∀ k j a, ok dead k a → g' (k + j) a = rw_an a).
  (** The replacement keeps a value that has no live anchor. *)
  Lemma dead_id j v : rwf dead 0 v → rsu g' j v = v.
  Proof. intros H. apply (rsu_id dead g' 0 j v H). intros k a Ha. apply H2.
  rewrite Nat.add_0_r in Ha. auto. Qed.

  (** The 4 relations are stable under replacement. *)
  Lemma su_rel :
    (∀ γ0 v v', Vr W Φ γ0 v v' → ∀ δ, γ0 = δ ++ γ →
      Vr W Φ2 (δ ++ γ2) (rsu g (List.length δ) v) (rsu g' (List.length δ) v')) ∧
    (∀ γ0 v v', Er W Φ γ0 v v' → ∀ δ, γ0 = δ ++ γ →
      Er W Φ2 (δ ++ γ2) (rsu_env g (List.length δ) v) (rsu_env g' (List.length δ) v')) ∧
    (∀ γ0 v v', Lr W Φ γ0 v v' → ∀ δ, γ0 = δ ++ γ →
      Lr W Φ2 (δ ++ γ2) (rsu_vls g (List.length δ) v) (rsu_vls g' (List.length δ) v')) ∧
    (∀ γ0 v v', Wr W Φ γ0 v v' → ∀ δ, γ0 = δ ++ γ →
      Wr W Φ2 (δ ++ γ2) (rsu_w g (List.length δ) v) (su_t g' (List.length δ) v')).
  Proof.
    apply (Vr_mutind W Φ (fun γ0 v v' => ∀ δ, γ0 = δ ++ γ →
      Vr W Φ2 (δ ++ γ2) (rsu g (List.length δ) v) (rsu g' (List.length δ) v'))
      (fun γ0 v v' => ∀ δ, γ0 = δ ++ γ →
      Er W Φ2 (δ ++ γ2) (rsu_env g (List.length δ) v) (rsu_env g' (List.length δ) v'))
      (fun γ0 v v' => ∀ δ, γ0 = δ ++ γ →
      Lr W Φ2 (δ ++ γ2) (rsu_vls g (List.length δ) v) (rsu_vls g' (List.length δ) v'))
      (fun γ0 v v' => ∀ δ, γ0 = δ ++ γ →
      Wr W Φ2 (δ ++ γ2) (rsu_w g (List.length δ) v) (su_t g' (List.length δ) v')));
      cbn [rsu rsu_env rsu_vls].
    - intros γ0 ρ ρ' _ IH δ E. constructor. auto.
    - intros γ0 K x e ρ ρ' HL Ht _ IH δ E. constructor; auto.
      + intros y w O L. rewrite look_su in L. destruct (look y ρ) as [w0|] eqn:L0;
          [|discriminate].
        destruct (tgt K ρ' y) as [t|] eqn:T; [|destruct (Ht y w0 O L0 T)].
        rewrite (tgt_su _ _ _ _ _ _ T). discriminate.
      + intros y w t O L T. rewrite look_su in L.
        destruct (look y ρ) as [w0|] eqn:L0; [|discriminate]. injection L as <-.
        destruct (tgt K ρ' y) as [t0|] eqn:T0; [|destruct (Ht y w0 O L0 T0)].
        rewrite (tgt_su _ _ _ _ _ _ T0) in T. injection T as <-. eauto.
    - intros γ0 c vs vs' _ IH δ E. constructor. auto.
    - intros γ0 k k' H δ E. constructor. auto.
    - constructor.
    - intros γ0 x w w' ρ ρ' _ IH1 _ IH2 δ E. constructor; [apply (IH1 δ E)|auto].
    - constructor.
    - intros γ0 v v' vs vs' _ IH1 _ IH2 δ E. constructor; auto.
    - intros γ0 v v' _ IH δ E. apply w_v. auto.
    - intros γ0 v v' _ IH δ E. apply w_mu. apply (IH (bs :: δ)). rewrite E. reflexivity.
    - intros γ0 v v' _ IH D δ E. cbn [su_t rsu_w].
      specialize (IH (bn :: δ) ltac:(rewrite E; reflexivity)).
      cbn [List.length List.app] in IH.
      rewrite (dead_id _ _ D) in *. apply w_mn; auto.
    - intros γ0 a v v' _ IH D C δ E. cbn [su_t rsu_w].
      specialize (IH (bc a :: δ) ltac:(rewrite E; reflexivity)).
      cbn [List.length List.app] in IH.
      rewrite (dead_id _ _ D) in *. apply w_mk with a; auto.
    - intros γ0 a v v' _ IH D C δ E. cbn [su_t rsu_w].
      specialize (IH (bc a :: δ) ltac:(rewrite E; reflexivity)).
      cbn [List.length List.app] in IH.
      rewrite (dead_id _ _ D) in *. apply w_mc with v'; auto.
    - intros γ0 t δ ->. apply (H1 δ (F 0) t). apply w_dead.
    - intros γ0 ℓ ℓ' H δ ->. apply (H1 δ (F ℓ) (Tw (rw_an (F ℓ')))). apply w_fl. auto.
    - intros γ0 ℓ a H δ ->. apply (H1 δ (F ℓ) (Ta a)). apply w_fc. auto.
    - intros γ0 i H δ ->. apply (H1 δ (B i) (Tw (rw_an (B i)))). apply w_b. auto.
    - intros γ0 i a H δ ->. apply (H1 δ (B i) (Ta a)). apply w_bc. auto.
  Qed.
End su.

(** ** Recursive values *)

(** An element of a list with 1 more element at the end. *)
Lemma nth_mid {A} (δ : list A) b i c : nth_error (δ ++ [b]) i = Some c →
  (i = List.length δ ∧ c = b) ∨ (i ≠ List.length δ ∧ nth_error (δ ++ []) i = Some c).
Proof.
  intros H. rewrite app_nil_r. destruct (lt_eq_lt_dec i (List.length δ)) as [[L|L]|L].
  - right. split; [lia|]. rewrite nth_error_app1 in H; auto.
  - left. subst. rewrite nth_error_app2, Nat.sub_diag in H by lia. injection H as <-.
    auto.
  - rewrite nth_error_app2 in H by lia. destruct (i - _) as [|[|]] eqn:E; [lia| |];
      simpl in H; discriminate.
Qed.

(** The unrolling of related recursive values gives related values. *)
Lemma run_rel W Φ b v v' : Vr W Φ [b] v v' →
  (b = bs → ∀ δ, Wr W Φ δ (rw_mu v) (Tw (rw_mu v'))) →
  (∀ a, b = bc a → ∀ δ, Wr W Φ δ (rw_mu v) (Ta a)) →
  Vr W Φ [] (runroll v) (runroll v').
Proof.
  intros H Hs Hc. unfold runroll.
  unshelve epose proof (su_rel W Φ Φ (run_ v) (run_ v') [b] [] _ _) as X;
    [| |exact (proj1 X [b] v v' H [] eq_refl)]; clear H.
  - intros δ a t Ha. inversion Ha; subst; simpl.
    + apply w_dead. + apply w_fl. auto. + apply w_fc. auto.
    + destruct (nth_mid _ _ _ _ H1) as [[-> <-]|[N E]].
      * rewrite Nat.eqb_refl. auto.
      * rewrite (proj2 (Nat.eqb_neq _ _) N). apply w_b. auto.
    + destruct (nth_mid _ _ _ _ H1) as [[-> <-]|[N E]].
      * rewrite Nat.eqb_refl. auto.
      * rewrite (proj2 (Nat.eqb_neq _ _) N). apply w_bc. auto.
  - intros k j [i|ℓ] Ha; simpl in *; auto. destruct (Nat.eqb_spec i (k + j)); auto. lia.
Qed.

(** [wle] is reflexive. *)
Lemma wle_refl W : wle W W. Proof. split; auto. Qed.

(** 2 cases of [gle]. *)
Lemma gle_nil γ : gle [] γ. Proof. intros [|i] b; discriminate. Qed.
Lemma gle_one b γ : gle [b] (b :: γ).
Proof. intros [|[|i]] c; simpl; auto; discriminate. Qed.

(** A related value stays related below more binders. *)
Lemma Vr_weak W Φ γ γ2 v v' : gle γ γ2 → Vr W Φ γ v v' → Vr W Φ γ2 v v'.
Proof.
  intros G H. apply (proj1 (mono_rel W W Φ Φ (rsup v) (rsup v') (wle_refl W)
    ltac:(auto) ltac:(auto)) γ v v' H); auto.
Qed.

(** The unrolling of a value without an anchor is the same value. *)
Lemma run_dead v : rwf dead 0 v → runroll v = v.
Proof.
  intros H. apply (rsu_id dead _ 0 0 v H). intros k [i|ℓ] Ha; simpl in *; auto.
  destruct (Nat.eqb_spec i (k + 0)); auto. lia.
Qed.

(** A weak value with a value has a related weak value with a related value. *)
Lemma force_rel W Φ w w' v : Wr W Φ [] w (Tw w') → rforce w = Some v →
  ∃ v', rforce w' = Some v' ∧ Vr W Φ [] v v'.
Proof.
  intros H E. inversion H as [? u u' R|? u u' R|? u u' R D|? a u u' R D K| | | | | |];
    subst;
    simpl in *; try discriminate; injection E as <-; eexists; (split; [reflexivity|]);
      auto.
  - eapply run_rel; eauto; [|discriminate]. intros _ δ. apply w_mu.
    eapply Vr_weak; [apply gle_one|]; auto.
  - eapply run_rel; eauto; discriminate.
  - eapply run_rel; eauto; [discriminate|]. intros a0 [= <-] δ. apply w_mc with u'; auto.
    eapply Vr_weak; [apply gle_one|]; auto.
Qed.

(** When the place of a weak value with a value is a cell, the cell has a related
    value. *)
Lemma force_cell W Φ w a v : Wr W Φ [] w (Ta a) → rforce w = Some v →
  ∃ v', kn W a = Some (Some v') ∧ Vr W Φ [] v v'.
Proof.
  intros H E. inversion H as [| | | |? a0 u u' R D K| | | | |]; subst;
    simpl in *; try discriminate. injection E as <-.
  exists u'. split; auto. rewrite <- (run_dead u') by auto. eapply run_rel; eauto;
    [discriminate|].
  intros a0 [= <-] δ. apply w_mc with u'; auto. eapply Vr_weak; [apply gle_one|]; auto.
Qed.

(** ** The end of a binding *)

(** The places while a binding is in progress. [ℓ] and [ℓ'] are the anchors of the
    binding in the 2 runs, and [T] is the place of [ℓ]. *)
Definition on (ℓ ℓ' : loc) (T : option (loc + nat)) (Φ : loc → loc + nat → Prop) :
  loc → loc + nat → Prop :=
  fun ℓ2 t => (ℓ2 = ℓ ∧ T = Some t) ∨ (ℓ2 ≠ ℓ ∧ Φ ℓ2 t ∧ t ≠ inl ℓ').

(** The mode of a binding from the place of its anchor. *)
Definition kof (T : option (loc + nat)) : mode :=
  match T with Some (inl _) => bs | Some (inr a) => bc a | None => bn end.

(** The variable of a binding has the anchor [ℓ] in the original run and [ℓ'] in the
    translated run. *)
Section bind.
  Context (W : layout) (Φ : loc → loc + nat → Prop) (ℓ ℓ' : loc) (T : option (loc + nat)).
  Context (L : ℓ ≠ 0) (L' : ℓ' ≠ 0) (HT : ∀ x, T = Some (inl x) → x = ℓ').
  (** The end of the right side closes the anchor in the 2 runs. *)
  Lemma close_rel v v' : Vr W (on ℓ ℓ' T Φ) [] v v' →
    Vr W Φ [kof T] (rsu (rcl ℓ) 0 v) (rsu (rcl ℓ') 0 v').
  Proof.
    intros H. unshelve epose proof (su_rel W (on ℓ ℓ' T Φ) Φ (rcl ℓ) (rcl ℓ') [] [kof T]
      _ _) as X; [| |exact (proj1 X [] v v' H [] eq_refl)]; clear H.
    - intros δ a t Ha. assert (nth_error (δ ++ [kof T]) (List.length δ) = Some (kof T))
        as N.
      { rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
      inversion Ha; subst; cbn -[Nat.eqb].
      + destruct (Nat.eqb_spec 0 ℓ); [congruence|]. apply w_dead.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)].
        * rewrite (HT _ E), !Nat.eqb_refl. apply w_b. rewrite N, E. reflexivity.
        * rewrite (proj2 (Nat.eqb_neq _ _) N1). destruct (Nat.eqb_spec ℓ'0 ℓ');
            [congruence|].
          apply w_fl. auto.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)].
        * rewrite Nat.eqb_refl. apply w_bc. rewrite N, E. reflexivity.
        * rewrite (proj2 (Nat.eqb_neq _ _) N1). apply w_fc. auto.
      + apply w_b. rewrite app_nil_r in H1. rewrite nth_error_app1; auto.
        apply nth_error_Some. congruence.
      + apply w_bc. rewrite app_nil_r in H1. rewrite nth_error_app1; auto.
        apply nth_error_Some. congruence.
    - intros k j [i|x] Ha; cbn -[Nat.eqb] in *; auto. rewrite Ha.
      destruct (Nat.eqb_spec 0 ℓ'); [congruence|]. auto.
  Qed.

  (** The end of the right side puts the related values [u] and [u'] in the place of
      the anchor. *)
  Lemma sub_rel u u' : (∀ δ x, T = Some (inl x) → Wr W Φ δ u (Tw u')) →
    (∀ δ a, T = Some (inr a) → Wr W Φ δ u (Ta a)) → ∀ v v', Vr W (on ℓ ℓ' T Φ) [] v v' →
    Vr W Φ [] (rsu (rnm (rsub ℓ u)) 0 v) (rsu (rnm (rsub ℓ' u')) 0 v').
  Proof.
    intros U1 U2 v v' H. unshelve epose proof (su_rel W (on ℓ ℓ' T Φ) Φ (rnm (rsub ℓ u))
      (rnm (rsub ℓ' u')) [] [] _ _) as X; [| |exact (proj1 X [] v v' H [] eq_refl)];
        clear H.
    - intros δ a t Ha. inversion Ha; subst; cbn -[Nat.eqb]; unfold rsub.
      + destruct (Nat.eqb_spec 0 ℓ); [congruence|]. apply w_dead.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)].
        * rewrite (HT _ E), !Nat.eqb_refl. eauto.
        * rewrite (proj2 (Nat.eqb_neq _ _) N1). destruct (Nat.eqb_spec ℓ'0 ℓ');
            [congruence|].
          apply w_fl. auto.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)].
        * rewrite Nat.eqb_refl. eauto.
        * rewrite (proj2 (Nat.eqb_neq _ _) N1). apply w_fc. auto.
      + apply w_b. auto. + apply w_bc. auto.
    - intros k j [i|x] Ha; cbn -[Nat.eqb] in *; auto. rewrite Ha. unfold rsub.
      destruct (Nat.eqb_spec 0 ℓ'); [congruence|]. auto.
  Qed.

  (** The dead anchor is related to each place. So the original run can hide its
      anchor. *)
  Lemma kill_rel v v' : Vr W (on ℓ ℓ' T Φ) [] v v' →
    Vr W Φ [] (rsu (rnm (rrn (kap ℓ))) 0 v) v'.
  Proof.
    intros H. rewrite <- ((proj1 rsu_an_all) v' 0).
    unshelve epose proof (su_rel W (on ℓ ℓ' T Φ) Φ (rnm (rrn (kap ℓ)))
      (fun _ a => rw_an a) [] [] _ _) as X; [| |exact (proj1 X [] v v' H [] eq_refl)];
        clear H.
    - intros δ a t Ha. assert (su_t (fun _ a => rw_an a) (List.length δ) t = t) as ->.
      { destruct t as [w|]; [|reflexivity]. simpl. f_equal.
        apply (proj1 (proj2 (proj2 rsu_an_all))). }
      inversion Ha; subst; cbn -[Nat.eqb]; unfold rrn, kap.
      + destruct (Nat.eqb 0 ℓ); apply w_dead.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)]; [rewrite Nat.eqb_refl; apply w_dead|].
        rewrite (proj2 (Nat.eqb_neq _ _) N1). apply w_fl. auto.
      + destruct H1 as [[-> E]|(N1 & H1 & N2)]; [rewrite Nat.eqb_refl; apply w_dead|].
        rewrite (proj2 (Nat.eqb_neq _ _) N1). apply w_fc. auto.
      + apply w_b. auto. + apply w_bc. auto.
    - auto.
  Qed.
End bind.

(** ** The relation of states *)

(** Facts about the change of 1 element of a list. *)
Lemma upd_len {A} (l : list A) : ∀ i a, List.length (upd l i a) = List.length l.
Proof. induction l as [|b l IH]; intros [|i] a; simpl; auto. Qed.
Lemma upd_ne {A} (l : list A) : ∀ i a j, i ≠ j → nth_error (upd l i a) j = nth_error l j.
Proof.
  induction l as [|b l IH]; intros [|i] a [|j] N; simpl; auto; congruence.
Qed.
Lemma upd_eq {A} (l : list A) : ∀ i a, i < List.length l →
  nth_error (upd l i a) i = Some a.
Proof.
  induction l as [|b l IH]; intros [|i] a N; simpl in *; try lia; auto. apply IH. lia.
Qed.

(** The value in a cell of the translation: [none], or [some v]. *)
Definition content (s : option rvl) : rvl :=
  match s with
  | None => r_cstr "none"%string rvnil | Some v => r_cstr "some"%string (rvcons v rvnil)
  end.

(** The states of the 2 runs are related. They have related cells and threads, and the
    same choices. The cells that the translation adds have the content that the layout
    gives. *)
Record St (W : layout) (Φ : loc → loc + nat → Prop) (μ μ' : rst) : Prop := {
  st_len : List.length (cells μ) = List.length (ads W);
  st_nd : NoDup (ads W);
  st_out : ∀ a, In a (ads W) → kn W a = None;
  st_kn : ∀ a s, kn W a = Some s → nth_error (cells μ') a = Some (content s);
  st_wf : ∀ a v, kn W a = Some (Some v) → rwf dead 0 v;
  st_cell : ∀ k v, nth_error (cells μ) k = Some v → ∃ k' v',
    nth_error (ads W) k = Some k' ∧
    nth_error (cells μ') k' = Some v' ∧ Vr W Φ [] v v';
  st_cnt : cnt μ' = cnt μ; st_orc : orc μ' = orc μ;
  st_thr : Forall2 (Vr W Φ []) (forks μ) (forks μ') }.

(** The layout [W2] adds only new cells to [W]. *)
Definition ext (W W2 : layout) : Prop :=
  (∃ l, ads W2 = ads W ++ l) ∧ ∀ a s, kn W a = Some s → kn W2 a = Some s.

(** [ext] is a preorder. *)
Lemma ext_refl W : ext W W. Proof. split; [exists []; rewrite app_nil_r|]; auto. Qed.
Lemma ext_trans W1 W2 W3 : ext W1 W2 → ext W2 W3 → ext W1 W3.
Proof.
  intros [[l1 E1] H1] [[l2 E2] H2]. split; [|auto]. exists (l1 ++ l2).
  rewrite E2, E1, app_assoc. auto.
Qed.

(** A layout with new cells is a later layout. *)
Lemma ext_wle W W2 : ext W W2 → wle W W2.
Proof.
  intros [[l E] H]. split; [|auto]. intros k k' N. rewrite E, nth_error_app1; auto.
  apply nth_error_Some. congruence.
Qed.

(** A later layout and more places keep the relation of values. *)
Lemma Vr_mono W W2 (Φ Φ2 : loc → loc + nat → Prop) γ v v' : wle W W2 → (∀ ℓ t, Φ ℓ t →
  Φ2 ℓ t) → Vr W Φ γ v v' →
  Vr W2 Φ2 γ v v'.
Proof.
  intros HW H R. apply (proj1 (mono_rel W W2 Φ Φ2 (rsup v) (rsup v') HW
    ltac:(auto) ltac:(auto)) γ v v' R); auto. intros i b; auto.
Qed.

(** A later layout keeps the relation of values. *)
Lemma Vr_up W W2 Φ γ v v' : wle W W2 → Vr W Φ γ v v' → Vr W2 Φ γ v v'.
Proof. intros H. apply Vr_mono; auto. Qed.

(** [Forall2] is monotone. *)
Lemma F2_imp {A B} (R R' : A → B → Prop) l l' : (∀ a b, R a b → R' a b) → Forall2 R l l' →
  Forall2 R' l l'.
Proof. induction 2; constructor; auto. Qed.

(** Operations on related states. *)
Section ops.
  Context (W : layout) (Φ : loc → loc + nat → Prop) (μ μ' : rst) (H : St W Φ μ μ').
  (** The address of a cell exists in the translated run. *)
  Lemma st_lt a : In a (ads W) → a < List.length (cells μ').
  Proof.
    intros I. apply In_nth_error in I as [k E].
    destruct (nth_error (cells μ) k) as [v|] eqn:C.
    - destruct (st_cell _ _ _ _ H k v C) as (k' & v' & E1 & E2 & _). rewrite E in E1.
      injection E1 as <-. apply nth_error_Some. congruence.
    - apply nth_error_None in C. rewrite (st_len _ _ _ _ H) in C.
      apply nth_error_None in C. congruence.
  Qed.
  Lemma kn_lt a s : kn W a = Some s → a < List.length (cells μ').
  Proof. intros E. apply nth_error_Some. rewrite (st_kn _ _ _ _ H _ _ E). discriminate.
  Qed.
  Lemma kn_new : kn W (List.length (cells μ')) = None.
  Proof. destruct (kn W _) eqn:E; auto. apply kn_lt in E. lia. Qed.
  (* the same change of the 2 states *)

  (** A choice and the start of a thread keep the relation of states. *)
  Lemma St_flip : St W Φ (rflip μ) (rflip μ').
  Proof. destruct H. constructor; simpl; auto. Qed.
  Lemma St_fork v v' : Vr W Φ [] v v' → St W Φ (rfork μ v) (rfork μ' v').
  Proof. intros R. destruct H. constructor; simpl; auto. apply Forall2_app; auto. Qed.

  (** The layout after an allocation in the 2 runs. *)
  Definition more : layout := {| ads := ads W ++ [List.length (cells μ')]; kn := kn W |}.

  (** An allocation adds only new cells. *)
  Lemma more_ext : ext W more. Proof. split; [eexists; reflexivity|auto]. Qed.

  (** An allocation keeps the relation of states. The 2 new addresses are related. *)
  Lemma St_alloc v v' : Vr W Φ [] v v' → St more Φ (ralloc μ v) (ralloc μ' v') ∧
    nth_error (ads more) (List.length (cells μ)) = Some (List.length (cells μ')).
  Proof.
    intros R. assert (∀ x x', Vr W Φ [] x x' → Vr more Φ [] x x') as M.
    { intros. eapply Vr_up; [apply ext_wle, more_ext|auto]. }
    pose proof st_lt as Lt. pose proof kn_new as N. pose proof kn_lt as Kt.
    destruct H as [L ND O K Wf C Cn Or Th]. split.
    - constructor; cbn [ads kn more ralloc cells cnt orc forks]; auto.
      + rewrite !length_app, L. auto.
      + apply NoDup_app; [exact ND| |].
        * apply NoDup_cons; [intros []|apply NoDup_nil].
        * intros a I [<-|[]]. apply Lt in I. lia.
      + intros a I. apply in_app_iff in I as [I|[<-|[]]]; auto.
      + intros a s E. rewrite nth_error_app1; eauto.
      + intros k x E. destruct (lt_dec k (List.length (cells μ))) as [Lk|Lk].
        * rewrite nth_error_app1 in E by auto. destruct (C k x E) as (k' & x' & E1 & E2 &
            E3).
          exists k', x'. rewrite nth_error_app1 by lia. rewrite nth_error_app1; auto.
          apply Lt. eapply nth_error_In; eauto.
        * rewrite nth_error_app2 in E by lia.
          destruct (k - List.length (cells μ)) as [|[|]] eqn:D; try discriminate.
          injection E as <-. exists (List.length (cells μ')), v'.
          rewrite nth_error_app2 by lia. rewrite <- L, D. split; [reflexivity|].
          rewrite nth_error_app2, Nat.sub_diag by lia. auto.
      + eapply F2_imp; eauto.
    - cbn. rewrite L, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  Qed.

  (** A write to related cells keeps the relation of states. *)
  Lemma St_upd k k' v v' : nth_error (ads W) k = Some k' → Vr W Φ [] v v' →
    St W Φ (rupd μ k v) (rupd μ' k' v').
  Proof.
    intros E R. pose proof st_lt as Lt. destruct H as [L ND O K Wf C Cn Or Th].
    constructor; cbn [rupd cells cnt orc forks]; auto.
    - rewrite upd_len. auto.
    - intros a s Ka. rewrite upd_ne; auto. intros ->. rewrite O in Ka; [discriminate|].
      eapply nth_error_In; eauto.
    - intros j x Ex. destruct (Nat.eq_dec k j) as [<-|N].
      + assert (k < List.length (cells μ)) as Lk.
        { rewrite <- (upd_len (cells μ) k v). apply nth_error_Some. congruence. }
        rewrite upd_eq in Ex by auto. injection Ex as <-. exists k', v'. repeat split;
          auto.
        apply upd_eq. apply Lt. eapply nth_error_In; eauto.
      + rewrite upd_ne in Ex by auto. destruct (C j x Ex) as (j' & x' & E1 & E2 & E3).
        exists j', x'. repeat split; auto. rewrite upd_ne; auto. intros <-. apply N.
        apply (proj1 (NoDup_nth_error (ads W)) ND k j); [|congruence].
        apply nth_error_Some. congruence.
  Qed.
  (* a cell of the translation *)

  (** The layout where the cell [a] of the translation has the content [s]. *)
  Definition hold (a : nat) (s : option rvl) : layout :=
    {| ads := ads W; kn := fun b => if Nat.eqb b a then Some s else kn W b |}.

  (** The layout for a new cell, or for a cell that gets its value, is a later layout. *)
  Lemma hold_ext a s : kn W a = None → ext W (hold a s).
  Proof.
    intros N. split; [exists []; rewrite app_nil_r; auto|]. intros b s1 E. simpl.
    destruct (Nat.eqb_spec b a); congruence.
  Qed.
  Lemma hold_wle a v : kn W a = Some None ∨ kn W a = None → wle W (hold a (Some v)).
  Proof.
    intros N. split; auto. intros b s1 E. simpl.
    destruct (Nat.eqb_spec b a) as [->|]; auto. destruct N; congruence.
  Qed.

  (** The translated run allocates an empty cell, and the original run does nothing. *)
  Lemma St_cell : St (hold (List.length (cells μ')) None) Φ μ (ralloc μ' (content None)).
  Proof.
    pose proof (hold_ext _ None kn_new) as X. apply ext_wle in X.
    pose proof st_lt as Lt. pose proof kn_lt as Kt.
    destruct H as [L ND O K Wf C Cn Or Th].
    constructor; cbn [hold ads kn ralloc cells cnt orc forks]; auto.
    - intros a I. destruct (Nat.eqb_spec a (List.length (cells μ'))); auto. subst.
      apply Lt in I. lia.
    - intros a s E. destruct (Nat.eqb_spec a (List.length (cells μ'))).
      + subst. injection E as <-. rewrite nth_error_app2, Nat.sub_diag by lia. auto.
      + rewrite nth_error_app1; eauto.
    - intros a v E. destruct (Nat.eqb_spec a (List.length (cells μ')));
        [discriminate|eauto].
    - intros k v E. destruct (C k v E) as (k' & v' & E1 & E2 & E3). exists k', v'.
      repeat split; auto.
      + rewrite nth_error_app1; auto. apply nth_error_Some. congruence.
      + eapply Vr_up; [exact X|auto].
    - eapply F2_imp; [|exact Th]. intros. eapply Vr_up; [exact X|auto].
  Qed.

  (** The translated run writes a value to its empty cell, and the original run does
      nothing. *)
  Lemma St_fill a v : kn W a = Some None → rwf dead 0 v →
    St (hold a (Some v)) Φ μ (rupd μ' a (content (Some v))).
  Proof.
    intros Ka D. pose proof (hold_wle a v (or_introl Ka)) as X.
    pose proof st_lt as Lt. pose proof kn_lt as Kt.
    destruct H as [L ND O K Wf C Cn Or Th].
    assert (∀ b, In b (ads W) → b ≠ a) as Na by (intros b I ->; rewrite O in Ka; auto;
      discriminate).
    constructor; cbn [hold ads kn rupd cells cnt orc forks]; auto.
    - intros b I. destruct (Nat.eqb_spec b a); auto. destruct (Na b I e).
    - intros b s E. destruct (Nat.eqb_spec b a).
      + subst. injection E as <-. apply upd_eq. eauto.
      + rewrite upd_ne; auto.
    - intros b x E. destruct (Nat.eqb_spec b a); [congruence|eauto].
    - intros k x E. destruct (C k x E) as (k' & x' & E1 & E2 & E3). exists k', x'.
      repeat split; auto.
      + rewrite upd_ne; auto. intros <-. eapply Na; [eapply nth_error_In; eauto|auto].
      + eapply Vr_up; [exact X|auto].
    - eapply F2_imp; [|exact Th]. intros. eapply Vr_up; [exact X|auto].
  Qed.
End ops.

(** More places keep the relation of states. It is sufficient to look at the values of
    the states. *)
Lemma St_mono W Φ Φ2 μ μ' : (∀ v v', In v (cells μ ++ forks μ) →
  In v' (cells μ' ++ forks μ') →
    Vr W Φ [] v v' → Vr W Φ2 [] v v') → St W Φ μ μ' → St W Φ2 μ μ'.
Proof.
  intros M [L ND O K Wf C Cn Or Th]. constructor; auto.
  - intros k v E. destruct (C k v E) as (k' & v' & E1 & E2 & E3). exists k', v'.
    repeat split; auto. apply M; auto; apply in_app_iff; left; eapply nth_error_In; eauto.
  - assert (∀ v, In v (forks μ) → In v (cells μ ++ forks μ)) as I1 by (intros;
      apply in_app_iff; auto).
    assert (∀ v, In v (forks μ') → In v (cells μ' ++ forks μ')) as I2 by (intros;
      apply in_app_iff; auto).
    revert M I1 I2. generalize (cells μ ++ forks μ) (cells μ' ++ forks μ').
    induction Th; intros l1 l2 M I1 I2; constructor; auto with datatypes.
    eapply IHTh; eauto with datatypes.
Qed.

(** A replacement in the 2 states keeps the relation. *)
Lemma St_su W Φ Φ2 g g' μ μ' : (∀ v v', Vr W Φ [] v v' →
  Vr W Φ2 [] (rsu g 0 v) (rsu g' 0 v')) →
  (∀ v, rwf dead 0 v → rsu g' 0 v = v) → St W Φ μ μ' →
    St W Φ2 (rsu_st g μ) (rsu_st g' μ').
Proof.
  intros M D [L ND O K Wf C Cn Or Th]. constructor;
    rewrite ?rsu_cells, ?rsu_cnt, ?rsu_orc, ?rsu_forks; auto.
  - rewrite length_map. auto.
  - intros a s E. rewrite nth_error_map, (K _ _ E). simpl. f_equal.
    destruct s; simpl; auto. rewrite D; eauto.
  - intros k v E. rewrite nth_error_map in E. destruct (nth_error (cells μ) k) as [v0|]
      eqn:E0; [|discriminate].
    injection E as <-. destruct (C k v0 E0) as (k' & v' & E1 & E2 & E3).
    exists k', (rsu g' 0 v'). rewrite nth_error_map, E2. auto.
  - clear - M Th. induction Th; simpl; constructor; auto.
Qed.
