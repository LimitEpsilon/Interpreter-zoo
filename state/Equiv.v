(** * Linking and the renaming of anchors

    This file proves that linking commutes with a renaming. Thus the fresh
    anchor that linking selects does not change the result.

    ** Main definitions

    - [muwith]: linking into a recursive value, with the anchor [ℓ].
    - [tie]: the recursive value of a binding, and the state with this value
      in the place of the anchor.
    - [right_side]: the right side of a binding, with the anchor [ℓ].

    ** Main results

    - [link_rn]: linking commutes with a renaming that keeps the dead anchor.
    - [link_mu_any]: each fresh name can be the anchor of a recursive value.
    - [right_side_any]: each name except the dead anchor can be the anchor of
      a binding. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Wf.
Import ListNotations.

(** ** Maps on traces *)
Section tmap.
  Context {G S : Type}.
  (** 2 maps that agree on the parts of a trace give the same trace. *)
  Lemma tmap_ext_all {A B} (PG : G → Prop) (PS : S → Prop) (PA : A → Prop) g g' gs gs'
    (h h' : A → B)
    (Hg : ∀ u, PG u → g u = g' u) (Hs : ∀ s, PS s → gs s = gs' s) (Hh : ∀ a, PA a →
      h a = h' a) :
    (∀ t, trall PG PS PA t → tmap g gs h t = tmap g' gs' h' t) ∧
    (∀ bs, trall_brs PG PS PA bs → map (fun b => (fst b, tmap g gs h (snd b))) bs = map
      (fun b => (fst b, tmap g' gs' h' (snd b))) bs).
  Proof. apply tree_mutind; simpl; intros; sp; f_equal; auto. f_equal; auto. Qed.
  (** 2 maps are 1 map. *)
  Lemma tmap_tmap_all {A B C} g g' gs gs' (h : A → B) (h' : B → C) :
    (∀ t : tree G S A, tmap g' gs' h' (tmap g gs h t) = tmap (fun u => g' (g u))
      (fun s => gs' (gs s)) (fun a => h' (h a)) t) ∧
    (∀ bs : brs G S A, map (fun b => (fst b, tmap g' gs' h' (snd b)))
      (map (fun b => (fst b, tmap g gs h (snd b))) bs) =
      map (fun b =>
        (fst b, tmap (fun u => g' (g u)) (fun s => gs' (gs s)) (fun a => h' (h a))
        (snd b))) bs).
  Proof. apply tree_mutind; simpl; intros; f_equal; auto. f_equal; auto. Qed.
  (** A map that keeps the parts of a trace keeps the trace. *)
  Lemma tmap_id_all {A} (PG : G → Prop) (PS : S → Prop) (PA : A → Prop) g gs (h : A → A)
    (Hg : ∀ u, PG u → g u = u) (Hs : ∀ s, PS s → gs s = s) (Hh : ∀ a, PA a → h a = a) :
    (∀ t, trall PG PS PA t → tmap g gs h t = t) ∧
      (∀ bs, trall_brs PG PS PA bs → map (fun b => (fst b, tmap g gs h (snd b))) bs = bs).
  Proof. apply tree_mutind; simpl; intros; sp; f_equal; auto. f_equal; auto. Qed.
  (** A [bind] that only changes the leaves is a map. *)
  Lemma bind_ret_all {A B} g gs (f : A → B) :
    (∀ t : tree G S A, bind (tmap g gs (fun a => a) t) (fun a => Ret (f a)) = tmap g gs f
      t) ∧
    (∀ bs : brs G S A, map (fun b => (fst b, bind (snd b) (fun a => Ret (f a))))
      (map (fun b => (fst b, tmap g gs (fun a => a) (snd b))) bs) = map
      (fun b => (fst b, tmap g gs f (snd b))) bs).
  Proof. apply tree_mutind; simpl; intros; f_equal; auto. f_equal; auto. Qed.
  (** A map commutes with [bind]. *)
  Lemma tmap_bind_all {A A' B B'} (PG : G → Prop) (PS : S → Prop) (PA : A → Prop) g gs
    (h : A → A') (h' : B → B') (k : A → tree G S B) (k' : A' → tree G S B')
    (Hk : ∀ a, PA a → k' (h a) = tmap g gs h' (k a)) :
    (∀ t, trall PG PS PA t → bind (tmap g gs h t) k' = tmap g gs h' (bind t k)) ∧
    (∀ bs, trall_brs PG PS PA bs →
      map (fun b => (fst b, bind (snd b) k'))
      (map (fun b => (fst b, tmap g gs h (snd b))) bs) = map
      (fun b => (fst b, tmap g gs h' (snd b)))
      (map (fun b => (fst b, bind (snd b) k)) bs)).
  Proof. apply tree_mutind; simpl; intros; sp; f_equal; auto. f_equal; auto. Qed.
End tmap.

(** ** Equality of addresses does not see anchors *)

(** Equality of the syntax does not depend on the anchors. *)
Lemma same_su_all g :
  (∀ X k k' Y, same_comp (su_comp g k X) (su_comp g k' Y) = same_comp X Y) ∧
    (∀ X k k' Y, same_shdw (su_shdw g k X) (su_shdw g k' Y) = same_shdw X Y) ∧
  (∀ X k k' Y, same_nv (su_nv g k X) (su_nv g k' Y) = same_nv X Y) ∧ (∀ X : wvl, True) ∧
  (∀ X k k' Y, same_vl (su_vl g k X) (su_vl g k' Y) = same_vl X Y) ∧
    (∀ X k k' Y, same_vls (su_vls g k X) (su_vls g k' Y) = same_vls X Y) ∧
  (∀ X k k' Y, same_st (su_st g k X) (su_st g k' Y) = same_st X Y).
Proof.
  apply dom_mutind; auto; intros; destruct Y; simpl; auto; repeat (f_equal; auto).
Qed.

(** The end of a turn does not depend on the anchors. *)
Lemma spent_su g k m : spent (su_st g k m) = spent m.
Proof. induction m using st_ind1; simpl; auto. Qed.
Lemma at_stop_su g k c : at_stop (su_comp g k c) = at_stop c.
Proof. destruct c; simpl; auto using spent_su. Qed.
Lemma stop_st_su g k c : stop_st (su_comp g k c) = su_st g k (stop_st c).
Proof. destruct c; reflexivity. Qed.
Lemma leaf_of_su g k v m : leaf_of (su_vl g k v, su_st g k m) =
  (su_vl g k (fst (leaf_of (v, m))), su_st g k (snd (leaf_of (v, m)))).
Proof.
  destruct v as [|[c| | | | |]| | |]; try reflexivity.
  destruct m as [|c'| | | | |]; try reflexivity. simpl. rewrite !at_stop_su, stop_st_su.
  destruct (at_stop c), (at_stop c'); reflexivity.
Qed.
(** [cut] commutes with a replacement of the anchors. *)
Lemma cut_su {B B'} g k (h : B → B') (fd : vl * st → B) (fs : st → B) fd' fs'
  (Hd : ∀ v m, fd' (su_vl g k v, su_st g k m) = h (fd (v, m)))
  (Hs : ∀ m, fs' (su_st g k m) = h (fs m)) :
  (∀ t, cut fd' fs' (tmap (su_vl g k) (su_shdw g k)
      (fun p : vl * st => (su_vl g k (fst p), su_st g k (snd p))) t) =
    tmap (su_vl g k) (su_shdw g k) h (cut fd fs t)) ∧
  (∀ bs : brs vl shdw (vl * st), map (fun b => (fst b, cut fd' fs' (snd b)))
    (map (fun b => (fst b,
      tmap (su_vl g k) (su_shdw g k)
        (fun p : vl * st => (su_vl g k (fst p), su_st g k (snd p))) (snd b))) bs) =
    map (fun b => (fst b, tmap (su_vl g k) (su_shdw g k) h (snd b)))
      (map (fun b => (fst b, cut fd fs (snd b))) bs)).
Proof.
  apply tree_mutind; try (simpl; intros; repeat (f_equal; auto); fail).
  - intros [v m]. simpl. f_equal. apply Hd.
  - intros u t IH. cbn [tmap cut].
    destruct u as [|[c| | | | |]| | |]; simpl; try (f_equal; auto; fail).
    rewrite at_stop_su, stop_st_su, Hs. destruct (at_stop c); simpl; auto.
    rewrite IH. auto.
Qed.

(** The comparison of 2 addresses does not depend on the anchors. *)
Lemma acmp_su g k k' a b : acmp (su_vl g k a) (su_vl g k' b) = acmp a b.
Proof.
  destruct a as [|s| | |], b as [|s'| | |]; simpl; auto; try (destruct s; auto; fail).
  pose proof (proj1 (proj2 (same_su_all g)) s k k' s') as H.
  destruct s, s'; simpl in *; rewrite ?(proj1 (same_su_all g)), ?H; auto.
Qed.

(** The address of an allocation after a replacement. *)
Lemma new_at_su g m k : new_at (su_st g 0 m) k = su_vl g 0 (new_at m k).
Proof. revert k. induction m using st_ind1; simpl; auto. Qed.
(** The answer of a choice after a replacement. *)
Lemma pick_at_su g m k : pick_at (su_st g 0 m) k = su_vl g 0 (pick_at m k).
Proof. revert k. induction m using st_ind1; simpl; auto. Qed.
(** A replacement in an answer of [look]. *)
Definition su_ans g (r : ans) : ans :=
  match r with
  | Known v => Known (su_vl g 0 v) | Wait s => Wait (su_shdw g 0 s) | Wrong => Wrong
  end.

(** The answer to a read of a cell after a replacement. *)
Lemma look_su g m a : look (su_st g 0 m) (su_vl g 0 a) = su_ans g (look m a).
Proof.
  assert (walk (su_st g 0 m) (su_vl g 0 a) = su_ans g (walk m a)) as H;
    [|destruct a; simpl; auto].
  induction m using st_ind1; simpl; auto; rewrite ?new_at_su, acmp_su; destruct (acmp a _)
    as [[]|]; auto.
Qed.

(** The state at the end of the next yield, after a replacement. *)
Lemma next_su g m : next (su_st g 0 m) = option_map (su_st g 0) (next m).
Proof. induction m using st_ind1; simpl; auto. Qed.

(** A field after a replacement. *)
Lemma vnth_su g i vs : vnth i (su_vls g 0 vs) = option_map (su_vl g 0) (vnth i vs).
Proof. revert i. induction vs using vls_ind1; intros [|i]; simpl; auto. Qed.
(** A replacement keeps the number of fields. *)
Lemma vlen_su g vs : vlen (su_vls g 0 vs) = vlen vs.
Proof. induction vs using vls_ind1; simpl; auto. Qed.

(** ** Reads *)

(** A replacement of names does not depend on the depth. *)
Lemma nm_depth_vl h j k v : su_vl (nm h) j v = su_vl (nm h) k v.
Proof.
  assert (all7 (fun X => ∀ j k, su_comp (nm h) j X = su_comp (nm h) k X)
    (fun X => ∀ j k, su_shdw (nm h) j X = su_shdw (nm h) k X)
    (fun X => ∀ j k, su_nv (nm h) j X = su_nv (nm h) k X)
      (fun X => ∀ j k, su_wvl (nm h) j X = su_wvl (nm h) k X)
    (fun X => ∀ j k, su_vl (nm h) j X = su_vl (nm h) k X)
      (fun X => ∀ j k, su_vls (nm h) j X = su_vls (nm h) k X)
      (fun X => ∀ j k, su_st (nm h) j X = su_st (nm h) k X)) as H.
  - apply dom_mutind; simpl; intros; try (f_equal; auto; fail). auto.
  - apply H.
Qed.

(** Each weak value that [h] gives has no open index. *)
Definition lc (h : loc → wvl) : Prop := ∀ ℓ, wf_wvl anyl 0 (h ℓ).

(** A replacement of names commutes with an unrolling. *)
Lemma su_unroll h v : lc h → wf_vl anyl 1 v →
  su_vl (nm h) 0 (unroll v) = unroll (su_vl (nm h) 1 v).
Proof.
  intros Hh H. unfold unroll. rewrite su_su_vl, (nm_depth_vl h 1 0), su_su_vl.
  eapply (su_ext_vl anyl _ _ 1 0 0); eauto.
  intros k [i|ℓ] Ha; simpl in *; rewrite ?Nat.add_0_r.
  - beq; simpl; auto. f_equal. apply nm_depth_vl.
  - symmetry. eapply (su_id_wvl anyl _ 0); [apply Hh|].
    intros k' [i|ℓ'] Hi; simpl in *; auto. beq; auto. lia.
Qed.

(** The renaming [ξ], as a function on anchors. *)
Notation Rn ξ := (nm (rn ξ)).

(** A renaming gives weak values without open indices. *)
Lemma rn_lc ξ : lc (rn ξ). Proof. intros ℓ. simpl. auto. Qed.

(** A read commutes with a renaming. *)
Lemma read_rn ξ x σ : wf_nv anyl 0 σ →
  read x (su_nv (Rn ξ) 0 σ) = option_map (su_vl (Rn ξ) 0) (read x σ).
Proof.
  induction σ as [|s|y w σ IH] using nv_ind1; simpl; auto. intros [Hw Hσ].
  destruct (String.eqb x y); auto.
  destruct w as [v|v|[i|ℓ]]; simpl in *; auto. rewrite su_unroll; auto. apply rn_lc.
Qed.

(** A replacement does not change if a demand can fail. *)
Lemma isopen_su g k v : isopen (su_vl g k v) = isopen v.
Proof. destruct v as [σ|s| | |]; simpl; auto; [destruct σ|destruct s]; reflexivity. Qed.

(** ** A fresh anchor before and after renaming *)

(** The renaming [ξ], with the anchor [ℓ'] for the anchor [ℓ]. *)
Definition ext_ξ (ξ : loc → loc) (ℓ ℓ' x : loc) : loc := if Nat.eqb x ℓ then ℓ' else ξ x.

(** The name [x] is not [ℓ], and its image is not [ℓ']. *)
Definition Qx (ξ : loc → loc) (ℓ ℓ' x : loc) : Prop := x ≠ ℓ ∧ ξ x ≠ ℓ'.
Section fresh.
  Context (ξ : loc → loc) (ξ0 : ξ 0 = 0) (ℓ ℓ' : loc) (N0 : ℓ ≠ 0) (N0' : ℓ' ≠ 0).
  Let ξ' := ext_ξ ξ ℓ ℓ'.
  Notation Q := (Qx ξ ℓ ℓ').

  (** [ext_ξ] keeps the dead anchor, and it agrees with [ξ] on the names in
      [Qx]. *)
  Lemma ext_0 : ξ' 0 = 0. Proof. unfold ξ', ext_ξ. beq; auto. contradiction. Qed.
  Lemma Qx_0 : Q 0. Proof. split; auto. rewrite ξ0. auto. Qed.
  Lemma ext_Q x : Q x → ξ' x = ξ x.
  Proof. intros [N _]. unfold ξ', ext_ξ. beq; auto. contradiction. Qed.

  (** [ext_ξ] and [ξ] agree on an environment and on a state. *)
  Lemma ext_nv σ : wf_nv Q 0 σ → su_nv (Rn ξ') 0 σ = su_nv (Rn ξ) 0 σ.
  Proof.
    intros H. eapply (su_ext_nv _ _ _ 0 0 0); eauto. intros k [i|x] Hx; simpl in *; auto.
    unfold rn. rewrite ext_Q; auto.
  Qed.
  Lemma ext_st m : wf_st Q 0 m → su_st (Rn ξ') 0 m = su_st (Rn ξ) 0 m.
  Proof.
    intros H. eapply (su_ext_st _ _ _ 0 0 0); eauto. intros k [i|x] Hx; simpl in *; auto.
    unfold rn. rewrite ext_Q; auto.
  Qed.

  (** Open before or after the renaming. *)
  Lemma ext_open v : wf_vl Q 1 v → su_vl (Rn ξ') 0 (su_vl (op ℓ) 0 v) = su_vl (op ℓ') 0
    (su_vl (Rn ξ) 1 v).
  Proof.
    intros H. rewrite (nm_depth_vl _ 1 0), !su_su_vl.
    eapply (su_ext_vl _ _ _ 1 0 0); eauto. intros k [i|x] Hx; simpl in *; auto.
    - beq; simpl; auto. unfold rn, ξ', ext_ξ. rewrite Nat.eqb_refl. auto.
    - unfold rn. rewrite ext_Q; auto.
  Qed.

  (** Close before or after the renaming. *)
  Lemma ext_close v : wf_vl (fun x => Q x ∨ x = ℓ) 0 v →
    su_vl (cl ℓ') 0 (su_vl (Rn ξ') 0 v) = su_vl (Rn ξ) 1 (su_vl (cl ℓ) 0 v).
  Proof.
    intros H. rewrite (nm_depth_vl _ 1 0), !su_su_vl.
    eapply (su_ext_vl _ _ _ 0 0 0); eauto. intros k [i|x] Hx; simpl in *; auto.
    unfold rn, ξ', ext_ξ.
    destruct (Nat.eqb_spec x ℓ) as [->|N]; simpl; [rewrite Nat.eqb_refl; auto|].
    destruct Hx as [[_ Hx]|]; [|contradiction]. unfold rn. beq; auto. contradiction.
  Qed.

  (** Kill the anchor before or after the renaming. *)
  Lemma ext_kap_eq x : Q x ∨ x = ℓ → kap ℓ' (ξ' x) = ξ (kap ℓ x).
  Proof.
    unfold ξ', ext_ξ, kap. intros [[N1 N2]| ->]; [|rewrite !Nat.eqb_refl; auto].
    beq; auto; contradiction.
  Qed.
  Lemma ext_kap_vl v : wf_vl (fun x => Q x ∨ x = ℓ) 0 v →
    su_vl (Rn (kap ℓ')) 0 (su_vl (Rn ξ') 0 v) = su_vl (Rn ξ) 0 (su_vl (Rn (kap ℓ)) 0 v).
  Proof.
    intros H. rewrite !su_su_vl. eapply (su_ext_vl _ _ _ 0 0 0); eauto.
    intros k [i|x] Hx; simpl in *; auto. unfold rn. rewrite ext_kap_eq; auto.
  Qed.
  Lemma ext_kap_shdw v : wf_shdw (fun x => Q x ∨ x = ℓ) 0 v →
    su_shdw (Rn (kap ℓ')) 0 (su_shdw (Rn ξ') 0 v) = su_shdw (Rn ξ) 0
    (su_shdw (Rn (kap ℓ)) 0 v).
  Proof.
    intros H. rewrite !su_su_shdw. eapply (su_ext_shdw _ _ _ 0 0 0); eauto.
    intros k [i|x] Hx; simpl in *; auto. unfold rn. rewrite ext_kap_eq; auto.
  Qed.
End fresh.

(** ** Linking *)

(** The renaming [ξ] of the spine of a trace, with [h] for its leaves. *)
Notation tmapR ξ h := (tmap (su_vl (Rn ξ) 0) (su_shdw (Rn ξ) 0) h).

(** The renaming [ξ] of a leaf. *)
Definition Rp (ξ : loc → loc) (p : vl * st) : vl * st :=
  (su_vl (Rn ξ) 0 (fst p), su_st (Rn ξ) 0 (snd p)).

(** Linking into the recursive value with the body [v], with the anchor [ℓ]. *)
Definition muwith (lk : nv → st → vl → trace vl) (ℓ : loc) (σ : nv) (m : st) (v : vl) :
  trace wvl :=
  tmap (su_vl (Rn (kap ℓ)) 0) (su_shdw (Rn (kap ℓ)) 0)
    (fun v' => wvl_mu (su_vl (cl ℓ) 0 v')) (lk σ m (su_vl (op ℓ) 0 v)).

(** Linking into a recursive value uses the anchor [fresh σ m v]. *)
Lemma link_mu en lk σ m v : link_wvl en lk σ m (wvl_mu v) = muwith lk (fresh σ m v) σ m v.
Proof. apply (bind_ret_all (G := vl) (S := shdw)). Qed.
(** A renaming commutes with 1 step of linking. *)
Lemma eq_bind {A B} ξ (PA : A → Prop) (h : A → A) (h' : B → B) (t t1 : trace A)
  (k k1 : A → trace B) :
  t1 = tmapR ξ h t → wft anyl PA t → (∀ a, PA a → k1 (h a) = tmapR ξ h' (k a)) →
    bind t1 k1 = tmapR ξ h' (bind t k).
Proof. intros -> Ht Hk. exact (proj1 (tmap_bind_all _ _ PA _ _ h h' k k1 Hk) t Ht). Qed.
(** A renaming keeps a value well formed. *)
Lemma wf_rn_nv ξ X k : wf_nv anyl k X → wf_nv anyl k (su_nv (Rn ξ) k X).
Proof.
  intros H. apply (wf_su_nv anyl anyl _ k k k); auto. intros k' [i|x]; simpl; auto.
Qed.
Lemma wf_rn_st ξ X k : wf_st anyl k X → wf_st anyl k (su_st (Rn ξ) k X).
Proof.
  intros H. apply (wf_su_st anyl anyl _ k k k); auto. intros k' [i|x]; simpl; auto.
Qed.
Lemma wf_rn_vl ξ X k : wf_vl anyl k X → wf_vl anyl k (su_vl (Rn ξ) k X).
Proof.
  intros H. apply (wf_su_vl anyl anyl _ k k k); auto. intros k' [i|x]; simpl; auto.
Qed.

(** The names of a value satisfy [Qx] when [ℓ] and [ℓ'] are above them and
    above their images. *)
Lemma Qx_nv ξ ℓ ℓ' σ : wf_nv anyl 0 σ → sup_nv σ < ℓ → sup_nv (su_nv (Rn ξ) 0 σ) < ℓ' →
  wf_nv (Qx ξ ℓ ℓ') 0 σ.
Proof.
  intros H L L'. assert (wf_nv (fun x => ξ x < ℓ') 0 σ) as H2.
  - eapply (wf_su_inv_nv _ (fun x => x < ℓ') (Rn ξ) 0 0 0);
      [|intros k [i|x]; simpl; auto].
    eapply wf_mono_nv; [apply (wf_lt_nv anyl 0 _ ℓ' (wf_rn_nv ξ _ 0 H) L')|]. simpl.
    tauto.
  - eapply wf_mono_nv; [apply (wf_lt_nv _ 0 _ ℓ H2 L)|]. unfold Qx. simpl. intros x [].
    lia.
Qed.
Lemma Qx_st ξ ℓ ℓ' σ : wf_st anyl 0 σ → sup_st σ < ℓ → sup_st (su_st (Rn ξ) 0 σ) < ℓ' →
  wf_st (Qx ξ ℓ ℓ') 0 σ.
Proof.
  intros H L L'. assert (wf_st (fun x => ξ x < ℓ') 0 σ) as H2.
  - eapply (wf_su_inv_st _ (fun x => x < ℓ') (Rn ξ) 0 0 0);
      [|intros k [i|x]; simpl; auto].
    eapply wf_mono_st; [apply (wf_lt_st anyl 0 _ ℓ' (wf_rn_st ξ _ 0 H) L')|]. simpl.
    tauto.
  - eapply wf_mono_st; [apply (wf_lt_st _ 0 _ ℓ H2 L)|]. unfold Qx. simpl. intros x [].
    lia.
Qed.
Lemma Qx_vl ξ ℓ ℓ' σ : wf_vl anyl 1 σ → sup_vl σ < ℓ → sup_vl (su_vl (Rn ξ) 1 σ) < ℓ' →
  wf_vl (Qx ξ ℓ ℓ') 1 σ.
Proof.
  intros H L L'. assert (wf_vl (fun x => ξ x < ℓ') 1 σ) as H2.
  - eapply (wf_su_inv_vl _ (fun x => x < ℓ') (Rn ξ) 1 1 1);
      [|intros k [i|x]; simpl; auto].
    eapply wf_mono_vl; [apply (wf_lt_vl anyl 1 _ ℓ' (wf_rn_vl ξ _ 1 H) L')|]. simpl.
    tauto.
  - eapply wf_mono_vl; [apply (wf_lt_vl _ 1 _ ℓ H2 L)|]. unfold Qx. simpl. intros x [].
    lia.
Qed.
Section link.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  Context (Hen : ∀ ξ σ m b, ξ 0 = 0 → wf_nv anyl 0 σ → wf_st anyl 0 m → good b →
    en (su_nv (Rn ξ) 0 σ) (su_st (Rn ξ) 0 m) b = tmapR ξ (Rp ξ) (en σ m b)).
  Context (Hlk : ∀ ξ σ m v, ξ 0 = 0 → wf_nv anyl 0 σ → wf_st anyl 0 m → wf_vl anyl 0 v →
    lk (su_nv (Rn ξ) 0 σ) (su_st (Rn ξ) 0 m) (su_vl (Rn ξ) 0 v) = tmapR ξ (su_vl (Rn ξ) 0)
    (lk σ m v)).
  Context (Wen : ∀ Q σ m b, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → good b →
    wft Q (pw Q) (en σ m b)).
  Context (Wlk : ∀ Q σ m v, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → wf_vl Q 0 v →
    wft Q (wf_vl Q 0) (lk σ m v)).

  (** Linking into a recursive value commutes with a renaming, for each 2 fresh
      anchors. *)
  Lemma mu_rn ξ ℓ ℓ' σ m v : ξ 0 = 0 → ℓ ≠ 0 → ℓ' ≠ 0 → wf_nv (Qx ξ ℓ ℓ') 0 σ →
    wf_st (Qx ξ ℓ ℓ') 0 m → wf_vl (Qx ξ ℓ ℓ') 1 v →
    muwith lk ℓ' (su_nv (Rn ξ) 0 σ) (su_st (Rn ξ) 0 m) (su_vl (Rn ξ) 1 v) = tmapR ξ
      (su_wvl (Rn ξ) 0) (muwith lk ℓ σ m v).
  Proof.
    intros ξ0 N N' Hσ Hm Hv. unfold muwith.
    rewrite <- (ext_open ξ ℓ ℓ'), <- (ext_nv ξ ℓ ℓ'), <- (ext_st ξ ℓ ℓ') by auto.
    assert (∀ ℓ0, Qx ξ ℓ ℓ' ℓ0 → Qx ξ ℓ ℓ' ℓ0 ∨ ℓ0 = ℓ) as L by auto.
    pose proof (wf_open _ ℓ _ Hv) as Ho.
    rewrite Hlk; [|apply ext_0; auto|eapply wf_mono_nv; eauto|eapply wf_mono_st;
      eauto|eapply wf_mono_vl; eauto].
    rewrite !(proj1 (tmap_tmap_all _ _ _ _ _ _)).
    eapply (proj1
      (tmap_ext_all (wf_vl (fun x => Qx ξ ℓ ℓ' x ∨ x = ℓ) 0)
      (wf_shdw (fun x => Qx ξ ℓ ℓ' x ∨ x = ℓ) 0) (wf_vl (fun x => Qx ξ ℓ ℓ' x ∨ x = ℓ) 0)
      _ _ _ _ _ _ _ _ _)).
    Unshelve.
    - apply Wlk; auto; [left; apply Qx_0; auto|eapply wf_mono_nv; eauto|eapply wf_mono_st;
        eauto].
    - intros. apply ext_kap_vl; auto.
    - intros. apply ext_kap_shdw; auto.
    - intros. simpl. f_equal. apply ext_close; auto.
  Qed.
  Context (ξ : loc → loc) (ξ0 : ξ 0 = 0) (σ0 : nv) (m0 : st) (Hσ : wf_nv anyl 0 σ0)
    (Hm : wf_st anyl 0 m0).
  Local Notation σ1 := (su_nv (Rn ξ) 0 σ0).
  Local Notation m1 := (su_st (Rn ξ) 0 m0).
  Local Notation W := (wf_link_all en lk anyl I σ0 m0 Wen Wlk Hσ Hm).

  (** The operations on values commute with a renaming. *)
  Lemma ap_rn f a m : wf_vl anyl 0 f → wf_vl anyl 0 a → wf_st anyl 0 m →
    ap en (su_vl (Rn ξ) 0 f) (su_vl (Rn ξ) 0 a) (su_st (Rn ξ) 0 m) = tmapR ξ (Rp ξ)
      (ap en f a m).
  Proof. destruct f; simpl; auto. intros [] ? ?. rewrite <- Hen; simpl; auto. Qed.
  Lemma rd_rn x v : wf_vl anyl 0 v → rd x (su_vl (Rn ξ) 0 v) = tmapR ξ (su_vl (Rn ξ) 0)
    (rd x v).
  Proof.
    destruct v; simpl; auto. intros H. rewrite read_rn; auto. destruct (read x σ); auto.
  Qed.
  Lemma ds_rn c i v : ds c i (su_vl (Rn ξ) 0 v) = tmapR ξ (su_vl (Rn ξ) 0) (ds c i v).
  Proof.
    destruct v; simpl; auto. destruct (String.eqb _ _); auto. rewrite vnth_su.
    destruct (vnth i vs); auto.
  Qed.
  Lemma dr_rn m a : dr (su_st (Rn ξ) 0 m) (su_vl (Rn ξ) 0 a) = tmapR ξ (su_vl (Rn ξ) 0)
    (dr m a).
  Proof. unfold dr. rewrite look_su. destruct (look m a); auto. Qed.
  Lemma resume_rn m : resume (su_st (Rn ξ) 0 m) = Rp ξ (resume m).
  Proof. unfold resume. rewrite next_su. destruct (next m); reflexivity. Qed.

  (** Linking into a value of each type commutes with a renaming. *)
  Lemma link_rn_all :
    all7 (fun X => wf_comp anyl 0 X → link_comp en lk σ1 m1 (su_comp (Rn ξ) 0 X) = tmapR ξ
      (Rp ξ) (link_comp en lk σ0 m0 X))
      (fun X => wf_shdw anyl 0 X → link_shdw en lk σ1 m1 (su_shdw (Rn ξ) 0 X) = tmapR ξ
        (su_vl (Rn ξ) 0) (link_shdw en lk σ0 m0 X))
      (fun X => wf_nv anyl 0 X → link_nv en lk σ1 m1 (su_nv (Rn ξ) 0 X) = tmapR ξ
        (su_nv (Rn ξ) 0) (link_nv en lk σ0 m0 X))
      (fun X => wf_wvl anyl 0 X → link_wvl en lk σ1 m1 (su_wvl (Rn ξ) 0 X) = tmapR ξ
        (su_wvl (Rn ξ) 0) (link_wvl en lk σ0 m0 X))
      (fun X => wf_vl anyl 0 X → link_vl en lk σ1 m1 (su_vl (Rn ξ) 0 X) = tmapR ξ
        (su_vl (Rn ξ) 0) (link_vl en lk σ0 m0 X))
      (fun X => wf_vls anyl 0 X → link_vls en lk σ1 m1 (su_vls (Rn ξ) 0 X) = tmapR ξ
        (su_vls (Rn ξ) 0) (link_vls en lk σ0 m0 X))
      (fun X => wf_st anyl 0 X → link_st en lk σ1 m1 (su_st (Rn ξ) 0 X) = tmapR ξ
        (su_st (Rn ξ) 0) (link_st en lk σ0 m0 X)).
  Proof.
    (** Use [eq_bind] for 1 part of a value. *)
    Ltac eb := eapply eq_bind;
      [match goal with IH : _ → _ = tmap _ _ _ _ |- _ => apply IH; assumption end|apply W;
      assumption|intros; cbv beta in *].

    (** Use [eq_bind] for a part that gives a value and a state. *)
    Ltac ebp := eapply eq_bind;
      [match goal with IH : _ → _ = tmap _ _ _ _ |- _ => apply IH; assumption end|apply W;
      assumption|intros [? ?] []; cbv beta in *; simpl in * ].
    apply dom_mutind; simpl; intros; sp; try reflexivity; auto;
      try (repeat eb; reflexivity).
    - eb. eb. eb. apply ap_rn; auto.
    - eb. rewrite resume_rn. reflexivity.
    - rewrite H by auto. apply cut_su; [|reflexivity]. intros v m. apply leaf_of_su.
    - ebp. reflexivity.
    - eb. apply rd_rn; auto.
    - eb. apply ds_rn; auto.
    - eb. eb. apply dr_rn; auto.
    - ebp. rewrite new_at_su. reflexivity.
    - ebp. rewrite pick_at_su. reflexivity.
    - eb. destruct a; reflexivity.
    - change (link_wvl en lk σ1 m1 (wvl_mu (su_vl (Rn ξ) 1 v)) = tmapR ξ (su_wvl (Rn ξ) 0)
        (link_wvl en lk σ0 m0 (wvl_mu v))).
      rewrite !link_mu. apply mu_rn; auto; try (unfold fresh; discriminate).
      + apply Qx_nv; auto; unfold fresh; lia.
      + apply Qx_st; auto; unfold fresh; lia.
      + apply Qx_vl; auto; unfold fresh; lia.
    - destruct a; reflexivity.
    - ebp. reflexivity.
  Qed.

  (** The selection of a branch commutes with a renaming. *)
  Lemma sel_rn {A B} (h : A → B) c n bs : sel c n
    (map (fun b => (fst b, tmapR ξ h (snd b))) bs) = tmapR ξ h (sel c n bs).
  Proof. induction bs as [|[[c' n'] t] bs IH]; simpl; auto. destruct (_ && _); auto. Qed.
  Lemma branch_rn {A B} (h : A → B) v bs : branch (su_vl (Rn ξ) 0 v)
    (map (fun b => (fst b, tmapR ξ h (snd b))) bs) = tmapR ξ h (branch v bs).
  Proof. destruct v; simpl; auto. rewrite vlen_su. apply sel_rn. Qed.
  (** [demand] commutes with a renaming. *)
  Lemma demand_rn {A B} (h : A → B) v t : demand (su_vl (Rn ξ) 0 v) (tmapR ξ h t) = tmapR
    ξ h (demand v t).
  Proof. unfold demand. rewrite isopen_su. destruct (isopen v); auto. Qed.
  (** Linking into a trace commutes with a renaming. *)
  Lemma link_tr_rn : (∀ t, wft anyl (pw anyl) t →
    link_tr en lk σ1 m1 (tmapR ξ (Rp ξ) t) = tmapR ξ (Rp ξ) (link_tr en lk σ0 m0 t)) ∧
    (∀ bs, trall_brs (wf_vl anyl 0) (wf_shdw anyl 0) (pw anyl) bs →
      map (fun b => (fst b, link_tr en lk σ1 m1 (snd b)))
        (map (fun b => (fst b, tmapR ξ (Rp ξ) (snd b))) bs) =
      map (fun b => (fst b, tmapR ξ (Rp ξ) (snd b)))
        (map (fun b => (fst b, link_tr en lk σ0 m0 (snd b))) bs)).
  Proof.
    unfold link_tr. apply tree_mutind; simpl; auto.
    - intros [v m] [Hv Hm']. simpl in *.
      eapply eq_bind; [apply link_rn_all; auto|apply W; auto|]. intros v' Hv'.
      cbv beta in *.
      eapply eq_bind; [apply link_rn_all; auto|apply W; auto|]. reflexivity.
    - intros u t IH [Hu Ht]. eapply eq_bind; [apply link_rn_all; auto|apply W; auto|].
      intros u' Hu'. cbv beta in *. rewrite IH; auto. apply demand_rn.
    - intros s bs IH [Hs Hb]. eapply eq_bind; [apply link_rn_all; auto|apply W; auto|].
      intros v Hv. cbv beta in *. rewrite IH; auto. apply branch_rn.
    - intros c n t bs IH1 IH2 []. f_equal; auto. f_equal; auto.
  Qed.
End link.

(** ** Fuel *)

(** A renaming does not change a denotation. *)
Lemma den_rn ξ n e : ξ 0 = 0 → tmapR ξ (Rp ξ) (denote n e) = denote n e.
Proof.
  intros ξ0. pose proof (wf_denote n e (fun x => x = 0) eq_refl) as H.
  refine (proj1 (tmap_id_all _ _ _ _ _ _ _ _ _) _ H); unfold pw.
  - intros u Hu. eapply (su_id_vl _ _ 0 0); [exact Hu|].
    intros k [i|x] Hx; simpl in *; auto. unfold rn. rewrite Hx, ξ0. auto.
  - intros u Hu. eapply (su_id_shdw _ _ 0 0); [exact Hu|].
    intros k [i|x] Hx; simpl in *; auto. unfold rn. rewrite Hx, ξ0. auto.
  - intros [v m] [Hv Hm]. unfold Rp. simpl in *. f_equal.
    + eapply (su_id_vl _ _ 0 0); [exact Hv|]. intros k [i|x] Hx; simpl in *; auto.
      unfold rn. rewrite Hx, ξ0. auto.
    + eapply (su_id_st _ _ 0 0); [exact Hm|]. intros k [i|x] Hx; simpl in *; auto.
      unfold rn. rewrite Hx, ξ0. auto.
Qed.

(** Linking commutes with a renaming, at each fuel. *)
Lemma link_rn n : (∀ ξ σ m b, ξ 0 = 0 → wf_nv anyl 0 σ → wf_st anyl 0 m → good b →
  linkb n (su_nv (Rn ξ) 0 σ) (su_st (Rn ξ) 0 m) b = tmapR ξ (Rp ξ) (linkb n σ m b)) ∧
  (∀ ξ σ m v, ξ 0 = 0 → wf_nv anyl 0 σ → wf_st anyl 0 m → wf_vl anyl 0 v →
    linkv n (su_nv (Rn ξ) 0 σ) (su_st (Rn ξ) 0 m) (su_vl (Rn ξ) 0 v) = tmapR ξ
    (su_vl (Rn ξ) 0) (linkv n σ m v)).
Proof.
  induction n as [|n [IH1 IH2]];
    [split; intros; rewrite ?linkb_0, ?linkv_0; reflexivity|]. split.
  - intros ξ σ m b ξ0 Hσ Hm [e ->]. rewrite !linkb_S. unfold den.
    rewrite <- (den_rn ξ n e ξ0) at 1.
    apply link_tr_rn; auto; try apply wf_linkb; try apply wf_linkv. apply wf_denote.
    exact I.
  - intros ξ σ m v ξ0 Hσ Hm Hv. rewrite !linkv_S.
    apply link_rn_all; auto; try apply wf_linkb; try apply wf_linkv.
Qed.

(** The identity renaming. *)
Definition idl (x : loc) : loc := x.

(** The identity renaming changes no value. *)
Lemma Rn_id_vl Q k v : wf_vl Q k v → su_vl (Rn idl) k v = v.
Proof. intros H. eapply (su_id_vl _ _ k k); [exact H|]. intros ? []; reflexivity. Qed.
Lemma Rn_id_nv Q k v : wf_nv Q k v → su_nv (Rn idl) k v = v.
Proof. intros H. eapply (su_id_nv _ _ k k); [exact H|]. intros ? []; reflexivity. Qed.
Lemma Rn_id_st Q k v : wf_st Q k v → su_st (Rn idl) k v = v.
Proof. intros H. eapply (su_id_st _ _ k k); [exact H|]. intros ? []; reflexivity. Qed.
Lemma Rn_id_shdw Q k v : wf_shdw Q k v → su_shdw (Rn idl) k v = v.
Proof. intros H. eapply (su_id_shdw _ _ k k); [exact H|]. intros ? []; reflexivity. Qed.
Lemma Rn_id_wvl Q k v : wf_wvl Q k v → su_wvl (Rn idl) k v = v.
Proof. intros H. eapply (su_id_wvl _ _ k k); [exact H|]. intros ? []; reflexivity. Qed.
(** Each fresh name except 0 can be the anchor of a recursive value. *)
Lemma link_mu_any n ℓ σ m v : ℓ ≠ 0 → wf_nv (fun x => x ≠ ℓ) 0 σ →
  wf_st (fun x => x ≠ ℓ) 0 m → wf_vl (fun x => x ≠ ℓ) 1 v →
  link_wvl (linkb n) (linkv n) σ m (wvl_mu v) = muwith (linkv n) ℓ σ m v.
Proof.
  intros N Hσ Hm Hv. rewrite link_mu. set (ℓ' := fresh σ m v).
  assert (wf_nv (Qx idl ℓ' ℓ) 0 σ) as Q1.
  { eapply wf_mono_nv; [apply (wf_lt_nv _ 0 _ ℓ' Hσ)|]; [unfold ℓ', fresh; lia|].
  unfold Qx, idl. intros x []. lia. }
  assert (wf_st (Qx idl ℓ' ℓ) 0 m) as Q2.
  { eapply wf_mono_st; [apply (wf_lt_st _ 0 _ ℓ' Hm)|]; [unfold ℓ', fresh; lia|].
  unfold Qx, idl. intros x []. lia. }
  assert (wf_vl (Qx idl ℓ' ℓ) 1 v) as Q3.
  { eapply wf_mono_vl; [apply (wf_lt_vl _ 1 _ ℓ' Hv)|]; [unfold ℓ', fresh; lia|].
  unfold Qx, idl. intros x []. lia. }
  pose proof (mu_rn (linkv n) (proj2 (link_rn n)) (wf_linkv n) idl ℓ' ℓ σ m v eq_refl
    ltac:(discriminate) N Q1 Q2 Q3) as E.
  rewrite (Rn_id_nv _ _ _ Hσ), (Rn_id_st _ _ _ Hm), (Rn_id_vl _ _ _ Hv) in E. rewrite E.
  symmetry.
  unfold muwith. rewrite (proj1 (tmap_tmap_all _ _ _ _ _ _)).
  set (P := fun x => Qx idl ℓ' ℓ x ∨ x = ℓ').
  refine (proj1 (tmap_ext_all (wf_vl P 0) (wf_shdw P 0) (wf_vl P 0) _ _ _ _ _ _ _ _ _) _
    _).
  - intros u Hu. eapply Rn_id_vl. eapply (wf_su_vl _ anyl _ 0 0 0); [exact Hu|].
    intros k [i|x] ?; simpl in *; auto.
  - intros u Hu. eapply Rn_id_shdw. eapply (wf_su_shdw _ anyl _ 0 0 0); [exact Hu|].
    intros k [i|x] ?; simpl in *; auto.
  - intros u Hu. eapply (Rn_id_wvl (Qx idl ℓ' ℓ)). simpl. apply wf_close. exact Hu.
  - apply wf_linkv.
    + left. split; [discriminate|auto].
    + eapply wf_mono_nv; [exact Q1|]. unfold P. auto.
    + eapply wf_mono_st; [exact Q2|]. unfold P. auto.
    + apply wf_open. exact Q3.
Qed.

(** ** The denotation of a binding *)

(** The recursive value of a binding, and the state with this value in the
    place of the anchor [ℓ]. *)
Definition tie (ℓ : loc) (p : vl * st) : wvl * st :=
  let u := wvl_mu (su_vl (cl ℓ) 0 (fst p)) in (u, su_st (nm (sub ℓ u)) 0 (snd p)).

(** The right side of the binding of [x] to [e], with the anchor [ℓ]. *)
Definition right_side (n : nat) (ℓ : loc) (x : var) (e : tm) : trace (wvl * st) :=
  tmap (su_vl (Rn (kap ℓ)) 0) (su_shdw (Rn (kap ℓ)) 0) (tie ℓ)
    (linkb n (nv_bd x (wvl_an (F ℓ)) E0) M0 (den e)).

(** Each name except 0 can be the anchor of a binding. *)
Lemma right_side_any n ℓ x e : ℓ ≠ 0 → right_side n 1 x e = right_side n ℓ x e.
Proof.
  intros N. unfold right_side. set (ξ := kap 1).
  set (ξ' := fun x : loc => if Nat.eqb x 1 then ℓ else x).
  pose proof (proj1 (link_rn n) ξ' (nv_bd x (wvl_an (F 1)) E0) M0 (den e) eq_refl
    ltac:(simpl; auto) ltac:(simpl; auto) ltac:(exists e; reflexivity)) as E.
  change (su_nv (Rn ξ') 0 (nv_bd x (wvl_an (F 1)) E0)) with (nv_bd x (wvl_an (F ℓ)) E0)
    in E. change (su_st (Rn ξ') 0 M0) with M0 in E. rewrite E.
  rewrite (proj1 (tmap_tmap_all _ _ _ _ _ _)). set (P := fun x => x = 0 ∨ x = 1).
  assert (∀ x, P x → kap 1 x = kap ℓ (ξ' x)) as K.
  { intros y [->| ->]; unfold kap, ξ'; simpl; [|rewrite Nat.eqb_refl; auto].
  destruct ℓ; auto. }
  refine (proj1 (tmap_ext_all (wf_vl P 0) (wf_shdw P 0) (pw P) _ _ _ _ _ _ _ _ _) _ _).
  - intros u Hu. rewrite su_su_vl. eapply (su_ext_vl _ _ _ 0 0 0); [exact Hu|].
    intros k [i|y] Hy; simpl in *; auto. unfold rn. rewrite <- K; auto.
  - intros u Hu. rewrite su_su_shdw. eapply (su_ext_shdw _ _ _ 0 0 0); [exact Hu|].
    intros k [i|y] Hy; simpl in *; auto. unfold rn. rewrite <- K; auto.
  - intros [v m] [Hv Hm]. unfold tie, Rp. simpl in *.
    assert (su_vl (cl ℓ) 0 (su_vl (Rn ξ') 0 v) = su_vl (cl 1) 0 v) as C.
    { rewrite su_su_vl. eapply (su_ext_vl _ _ _ 0 0 0); [exact Hv|].
    intros k [i|y] Hy; simpl in *; auto. unfold ξ'.
    destruct Hy as [->| ->]; simpl; [|rewrite Nat.eqb_refl; auto].
      destruct ℓ; auto; contradiction. }
    rewrite C. f_equal. rewrite su_su_st. eapply (su_ext_st _ _ _ 0 0 0); [exact Hm|].
    intros k [i|y] Hy; simpl in *; auto.
    unfold sub, ξ'. destruct Hy as [->| ->]; simpl; [|rewrite Nat.eqb_refl; auto].
    destruct ℓ; auto; contradiction.
  - apply wf_linkb; simpl; unfold P; auto. exists e. reflexivity.
Qed.
