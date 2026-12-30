(** * Linking keeps well-formed values

    This file proves that the names in the result of linking are names of the
    inputs. The later files use it to select fresh anchors.

    ** Main definitions

    - [trall]: a property of each guard, each scrutinee and each leaf of a
      trace.
    - [wft Q PA t]: the spine of [t] is well formed with the names [Q], and
      each leaf of [t] satisfies [PA].

    ** Main results

    - [wf_linkb], [wf_linkv]: linking keeps well-formed values.
    - [wf_denote]: the only name in a denotation is the dead anchor. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names.
Import ListNotations.

(** ** Properties of the values of a trace *)

(** Each guard satisfies [PG], each scrutinee satisfies [PS], and each leaf
    satisfies [PA]. *)
Fixpoint trall {G S A} (PG : G → Prop) (PS : S → Prop) (PA : A → Prop) (t : tree G S A) :
  Prop :=
  match t with
  | Bot => True | Ret a => PA a | Guard u t => PG u ∧ trall PG PS PA t
  | Match s bs => PS s ∧ fold_right (fun b P => trall PG PS PA (snd b) ∧ P) True bs
  end.

(** The same property for a list of branches. *)
Notation trall_brs PG PS PA bs :=
  (fold_right (fun (b : cstr * nat * tree _ _ _) P => trall PG PS PA (snd b) ∧ P) True
  bs).

(** The property of a trace after [bind]. *)
Lemma trall_bind {G S A B} PG PS (PA : A → Prop) (PB : B → Prop) (k : A → tree G S B)
  (Hk : ∀ a, PA a → trall PG PS PB (k a)) :
  (∀ t, trall PG PS PA t → trall PG PS PB (bind t k)) ∧
  (∀ bs, trall_brs PG PS PA bs →
    trall_brs PG PS PB (map (fun b => (fst b, bind (snd b) k)) bs)).
Proof. apply tree_mutind; simpl; intros; sp; auto. Qed.
(** The property of a trace after [tmap]. *)
Lemma trall_tmap {G S A B} (PG PG' : G → Prop) (PS PS' : S → Prop) (PA : A → Prop)
  (PB : B → Prop) g gs (h : A → B)
  (Hg : ∀ u, PG u → PG' (g u)) (Hs : ∀ s, PS s → PS' (gs s)) (Hh : ∀ a, PA a → PB (h a)) :
  (∀ t, trall PG PS PA t → trall PG' PS' PB (tmap g gs h t)) ∧
  (∀ bs, trall_brs PG PS PA bs →
    trall_brs PG' PS' PB (map (fun b => (fst b, tmap g gs h (snd b))) bs)).
Proof. apply tree_mutind; simpl; intros; sp; auto. Qed.
(** A trace with a well-formed spine. *)
Notation wft Q := (trall (wf_vl Q 0) (wf_shdw Q 0)).

(** A leaf with a well-formed value and a well-formed state. *)
Definition pw (Q : loc → Prop) (p : vl * st) : Prop := wf_vl Q 0 (fst p) ∧
  wf_st Q 0 (snd p).

(** [bind] keeps a trace well formed. *)
Lemma wft_bind {A B} Q (PA : A → Prop) (PB : B → Prop) (t : trace A) k :
  wft Q PA t → (∀ a, PA a → wft Q PB (k a)) → wft Q PB (bind t k).
Proof. intros H Hk. apply (proj1 (trall_bind _ _ PA PB k Hk)); auto. Qed.
(** [demand] keeps a trace well formed. *)
Lemma wft_demand {A} Q (PA : A → Prop) v (t : trace A) : wf_vl Q 0 v → wft Q PA t →
  wft Q PA (demand v t).
Proof. unfold demand. destruct (isopen v); simpl; auto. Qed.
(** [oret] gives a well-formed trace. *)
Lemma wft_oret {A} Q (PA : A → Prop) (o : option A) : (∀ a, o = Some a → PA a) →
  wft Q PA (@oret vl shdw A o).
Proof. destruct o; simpl; auto. Qed.
(** [killg] removes the name [ℓ] from the spine. *)
Lemma wft_killg {A} Q ℓ (PA : A → Prop) (t : trace A) : Q 0 →
  wft (fun x => Q x ∨ x = ℓ) PA t → wft Q PA (killg ℓ t).
Proof.
  intros H0.
  apply trall_tmap; auto; intros u Hu;
    [eapply (wf_su_vl _ _ _ 0 0 0)|eapply (wf_su_shdw _ _ _ 0 0 0)]; eauto;
    intros k [i|x] Ha; simpl in *; auto; unfold kap; beq; auto; destruct Ha; auto;
      contradiction.
Qed.

(** ** The end of a turn *)

(** The state in which a computation stops is well formed. *)
Lemma wf_stop_st Q c : wf_comp Q 0 c → wf_st Q 0 (stop_st c).
Proof. destruct c; simpl; auto. Qed.
(** The outcome of a leaf is well formed. *)
Lemma wf_leaf_of Q p : pw Q p → pw Q (leaf_of p).
Proof.
  destruct p as [v m]. intros [Hv Hm]. simpl in Hv, Hm.
  destruct v as [|[c| | | | |]| | |]; try (split; simpl; auto; fail).
  destruct m as [|c'| | | | |]; try (split; simpl; auto; fail). simpl in *. split; simpl.
  - destruct (at_stop c); simpl; auto.
  - destruct (at_stop c'); [apply wf_stop_st|]; auto.
Qed.
(** [cut] keeps a trace well formed. *)
Lemma wft_cut {B} Q (PB : B → Prop) (fd : vl * st → B) (fs : st → B)
  (Hd : ∀ p, pw Q p → PB (fd p)) (Hs : ∀ m, wf_st Q 0 m → PB (fs m)) :
  (∀ t, wft Q (pw Q) t → wft Q PB (cut fd fs t)) ∧
  (∀ bs, trall_brs (wf_vl Q 0) (wf_shdw Q 0) (pw Q) bs →
    trall_brs (wf_vl Q 0) (wf_shdw Q 0) PB
      (map (fun b => (fst b, cut fd fs (snd b))) bs)).
Proof.
  apply tree_mutind; try (simpl; intros; sp; auto; fail).
  intros u t IH [H1 H2]. cbn [cut].
  destruct u as [|[c| | | | |]| | |]; try (split; auto; fail).
  pose proof (wf_stop_st Q c H1). destruct (at_stop c); simpl; auto.
Qed.

(** ** Open, close, unroll *)

(** A weak value without open indices is well formed at each depth. *)
Lemma wf_lift_wvl Q w k : wf_wvl Q 0 w → wf_wvl Q k w.
Proof.
  intros H.
  exact (proj1 (proj2 (proj2 (proj2 (wf_mono_all Q Q (fun _ x => x))))) w 0 k H
    (Nat.le_0_l k)).
Qed.

(** The unrolling of a well-formed value is well formed. *)
Lemma wf_unroll Q v : wf_vl Q 1 v → wf_vl Q 0 (unroll v).
Proof.
  intros H. eapply (wf_su_vl Q Q (un v) 1 0 0); eauto.
  intros k [i|ℓ] Ha; simpl in *; auto.
  rewrite !Nat.add_0_r. beq; simpl; [|lia].
  exact (proj1 (proj2 (proj2 (proj2 (proj2 (wf_mono_all Q Q (fun _ x => x)))))) v 1 (S k)
    H ltac:(lia)).
Qed.

(** An opened value has 1 more name. *)
Lemma wf_open Q ℓ v : wf_vl Q 1 v → wf_vl (fun x => Q x ∨ x = ℓ) 0 (su_vl (op ℓ) 0 v).
Proof.
  intros H. eapply (wf_su_vl Q _ _ 1 0 0); eauto. intros k [i|x] Ha; simpl in *; auto.
  beq; simpl; auto. lia.
Qed.

(** A closed value has 1 name less. *)
Lemma wf_close Q ℓ v : wf_vl (fun x => Q x ∨ x = ℓ) 0 v → wf_vl Q 1 (su_vl (cl ℓ) 0 v).
Proof.
  intros H. eapply (wf_su_vl _ _ _ 0 1 0); eauto. intros k [i|x] Ha; simpl in *; [lia|].
  beq; simpl; [lia|]. destruct Ha; auto; contradiction.
Qed.

(** The replacement of a name removes this name from a state. *)
Lemma wf_sub Q ℓ w m : wf_st (fun x => Q x ∨ x = ℓ) 0 m → wf_wvl Q 0 w →
  wf_st Q 0 (su_st (nm (sub ℓ w)) 0 m).
Proof.
  intros H Hw. eapply (wf_su_st _ _ _ 0 0 0); eauto. intros k [i|x] Ha; simpl in *; auto.
  unfold sub. beq; simpl; [apply wf_lift_wvl; auto|].
  destruct Ha; auto; contradiction.
Qed.

(** ** Environments and states *)

(** The value of a variable is well formed. *)
Lemma wf_read Q x σ v : wf_nv Q 0 σ → read x σ = Some v → wf_vl Q 0 v.
Proof.
  revert v. induction σ using nv_ind1; simpl; try discriminate.
  - intros v H [= <-]. simpl. auto.
  - intros v [Hw Hσ]. destruct (String.eqb x x0); auto.
    destruct w; simpl in *; intros [= <-]; auto. apply wf_unroll; auto.
Qed.

(** A field is well formed. *)
Lemma wf_nth Q i vs v : wf_vls Q 0 vs → vnth i vs = Some v → wf_vl Q 0 v.
Proof.
  revert i.
  induction vs using vls_ind1; intros [|i]; simpl; try discriminate; intros [];
    [intros [= <-]; auto|eauto].
Qed.

(** An environment with pattern variables is well formed. *)
Lemma wf_bindV Q xs vs σ : wf_vls Q 0 vs → wf_nv Q 0 σ → wf_nv Q 0 (bindV xs vs σ).
Proof. revert vs. induction xs; intros [|v vs]; simpl; auto. intros [] ?. auto. Qed.
(** An environment with the fields of a shadow is well formed. *)
Lemma wf_bindD Q xs s c i σ : wf_shdw Q 0 s → wf_nv Q 0 σ → wf_nv Q 0 (bindD xs s c i σ).
Proof. revert i. induction xs; simpl; auto. Qed.
(** The address of an allocation is well formed. *)
Lemma wf_new_at Q m k : wf_st Q 0 m → wf_vl Q 0 (new_at m k).
Proof. revert k. induction m using st_ind1; simpl; intros; sp; auto. Qed.
(** The answer of a choice is well formed. *)
Lemma wf_pick_at Q m k : wf_st Q 0 m → wf_vl Q 0 (pick_at m k).
Proof. revert k. induction m using st_ind1; simpl; intros; sp; auto. Qed.
(** A well-formed answer of [look]. *)
Definition wf_ans Q (r : ans) : Prop :=
  match r with
  | Known v => wf_vl Q 0 v | Wait s => wf_shdw Q 0 s | Wrong => True
  end.

(** The answer to a read of a cell is well formed. *)
Lemma wf_look Q m a : wf_st Q 0 m → wf_vl Q 0 a → wf_ans Q (look m a).
Proof.
  intros Hm Ha. assert (wf_ans Q (walk m a)) as H; [|destruct a; simpl in *; auto].
  induction m using st_ind1; simpl in Hm |- *; sp; auto; destruct (acmp a _) as [[]|];
    simpl; auto.
Qed.

(** The state at the end of the next yield is well formed. *)
Lemma wf_next Q m m1 : wf_st Q 0 m → next m = Some m1 → wf_st Q 0 m1.
Proof.
  induction m using st_ind1; simpl; try discriminate; intros H E; sp; auto. congruence.
Qed.

(** The value and the state after a yield are well formed. *)
Lemma wf_resume Q m : wf_st Q 0 m → pw Q (resume m).
Proof.
  intros H. unfold resume, pw. destruct (next m) eqn:E; simpl; auto. split; auto.
  eapply wf_next; eauto.
Qed.

(** ** Linking *)
Section link.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl)
    (Q : loc → Prop) (Q0 : Q 0) (σ0 : nv) (m0 : st).
  Context (Hen : ∀ Q σ m b, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → good b →
    wft Q (pw Q) (en σ m b)).
  Context (Hlk : ∀ Q σ m v, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → wf_vl Q 0 v →
    wft Q (wf_vl Q 0) (lk σ m v)).
  Context (Hσ : wf_nv Q 0 σ0) (Hm : wf_st Q 0 m0).
  (** The operations on values keep well-formed values. *)
  Lemma wf_ap f a m : wf_vl Q 0 f → wf_vl Q 0 a → wf_st Q 0 m →
    wft Q (pw Q) (ap en f a m).
  Proof.
    destruct f; simpl; auto. - unfold pw; simpl; auto 6. - intros [] ? ?.
    apply Hen; simpl; auto.
  Qed.
  Lemma wf_rd x v : wf_vl Q 0 v → wft Q (wf_vl Q 0) (rd x v).
  Proof.
    destruct v; simpl; auto. intros H. apply wft_oret. intros v. apply wf_read. auto.
  Qed.
  Lemma wf_ds c i v : wf_vl Q 0 v → wft Q (wf_vl Q 0) (ds c i v).
  Proof.
    destruct v; simpl; auto. intros H. destruct (String.eqb _ _); simpl; auto.
    apply wft_oret. intros v. apply wf_nth. auto.
  Qed.
  Lemma wf_dr m a : wf_st Q 0 m → wf_vl Q 0 a → wft Q (wf_vl Q 0) (dr m a).
  Proof.
    intros H1 H2. unfold dr. pose proof (wf_look Q m a H1 H2).
    destruct (look m a); simpl in *; auto.
  Qed.

  (** Linking keeps a value of each type well formed. *)
  Lemma wf_link_all :
    all7 (fun X => wf_comp Q 0 X → wft Q (pw Q) (link_comp en lk σ0 m0 X))
      (fun X => wf_shdw Q 0 X → wft Q (wf_vl Q 0) (link_shdw en lk σ0 m0 X))
      (fun X => wf_nv Q 0 X → wft Q (wf_nv Q 0) (link_nv en lk σ0 m0 X))
        (fun X => wf_wvl Q 0 X → wft Q (wf_wvl Q 0) (link_wvl en lk σ0 m0 X))
      (fun X => wf_vl Q 0 X → wft Q (wf_vl Q 0) (link_vl en lk σ0 m0 X))
        (fun X => wf_vls Q 0 X → wft Q (wf_vls Q 0) (link_vls en lk σ0 m0 X))
      (fun X => wf_st Q 0 X → wft Q (wf_st Q 0) (link_st en lk σ0 m0 X)).
  Proof.
    (** Use [wft_bind] for each part of a value. *)
    Ltac bs := repeat (eapply wft_bind; [eauto; fail|intros; cbv beta in *]).
    apply dom_mutind; simpl; intros; sp; auto; try (bs; simpl; auto; fail).
    - unfold pw. simpl. auto.
    - bs. apply wf_ap; auto.
    - bs. apply wf_resume; auto.
    - apply wft_cut; auto; [apply wf_leaf_of|]. intros m Hm'. split; simpl; auto.
    - eapply wft_bind; [eauto|]. intros [? ?] []. auto.
    - bs. apply wf_rd; auto.
    - bs. apply wf_ds; auto.
    - bs. apply wf_dr; auto.
    - eapply wft_bind; [eauto|]. intros [? ?] []. apply wf_new_at; auto.
    - eapply wft_bind; [eauto|]. intros [? ?] []. apply wf_pick_at; auto.
    - bs. destruct a; simpl in *; auto.
    - eapply wft_bind.
      + apply wft_killg; auto.
        apply Hlk; [auto|eapply wf_mono_nv; eauto|eapply wf_mono_st; eauto|apply wf_open;
          auto].
      + intros v' Hv'. simpl. apply wf_close, Hv'.
    - eapply wft_bind; [eauto|]. intros [? ?] []. auto.
  Qed.

  (** A selected branch is well formed. *)
  Lemma wf_sel {A} (PA : A → Prop) c n (bs : brs vl shdw A) : trall_brs (wf_vl Q 0)
    (wf_shdw Q 0) PA bs → wft Q PA (sel c n bs).
  Proof.
    induction bs as [|[[c' n'] t] bs IH]; simpl; auto. intros []. destruct (_ && _); auto.
  Qed.

  (** The selection of a branch keeps a trace well formed. *)
  Lemma wf_branch {A} (PA : A → Prop) v (bs : brs vl shdw A) : wf_vl Q 0 v →
    trall_brs (wf_vl Q 0) (wf_shdw Q 0) PA bs → wft Q PA (branch v bs).
  Proof. destruct v; simpl; auto. intros. apply wf_sel; auto. Qed.
  (** Linking keeps a trace well formed, when the function for the leaves does. *)
  Lemma wf_link_tree {A B} (PA : A → Prop) (PB : B → Prop) (lf : A → trace B)
    (Hf : ∀ a, PA a → wft Q PB (lf a)) :
    (∀ t, wft Q PA t → wft Q PB (link_tree en lk σ0 m0 lf t)) ∧
    (∀ bs, trall_brs (wf_vl Q 0) (wf_shdw Q 0) PA bs →
      trall_brs (wf_vl Q 0) (wf_shdw Q 0) PB
      (map (fun b => (fst b, link_tree en lk σ0 m0 lf (snd b))) bs)).
  Proof.
    apply tree_mutind; simpl; auto.
    - intros u t IH [Hu Ht]. eapply wft_bind; [apply wf_link_all; exact Hu|]. intros.
      apply wft_demand; auto.
    - intros s bs IH [Hs Hb]. eapply wft_bind; [apply wf_link_all; exact Hs|]. intros.
      apply wf_branch; auto.
    - intros c n t bs IH1 IH2 []. auto.
  Qed.
  Lemma wf_link_tr t : wft Q (pw Q) t → wft Q (pw Q) (link_tr en lk σ0 m0 t).
  Proof.
    apply wf_link_tree. intros [v m] [Hv Hm'].
    eapply wft_bind; [apply wf_link_all; exact Hv|]. intros v' ?.
    eapply wft_bind; [apply wf_link_all; exact Hm'|]. intros. simpl. unfold pw. auto.
  Qed.
End link.

(** ** Fuel *)

(** The statement of the main result for [linkb]. *)
Definition wf_en n : Prop := ∀ Q σ m b, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → good b →
  wft Q (pw Q) (linkb n σ m b).

(** The statement of the main result for [linkv]. *)
Definition wf_lk n : Prop := ∀ Q σ m v, Q 0 → wf_nv Q 0 σ → wf_st Q 0 m → wf_vl Q 0 v →
  wft Q (wf_vl Q 0) (linkv n σ m v).

(** A denotation is a good body. *)
Lemma good_den e : good (fun n => denote n e).
Proof. exists e. reflexivity. Qed.
Global Hint Resolve good_den : core.
Section den.
  Context (n : nat) (Hen : wf_en n) (Q : loc → Prop) (Q0 : Q 0).
  (** The application of a function in a denotation is well formed. *)
  Lemma wf_app f a m : wf_vl Q 0 f → wf_vl Q 0 a → wf_st Q 0 m →
    wft Q (pw Q) (app n f a m).
  Proof.
    intros. unfold app. eapply wft_bind; [apply (wf_ap (linkb n) Q Q0); auto|].
    intros [v m'] []. destruct f; simpl; unfold pw; auto.
    apply wft_demand; simpl; auto.
  Qed.

  (** Each denotation is well formed. *)
  Lemma wf_denote_all : (∀ e, wft Q (pw Q) (denote n e)) ∧
    (∀ es m, wf_st Q 0 m → wft Q (fun p => wf_vls Q 0 (fst p) ∧ wf_st Q 0 (snd p))
      (denote_list n es m)) ∧
    (∀ bs, (∀ c vs m, wf_vls Q 0 vs → wf_st Q 0 m →
      wft Q (pw Q) (denote_sel n c vs m bs)) ∧
           (∀ s m, wf_shdw Q 0 s → wf_st Q 0 m →
             trall_brs (wf_vl Q 0) (wf_shdw Q 0) (pw Q) (denote_brs n s m bs))).
  Proof.
    apply tm_mutind; simpl; auto; try (unfold pw; simpl; auto; fail).
    - intros e1 IH1 e2 IH2. eapply wft_bind; [exact IH1|]. intros [f m1] [].
      eapply wft_bind; [apply Hen; simpl; auto|]. intros [a m2] []. apply wf_app; auto.
    - intros e1 IH1 e2 IH2. eapply wft_bind; [exact IH1|]. intros [v m1] [Hv Hm].
      eapply wft_bind.
      + apply wft_oret with (PA := wf_nv Q 0).
        destruct v; simpl in *; intros ? [= <-]; auto.
      + intros σ Hσ. apply wft_demand; auto.
    - intros x e1 IH1 e2 IH2. eapply wft_bind.
      + apply wft_killg; auto. apply (Hen (fun x => Q x ∨ x = 1)); simpl; auto.
      + intros [v1 m1] [Hv Hm]. simpl in *. pose proof (wf_close _ _ _ Hv) as Hu.
        eapply wft_bind.
        * apply Hen; simpl; auto. apply wf_sub; auto.
        * intros [v2 m2] [Hv2 Hm2]. eapply wft_bind.
          -- apply wft_oret with (PA := wf_nv Q 0).
             destruct v2; simpl in *; intros ? [= <-]; auto.
          -- intros σ Hσ. apply wft_demand; auto. unfold pw. simpl. auto.
    - intros c es IH. eapply wft_bind; [apply IH; simpl; auto|]. intros [vs m] [].
      unfold pw. simpl. auto.
    - intros e IH bs [IH1 IH2]. eapply wft_bind; [exact IH|]. intros [v m] [Hv Hm].
      simpl in *. destruct v; simpl; auto.
    - intros e IH. eapply wft_bind; [exact IH|]. intros [v m] []. unfold pw. simpl in *.
      split; auto. apply wf_new_at; auto.
    - intros e IH. eapply wft_bind; [exact IH|]. intros [a m] []. simpl in *.
      eapply wft_bind; [apply (wf_dr Q); auto|]. intros v Hv.
      destruct (look m a); try apply wft_demand; unfold pw; simpl; auto.
    - intros e1 IH1 e2 IH2. eapply wft_bind; [exact IH1|]. intros [a m1] []. simpl in *.
      eapply wft_bind; [apply Hen; simpl; auto|]. intros [v m] []. simpl in *.
      eapply wft_bind; [apply (wf_dr Q); auto|]. intros v' Hv'.
      destruct (look m a); try apply wft_demand; unfold pw; simpl; auto.
    - intros e IH. eapply wft_bind; [exact IH|]. intros [v m] []. unfold pw. simpl in *.
      auto.
    - intros e IH es IHs m Hm. eapply wft_bind; [apply Hen; simpl; auto|].
      intros [v m1] []. eapply wft_bind; [apply IHs; auto|]. intros [vs m2] []. simpl.
      auto.
    - intros c xs e IH bs [IH1 IH2]. split.
      + intros c' vs m Hvs Hm. destruct (_ && _); auto. apply Hen; auto.
        apply wf_bindV; simpl; auto.
      + intros s m Hs Hm. split; auto. apply Hen; auto. apply wf_bindD; simpl; auto.
  Qed.
End den.

(** Linking keeps well-formed values at each fuel. *)
Lemma wf_fuel n : wf_en n ∧ wf_lk n.
Proof.
  induction n as [|n [IH1 IH2]];
    [split; intros ? ? ? ? ? ? ? ?; rewrite ?linkb_0, ?linkv_0; exact I|]. split.
  - intros Q σ m b Q0 Hσ Hm [e ->]. rewrite linkb_S. apply wf_link_tr; auto.
    apply wf_denote_all; auto.
  - intros Q σ m v Q0 Hσ Hm Hv. rewrite linkv_S. apply wf_link_all; auto.
Qed.

(** Linking into a body gives a well-formed trace. *)
Lemma wf_linkb n : wf_en n. Proof. apply wf_fuel. Qed.

(** Linking into a value gives a well-formed trace. *)
Lemma wf_linkv n : wf_lk n. Proof. apply wf_fuel. Qed.

(** A denotation is well formed for each set of names that holds the dead
    anchor. *)
Lemma wf_denote n e Q : Q 0 → wft Q (pw Q) (denote n e).
Proof. intros. apply wf_denote_all; auto. apply wf_linkb. Qed.
