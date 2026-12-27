(** * A change of the names in the interpreter

    This file proves that an injective change of the variable names does not change a
    run of the interpreter. A change of the labels is a change of the parameter names.
    So a relabelled module has the runs of the module.

    ** Main definitions

    - [rn_tm f], [rn_vl f], [rn_env f], [rn_st f]: apply the function [f] to each
      variable name of a term, a value, an environment and a state.

    ** Main results

    - [ev_rename]: the term with changed names has the result with changed names.
    - [er_rl]: a change of the labels is a change of the names of the parameters.
    - [ev_relabel]: the relabelled term has the result of the term, with the names
      changed. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Reference Interp.
From Analysis Require Import Label Table Shift.
Import ListNotations.

Section rename.
  Context (f : var → var).
  (** Change the names of a term, of a value and of a state. *)
  Fixpoint rn_tm (e : tm) : tm :=
    match e with
    | Var x => Var (f x) | Fn x e => Fn (f x) (rn_tm e) | App e1 e2 =>
      App (rn_tm e1) (rn_tm e2)
    | Link e1 e2 => Link (rn_tm e1) (rn_tm e2) | Mt => Mt
    | Bind x e1 e2 => Bind (f x) (rn_tm e1) (rn_tm e2) | Cstr c es => Cstr c (rn_tms es)
    | Case e bs => Case (rn_tm e) (rn_brs bs) | Ref e => Ref (rn_tm e) | Get e =>
      Get (rn_tm e)
    | Put e1 e2 => Put (rn_tm e1) (rn_tm e2) | Flip => Flip | Fork e => Fork (rn_tm e)
    | Yield => Yield
    end
  with rn_tms (es : tms) := match es with tnil => tnil | tcons e es =>
    tcons (rn_tm e) (rn_tms es) end
  with rn_brs (bs : branches) :=
    match bs with
    | brnil => brnil | brcons c xs e bs => brcons c (map f xs) (rn_tm e) (rn_brs bs)
    end.
  (** Change the names of a value. *)
  Fixpoint rn_vl (v : rvl) : rvl :=
    match v with
    | r_exp ρ => r_exp (rn_env ρ) | r_clos x e ρ => r_clos (f x) (rn_tm e) (rn_env ρ)
    | r_cstr c vs => r_cstr c (rn_vls vs) | r_ad k => r_ad k
    end
  with rn_env ρ := match ρ with rnil => rnil | rcons x w ρ =>
    rcons (f x) (rn_w w) (rn_env ρ) end
  with rn_w w := match w with rw_v v => rw_v (rn_vl v) | rw_mu v => rw_mu (rn_vl v)
    | rw_an a => rw_an a end
  with rn_vls vs := match vs with rvnil => rvnil | rvcons v vs =>
    rvcons (rn_vl v) (rn_vls vs) end.
  (** Change the names of a state and of an outcome. *)
  Fixpoint rn_st (μ : rst) : rst :=
    match μ with
    | mk cs n ω fs μ1 => mk (map rn_vl cs) n ω (map rn_vl fs)
        match μ1 with Some μ1 => Some (rn_st μ1) | None => None end
    end.
  Definition rn_out {A} (g : A → A) (o : out A) : out A :=
    match o with Done a μ => Done (g a) (rn_st μ) | Stop μ => Stop (rn_st μ) end.

  (** The change of the names commutes with the replacement of anchors. *)
  Lemma n_su g h (H : ∀ k a, rn_w (g k a) = h k a) :
    (∀ v k, rn_vl (rsu g k v) = rsu h k (rn_vl v)) ∧
      (∀ ρ k, rn_env (rsu_env g k ρ) = rsu_env h k (rn_env ρ)) ∧
    (∀ w k, rn_w (rsu_w g k w) = rsu_w h k (rn_w w)) ∧
    (∀ vs k, rn_vls (rsu_vls g k vs) = rsu_vls h k (rn_vls vs)).
  Proof. apply rvl_mutind; simpl; intros; f_equal; auto. Qed.
  Lemma nm_su g h (H : ∀ k a, rn_w (g k a) = h k a) : ∀ μ, rn_st (rsu_st g μ) = rsu_st h
    (rn_st μ).
  Proof.
    fix IH 1. intros [cs n ω fs μ1]. simpl. f_equal.
    - rewrite !map_map. apply map_ext. intros v. apply (n_su g h H).
    - rewrite !map_map. apply map_ext. intros v. apply (n_su g h H).
    - destruct μ1 as [μ1|]; [f_equal; apply IH|reflexivity].
  Qed.
  (** The change of the names commutes with the 4 replacements of the interpreter. *)
  Lemma n_cl ℓ k a : rn_w (rcl ℓ k a) = rcl ℓ k a.
  Proof. destruct a; simpl; auto. destruct (Nat.eqb _ _); auto. Qed.
  Lemma n_un v k a : rn_w (run_ v k a) = run_ (rn_vl v) k a.
  Proof. destruct a; simpl; auto. destruct (Nat.eqb _ _); auto. Qed.
  Lemma n_sub ℓ w k a : rn_w (rnm (rsub ℓ w) k a) = rnm (rsub ℓ (rn_w w)) k a.
  Proof. destruct a; simpl; auto. unfold rsub. destruct (Nat.eqb _ _); auto. Qed.
  Lemma n_rn ξ k a : rn_w (rnm (rrn ξ) k a) = rnm (rrn ξ) k a.
  Proof. destruct a; reflexivity. Qed.
  (** The change of the names keeps the largest anchor. *)
  Lemma n_sup : (∀ v, rsup (rn_vl v) = rsup v) ∧ (∀ ρ, rsup_env (rn_env ρ) = rsup_env ρ) ∧
    (∀ w, rsup_w (rn_w w) = rsup_w w) ∧ (∀ vs, rsup_vls (rn_vls vs) = rsup_vls vs).
  Proof. apply rvl_mutind; simpl; intros; auto. Qed.
  Lemma n_sup_st : ∀ μ, rsup_st (rn_st μ) = rsup_st μ.
  Proof.
    fix IH 1. intros [cs n ω fs μ1]. simpl.
    assert (∀ l, rsup_l (map rn_vl l) = rsup_l l) as K.
    { intros l. induction l as [|v l IHl]; simpl; auto. rewrite IHl, (proj1 n_sup). auto.
    }
    rewrite !K. destruct μ1 as [μ1|]; [rewrite IH|]; reflexivity.
  Qed.
  (** So the interpreter selects the same anchor. *)
  Lemma n_fresh ρ μ : rfresh (rn_env ρ) (rn_st μ) = rfresh ρ μ.
  Proof. unfold rfresh. rewrite n_sup_st, (proj1 (proj2 n_sup)). reflexivity. Qed.
  (** The change of the names commutes with the operations on states, lists and
      branches. *)
  Lemma n_cells μ : cells (rn_st μ) = map rn_vl (cells μ).
  Proof. destruct μ. reflexivity. Qed.
  Lemma n_nx μ : nx (rn_st μ) = option_map rn_st (nx μ).
  Proof. destruct μ. reflexivity. Qed.
  Lemma n_len vs : rlen (rn_vls vs) = rlen vs. Proof. induction vs; simpl; auto. Qed.
  Lemma n_bindV xs : ∀ vs ρ, rn_env (rbindV xs vs ρ) = rbindV (map f xs) (rn_vls vs)
    (rn_env ρ).
  Proof. induction xs; intros [|v vs] ρ; simpl; f_equal; auto. Qed.
  Lemma n_sel c n bs : rsel c n (rn_brs bs) = option_map
    (fun p => (map f (fst p), rn_tm (snd p)))
    (rsel c n bs).
  Proof. induction bs; simpl; auto. rewrite length_map. destruct (_ && _); auto. Qed.
  Lemma n_upd (l : list rvl) : ∀ k v, map rn_vl (upd l k v) = upd (map rn_vl l) k
    (rn_vl v).
  Proof. induction l; intros [|k] v; simpl; f_equal; auto. Qed.

  Context (Inj : ∀ x y, f x = f y → x = y).
  (** A read needs an injective change of the names. *)
  Lemma n_read x ρ : rread (f x) (rn_env ρ) = option_map rn_vl (rread x ρ).
  Proof.
    induction ρ as [|y w ρ IH]; simpl; auto.
    destruct (String.eqb_spec x y) as [<-|N]; [rewrite String.eqb_refl|].
    2:{ destruct (String.eqb_spec (f x) (f y)) as [E|E]; [destruct N; auto|exact IH]. }
    destruct w; simpl; auto. unfold runroll. f_equal. symmetry. apply n_su.
    intros. apply n_un.
  Qed.
  (** The same fact for a list of terms. *)
  Lemma n_evs g h es :
    (∀ e μ, h (rn_tm e) (rn_st μ) = option_map (rn_out rn_vl) (g e μ)) → ∀ μ,
    evs h (rn_tms es) (rn_st μ) = option_map (rn_out rn_vls) (evs g es μ).
  Proof.
    intros H. induction es as [|e es IH]; intros μ; simpl; auto. rewrite H.
    destruct (g e μ) as [[v μ1|μ1]|]; simpl; auto. rewrite IH.
    destruct (evs g es μ1) as [[vs μ2|μ2]|]; reflexivity.
  Qed.
  (** The interpreter commutes with the change of the names. *)
  Theorem ev_rename k : ∀ e ρ μ, ev k (rn_tm e) (rn_env ρ) (rn_st μ) = option_map
    (rn_out rn_vl) (ev k e ρ μ).
  Proof.
    induction k as [|k IH]; auto. intros e ρ μ.
    (** Evaluate a subterm in the 2 runs. *)
    Ltac go IH := rewrite IH; match goal with |- context [ev ?k ?e ?ρ ?μ] =>
      destruct (ev k e ρ μ) as [[? ?|?]|]; simpl; auto end.
    destruct e; cbn [rn_tm ev].
    - rewrite n_read. destruct (rread x ρ); reflexivity.
    - reflexivity.
    - go IH. go IH. destruct a; simpl; auto. apply (IH _ (rcons x (rw_v a0) ρ0)).
    - go IH. destruct a; simpl; auto.
    - reflexivity.
    - cbv zeta. rewrite n_fresh. rewrite (IH _ (rcons x (rw_an (F (rfresh ρ μ))) ρ)).
      destruct (ev k e1 _ μ) as [[v μ1|μ1]|]; simpl; auto.
      2:{ do 2 f_equal. symmetry. apply nm_su. intros. apply n_rn. }
      set (i := rfresh ρ μ).
      assert (rw_mu (rsu (rcl i) 0 (rn_vl v)) = rn_w (rw_mu (rsu (rcl i) 0 v))) as ->.
      { simpl. f_equal. symmetry. apply n_su. intros. apply n_cl. }
      set (u := rw_mu (rsu (rcl i) 0 v)).
      assert (rsu_st (rnm (rsub i (rn_w u))) (rn_st μ1) = rn_st
        (rsu_st (rnm (rsub i u)) μ1)) as ->.
      { symmetry. apply nm_su. intros. apply n_sub. }
      rewrite (IH _ (rcons x u ρ)). destruct (ev k e2 _ _) as [[v2 μ2|μ2]|]; simpl; auto.
      destruct v2; reflexivity.
    - rewrite (n_evs (fun e μ => ev k e ρ μ)) by auto.
      destruct (evs _ es μ) as [[vs μ1|μ1]|]; reflexivity.
    - go IH. destruct a; simpl; auto. rewrite n_len, n_sel.
      destruct (rsel c (rlen vs) bs) as [[xs b]|]; simpl; auto. rewrite <- n_bindV. auto.
    - go IH. rewrite n_cells, length_map. do 2 f_equal. destruct μ0. unfold ralloc. simpl.
      rewrite map_app. reflexivity.
    - go IH. destruct a; simpl; auto. rewrite n_cells, nth_error_map.
      destruct (nth_error (cells μ0) k0); reflexivity.
    - go IH. go IH. destruct a; simpl; auto. rewrite n_cells, nth_error_map.
      destruct (nth_error (cells μ1) k0); simpl; auto. do 2 f_equal. destruct μ1.
      unfold rupd. simpl. rewrite n_upd. reflexivity.
    - destruct μ. simpl. destruct (orc cnt); reflexivity.
    - go IH. do 2 f_equal. destruct μ0. unfold rfork. simpl. rewrite map_app. reflexivity.
    - rewrite n_nx. destruct (nx μ); reflexivity.
  Qed.
End rename.

(** The change of the labels is a change of the names of the parameters. *)
Lemma er_rl s : (∀ e, er (rl s e) = rn_tm (rv s) (er e)) ∧
  (∀ es, ers (rls s es) = rn_tms (rv s) (ers es)) ∧
    (∀ bs, erb (rlb s bs) = rn_brs (rv s) (erb bs)).
Proof. apply ltm_mutind; simpl; intros; f_equal; auto. symmetry. apply rv_par. Qed.
(** A change of the labels does not change a run. *)
Theorem ev_relabel s (Inj : ∀ i j, s i = s j → i = j) k e ρ μ :
  ev k (er (rl s e)) (rn_env (rv s) ρ) (rn_st (rv s) μ) =
    option_map (rn_out (rv s) (rn_vl (rv s))) (ev k (er e) ρ μ).
Proof. rewrite (proj1 (er_rl s)). apply ev_rename. intros x y. apply rv_inj, Inj. Qed.
