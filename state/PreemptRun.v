(** * The simulation of a run by its translation

    This file defines when the result of a run is simulated by the result of the run of
    the translated term. It also has the facts about names, about the terms that the
    translation adds, and about environments.

    ** Main definitions

    - [reach]: the translated run continues its own pauses at once.
    - [sim]: the simulation of a result.
    - [ER]: the relation of environments for the variables that occur in a term.

    ** Main results

    - [sim_bind], [sim_more], [sim_hide]: the simulation of the parts of a run.
    - [wait_run]: a read of a variable in a cell gives its value when the cell is full.
    - [quiet_np]: the translation of a quiet term does not pause.

    ** Notes

    - The translated run has more pauses than the original run. The schedule can give the
      next turn to the same thread. So such a pause does not change the result.
    - Between 2 turns of a thread, a different thread can add cells and can fill its own
      cells. It cannot fill the cells of the first thread. The relation [move] says
      this. *)
From Stdlib Require Import Utf8 String Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Names Interp Resume Schedule.
From State Require Import Preempt PreemptRel.
Import ListNotations.
Local Open Scope string_scope.

(** ** The pauses that only the translation has *)

(** The run [t] gives [u] after some pauses, when each pause continues at once with the
    same state. *)
Inductive reach {A} : res A → res A → Prop :=
  | reach_0 t : reach t t
  | reach_1 μ k t : reach (k μ) t → reach (Pause μ k) t.

(** [reach] is transitive. *)
Lemma reach_trans {A} (t1 t2 t3 : res A) : reach t1 t2 → reach t2 t3 → reach t1 t3.
Proof. induction 1; auto. intros. constructor. auto. Qed.

(** [reach] in the first part of a [rbind]. *)
Lemma reach_ok {A B} (t : res A) (f : A → rst → res B) a μ : reach t (Ok a μ) →
  reach (rbind t f) (f a μ).
Proof.
  remember (Ok a μ) as u eqn:E. induction 1; subst; simpl; constructor; auto.
Qed.

(** The same when the first part pauses. *)
Lemma reach_pause {A B} (t : res A) (f : A → rst → res B) μ k : reach t (Pause μ k) →
  reach (rbind t f) (Pause μ (fun μ => rbind (k μ) f)).
Proof.
  remember (Pause μ k) as u eqn:E. induction 1; subst; simpl; constructor; auto.
Qed.

(** ** The cells that a thread fills *)

(** The cells of [O] are empty. *)
Definition pend (O : list nat) (W : layout) : Prop := ∀ a, In a O → kn W a = Some None.

(** No anchor has a place. This is the relation of anchors for a state that threads
    share. *)
Definition no_anc : loc → loc + nat → Prop := fun _ _ => False.

(** A thread that must fill the cells [O] goes from the layout [W] to [W']. Then it
    must fill the cells [O']. It does not change an empty cell of a different thread. *)
Record move (O : list nat) (W : layout) (O' : list nat) (W' : layout) : Prop := {
  mv_le : wle W W';
  mv_pend : ∀ a, ¬ In a O → kn W a = Some None → kn W' a = Some None;
  mv_dom : ∀ a, kn W' a = None → kn W a = None;
  mv_own : ∀ a, In a O' → In a O ∨ kn W a = None }.

(** [wle] is transitive. *)
Lemma wle_trans W1 W2 W3 : wle W1 W2 → wle W2 W3 → wle W1 W3.
Proof. intros [A1 B1] [A2 B2]. split; auto. Qed.

(** [move] is a preorder. *)
Lemma move_refl O W : move O W O W.
Proof. constructor; auto. apply wle_refl. Qed.
Lemma move_trans O W O1 W1 O2 W2 : move O W O1 W1 → move O1 W1 O2 W2 → move O W O2 W2.
Proof.
  intros [A1 B1 C1 D1] [A2 B2 C2 D2]. constructor; auto.
  - eapply wle_trans; eauto.
  - intros a N E. apply B2; auto. intros I. destruct (D1 a I); congruence.
  - intros a I. destruct (D2 a I) as [I1|E]; auto.
Qed.

(** A thread can forget a cell that it must fill. *)
Lemma move_sub O W O1 W1 O2 : incl O2 O1 → move O W O1 W1 → move O W O2 W1.
Proof. intros I [A1 B1 C1 D1]. constructor; auto. Qed.

(** ** The simulation *)

(** A relation between the results of 2 runs. *)
Definition rel A B := layout → A → rst → B → rst → Prop.

(** The result [t] of the original run is simulated by [t']. When [t] is done, [t'] is
    done after some pauses. When [t] pauses, [t'] pauses with a related state. Then the
    2 runs stay related for each later layout and all related states. A failure of the
    original run says nothing. *)
Fixpoint sim {A B} (Φ : loc → loc + nat → Prop) (R : rel A B) (O0 : list nat) (t : res A)
  (t' : res B) (O : list nat) (W : layout) {struct t} : Prop :=
  match t with
  | Fail => True
  | Ok a μ => ∃ W' b μ', reach t' (Ok b μ') ∧ move O W O0 W' ∧ pend O0 W' ∧ R W' a μ b μ'
  | Pause μ k => ∃ W' O' μ' k', reach t' (Pause μ' k') ∧ move O W O' W' ∧ pend O' W' ∧
      incl O0 O' ∧ St W' Φ μ μ' ∧ rwf_st dead μ' ∧
      ∀ W2 μ2 μ2', wle W' W2 → pend O' W2 → St W2 no_anc μ2 μ2' → rwf_st dead μ2' →
        sim Φ R O0 (k μ2) (k' μ2') O' W2
  end.

(** The simulation can start earlier. *)
Lemma sim_move {A B} Φ (R : rel A B) O0 t t' O W O1 W1 : move O W O1 W1 →
  sim Φ R O0 t t' O1 W1 → sim Φ R O0 t t' O W.
Proof.
  intros M. destruct t; simpl; auto.
  - intros (W' & b & μ' & H1 & H2 & H3). exists W', b, μ'. split; auto. split; auto.
    eapply move_trans; eauto.
  - intros (W' & O' & μ' & k' & H1 & H2 & H3). exists W', O', μ', k'. split; auto.
    split; auto.
    eapply move_trans; eauto.
Qed.

(** The translated run can have more pauses at its start. *)
Lemma sim_reach {A B} Φ (R : rel A B) O0 t t1 t' O W : reach t1 t' →
  sim Φ R O0 t t' O W → sim Φ R O0 t t1 O W.
Proof.
  intros M. destruct t; simpl; auto.
  - intros (W' & b & μ' & H1 & H2). exists W', b, μ'. split; auto. eapply reach_trans;
      eauto.
  - intros (W' & O' & μ' & k' & H1 & H2). exists W', O', μ', k'. split; auto.
    eapply reach_trans; eauto.
Qed.

(** 2 runs that are done. *)
Lemma sim_ok {A B} Φ (R : rel A B) O a μ b μ' W : pend O W → R W a μ b μ' →
  sim Φ R O (Ok a μ) (Ok b μ') O W.
Proof.
  intros P H. exists W, b, μ'. repeat split; auto using reach_0, move_refl;
    apply (move_refl O W).
Qed.

(** The simulation of a [rbind]. *)
Lemma sim_bind {A A' B B'} Φ (R1 : rel A A') (R : rel B B') O0 f f' (t : res A) :
  ∀ t' O W, incl O0 O → sim Φ R1 O0 t t' O W →
  (∀ W' a μ b μ', wle W W' → pend O0 W' → R1 W' a μ b μ' →
    sim Φ R O0 (f a μ) (f' b μ') O0 W') →
  sim Φ R O0 (rbind t f) (rbind t' f') O W.
Proof.
  induction t as [|a μ|μ k IH]; intros t' O W I H F; simpl in H |- *; auto.
  - destruct H as (W' & b & μ' & H1 & H2 & H3 & H4). eapply sim_reach;
      [apply reach_ok, H1|].
    eapply sim_move; [exact H2|]. apply F; auto. apply H2.
  - destruct H as (W' & O' & μ' & k' & H1 & H2 & H3 & I' & H4 & H5 & H6).
    exists W', O', μ', (fun μ => rbind (k' μ) f'). split; [apply reach_pause; auto|].
    repeat (split; auto). intros W2 μ2 μ2' L P S2 D2. apply IH; auto.
    intros W3 a μ3 b μ3' L3. apply F. eapply wle_trans; [apply H2|].
    eapply wle_trans; eauto.
Qed.

(** The translated run does more work [G] after a run. This work has no pause of the
    original run. *)
Lemma sim_more {A A' B'} Φ (R1 : rel A A') (R : rel A B') O0 O1 (G : res A' → res B')
  (HG : ∀ μ k, G (Pause μ k) = Pause μ (fun μ => G (k μ))) (t : res A) :
  ∀ t' O W, incl O1 O0 → sim Φ R1 O0 t t' O W →
  (∀ W' a μ b μ', wle W W' → pend O0 W' → R1 W' a μ b μ' →
    ∃ W2 c μ2, reach (G (Ok b μ')) (Ok c μ2) ∧ move O0 W' O1 W2 ∧ pend O1 W2 ∧
      R W2 a μ c μ2) →
  sim Φ R O1 t (G t') O W.
Proof.
  assert (∀ t1 t2, reach t1 t2 → reach (G t1) (G t2)) as RG.
  { induction 1; [constructor|]. rewrite HG. constructor. auto. }
  induction t as [|a μ|μ k IH]; intros t' O W I H F; simpl in H |- *; auto.
  - destruct H as (W' & b & μ' & H1 & H2 & H3 & H4).
    destruct (F W' a μ b μ' (mv_le _ _ _ _ H2) H3 H4) as (W2 & c & μ2 & G1 & G2 & G3 &
      G4).
    exists W2, c, μ2. split; [eapply reach_trans; [apply RG, H1|exact G1]|].
    split; [eapply move_trans; eauto|]. auto.
  - destruct H as (W' & O' & μ' & k' & H1 & H2 & H3 & I' & H4 & H5 & H6).
    exists W', O', μ', (fun μ => G (k' μ)). split; [rewrite <- HG; apply RG; auto|].
    repeat (split; auto). { intros b Hb. auto. }
    intros W2 μ2 μ2' L P S2 D2. apply IH; auto.
    intros W3 a μ3 b μ3' L3. apply F. eapply wle_trans; [apply H2|].
    eapply wle_trans; eauto.
Qed.

(** The original run hides an anchor. *)
Lemma sim_hide {A B} Φ Φ2 ℓ (R : rel A B) O0 (t : res A) :
  (∀ W μ μ', St W Φ2 μ μ' → rwf_st dead μ' →
    St W Φ (rsu_st (rnm (rrn (kap ℓ))) μ) μ') → ∀ t' O W,
  sim Φ2 R O0 t t' O W → sim Φ R O0 (rhide ℓ t) t' O W.
Proof.
  intros K. induction t as [|a μ|μ k IH]; intros t' O W H; simpl in H |- *; auto.
  destruct H as (W' & O' & μ' & k' & H1 & H2 & H3 & I' & H4 & H5 & H6).
  exists W', O', μ', k'. repeat (split; auto).
Qed.

(** A weaker relation of results. *)
Lemma sim_imp {A B} Φ (R R' : rel A B) O0 (t : res A) : ∀ t' O W, sim Φ R O0 t t' O W →
  (∀ W' a μ b μ', wle W W' → R W' a μ b μ' → R' W' a μ b μ') → sim Φ R' O0 t t' O W.
Proof.
  induction t as [|a μ|μ k IH]; intros t' O W H F; simpl in H |- *; auto.
  - destruct H as (W' & b & μ' & H1 & H2 & H3 & H4). exists W', b, μ'.
    repeat (split; auto). apply F; auto. apply H2.
  - destruct H as (W' & O' & μ' & k' & H1 & H2 & H3 & I' & H4 & H5 & H6).
    exists W', O', μ', k'. repeat (split; auto). intros W2 μ2 μ2' L P S2 D2. eapply IH;
      eauto.
    intros W3 a μ3 b μ3' L3. apply F. eapply wle_trans; [apply H2|]. eapply wle_trans;
      eauto.
Qed.

(** ** Names of variables and of cells *)

(** Induction for terms, lists of terms and branches. *)
Scheme tm_ind' := Induction for tm Sort Prop with tms_ind' := Induction for tms Sort Prop
  with branches_ind' := Induction for branches Sort Prop.

(** The same as 1 fact. *)
Combined Scheme tm_mutind' from tm_ind', tms_ind', branches_ind'.

(** The length of [name n]. *)
Lemma name_len n : String.length (name n) = S n.
Proof. induction n; simpl; auto. Qed.

(** [binds] is membership. *)
Lemma binds_in x xs : binds x xs = true ↔ In x xs.
Proof.
  unfold binds. rewrite existsb_exists. split.
  - intros (y & I & E). apply String.eqb_eq in E. subst. auto.
  - intros I. exists x. split; auto. apply String.eqb_refl.
Qed.

(** A name is not longer than the longest name of its list. *)
Lemma in_len x xs : In x xs → String.length x ≤ list_max (map String.length xs).
Proof.
  intros I. assert (Forall (fun k => k ≤ list_max (map String.length xs)) (map
    String.length xs)) as F
    by (apply list_max_le; auto).
  rewrite Forall_forall in F. apply F. apply in_map. auto.
Qed.

(** A variable that occurs in a term is not longer than the longest name of the term. *)
Lemma occurs_width x : (∀ e, occurs x e = true → String.length x ≤ width e) ∧
  (∀ es, occurs_list x es = true → String.length x ≤ width_list es) ∧
  (∀ bs, occurs_brs x bs = true → String.length x ≤ width_brs bs).
Proof.
  apply tm_mutind'; simpl; intros; try discriminate; auto;
    repeat (rewrite ?orb_true_iff, ?andb_true_iff in *);
    repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧
      _ |- _ => destruct H end;
    try (apply String.eqb_eq in H; subst; auto);
    repeat match goal with H : ?P → _, H' : ?P |- _ => specialize (H H') end; lia.
Qed.

(** A variable with a cell is in the list. *)
Lemma cell_in K x c : cell_of K x = Some c → In (x, c) K.
Proof.
  induction K as [|[y d] K IH]; simpl; [discriminate|]. destruct (String.eqb_spec x y);
    auto.
  intros [= <-]. subst. auto.
Qed.

(** The cell of a variable after [drops]. *)
Lemma cell_drops xs K x : cell_of (drops xs K) x = if binds x xs then None else cell_of K
  x.
Proof.
  unfold drops. induction K as [|[y d] K IH]; simpl; [destruct (binds x xs); auto|].
  destruct (binds y xs) eqn:B; simpl; rewrite IH; destruct (String.eqb_spec x y); subst;
    auto.
  - rewrite B. auto.
  - rewrite B. auto.
Qed.

(** The name [fresh K e] is longer than each name of [e] and each cell name of [K]. *)
Lemma longer_fresh K e x : cell_of K x = None ∨ True →
  width e < String.length (fresh K e) ∧
  ∀ y c, cell_of K y = Some c → String.length c < String.length (fresh K e).
Proof.
  intros _. unfold fresh. rewrite name_len. split; [lia|]. intros y c E.
  apply cell_in in E.
  assert (In (String.length c) (map (fun p => String.length (snd p)) K)) as I.
  { apply (in_map (fun p => String.length (snd p))) in E. auto. }
  assert (Forall (fun k => k ≤ list_max (map (fun p => String.length (snd p)) K))
    (map (fun p => String.length (snd p)) K)) as F by (apply list_max_le; auto).
  rewrite Forall_forall in F. apply F in I. lia.
Qed.

(** [longer] for a smaller list or a smaller term. *)
Lemma longer_drops xs K e e' : longer K e → width e' ≤ width e → longer (drops xs K) e'.
Proof.
  intros H L y c E. rewrite cell_drops in E. destruct (binds y xs); [discriminate|].
  apply H in E. lia.
Qed.
Lemma longer_sub K e e' : longer K e → width e' ≤ width e → longer K e'.
Proof. intros H L y c E. apply H in E. lia. Qed.
Lemma longer_nil e : longer [] e. Proof. intros y c E. discriminate. Qed.

(** The branch that [rsel] selects in the translation is the translation of the branch. *)
Lemma rsel_pre K c n bs xs e : rsel c n bs = Some (xs, e) →
  rsel c n (pre_brs K bs) = Some (xs, pre (drops xs K) e) ∧ n = List.length xs ∧
  width e ≤ width_brs bs ∧ list_max (map String.length xs) ≤ width_brs bs ∧
  (∀ y, occurs y e = true → binds y xs = false → occurs_brs y bs = true) ∧
  (quiet_brs K bs = true → quiet (drops xs K) e = true).
Proof.
  induction bs as [|c' ys e' bs IH]; simpl; [discriminate|].
  destruct (String.eqb c c' && Nat.eqb n (List.length ys)) eqn:E.
  - intros [= -> ->]. apply andb_true_iff in E as [_ E]. apply Nat.eqb_eq in E.
    repeat split; auto; try lia.
    + intros y O B. rewrite O, B. auto.
    + rewrite andb_true_iff. tauto.
  - intros H. destruct (IH H) as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; auto;
      try lia.
    + intros y O B. rewrite (H5 y O B). apply orb_true_r.
    + rewrite andb_true_iff. tauto.
Qed.

(** [look] in an environment with 1 more variable. *)
Lemma look_cons x y w ρ : look x (rcons y w ρ) = if String.eqb x y then Some w else look
  x ρ.
Proof. reflexivity. Qed.

(** ** The interpreter on each term *)

(** 1 step of [rv] for each term. The proofs rewrite with these equations, so that Rocq
    does not unfold a run too far. *)
Section eqs.
  Context (n : nat) (ρ : renv) (μ : rst).
  (** The equation for each form of terms. *)
  Lemma rv_var x : rv (S n) (Var x) ρ μ = opt (rread x ρ) μ. Proof. reflexivity. Qed.
  Lemma rv_fn x e : rv (S n) (Fn x e) ρ μ = Ok (r_clos x e ρ) μ. Proof. reflexivity. Qed.
  Lemma rv_app e1 e2 : rv (S n) (App e1 e2) ρ μ = rbind (rv n e1 ρ μ) (fun f μ =>
    rbind (rv n e2 ρ μ) (fun a μ => match f with
      r_clos x e ρ' => rv n e (rcons x (rw_v a) ρ') μ | _ => Fail end)).
  Proof. reflexivity. Qed.
  Lemma rv_link e1 e2 : rv (S n) (Link e1 e2) ρ μ = rbind (rv n e1 ρ μ) (fun v μ =>
    match v with r_exp ρ1 => rv n e2 ρ1 μ | _ => Fail end). Proof. reflexivity. Qed.
  Lemma rv_mt : rv (S n) Mt ρ μ = Ok (r_exp rnil) μ. Proof. reflexivity. Qed.
  Lemma rv_bind x e1 e2 : rv (S n) (Bind x e1 e2) ρ μ = let ℓ := rfresh ρ μ in
    rbind (rhide ℓ (rv n e1 (rcons x (rw_an (F ℓ)) ρ) μ)) (fun v1 μ1 =>
      let u := rw_mu (rsu (rcl ℓ) 0 v1) in
      rbind (rv n e2 (rcons x u ρ) (rsu_st (rnm (rsub ℓ u)) μ1)) (fun v2 μ2 =>
        match v2 with r_exp ρ2 => Ok (r_exp (rcons x u ρ2)) μ2 | _ => Fail end)).
  Proof. reflexivity. Qed.
  Lemma rv_cstr c es : rv (S n) (Cstr c es) ρ μ = rbind (rvs (fun e μ => rv n e ρ μ) es μ)
    (fun vs μ => Ok (r_cstr c vs) μ). Proof. reflexivity. Qed.
  Lemma rv_case e bs : rv (S n) (Case e bs) ρ μ = rbind (rv n e ρ μ) (fun v μ =>
    match v with
    | r_cstr c vs => match rsel c (rlen vs) bs with
      | Some (xs, e') => rv n e' (rbindV xs vs ρ) μ | None => Fail end
    | _ => Fail end). Proof. reflexivity. Qed.
  Lemma rv_ref e : rv (S n) (Ref e) ρ μ = rbind (rv n e ρ μ) (fun v μ =>
    Ok (r_ad (List.length (cells μ))) (ralloc μ v)). Proof. reflexivity. Qed.
  Lemma rv_get e : rv (S n) (Get e) ρ μ = rbind (rv n e ρ μ) (fun v μ =>
    match v with r_ad k => opt (nth_error (cells μ) k) μ | _ => Fail end).
  Proof. reflexivity. Qed.
  Lemma rv_put e1 e2 : rv (S n) (Put e1 e2) ρ μ = rbind (rv n e1 ρ μ) (fun a μ =>
    rbind (rv n e2 ρ μ) (fun v μ => match a with
      | r_ad k => match nth_error (cells μ) k with
        | Some _ => Ok v (rupd μ k v) | None => Fail end
      | _ => Fail end)). Proof. reflexivity. Qed.
  Lemma rv_flip : rv (S n) Flip ρ μ = Ok (rbool (orc μ (cnt μ))) (rflip μ).
  Proof. reflexivity. Qed.
  Lemma rv_fork e : rv (S n) (Fork e) ρ μ = rbind (rv n e ρ μ) (fun v μ =>
    Ok runit (rfork μ v)). Proof. reflexivity. Qed.
  Lemma rv_yield : rv (S n) Yield ρ μ = Pause μ (fun μ => Ok runit μ).
  Proof. reflexivity. Qed.
End eqs.

(** ** The terms that the translation adds *)

(** A read after its operand. *)
Lemma get_eq m E ρ μ : 0 < m → rv (S m) (App get_y E) ρ μ = rbind (rv m E ρ μ)
  (fun a μ => rv m (Seq Yield (Get (Var "a"))) (rcons "a" (rw_v a) ρ) μ).
Proof. intros H. do 1 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** The read stops, and then it reads the cell. *)
Lemma get_run m a ρ μ : 4 ≤ m → rv m (Seq Yield (Get (Var "a"))) (rcons "a" (rw_v a) ρ) μ
  =
  Pause μ (fun μ => match a with r_ad k => opt (nth_error (cells μ) k) μ | _ => Fail end).
Proof. intros H. do 4 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** A write after its first operand. *)
Lemma put_eq m E1 E2 ρ μ : 0 < m → rv (S (S m)) (App (App put_y E1) E2) ρ μ =
  rbind (rbind (rv m E1 ρ μ) (fun a μ => rv m (Fn "v" (Seq Yield (Put (Var "a") (Var
    "v"))))
    (rcons "a" (rw_v a) ρ) μ)) (fun f μ => rbind (rv (S m) E2 ρ μ) (fun a μ =>
      match f with r_clos x e ρ' => rv (S m) e (rcons x (rw_v a) ρ') μ | _ => Fail end)).
Proof. intros H. do 1 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** The write stops, and then it writes to the cell. *)
Lemma put_run m a v ρ μ : 4 ≤ m → rv m (Seq Yield (Put (Var "a") (Var "v")))
  (rcons "v" (rw_v v) (rcons "a" (rw_v a) ρ)) μ = Pause μ (fun μ => match a with r_ad k =>
    match nth_error (cells μ) k with Some _ => Ok v (rupd μ k v) | None => Fail end | _
      => Fail end).
Proof. intros H. do 4 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** The run of [Let]. *)
Lemma let_eq m c E1 E2 ρ μ : 0 < m → rv (S m) (Let c E1 E2) ρ μ = rbind (rv m E1 ρ μ)
  (fun v μ => rv m E2 (rcons c (rw_v v) ρ) μ).
Proof. intros H. do 1 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** The allocation of an empty cell. *)
Lemma none_eq m ρ μ : 3 ≤ m → rv m (Ref (C0 "none")) ρ μ =
  Ok (r_ad (List.length (cells μ))) (ralloc μ (content None)).
Proof. intros H. do 3 (destruct m as [|m]; [lia|]). reflexivity. Qed.

(** The body of the loop of [wait]. *)
Definition loop_body : tm := Seq Yield (Case (Get (Var "c"))
    (brcons "none" [] (App (Var "w") (Var "c")) (brcons "some" ["v"] (Var "v") brnil))).

(** The run of a module with 1 function. *)
Lemma loop_mod m x y b ρ μ : rv (S (S m)) (Bind x (Fn y b) Mt) ρ μ =
  let ℓ := rfresh ρ μ in let u := rw_mu (rsu (rcl ℓ) 0 (r_clos y b (rcons x (rw_an (F ℓ))
    ρ))) in
  Ok (r_exp (rcons x u rnil)) (rsu_st (rnm (rsub ℓ u)) μ).
Proof. reflexivity. Qed.

(** The loop of [wait] is a function with the body [loop_body]. The state does not
    change, because it has no live anchor. *)
Lemma loop_eq m ρ μ : rwf_st dead μ → ∃ ρ2,
  rv (S (S (S m))) (Link (Bind "w" (Fn "c" loop_body) Mt) (Var "w")) ρ μ =
  Ok (r_clos "c" loop_body ρ2) μ.
Proof.
  intros D. eexists. change (rv (S (S (S m))) (Link ?a ?b) ρ μ) with
    (rbind (rv (S (S m)) a ρ μ) (fun v μ =>
      match v with r_exp ρ1 => rv (S (S m)) b ρ1 μ | _ => Fail end)).
  rewrite loop_mod. cbv zeta. cbn [rbind]. rewrite clean_su; [|reflexivity|exact D].
  change (rv (S (S m)) (Var "w") ?r μ) with (opt (rread "w" r) μ). cbn [rread String.eqb].
  reflexivity.
Qed.

(** When the cell has a value, the loop stops 1 time and gives the value. *)
Lemma loop_run m a v ρ μ : nth_error (cells μ) a = Some (content (Some v)) → ∃ k,
  rv (S (S (S (S m)))) loop_body (rcons "c" (rw_v (r_ad a)) ρ) μ = Pause μ k ∧
    k μ = Ok v μ.
Proof.
  intros N. exists (fun μ => rbind (opt (nth_error (cells μ) a) μ)
    (fun v μ => match v with
      | r_cstr c vs => match rsel c (rlen vs) (brcons "none" [] (App (Var "w") (Var "c"))
          (brcons "some" ["v"] (Var "v") brnil)) with
        | Some (xs, e') => rv (S (S m)) e' (rbindV xs vs (rcons "_" (rw_v runit)
          (rcons "c" (rw_v (r_ad a)) ρ))) μ | None => Fail end
      | _ => Fail end)).
  split; [|rewrite N; reflexivity]. reflexivity.
Qed.

(** When the cell has a value, [wait] stops 1 time and gives the value. *)
Lemma wait_run m c a v ρ μ : 6 ≤ m → rread c ρ = Some (r_ad a) → rwf_st dead μ →
  nth_error (cells μ) a = Some (content (Some v)) →
  ∃ k, rv m (wait c) ρ μ = Pause μ k ∧ k μ = Ok v μ.
Proof.
  intros H E D N. do 6 (destruct m as [|m]; [lia|]).
  destruct (loop_eq (S (S m)) ρ μ D) as [ρ2 L]. unfold wait. rewrite rv_app.
  fold loop_body. rewrite L. cbn [rbind]. rewrite rv_var, E. cbn [opt rbind].
  apply loop_run. exact N.
Qed.

(** ** Environments *)

(** The environments of the 2 runs are related for the variables that occur in [e]. *)
Definition ER (W : layout) (Φ : loc → loc + nat → Prop) (K : knots) (e : tm) (ρ ρ' :
  renv) : Prop :=
  ∀ y w, occurs y e = true → look y ρ = Some w →
    ∃ t, tgt K ρ' y = Some t ∧ Wr W Φ [] w t.
Lemma gle_refl γ : gle γ γ. Proof. intros i b; auto. Qed.

(** A later layout keeps the relations. *)
Lemma Wr_up W W2 Φ γ γ2 w t : wle W W2 → gle γ γ2 → Wr W Φ γ w t → Wr W2 Φ γ2 w t.
Proof.
  intros L G H. apply (proj2 (proj2 (proj2 (mono_rel W W2 Φ Φ (rsup_w w) (rsup_t t) L
    ltac:(auto) ltac:(auto)))) γ w t H); auto.
Qed.
Lemma Er_up W W2 Φ γ w t : wle W W2 → Er W Φ γ w t → Er W2 Φ γ w t.
Proof.
  intros L H. apply (proj1 (proj2 (mono_rel W W2 Φ Φ (rsup_env w) (rsup_env t) L
    ltac:(auto) ltac:(auto))) γ w t H); auto using gle_refl.
Qed.
Lemma Lr_up W W2 Φ γ w t : wle W W2 → Lr W Φ γ w t → Lr W2 Φ γ w t.
Proof.
  intros L H. apply (proj1 (proj2 (proj2 (mono_rel W W2 Φ Φ (rsup_vls w) (rsup_vls t) L
    ltac:(auto) ltac:(auto)))) γ w t H); auto using gle_refl.
Qed.

(** The same for environments. *)
Lemma ER_up W W2 Φ K e ρ ρ' : wle W W2 → ER W Φ K e ρ ρ' → ER W2 Φ K e ρ ρ'.
Proof.
  intros L H y w O E. destruct (H y w O E) as (t & T & R). exists t. split; auto.
  eapply Wr_up; eauto using gle_refl.
Qed.

(** A part of a term needs only its variables. *)
Lemma ER_sub W Φ K e e' ρ ρ' : (∀ y, occurs y e' = true → occurs y e = true) →
  ER W Φ K e ρ ρ' → ER W Φ K e' ρ ρ'.
Proof. intros S H y w O E. apply H; auto. Qed.

(** The environments of related modules are related, without variables in cells. *)
Lemma ER_exp W Φ e ρ ρ' : Er W Φ [] ρ ρ' → ER W Φ [] e ρ ρ'.
Proof.
  intros H y w _. unfold tgt. simpl. remember [] as γ eqn:Eg. revert Eg.
  induction H as [|γ x w1 w1' ρ ρ' R _ IH]; intros ->; simpl; [discriminate|].
  destruct (String.eqb y x).
  - intros [= <-]. eexists. split; [reflexivity|]. exact R.
  - apply IH; auto.
Qed.

(** ** The anchor of a binding *)

(** A new anchor does not change the place of an anchor that occurs. *)
Lemma on_lt (Φ : loc → loc + nat → Prop) ℓ ℓ' T n n' : n < ℓ → n' < ℓ' →
  (∀ ℓ1 ℓ2, ℓ1 ≤ n → ℓ2 ≤ n' → Φ ℓ1 (inl ℓ2) → on ℓ ℓ' T Φ ℓ1 (inl ℓ2)) ∧
  (∀ ℓ1 a, ℓ1 ≤ n → Φ ℓ1 (inr a) → on ℓ ℓ' T Φ ℓ1 (inr a)).
Proof.
  intros L L'. split; intros; right; repeat split; auto; try lia; try discriminate.
  intros [= E]. lia.
Qed.

(** A new anchor keeps the relation of environments. *)
Lemma ER_on W Φ ℓ ℓ' T K e ρ ρ' : rsup_env ρ < ℓ → rsup_env ρ' < ℓ' → ER W Φ K e ρ ρ' →
  ER W (on ℓ ℓ' T Φ) K e ρ ρ'.
Proof.
  intros L L' H y w O E. destruct (H y w O E) as (t & Et & R). exists t. split; auto.
  destruct (on_lt Φ ℓ ℓ' T _ _ L L') as [H1 H2].
  apply (proj2 (proj2 (proj2 (mono_rel W W Φ _ (rsup_env ρ) (rsup_env ρ') (wle_refl W)
    H1 H2))) [] w t R); auto using gle_refl.
  - eapply look_sup; eauto. - eapply tgt_sup; eauto.
Qed.

(** The anchors of an element of a list. *)
Lemma sup_l v l : In v l → rsup v ≤ rsup_l l.
Proof. unfold rsup_l. induction l; simpl; [tauto|]. intros [->|I]; [lia|].
apply IHl in I. lia. Qed.

(** The anchors of a value of a state. *)
Lemma sup_st v μ : In v (cells μ ++ forks μ) → rsup v ≤ rsup_st μ.
Proof.
  intros I. apply in_app_iff in I. destruct μ as [cs n ω fs [μ|]]; simpl in *;
    destruct I as [I|I]; apply sup_l in I; lia.
Qed.

(** A new anchor keeps the relation of states. *)
Lemma St_on W Φ ℓ ℓ' T μ μ' : rsup_st μ < ℓ → rsup_st μ' < ℓ' → St W Φ μ μ' →
  St W (on ℓ ℓ' T Φ) μ μ'.
Proof.
  intros L L'. apply St_mono. intros v v' I I' R.
  destruct (on_lt Φ ℓ ℓ' T _ _ L L') as [H1 H2].
  apply (proj1 (mono_rel W W Φ _ (rsup_st μ) (rsup_st μ') (wle_refl W) H1 H2) [] v v' R);
    auto using gle_refl, sup_st.
Qed.

(** States without live anchors are related for each relation of anchors. *)
Lemma St_bot W Φ μ μ' : St W no_anc μ μ' → St W Φ μ μ'.
Proof.
  apply St_mono. intros v v' _ _ R. eapply Vr_mono; [apply wle_refl| |exact R].
  intros ? ? [].
Qed.

(** ** A new variable *)

(** New variables do not change the place of a different variable. *)
Lemma tgt_drops xs K vs ρ y : binds y xs = false →
  (∀ c, cell_of K y = Some c → list_max (map String.length xs) < String.length c) →
  tgt (drops xs K) (rbindV xs vs ρ) y = tgt K ρ y.
Proof.
  intros B C. assert (∀ z, binds z xs = false → look z (rbindV xs vs ρ) = look z ρ) as L.
  { clear. intros z. revert vs. induction xs as [|x xs IH]; intros [|v vs]; simpl; auto.
    intros B. apply orb_false_iff in B as [B1 B2]. rewrite B1. auto. }
  unfold tgt. rewrite cell_drops, B. destruct (cell_of K y) as [c|] eqn:E; [|rewrite L;
    auto].
  rewrite L; auto. destruct (binds c xs) eqn:Bc; auto. apply binds_in, in_len in Bc.
  specialize (C c eq_refl). lia.
Qed.

(** The variables of a pattern in the 2 environments. *)
Lemma ER_bindV W Φ K e e' xs vs vs' ρ ρ' : rlen vs = List.length xs → Lr W Φ [] vs vs' →
  (∀ y, occurs y e' = true → binds y xs = false → occurs y e = true) →
  list_max (map String.length xs) ≤ width e → longer K e → ER W Φ K e ρ ρ' →
  ER W Φ (drops xs K) e' (rbindV xs vs ρ) (rbindV xs vs' ρ').
Proof.
  intros N H O L C E y w Oy Ey. destruct (binds y xs) eqn:B.
  - unfold tgt. rewrite cell_drops, B. clear O L C E Oy. remember [] as γ eqn:Eg.
    revert xs N Ey B Eg. induction H as [|γ v v' vs vs' R _ IH]; intros [|x xs] N Ey B ->;
      simpl in *; try discriminate. destruct (String.eqb y x) eqn:X.
    + injection Ey as <-. eexists. split; [reflexivity|]. constructor. exact R.
    + apply (IH xs); auto.
  - rewrite tgt_drops; auto; [|intros c Ec; apply C in Ec; lia].
    apply E; auto. rewrite <- Ey. clear - B. symmetry. revert vs.
    induction xs as [|x xs IH]; intros [|v vs]; simpl in *; auto.
    apply orb_false_iff in B as [B1 B2]. rewrite B1. auto.
Qed.

(** 1 new variable does not change the place of a different variable. *)
Lemma tgt_cons K x w ρ y : y ≠ x → (∀ c, cell_of K y = Some c → c ≠ x) →
  tgt K (rcons x w ρ) y = tgt K ρ y.
Proof.
  intros N C. unfold tgt. simpl. destruct (cell_of K y) as [c|].
  - rewrite (proj2 (String.eqb_neq c x) (C c eq_refl)). auto.
  - rewrite (proj2 (String.eqb_neq y x) N). auto.
Qed.

(** The same for the list of the variables in cells. *)
Lemma tgt_drop1 K x ρ y : y ≠ x → tgt (drops [x] K) ρ y = tgt K ρ y.
Proof.
  intros N. unfold tgt. rewrite cell_drops. simpl.
  rewrite (proj2 (String.eqb_neq y x) N). auto.
Qed.

(** 1 new variable in the 2 environments. *)
Lemma ER_cons W Φ K e e' x w w' ρ ρ' : Wr W Φ [] w (Tw w') →
  (∀ y, occurs y e' = true → y ≠ x → occurs y e = true) → String.length x ≤ width e →
  longer K e → ER W Φ K e ρ ρ' → ER W Φ (drops [x] K) e' (rcons x w ρ) (rcons x w' ρ').
Proof.
  intros R O L C E y w1 Oy Ey. rewrite look_cons in Ey.
  destruct (String.eqb_spec y x) as [->|N].
  - injection Ey as <-. exists (Tw w'). unfold tgt. rewrite cell_drops. simpl.
    rewrite String.eqb_refl. auto.
  - rewrite tgt_drop1, tgt_cons; auto. intros c Ec ->. apply C in Ec. lia.
Qed.

(** A new cell name in the environment of the translated run only. *)
Lemma ER_new W Φ K e c w ρ ρ' : width e < String.length c →
  (∀ y d, occurs y e = true → cell_of K y = Some d → String.length d < String.length c) →
  ER W Φ K e ρ ρ' → ER W Φ K e ρ (rcons c w ρ').
Proof.
  intros L C E y w1 Oy Ey. rewrite tgt_cons; auto.
  - intros ->. apply occurs_width in Oy. lia. - intros d Ed ->. apply C in Ed; auto. lia.
Qed.

(** ** Quiet terms *)

(** The run does not pause. *)
Definition nopause {A} (t : res A) : Prop := match t with Pause _ _ => False | _ => True
  end.

(** Runs without a pause. *)
Lemma np_bind {A B} (t : res A) (f : A → rst → res B) : nopause t →
  (∀ a μ, nopause (f a μ)) → nopause (rbind t f).
Proof. destruct t; simpl; auto; tauto. Qed.
Lemma np_hide {A} ℓ (t : res A) : nopause t → rhide ℓ t = t.
Proof. destruct t; simpl; auto; tauto. Qed.
Lemma np_opt {A} (o : option A) μ : nopause (opt o μ). Proof. destruct o; simpl; auto.
Qed.

(** The translation of a quiet term does not pause. *)
Lemma quiet_np m : ∀ e K ρ μ, quiet K e = true → nopause (rv m (pre K e) ρ μ).
Proof.
  induction m as [|m IH]; intros e K ρ μ Q; [exact I|]. destruct e; cbn [quiet pre] in *;
    try discriminate; try (apply andb_true_iff in Q as [Q1 Q2]).
  - destruct (cell_of K x); [discriminate|]. rewrite rv_var. apply np_opt.
  - exact I.
  - rewrite rv_link. apply np_bind; auto. intros [] ?; simpl; auto.
  - exact I.
  - rewrite Q1. rewrite rv_bind. cbv zeta. rewrite np_hide by auto. apply np_bind; auto.
    intros a μ1. apply np_bind; auto. intros [] ?; simpl; auto.
  - rewrite rv_cstr. apply np_bind; [|simpl; auto]. revert μ Q.
    induction es as [|e es IHs]; intros μ Q; [exact I|].
    cbn [pre_list rvs quiet_list] in *.
    apply andb_true_iff in Q as [Q1 Q2]. apply np_bind; auto. intros a μ1.
    apply np_bind; auto. simpl. auto.
  - rewrite rv_case. apply np_bind; auto. intros [| |c vs|] μ1; simpl; auto.
    destruct (rsel c (rlen vs) (pre_brs K bs)) as [[xs e']|] eqn:E; [|exact I].
    assert (∃ e0, e' = pre (drops xs K) e0 ∧ quiet (drops xs K) e0 = true) as (e0 & -> &
      Q0); auto.
    clear - E Q2. induction bs as [|c' ys e1 bs IH]; simpl in *; [discriminate|].
    apply andb_true_iff in Q2 as [Q2 Q3]. destruct (_ && _); auto.
    injection E as <- <-. eauto.
  - rewrite rv_ref. apply np_bind; simpl; auto.
  - exact I.
  - rewrite rv_fork. apply np_bind; simpl; auto.
Qed.
