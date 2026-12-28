(** * The labels keep the meaning of a program

    A source program has no labels. The function [num] gives them. It also changes the
    names of the parameters, because a function shows its label with the name of its
    parameter. This file proves that the labelled program has the runs of the source
    program.

    ** Main definitions

    - [plain x]: the name [x] is not the parameter name of a number.
    - [src e]: each variable and each binding of [e] has a plain name.
    - [number e]: the labelled program. Its labels start at 1.
    - [sv], [se], [sm]: the relation between the values, the environments and the states
      of the 2 runs.

    ** Main results

    - [ev_num]: a term and the labelled term have related results at each fuel.
    - [number_runs]: a program and the labelled program have related final states, for
      each schedule.
    - [number_data]: they have the same result when the result has only constructors.
    - [num_labels]: the numbers of the functions are distinct.
    - [num_clean]: the labels of a labelled program have the empty call string.
    - [num_shift]: larger labels are a shift of the labels.

    ** Notes

    - The parameter name of a number is the character "_" with a number of ticks. The
      source program has no variable with such a name. But a function of the source
      program can have such a parameter, because [num] changes the parameter.
    - The number 0 is the number of the function of thread 0. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Reference Interp Resume Schedule.
From Analysis Require Import Label Program Import.
Import ListNotations.

(** ** The names of a source program *)

(** The name [x] is not the parameter name of a number. *)
Definition plain (x : var) : Prop := unpar x = None.
(** The variables and the bindings of a source program have plain names. *)
Fixpoint src (e : tm) : Prop :=
  match e with
  | Var x => plain x | Fn _ e | Ref e | Get e | Fork e => src e
  | App e1 e2 | Link e1 e2 | Put e1 e2 => src e1 ∧ src e2
  | Mt | Flip | Yield => True | Bind x e1 e2 => plain x ∧ src e1 ∧ src e2
  | Cstr _ es => srcs es | Case e bs => src e ∧ srcb bs
  end
with srcs (es : tms) := match es with tnil => True | tcons e es => src e ∧ srcs es end
with srcb (bs : branches) :=
  match bs with
  | brnil => True | brcons _ xs e bs => Forall plain xs ∧ src e ∧ srcb bs
  end.
(** The name of a variable in a scope. *)
Definition ren (sc : list (var * nat)) (x : var) : var :=
  match find x sc with Some i => par i | None => x end.
(** The numbers of a scope are smaller than [k]. *)
Definition scope (sc : list (var * nat)) (k : nat) : Prop :=
  ∀ x i, find x sc = Some i → i < k.

(** The rules for [hide] and [scope]. *)
Lemma find_hide xs x sc : find x (hide xs sc) = if existsb (String.eqb x) xs then None
  else find x sc.
Proof.
  induction sc as [|[y i] sc IH]; simpl; [destruct (existsb _ _); auto|].
  destruct (existsb (String.eqb y) xs) eqn:E; simpl; rewrite IH;
    destruct (String.eqb_spec x y) as [->|]; auto; [rewrite E; auto|rewrite E; auto].
Qed.
Lemma scope_hide xs sc k : scope sc k → scope (hide xs sc) k.
Proof.
  intros H x i. rewrite find_hide. destruct (existsb _ _); [discriminate|apply H].
Qed.
Lemma scope_up sc k n : k ≤ n → scope sc k → scope sc n.
Proof. intros L H x i E. specialize (H x i E). lia. Qed.
Lemma scope_nil k : scope [] k. Proof. intros x i. discriminate. Qed.
Lemma scope_cons x k sc : scope sc k → scope ((x, k) :: sc) (S k).
Proof.
  intros H y i. simpl. destruct (String.eqb_spec y x) as [->|].
  - intros [= <-]. auto.
  - intros E. specialize (H y i E). lia.
Qed.
(** A plain name is not the parameter name of a number. *)
Lemma par_plain i x : plain x → par i ≠ x.
Proof. intros H <-. unfold plain in H. rewrite unpar_par in H. discriminate. Qed.

(** ** The relation between the values of the 2 runs *)

(** 2 closures are related when the second body is the labelled first body. In
    [se D f ρ ρ'], a variable [x] of the set [D] in [ρ] is the variable [f x] in [ρ']. *)
Fixpoint sv (v v' : rvl) : Prop :=
  match v, v' with
  | r_exp ρ, r_exp ρ' => se plain (fun x => x) ρ ρ'
  | r_clos x e ρ, r_clos y e' ρ' => ∃ sc k,
      (y = par k ∧ e' = er (fst (num ((x, k) :: sc) (S k) e))) ∧
      (src e ∧ scope sc k) ∧ se plain (ren sc) ρ ρ'
  | r_cstr c vs, r_cstr c' vs' => c = c' ∧ sl vs vs' | r_ad k, r_ad k' => k = k'
  | _, _ => False
  end
with se (D : var → Prop) (f : var → var) (ρ ρ' : renv) : Prop :=
  match ρ, ρ' with
  | rnil, rnil => True
  | rcons x w ρ, rcons y w' ρ' => (∀ z, D z → (f z = y ↔ z = x)) ∧ sw w w' ∧
      se (fun z => D z ∧ z ≠ x) f ρ ρ'
  | _, _ => False
  end
with sw (w w' : rwvl) : Prop :=
  match w, w' with
  | rw_v v, rw_v v' => sv v v' | rw_mu v, rw_mu v' => sv v v' | rw_an a, rw_an a' =>
    a = a'
  | _, _ => False
  end
with sl (vs vs' : rvls) : Prop :=
  match vs, vs' with
  | rvnil, rvnil => True | rvcons v vs, rvcons v' vs' => sv v v' ∧ sl vs vs' | _, _ =>
    False
  end.
(** The relation between 2 states. *)
Fixpoint sm (μ μ' : rst) : Prop :=
  match μ, μ' with
  | mk cs n ω fs μ1, mk cs' n' ω' fs' μ1' => (n = n' ∧ ω = ω') ∧ Forall2 sv cs cs' ∧
      Forall2 sv fs fs' ∧
      match μ1, μ1' with Some μ1, Some μ1' => sm μ1 μ1' | None, None => True | _, _ =>
        False end
  end.
(** The relation between 2 outcomes. *)
Definition so {A} (R : A → A → Prop) (o o' : option (out A)) : Prop :=
  match o, o' with
  | Some (Done a μ), Some (Done a' μ') => R a a' ∧ sm μ μ'
  | Some (Stop μ), Some (Stop μ') => sm μ μ' | None, None => True | _, _ => False
  end.

(** The relation needs only the names of the set [D]. *)
Lemma se_ext ρ : ∀ D D' f f' ρ', (∀ z, D' z → D z ∧ f' z = f z) → se D f ρ ρ' →
  se D' f' ρ ρ'.
Proof.
  induction ρ as [|x w ρ IH]; intros D D' f f' [|y w' ρ'] H; simpl; auto.
  intros (H1 & H2 & H3). split; [|split; [auto|]].
  - intros z Hz. destruct (H z Hz) as [Hd ->]. auto.
  - eapply IH; [|exact H3]. intros z [Hz N]. destruct (H z Hz). auto.
Qed.
(** The replacement of the anchors keeps the relation. *)
Lemma same_su g g' (H : ∀ k a, sw (g k a) (g' k a)) :
  (∀ v v' k, sv v v' → sv (rsu g k v) (rsu g' k v')) ∧
  (∀ ρ D f ρ' k, se D f ρ ρ' → se D f (rsu_env g k ρ) (rsu_env g' k ρ')) ∧
  (∀ w w' k, sw w w' → sw (rsu_w g k w) (rsu_w g' k w')) ∧
  (∀ vs vs' k, sl vs vs' → sl (rsu_vls g k vs) (rsu_vls g' k vs')).
Proof.
  apply rvl_mutind; simpl.
  - intros ρ IH [ρ'|? ? ?|? ?|?] k0; simpl; auto.
  - intros x e ρ IH [?|y e' ρ'|? ?|?] k0; simpl; auto. intros (sc & i & A & B & C).
    eauto 6.
  - intros c vs IH [?|? ? ?|c' vs'|?] k0; simpl; auto. intros []; auto.
  - intros i [?|? ? ?|? ?|j] k0; simpl; auto.
  - intros D f [|? ? ?] k0; simpl; auto.
  - intros x w IHw ρ IH D f [|y w' ρ'] k0; simpl; auto. intros (A & B & C). auto.
  - intros v IH [v'|v'|a] k0; simpl; try tauto; auto.
  - intros v IH [v'|v'|a] k0; simpl; try tauto; auto.
  - intros a [v'|v'|a'] k0; simpl; try tauto. intros <-. apply H.
  - intros [|? ?] k0; simpl; auto.
  - intros v IHv vs IH [|v' vs'] k0; simpl; auto. intros []; auto.
Qed.
Lemma sm_su g g' (H : ∀ k a, sw (g k a) (g' k a)) : ∀ μ μ', sm μ μ' →
  sm (rsu_st g μ) (rsu_st g' μ').
Proof.
  assert (∀ l l', Forall2 sv l l' → Forall2 sv (map (rsu g 0) l) (map (rsu g' 0) l'))
    as K.
  { induction 1; simpl; constructor; auto. apply (same_su g g' H). auto. }
  fix IH 1. intros [cs n ω fs μ1] [cs' n' ω' fs' μ1']. simpl. intros (H1 & H2 & H3 & H4).
  split; [auto|split; [auto|split; [auto|]]].
  destruct μ1 as [μ1|], μ1' as [μ1'|]; auto.
Qed.
(** Related objects have the same bound on their anchors. *)
Lemma same_sup : (∀ v v', sv v v' → rsup v = rsup v') ∧
  (∀ ρ D f ρ', se D f ρ ρ' → rsup_env ρ = rsup_env ρ') ∧
  (∀ w w', sw w w' → rsup_w w = rsup_w w') ∧
    (∀ vs vs', sl vs vs' → rsup_vls vs = rsup_vls vs').
Proof.
  apply rvl_mutind; simpl.
  - intros ρ IH [ρ'|? ? ?|? ?|?]; simpl; try tauto. apply IH.
  - intros x e ρ IH [?|y e' ρ'|? ?|?]; simpl; try tauto. intros (sc & i & _ & _ & C).
    eauto.
  - intros c vs IH [?|? ? ?|c' vs'|?]; simpl; try tauto. intros []; auto.
  - intros i [?|? ? ?|? ?|j]; simpl; tauto.
  - intros D f [|? ? ?]; simpl; tauto.
  - intros x w IHw ρ IH D f [|y w' ρ']; simpl; try tauto. intros (A & B & C).
    f_equal; eauto.
  - intros v IH [v'|v'|a]; simpl; try tauto. auto.
  - intros v IH [v'|v'|a]; simpl; try tauto. auto.
  - intros a [v'|v'|a']; simpl; try tauto. intros <-. auto.
  - intros [|? ?]; simpl; tauto.
  - intros v IHv vs IH [|v' vs']; simpl; try tauto. intros []; f_equal; auto.
Qed.
Lemma sm_sup : ∀ μ μ', sm μ μ' → rsup_st μ = rsup_st μ'.
Proof.
  assert (∀ l l', Forall2 sv l l' → rsup_l l = rsup_l l') as K.
  { induction 1; simpl; auto. f_equal; auto. apply same_sup. auto. }
  fix IH 1. intros [cs n ω fs μ1] [cs' n' ω' fs' μ1']. simpl. intros (H1 & H2 & H3 & H4).
  rewrite (K _ _ H2), (K _ _ H3). destruct μ1 as [μ1|], μ1' as [μ1'|]; try tauto.
  rewrite (IH _ _ H4). auto.
Qed.
Lemma same_fresh D f ρ ρ' μ μ' : se D f ρ ρ' → sm μ μ' → rfresh ρ μ = rfresh ρ' μ'.
Proof.
  intros H1 H2. unfold rfresh. rewrite (sm_sup _ _ H2). f_equal. f_equal.
  eapply same_sup, H1.
Qed.
(** The rules for a recursive value and for a read. *)
Lemma same_unroll v v' : sv v v' → sv (runroll v) (runroll v').
Proof.
  intros H. apply same_su; auto. intros k [i|ℓ]; simpl; auto.
  destruct (Nat.eqb _ _); simpl; auto.
Qed.
Lemma same_read z ρ : ∀ D f ρ', se D f ρ ρ' → D z →
  match rread z ρ, rread (f z) ρ' with
  | Some v, Some v' => sv v v' | None, None => True | _, _ => False end.
Proof.
  induction ρ as [|x w ρ IH]; intros D f [|y w' ρ']; simpl; try tauto.
  intros (H1 & H2 & H3) Hz. specialize (H1 z Hz).
  destruct (String.eqb_spec z x) as [E|E], (String.eqb_spec (f z) y) as [E'|E'];
    try tauto.
  - destruct w, w'; simpl in *; try tauto. apply same_unroll; auto.
  - apply (IH _ f ρ' H3). auto.
Qed.
(** Related lists have the same length. *)
Lemma same_len vs : ∀ vs', sl vs vs' → rlen vs = rlen vs'.
Proof. induction vs; intros [|v' vs']; simpl; try tauto. intros []; auto. Qed.

(** ** The labels increase *)

(** The next label is larger than the first label. *)
Lemma num_le : (∀ e sc k, k < snd (num sc k e)) ∧ (∀ es sc k, k ≤ snd (nums sc k es)) ∧
  (∀ bs sc k, k ≤ snd (numb sc k bs)).
Proof.
  assert (∀ {A} (p : A * nat), p = (fst p, snd p)) as P by (intros A [? ?]; auto).
  apply tm_mutind; simpl; intros; try lia;
    repeat match goal with
    | H : ∀ sc k, _ < snd (num sc k ?e) |- context [num ?sc ?k ?e] =>
      let L := fresh "L" in pose proof (H sc k) as L; destruct (num sc k e); simpl in L
    | H : ∀ sc k, _ ≤ snd (nums sc k ?e) |- context [nums ?sc ?k ?e] =>
      let L := fresh "L" in pose proof (H sc k) as L; destruct (nums sc k e); simpl in L
    | H : ∀ sc k, _ ≤ snd (numb sc k ?e) |- context [numb ?sc ?k ?e] =>
      let L := fresh "L" in pose proof (H sc k) as L; destruct (numb sc k e); simpl in L
    end; simpl; lia.
Qed.

(** ** The 2 runs *)

(** The rules for the names of a scope. *)
Lemma ren_nil x : ren [] x = x. Proof. reflexivity. Qed.
Lemma ren_cons x k sc z : ren ((x, k) :: sc) z = if String.eqb z x then
  par k else ren sc z.
Proof. unfold ren. simpl. destruct (String.eqb z x); auto. Qed.
Lemma ren_hide xs sc z : ren (hide xs sc) z = if existsb (String.eqb z) xs then
  z else ren sc z.
Proof. unfold ren. rewrite find_hide. destruct (existsb _ _); auto. Qed.
(** The environment of a body. *)
Lemma se_param x k sc w w' ρ ρ' : scope sc k → sw w w' →
  se plain (ren sc) ρ ρ' →
  se plain (ren ((x, k) :: sc)) (rcons x w ρ) (rcons (par k) w' ρ').
Proof.
  intros Hs Hw H. split; [|split; [exact Hw|]].
  - intros z Hz. rewrite ren_cons. destruct (String.eqb_spec z x) as [->|N]; [tauto|].
    split; [|tauto]. unfold ren. destruct (find z sc) as [i|] eqn:E.
    + intros X. apply par_inj in X as ->. specialize (Hs _ _ E). lia.
    + intros ->. destruct (par_plain k (par k) Hz eq_refl).
  - eapply se_ext; [|exact H]. intros z [Hz N]. split; auto. rewrite ren_cons.
    destruct (String.eqb_spec z x); [tauto|reflexivity].
Qed.
(** The environment after a binding with the name of the source program. *)
Lemma se_binder x sc w w' ρ ρ' (D : var → Prop) : plain x → sw w w' →
  se (fun z => D z ∧ z ≠ x) (ren sc) ρ ρ' → ren sc x = x →
  se D (ren sc) (rcons x w ρ) (rcons x w' ρ').
Proof.
  intros Hb Hw H Hx. split; [|split; auto]. intros z Hz. split; [|intros ->; auto].
  unfold ren. destruct (find z sc) as [i|]; [|auto]. intros <-.
  destruct (par_plain i _ Hb eq_refl).
Qed.
(** The environments after 1 binding, and after the bindings of a branch. *)
Lemma se_bind x sc w w' ρ ρ' : plain x → sw w w' →
  se plain (ren sc) ρ ρ' →
  se plain (ren (hide [x] sc)) (rcons x w ρ) (rcons x w' ρ').
Proof.
  intros Hb Hw H. apply se_binder; auto.
  - eapply se_ext; [|exact H]. intros z [Hz N]. split; auto. rewrite ren_hide. simpl.
    destruct (String.eqb_spec z x); [tauto|reflexivity].
  - rewrite ren_hide. simpl. rewrite String.eqb_refl. reflexivity.
Qed.
Lemma se_bindV sc ρ ρ' vs0 vs0' xs0 : se plain (ren sc) ρ ρ' →
  Forall plain xs0 → sl vs0 vs0' → rlen vs0 = List.length xs0 →
  se plain (ren (hide xs0 sc)) (rbindV xs0 vs0 ρ) (rbindV xs0 vs0' ρ').
Proof.
  intros H Hb Hv Hl.
  assert (∀ xs vs vs' (D : var → Prop), (∀ x, In x xs → In x xs0) → sl vs vs' →
    rlen vs = List.length xs → (∀ z, D z → plain z) → (∀ z, D z → In z xs0 → In z xs) →
    se D (ren (hide xs0 sc)) (rbindV xs vs ρ) (rbindV xs vs' ρ')) as K.
  { induction xs as [|x xs IH]; intros vs vs' D I L N HD HI.
    - simpl. eapply se_ext; [|exact H]. intros z Hz. split; auto. rewrite ren_hide.
      destruct (existsb (String.eqb z) xs0) eqn:E; auto.
      apply existsb_exists in E as (y & E & F).
      apply String.eqb_eq in F as <-. destruct (HI z Hz E).
    - destruct vs as [|v vs], vs' as [|v' vs']; simpl in L, N; try tauto;
        try discriminate.
      destruct L as [L1 L2]. cbn [rbindV].
      apply se_binder; auto.
      + eapply Forall_forall in Hb; [exact Hb|]. apply I. left. auto.
      + apply IH; auto; [intros; apply I; right; auto|intros z []; auto|].
        intros z [Hz Nz] Hi. destruct (HI z Hz Hi) as [E|E]; auto. congruence.
      + rewrite ren_hide. replace (existsb (String.eqb x) xs0) with true; auto.
        symmetry. apply existsb_exists. exists x. split; [apply I; left; auto|].
        apply String.eqb_refl. }
  apply K; auto.
Qed.

(** The 2 runs select the same branch. *)
Lemma same_sel sc k c n bs : srcb bs → scope sc k →
  match rsel c n bs, rsel c n (erb (fst (numb sc k bs))) with
  | Some (xs, e), Some (xs', e') => xs' = xs ∧ n = List.length xs ∧ Forall plain xs ∧
    src e ∧
      ∃ i, scope sc i ∧ e' = er (fst (num (hide xs sc) i e))
  | None, None => True | _, _ => False
  end.
Proof.
  revert k. induction bs as [|c' xs e bs IH]; simpl; auto. intros k (H1 & H2 & H3) Hs.
  destruct (num (hide xs sc) k e) as [a m] eqn:E.
  pose proof (proj1 num_le e (hide xs sc) k) as L.
  rewrite E in L. simpl in L. specialize (IH m H3 (scope_up sc k m ltac:(lia) Hs)).
  destruct (numb sc m bs) as [b m'] eqn:E'. simpl in *.
  destruct (String.eqb c c' && Nat.eqb n (List.length xs)) eqn:B; [|exact IH].
  apply andb_prop in B as [_ B]. apply Nat.eqb_eq in B. split; [auto|split; [auto|]].
  split; [auto|split; [auto|]]. exists k. rewrite E. auto.
Qed.

(** A sequence of 2 runs. *)
Lemma so_bind {A B} (R : A → A → Prop) (Q : B → B → Prop) o o' (f f' : A → rst →
  option (out B)) :
  so R o o' → (∀ a a' μ μ', R a a' → sm μ μ' → so Q (f a μ) (f' a' μ')) →
  so Q (let! (a, μ) := o in f a μ) (let! (a, μ) := o' in f' a μ).
Proof.
  destruct o as [[a μ|μ]|], o' as [[a' μ'|μ']|]; simpl; try tauto. intros []. auto.
Qed.
(** The parts of related states. *)
Lemma sm_parts μ μ' : sm μ μ' → Forall2 sv (cells μ) (cells μ') ∧ cnt μ = cnt μ' ∧
  orc μ = orc μ' ∧
  Forall2 sv (forks μ) (forks μ') ∧
  match nx μ, nx μ' with Some μ1, Some μ1' => sm μ1 μ1' | None, None => True | _, _ =>
    False end.
Proof. destruct μ, μ'. simpl. tauto. Qed.
Lemma sm_mk μ μ' cs cs' n fs fs' : sm μ μ' → Forall2 sv cs cs' → Forall2 sv fs fs' →
  sm (mk cs n (orc μ) fs (nx μ)) (mk cs' n (orc μ') fs' (nx μ')).
Proof. destruct μ, μ'. simpl. tauto. Qed.
(** A write keeps the relation. *)
Lemma F2_upd {A} (R : A → A → Prop) l l' a a' : Forall2 R l l' → R a a' → ∀ i,
  Forall2 R (upd l i a) (upd l' i a').
Proof. intros H Ha. induction H; intros [|i]; simpl; constructor; auto. Qed.

(** The 2 runs of a term have related outcomes at the fuel [j]. *)
Definition good_at (j : nat) : Prop := ∀ e sc k ρ ρ' μ μ', src e → scope sc k →
  se plain (ren sc) ρ ρ' → sm μ μ' →
  so sv (ev j e ρ μ) (ev j (er (fst (num sc k e))) ρ' μ').
(** The runs of a list of terms. *)
Lemma evs_num j (IH : good_at j) es : ∀ sc k ρ ρ' μ μ', srcs es → scope sc k →
  se plain (ren sc) ρ ρ' → sm μ μ' →
  so sl (evs (fun e μ => ev j e ρ μ) es μ)
    (evs (fun e μ => ev j e ρ' μ) (ers (fst (nums sc k es))) μ').
Proof.
  induction es as [|e es IHs]; intros sc k ρ ρ' μ μ' He Hs Hρ Hm; cbn [nums srcs] in *;
    [simpl; auto|]. destruct He as [H1 H2].
  pose proof (proj1 num_le e sc k) as L.
  pose proof (IH e sc k ρ ρ' μ μ' H1 Hs Hρ Hm) as X.
  destruct (num sc k e) as [a n]. simpl in L, X.
  specialize (IHs sc n ρ ρ'). destruct (nums sc n es) as [b m]. cbn [fst ers evs] in *.
  eapply so_bind; [exact X|]. intros v v' μ1 μ1' Hv Hm1.
  eapply so_bind; [apply IHs; auto; eapply scope_up; [|eassumption]; lia|].
  intros vs vs' μ2 μ2' Hvs Hm2. simpl. auto.
Qed.
(** The runs of a term and of the labelled term. *)
Theorem ev_num j : good_at j.
Proof.
  induction j as [|j IH]; [intros ? *; simpl; auto|].
  intros e sc k ρ ρ' μ μ' He Hs Hρ Hm.
  (** Use the induction hypothesis for the subterm [e], with labels from [k]. *)
  Ltac part IH e sc k := let L := fresh "L" in let Y := fresh "Y" in
    pose proof (proj1 num_le e sc k) as L; pose proof (IH e sc k) as Y;
    destruct (num sc k e) as [? ?]; cbn [fst snd] in L, Y.
  (** Use the result [Y] for a subterm that runs first. *)
  Ltac arg Y := eapply so_bind;
    [apply Y; auto using scope_hide, scope_nil;
      try (eapply scope_up; [|eauto using scope_hide]; lia)|].
  destruct e; cbn [num src] in *; repeat match goal with H : _ ∧ _ |- _ => destruct H end.
  - cbn [fst er ev].
    change (match find x sc with Some i => par i | None => x end) with (ren sc x).
    pose proof (same_read x ρ _ _ _ Hρ He) as X.
    destruct (rread x ρ), (rread (ren sc x) ρ'); simpl; auto.
  - rewrite (surjective_pairing (num ((x, k) :: sc) (S k) e)).
    cbn [fst er ev so]. split; auto. simpl. exists sc, k. auto.
  - part IH e1 sc (S k). part IH e2 sc n. cbn [fst er ev].
    arg Y. intros f f' μ1 μ1' Hf Hm1. arg Y0. intros a a' μ2 μ2' Ha Hm2.
    destruct f as [|x e ρ1| |], f' as [|y e' ρ1'| |]; simpl in Hf; try tauto; simpl; auto.
    destruct Hf as (sc1 & i & [-> ->] & (B1 & B2) & B4).
    apply IH; auto; [apply scope_cons; auto|]. apply se_param; auto.
  - part IH e1 sc (S k). part IH e2 (@nil (var * nat)) n. cbn [fst er ev].
    arg Y. intros f f' μ1 μ1' Hf Hm1.
    destruct f as [ρ1| | |], f' as [ρ1'| | |]; simpl in Hf; try tauto; simpl; auto.
    apply Y0; auto using scope_nil.
  - simpl. auto.
  - part IH e1 (hide [x] sc) (S k). part IH e2 (hide [x] sc) n. cbn [fst er ev]. cbv zeta.
    rewrite <- (same_fresh _ _ _ _ _ _ Hρ Hm). set (i := rfresh ρ μ).
    assert (so sv (Reference.hide i (ev j e1 (rcons x (rw_an (F i)) ρ) μ))
      (Reference.hide i (ev j (er l) (rcons x (rw_an (F i)) ρ') μ'))) as X.
    { match goal with |- so _ (Reference.hide _ ?a) (Reference.hide _ ?b) =>
        assert (so sv a b) as X end.
      { apply Y; auto using scope_hide;
        [eapply scope_up; [|eauto using scope_hide]; lia|].
        eapply se_bind; simpl; eauto. }
      destruct (ev j e1 _ μ) as [[v μ1|μ1]|], (ev j (er l) _ μ') as [[v' μ1'|μ1']|];
        simpl in X; try tauto; simpl; auto. apply sm_su; auto. intros k0 []; simpl; auto.
        }
    eapply so_bind; [exact X|]. intros v v' μ1 μ1' Hv Hm1.
    assert (sv (rsu (rcl i) 0 v) (rsu (rcl i) 0 v')) as Hu.
    { apply same_su; auto. intros k0 []; simpl; auto. destruct (Nat.eqb _ _); simpl; auto.
    }
    eapply so_bind; [apply Y0; auto using scope_hide|].
    + eapply scope_up; [|eauto using scope_hide]; lia.
    + eapply se_bind; simpl; eauto.
    + apply sm_su; auto. intros k0 []; simpl; auto. unfold rsub.
      destruct (Nat.eqb _ _); simpl; auto.
    + intros v2 v2' μ2 μ2' Hv2 Hm2.
      destruct v2 as [ρ2| | |], v2' as [ρ2'| | |]; simpl in Hv2; try tauto; simpl; auto.
      assert (se plain (ren []) (rcons x (rw_mu (rsu (rcl i) 0 v)) ρ2)
        (rcons x (rw_mu (rsu (rcl i) 0 v')) ρ2')) as X2; [|split; [exact X2|auto]].
      apply se_binder; auto.
      eapply se_ext; [|exact Hv2]. intros z [Hz _]. auto.
  - pose proof (evs_num j IH es sc (S k) ρ ρ' μ μ' He
      (scope_up sc k (S k) ltac:(lia) Hs) Hρ Hm) as X.
    destruct (nums sc (S k) es) as [a n]. cbn [fst er ev] in *.
    eapply so_bind; [exact X|]. simpl. auto.
  - part IH e sc (S k). pose proof (surjective_pairing (numb sc n bs)) as E. rewrite E.
    cbn [fst er ev]. arg Y. intros v v' μ1 μ1' Hv Hm1.
    destruct v as [| |c vs|], v' as [| |c' vs'|]; simpl in Hv; try tauto; simpl; auto.
    destruct Hv as [-> Hv]. rewrite <- (same_len _ _ Hv).
    pose proof (same_sel sc n c' (rlen vs) bs ltac:(auto)
      (scope_up sc k n ltac:(lia) Hs)) as X.
    destruct (rsel _ _ bs) as [[xs b]|], (rsel _ _ (erb _)) as [[xs' b']|]; try tauto;
      simpl; auto.
    destruct X as (-> & N & B1 & B2 & i & B4 & ->).
    apply IH; auto using scope_hide. eapply se_bindV; eauto.
  - part IH e sc (S k). cbn [fst er ev]. arg Y. intros v v' μ1 μ1' Hv Hm1.
    destruct (sm_parts _ _ Hm1) as (B1 & B2 & B3 & B4 & B5). simpl. split.
    + eapply Forall2_length, B1.
    + unfold ralloc. rewrite B2. apply sm_mk; auto. apply Forall2_app; auto.
  - part IH e sc (S k). cbn [fst er ev]. arg Y. intros v v' μ1 μ1' Hv Hm1.
    destruct v as [| | |i], v' as [| | |i']; simpl in Hv; try tauto; simpl; auto.
    subst i'.
    destruct (sm_parts _ _ Hm1) as (B1 & _). pose proof (F2_err _ _ _ B1 i) as X.
    destruct (nth_error _ _), (nth_error _ _); try tauto; simpl; auto.
  - part IH e1 sc (S k). part IH e2 sc n. cbn [fst er ev].
    arg Y. intros f f' μ1 μ1' Hf Hm1. arg Y0. intros a a' μ2 μ2' Ha Hm2.
    destruct f as [| | |i], f' as [| | |i']; simpl in Hf; try tauto; simpl; auto.
    subst i'.
    destruct (sm_parts _ _ Hm2) as (B1 & B2 & B3 & B4 & B5).
    pose proof (F2_err _ _ _ B1 i) as X.
    destruct (nth_error _ _), (nth_error _ _); try tauto; simpl; auto. split; auto.
    unfold rupd. rewrite B2. apply sm_mk; auto. apply F2_upd; auto.
  - assert (sm (rflip μ) (rflip μ')) as X.
    { clear -Hm. destruct μ, μ'. simpl in *. intuition congruence. }
    destruct (sm_parts _ _ Hm) as (_ & B2 & B3 & _). cbn [fst er ev so].
    rewrite <- B2, <- B3.
    split; [destruct (orc μ (cnt μ)); simpl; auto|exact X].
  - part IH e sc (S k). cbn [fst er ev]. arg Y. intros v v' μ1 μ1' Hv Hm1.
    destruct (sm_parts _ _ Hm1) as (B1 & B2 & B3 & B4 & B5). simpl. split; auto.
    unfold rfork. rewrite B2. apply sm_mk; auto. apply Forall2_app; auto.
  - destruct (sm_parts _ _ Hm) as (_ & _ & _ & _ & B). simpl.
    destruct (nx μ), (nx μ'); try tauto; simpl; auto.
Qed.

(** ** Programs with threads *)

(** The labelled program. Thread 0 has the function with the label 0, and the subterms
    have the labels from 1. *)
Definition number (e : tm) : ltm := fst (num [] 1 e).
(** The relation between the threads of the 2 runs. *)
Definition sth (t t' : mthread) : Prop :=
  match t, t' with
  | mstart, mstart => True | mdone v, mdone v' => sv v v'
  | mlive f s, mlive f' s' => sv f f' ∧ Forall2 sm s s' | _, _ => False
  end.
(** The states that a thread continues with. *)
Lemma sm_next μ μ' μ1 μ1' : sm μ μ' → sm μ1 μ1' → sm (rnext μ μ1) (rnext μ' μ1').
Proof. destruct μ, μ'. simpl. tauto. Qed.
Lemma sm_script s s' : Forall2 sm s s' → ∀ μ μ', sm μ μ' →
  sm (rscript s μ) (rscript s' μ').
Proof.
  induction 1 as [|a b s s' H _ IH]; intros μ μ' Hm; [exact Hm|]. apply sm_next; auto.
Qed.
(** The call of a function that starts a thread. *)
Lemma mcall_num N f f' μ μ' : sv f f' → sm μ μ' → so sv (mcall N f μ) (mcall N f' μ').
Proof.
  destruct f as [|x e ρ| |], f' as [|y e' ρ'| |]; simpl; try tauto.
  intros (sc & i & [-> ->] & (B1 & B2) & B4) Hm.
  apply ev_num; auto; [apply scope_cons; auto|]. apply se_param; simpl; auto.
Qed.
(** The turn of 1 thread. *)
Lemma mstep_num N i μ μ' p p' : sm μ μ' → Forall2 sth p p' →
  match mstep N i (μ, p), mstep N i (μ', p') with
  | Some (μ1, p1), Some (μ1', p1') => sm μ1 μ1' ∧ Forall2 sth p1 p1'
  | None, None => True | _, _ => False
  end.
Proof.
  intros Hm Hp. unfold mstep. pose proof (F2_nth sth _ _ mstart mstart Hp I i) as Ht.
  assert (∀ f f' s s', sv f f' → Forall2 sm s s' →
    match (match mcall N f (rscript s μ) with
      | None => None | Some (Done v μ') => Some (μ', put_th mstart p i (mdone v))
      | Some (Stop μ') => Some (μ', put_th mstart p i (mlive f (s ++ [μ]))) end),
      (match mcall N f' (rscript s' μ') with
      | None => None | Some (Done v μ') => Some (μ', put_th mstart p' i (mdone v))
      | Some (Stop μ1) => Some (μ1, put_th mstart p' i (mlive f' (s' ++ [μ']))) end) with
    | Some (μ1, p1), Some (μ1', p1') => sm μ1 μ1' ∧ Forall2 sth p1 p1'
    | None, None => True | _, _ => False end) as K.
  { intros f f' s s' Hf Hs.
  pose proof (mcall_num N _ _ _ _ Hf (sm_script _ _ Hs _ _ Hm)) as X.
    destruct (mcall N f _) as [[v μ1|μ1]|], (mcall N f' _) as [[v' μ1'|μ1']|]; simpl in X;
      try tauto.
    - destruct X. split; auto. apply F2_put; simpl; auto.
    - split; auto. apply F2_put; simpl; auto. split; auto. apply Forall2_app; auto. }
  destruct (nth i p mstart), (nth i p' mstart); simpl in Ht; try tauto.
  - destruct (sm_parts _ _ Hm) as (_ & _ & _ & B & _). pose proof (F2_err _ _ _ B i) as X.
    destruct (nth_error (forks μ) i) as [f|], (nth_error (forks μ') i) as [f'|]; simpl;
      try tauto.
    apply (K f f' [] []); auto.
  - apply K; tauto.
Qed.
(** The turns of a schedule. *)
Lemma mexec_num N π : ∀ μ μ' p p', sm μ μ' → Forall2 sth p p' →
  match mexec N π (μ, p), mexec N π (μ', p') with
  | Some (μ1, p1), Some (μ1', p1') => sm μ1 μ1' ∧ Forall2 sth p1 p1'
  | None, None => True | _, _ => False
  end.
Proof.
  induction π as [|i π IH]; intros μ μ' p p' Hm Hp; cbn [mexec]; [auto|].
  pose proof (mstep_num N i _ _ _ _ Hm Hp) as X.
  destruct (mstep N i (μ, p)) as [[μ1 p1]|], (mstep N i (μ', p')) as [[μ1' p1']|];
    try tauto.
  destruct X. apply IH; auto.
Qed.
(** 2 scopes with the same names of the source program give the same labelled term. *)
Definition agr (sc sc' : list (var * nat)) : Prop :=
  ∀ x, plain x → find x sc = find x sc'.
Lemma agr_cons x k sc sc' : agr sc sc' → agr ((x, k) :: sc) ((x, k) :: sc').
Proof. intros H y Hy. simpl. rewrite (H y Hy). reflexivity. Qed.
Lemma agr_hide xs sc sc' : agr sc sc' → agr (hide xs sc) (hide xs sc').
Proof. intros H y Hy. rewrite !find_hide, (H y Hy). reflexivity. Qed.
(** The labelled term is the same for the 2 scopes. *)
Lemma num_ext : (∀ e sc sc' k, src e → agr sc sc' → num sc k e = num sc' k e) ∧
  (∀ es sc sc' k, srcs es → agr sc sc' → nums sc k es = nums sc' k es) ∧
  (∀ bs sc sc' k, srcb bs → agr sc sc' → numb sc k bs = numb sc' k bs).
Proof.
  apply tm_mutind; intros; cbn [num nums numb src srcs srcb] in *;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end; auto;
    try match goal with A : agr ?s ?s' |- context [(?x, ?k) :: ?s] =>
      pose proof (agr_cons x k s s' A) end;
    try match goal with A : agr ?s ?s' |- context [hide ?xs ?s] =>
      pose proof (agr_hide xs s s' A) end;
    repeat match goal with
    | IH : ∀ sc sc' k, src ?e → _, A : agr ?s ?s' |- context [num ?s ?k ?e] =>
      rewrite (IH s s' k) by auto; destruct (num s' k e)
    | IH : ∀ sc sc' k, srcs ?e → _, A : agr ?s ?s' |- context [nums ?s ?k ?e] =>
      rewrite (IH s s' k) by auto; destruct (nums s' k e)
    | IH : ∀ sc sc' k, srcb ?e → _, A : agr ?s ?s' |- context [numb ?s ?k ?e] =>
      rewrite (IH s s' k) by auto; destruct (numb s' k e)
    end; auto.
  rewrite (H0 x) by auto. reflexivity.
Qed.
(** The labelled program has the runs of the source program, for each schedule. *)
Theorem number_runs N π e ω : src e →
  match rexec N π (rinit e ω), rexec N π (rinit (er (number e)) ω) with
  | Some (μ, _), Some (μ', _) => sm μ μ' | None, None => True | _, _ => False
  end.
Proof.
  intros He.
  assert (∀ e', clean (fst (rinit e' ω))) as C.
  { intros e'. repeat constructor. }
  pose proof (exec_mid N π _ [] [] (C e) (Forall2_nil _)) as X1.
  pose proof (exec_mid N π _ [] [] (C (er (number e))) (Forall2_nil _)) as X2.
  assert (sm (fst (rinit e ω)) (fst (rinit (er (number e)) ω))) as M.
  { simpl. repeat split; auto. constructor; auto. exists [], 0.
    split; [split; [reflexivity|]|split; [split; [exact He|apply scope_nil]|exact I]].
    unfold number. rewrite (proj1 num_ext e [] [(par 0, 0)] 1 He); [reflexivity|].
    intros x Hx. simpl. destruct (String.eqb_spec x (par 0)) as [->|]; auto. }
  pose proof (mexec_num N π _ _ [] [] M (Forall2_nil _)) as X3.
  unfold rinit in *. cbn [fst] in *.
  repeat match goal with
  | H : match rexec N π ?c with _ => _ end |- _ => destruct (rexec N π c) as [[? ?]|]
  | H : match mexec N π ?c with _ => _ end |- _ => destruct (mexec N π c) as [[? ?]|]
  end; try tauto.
  destruct X1 as [-> _], X2 as [-> _], X3 as [X3 _]. exact X3.
Qed.

(** ** Values without functions *)

(** The value has only constructors. *)
Fixpoint data (v : rvl) : Prop :=
  match v with r_cstr _ vs => datas vs | _ => False end
with datas (vs : rvls) : Prop :=
  match vs with rvnil => True | rvcons v vs => data v ∧ datas vs end.
(** The labels do not change these values. *)
Lemma data_eq : (∀ v v', data v → sv v v' → v' = v) ∧ (∀ ρ : renv, True) ∧
  (∀ w : rwvl, True) ∧
  (∀ vs vs', datas vs → sl vs vs' → vs' = vs).
Proof.
  apply rvl_mutind; simpl; auto; try tauto.
  - intros c vs IH [?|? ? ?|c' vs'|?] H; simpl; try tauto. intros [-> X]. f_equal. auto.
  - intros [|? ?]; simpl; tauto.
  - intros v IHv vs IH [|v' vs'] [H1 H2]; simpl; try tauto. intros []. f_equal; auto.
Qed.
(** A source program and its labelled program give the same data. *)
Theorem number_data j e ω v μ : src e → data v →
  ev j e rnil (mk [] 0 ω [] None) = Some (Done v μ) →
  ∃ μ', ev j (er (number e)) rnil (mk [] 0 ω [] None) = Some (Done v μ').
Proof.
  intros He Hv E.
  pose proof (ev_num j e [] 1 rnil rnil (mk [] 0 ω [] None) (mk [] 0 ω [] None)
    He (scope_nil 1) I ltac:(simpl; auto)) as X.
  fold (number e) in X. rewrite E in X.
  destruct (ev j (er (number e)) _ _) as [[v' μ'|μ']|]; simpl in X; try tauto.
  destruct X as [X _]. apply data_eq in X; auto. subst. eauto.
Qed.

(** ** The numbers are distinct *)

(** The functions have distinct numbers, from [k] to the next number. *)
Theorem num_labels : (∀ e sc k (r := num sc k e), NoDup (map fst (fns (fst r))) ∧
    ∀ i, In i (map fst (fns (fst r))) → k <= i < snd r) ∧
  (∀ es sc k (r := nums sc k es), NoDup (map fst (fnss (fst r))) ∧
    ∀ i, In i (map fst (fnss (fst r))) → k <= i < snd r) ∧
  (∀ bs sc k (r := numb sc k bs), NoDup (map fst (fnsb (fst r))) ∧
    ∀ i, In i (map fst (fnsb (fst r))) → k <= i < snd r).
Proof.
  assert (∀ (l1 l2 : list nat) a b c d, NoDup l1 ∧ (∀ i, In i l1 → a <= i < b) →
    NoDup l2 ∧ (∀ i, In i l2 → c <= i < d) → b ≤ c → a ≤ b → c ≤ d →
    NoDup (l1 ++ l2) ∧ ∀ i, In i (l1 ++ l2) → a <= i < d) as K.
  { intros l1 l2 a b c d [N1 H1] [N2 H2] L1 L2 L3. split.
    - apply NoDup_app; auto. intros i I1 I2. specialize (H1 i I1). specialize (H2 i I2).
      lia.
    - intros i Hi.
      apply in_app_or in Hi as [Hi|Hi]; [specialize (H1 i Hi)|specialize (H2 i Hi)];
        lia. }
  assert (∀ (l : list nat) a b a', NoDup l ∧ (∀ i, In i l → a <= i < b) → a' ≤ a →
    NoDup l ∧ ∀ i, In i l → a' <= i < b) as K1.
  { intros l a b a' [N H] L. split; auto. intros i Hi. specialize (H i Hi). lia. }
  assert (∀ a b, NoDup (@nil nat) ∧ ∀ i, In i [] → a <= i < b) as K0.
  { intros a b. split; [constructor|intros i []]. }
  (** Use the induction hypothesis for each part. *)
  Ltac lb := repeat match goal with
    | H : ∀ sc k, _ ∧ _ |- context [num ?sc ?k ?e] =>
      match type of H with context [num _ _ e] => pose proof (H sc k); 
        pose proof (proj1 num_le e sc k); destruct (num sc k e) end
    | H : ∀ sc k, _ ∧ _ |- context [nums ?sc ?k ?e] =>
      match type of H with context [nums _ _ e] => pose proof (H sc k);
        pose proof (proj1 (proj2 num_le) e sc k); destruct (nums sc k e) end
    | H : ∀ sc k, _ ∧ _ |- context [numb ?sc ?k ?e] =>
      match type of H with context [numb _ _ e] => pose proof (H sc k);
        pose proof (proj2 (proj2 num_le) e sc k); destruct (numb sc k e) end end.
  apply tm_mutind; cbv zeta; cbn [num nums numb]; intros; lb;
    cbn [fst snd fns fnss fnsb map pt lb0] in *; rewrite ?map_app; auto;
    try (eapply K1; [eassumption|lia]);
      try (eapply K; [eapply K1; [eassumption|lia]|eassumption|lia..]).
  (** The case of a function. *)
  destruct H0 as [N B]. split.
  - simpl. constructor; auto. intros Hi. specialize (B _ Hi). lia.
  - intros i [<-|Hi]; [lia|]. specialize (B _ Hi). lia.
Qed.

(** ** The labels of a module *)

(** The scope [sc] after a shift of its labels. *)
Definition up (d : nat) : list (var * nat) → list (var * nat) :=
  map (fun p => (fst p, d + snd p)).
(** The rules for [up]. *)
Lemma find_up d x sc : find x (up d sc) = option_map (Nat.add d) (find x sc).
Proof. induction sc as [|[y i] sc IH]; simpl; auto. destruct (String.eqb x y); auto. Qed.
Lemma hide_up d xs sc : hide xs (up d sc) = up d (hide xs sc).
Proof.
  induction sc as [|[y i] sc IH]; simpl; auto. destruct (existsb _ _); simpl; auto.
  f_equal. auto.
Qed.
(** A change of the labels keeps a plain name. *)
Lemma rv_plain s x : plain x → rv s x = x.
Proof. intros H. unfold rv. rewrite H. reflexivity. Qed.
Lemma rv_plains s xs : Forall plain xs → map (rv s) xs = xs.
Proof. induction 1; simpl; f_equal; auto using rv_plain. Qed.
(** The labels from [k + d] are the labels from [k] after a shift by [d]. So the stored
    table of a module is also a table for the module in a larger program. *)
Theorem num_shift d : (∀ e sc k, src e → num (up d sc) (d + k) e =
    (rl (shift d) (fst (num sc k e)), d + snd (num sc k e))) ∧
  (∀ es sc k, srcs es → nums (up d sc) (d + k) es =
    (rls (shift d) (fst (nums sc k es)), d + snd (nums sc k es))) ∧
  (∀ bs sc k, srcb bs → numb (up d sc) (d + k) bs =
    (rlb (shift d) (fst (numb sc k bs)), d + snd (numb sc k bs))).
Proof.
  assert (∀ k, S (d + k) = d + S k) as Sh by (intros; lia).
  assert (∀ x k sc, (x, d + k) :: up d sc = up d ((x, k) :: sc)) as Sc by reflexivity.
  assert (∀ k e, num [] (d + k) e = num (up d []) (d + k) e) as Sn by reflexivity.
  apply tm_mutind; intros; cbn [num nums numb src srcs srcb] in *;
    repeat match goal with H : _ ∧ _ |- _ => destruct H end;
    rewrite ?hide_up, ?Sh, ?Sc;
    repeat match goal with
    | |- context [num [] (d + _) _] => rewrite Sn
    | IH : ∀ sc k, src ?e → _ |- context [num (up d ?s) (d + ?k) ?e] =>
      rewrite (IH s k) by auto; destruct (num s k e); cbn [fst snd]
    | IH : ∀ sc k, srcs ?e → _ |- context [nums (up d ?s) (d + ?k) ?e] =>
      rewrite (IH s k) by auto; destruct (nums s k e); cbn [fst snd]
    | IH : ∀ sc k, srcb ?e → _ |- context [numb (up d ?s) (d + ?k) ?e] =>
      rewrite (IH s k) by auto; destruct (numb s k e); cbn [fst snd]
    end; simpl; rewrite ?rv_plain, ?rv_plains by auto; auto.
  rewrite find_up. destruct (find x sc); simpl; rewrite ?rv_par, ?rv_plain; auto.
Qed.
(** The labels of a labelled program have the empty call string. *)
Lemma num_clean : (∀ e sc k, inn [] (fst (num sc k e)) = fst (num sc k e)) ∧
  (∀ es sc k, rls (strings (fun _ => [])) (fst (nums sc k es)) = fst (nums sc k es)) ∧
  (∀ bs sc k, rlb (strings (fun _ => [])) (fst (numb sc k bs)) = fst (numb sc k bs)).
Proof.
  assert (∀ k, rb (strings (fun _ => [])) (lb0 k) = lb0 k) as B by reflexivity.
  unfold inn. apply tm_mutind; intros; cbn [num nums numb];
    repeat match goal with
    | IH : ∀ sc k, _ = fst (num sc k ?e) |- context [num ?s ?k ?e] =>
      specialize (IH s k); destruct (num s k e); cbn [fst] in *
    | IH : ∀ sc k, _ = fst (nums sc k ?e) |- context [nums ?s ?k ?e] =>
      specialize (IH s k); destruct (nums s k e); cbn [fst] in *
    | IH : ∀ sc k, _ = fst (numb sc k ?e) |- context [numb ?s ?k ?e] =>
      specialize (IH s k); destruct (numb s k e); cbn [fst] in *
    end; cbn [fst rl rls rlb]; rewrite ?B, ?rv_strings; f_equal; auto.
  rewrite <- map_id. apply map_ext, rv_strings.
Qed.
