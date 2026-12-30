(** * Preconditions from the cases

    A case of a summary has conditions on the unknown inputs. So the conditions of the
    cases with a good result give a precondition of the term. For a call, the linking
    removes the conditions that the caller satisfies. The other conditions are the part of
    the state that the caller must ask from its own callers. A cell without a write keeps
    its value.

    ** Main definitions

    - [at_ad a i]: the address [a] stands for the cell [i].
    - [alias K n a b]: the conditions [K] say that 2 addresses are equal.
    - [never K]: no run satisfies the conditions [K].
    - [given W K]: the conditions [K] are true in the world [W].
    - [suffices ok C K]: each case that stays possible under [K] has the property [ok].
    - [pre ok C]: the preconditions of the property [ok]. The function [shrink] removes
      conditions that the property does not need.
    - [decided ok C]: the conditions of each case with the property suffice for it.
    - [pre_link k N σ m ok C]: the preconditions of a caller with the environment [σ] and
      the state [m].
    - [apart_of K a m]: the conditions [K] say that the state [m] has no write to [a].

    ** Main results

    - [never_ok]: the test for conditions that contradict each other is correct.
    - [pre_ok], [pre_link_ok]: each precondition is sufficient.
    - [pre_all], [pre_link_all]: no precondition is missing when the cases are decided.
    - [pre_exact]: 1 of the preconditions is true exactly when the result has the
      constructor name [c].
    - [frame_ok]: a cell that is apart from each write keeps its value.

    ** Notes

    - The conditions are a normal form of the assumptions on the inputs. The semantics
      computes on known values, so a condition is only about 2 addresses that it cannot
      compare, or about a shadow.
    - The theorems hold for a list of cases from linking, because linking gives a sound
      list of cases. So the proofs need no separate argument about the caller.
    - The lemmas hold for the 2 views of a condition. The analysis of 1 term uses the view
      [weak], and the analysis of a run uses the view [exact].
    - The preconditions are about the runs with a result. They do not say that the term
      has a result. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy.
From State Require PreemptRel.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases.
Import ListNotations.
Local Open Scope list_scope.

(** ** Facts about cells *)

Section world.
  Context (G : view).
  Context (J : nat) (W : option (renv * rst)) (HW : wfw W) (HE : W = None ∨ EvL J).
  Notation holds K := (Forall (tr_in G (seen J W)) K).
  (** The address [a] stands for the cell [i]. *)
  Definition at_ad (a : vl) (i : nat) : Prop :=
    ∃ a0, vw_v G a0 a ∧ Rv J W a0 (r_ad i).
  (** Equal addresses stand for 1 cell. *)
  Lemma at_same a b i j : same_vl a b = true → at_ad a i → at_ad b j → i = j.
  Proof.
    intros Q (a0 & A & Ra) (b0 & B & Rb).
    rewrite (vw_same_v G _ _ _ _ A B Q) in Ra. eapply R_ad; eauto.
  Qed.
  (** The meaning of the 2 kinds of conditions. *)
  Lemma tr_cmp a b r : tr_in G (seen J W) (Cmp a b r) →
    ∃ i j, at_ad a i ∧ at_ad b j ∧ r = Nat.eqb i j.
  Proof.
    intros (a0 & b0 & A & B & [(i & j & Ra & Rb & E)|E] & E'); [|congruence].
    exists i, j. unfold at_ad. eauto 10.
  Qed.
  Lemma tr_con m a c n : tr_in G (seen J W) (Con (Deref m a) c n) → ∃ i m0 μ1 vs,
    at_ad a i ∧ vw_m G m0 m ∧ Rm J W m0 μ1 ∧ nth_error (cells μ1) i = Some (r_cstr c vs) ∧
    rlen vs = n ∧ W ≠ None.
  Proof.
    intros (s0 & A & vs & R & E). apply vw_deref in A as (m0 & a0 & -> & A1 & A2).
    inversion R as [| | |? ? μ1 i ? Nw R1 R2 N| |]; subst.
    exists i, m0, μ1, vs. unfold at_ad. eauto 10.
  Qed.

  (** ** The normal form under aliases *)

  (** The conditions [K] say that the addresses [a] and [b] are equal, in at most [n]
      steps. *)
  Fixpoint alias (K : list cnd) (n : nat) (a b : vl) : bool :=
    same_vl a b ||
    match n with
    | 0 => false
    | S n => existsb (fun q => match q with
        | Cmp x y true => (same_vl a x && alias K n y b) || (same_vl a y && alias K n x b)
        | _ => false end) K
    end%bool.
  Lemma alias_ok K n a b i j : holds K → alias K n a b = true →
    at_ad a i → at_ad b j → i = j.
  Proof.
    intros HK. rewrite Forall_forall in HK. revert a i.
    induction n as [|n IH]; intros a i Q A B; cbn [alias] in Q;
      apply orb_prop in Q as [Q|Q]; try discriminate; try (eapply at_same; eauto; fail).
    apply existsb_exists in Q as (q & Iq & Q). specialize (HK q Iq).
    destruct q as [x y [|]|]; try discriminate.
    apply tr_cmp in HK as (i1 & j1 & X & Y & E). symmetry in E. apply Nat.eqb_eq in E.
    subst j1. apply orb_prop in Q as [Q|Q]; apply andb_prop in Q as [Q1 Q2].
    - rewrite (at_same _ _ _ _ Q1 A X). eauto.
    - rewrite (at_same _ _ _ _ Q1 A Y). eauto.
  Qed.
  (** 2 conditions of [K] contradict each other: 1 cell has 2 constructors, or 2 equal
      addresses are different. *)
  Definition against (K : list cnd) (q q' : cnd) : bool :=
    let n := List.length K in
    clash q q' ||
    match q, q' with
    | Con (Deref m a) c i, Con (Deref m' a') c' i' =>
      same_st m m' && alias K n a a' && negb (String.eqb c c' && Nat.eqb i i')
    | Cmp a b false, _ => alias K n a b
    | _, _ => false
    end%bool.
  (** No run satisfies the conditions [K]. *)
  Definition never (K : list cnd) : bool := existsb (fun q => existsb (against K q) K) K.
  Lemma never_ok K : holds K → never K = true → False.
  Proof.
    intros HK Q. pose proof HK as HK'. rewrite Forall_forall in HK'.
    apply existsb_exists in Q as (q & I & Q). apply existsb_exists in Q as (q' & I' & Q).
    pose proof (HK' q I) as T. pose proof (HK' q' I') as T'.
    unfold against in Q. apply orb_prop in Q as [Q|Q].
    { eapply (clash_ok (seen J W) (good_seen J W HW HE)); eauto. }
    destruct q as [a b [|]|s c n]; try discriminate.
    - apply tr_cmp in T as (i & j & A & B & E).
      rewrite (alias_ok _ _ _ _ _ _ HK Q A B), Nat.eqb_refl in E. discriminate.
    - destruct s as [| | |m a| |]; try discriminate.
      destruct q' as [|s' c' n']; try discriminate.
      destruct s' as [| | |m' a'| |]; try discriminate.
      apply andb_prop in Q as [Q Q3]. apply andb_prop in Q as [Q1 Q2].
      apply tr_con in T as (i & m0 & μ1 & vs & A & Hm & R & N & <- & Nw).
      apply tr_con in T' as (i' & m1 & μ2 & vs' & A' & Hm' & R' & N' & <- & _).
      rewrite <- (alias_ok _ _ _ _ _ _ HK Q2 A A') in N'.
      rewrite <- (vw_same_m G _ _ _ _ Hm Hm' Q1) in R'.
      destruct A as (a0 & A & Ra).
      pose proof (Rs_deref J W _ _ _ _ _ Nw R Ra N) as S1.
      pose proof (Rs_deref J W _ _ _ _ _ Nw R' Ra N') as S2.
      pose proof (proj1 (proj2 (R_det J W HW HE)) _ _ S1 _ S2) as E. simpl in E.
      injection E as <- E. rewrite String.eqb_refl in Q3.
      rewrite <- !len_lift, E, Nat.eqb_refl in Q3. discriminate.
  Qed.
End world.

(** More fuel for the calls keeps a true condition. *)
Lemma tr_mono G J J' W q : J ≤ J' → tr_in G (seen J W) q → tr_in G (seen J' W) q.
Proof.
  intros L. pose proof (R_mono J J' W L) as (_ & Ms & _ & _ & Mv & _).
  destruct q as [a b r|s c n]; simpl.
  - intros (a0 & b0 & A & B & [(i & j & Ra & Rb & E)|E] & E'); [|congruence].
    exists a0, b0. repeat split; auto. left. eauto 10.
  - intros (s0 & A & vs & R & E). exists s0. eauto 10.
Qed.

(** ** Sufficient preconditions *)

Section pre.
  Context {A : Type}.
  (** The conditions [K] are true in the world [W]. *)
  Definition given_in (G : view) (W : option (renv * rst)) (K : list cnd) : Prop :=
    ∃ J, Forall (tr_in G (seen J W)) K.
  Notation given := (given_in weak).
  (** The cases of [C] that are possible when the conditions [K] are true. *)
  Definition spec (K : list cnd) (C : cs A) : cs A :=
    filter (fun p => negb (never (K ++ fst p))) C.
  Lemma spec_in G W J K C K' (p : A) : wfw W → given_in G W K → In (K', p) C →
    Forall (tr_in G (seen J W)) K' → In (K', p) (spec K C).
  Proof.
    intros HW (J0 & HK) I F. apply filter_In. split; auto. cbn [fst].
    destruct (never _) eqn:Q; auto. exfalso. set (J1 := Nat.max J J0).
    apply (never_ok G J1 W HW (or_intror (ev_lift J1)) (K ++ K')); auto. apply Forall_app.
    split; (eapply Forall_impl; [|eassumption]); intros q; apply tr_mono; lia.
  Qed.
  Context (ok : A → bool) (C : cs A).
  (** The conditions [K] are possible, and each case that stays possible has the property
      [ok]. *)
  Definition suffices (K : list cnd) : bool :=
    negb (never K) && forallb (fun p => ok (snd p)) (spec K C).
  (** Remove each condition that the property does not need. The list [K1] has the
      conditions that stay. *)
  Fixpoint shrink (K1 K : list cnd) : list cnd :=
    match K with
    | [] => K1
    | q :: K => shrink (if suffices (K1 ++ K) then K1 else K1 ++ [q]) K
    end.
  (** The conditions that stay are sufficient, and each of them is a condition of [K]. *)
  Lemma shrink_ok K : ∀ K1, suffices (K1 ++ K) = true → suffices (shrink K1 K) = true.
  Proof.
    induction K as [|q K IH]; intros K1 Q; cbn [shrink]; [now rewrite app_nil_r in Q|].
    apply IH. destruct (suffices (K1 ++ K)) eqn:E; [exact E|]. now rewrite <- app_assoc.
  Qed.
  Lemma shrink_sub K q : ∀ K1, In q (shrink K1 K) → In q K1 ∨ In q K.
  Proof.
    induction K as [|q0 K IH]; intros K1 I; cbn [shrink] in I; auto.
    destruct (IH _ I) as [H|H]; simpl; auto. destruct (suffices (K1 ++ K)); auto.
    apply in_app_iff in H as [H|[H|[]]]; auto.
  Qed.
  (** Remove each list that has all conditions of another list. *)
  Fixpoint weakest (Ks1 Ks : list (list cnd)) : list (list cnd) :=
    match Ks with
    | [] => rev Ks1
    | K :: Ks => weakest
        (if existsb (fun K' => forallb (fun q => existsb (dup q) K) K') Ks1 then Ks1
         else K :: Ks1) Ks
    end.
  (** Each list that stays is 1 of the lists. If 1 of the lists is true, then 1 of the
      lists that stay is true. *)
  Lemma weakest_in Ks : ∀ Ks1 K, In K (weakest Ks1 Ks) → In K Ks1 ∨ In K Ks.
  Proof.
    induction Ks as [|K0 Ks IH]; intros Ks1 K I; cbn [weakest] in I;
      [left; now apply in_rev|]. destruct (IH _ _ I) as [H|H]; [|simpl; auto].
    destruct (existsb _ Ks1); [auto|]. destruct H; simpl; auto.
  Qed.
  Lemma weakest_all G δ Ks : good δ → ∀ Ks1, some_in G δ Ks1 ∨ some_in G δ Ks →
    some_in G δ (weakest Ks1 Ks).
  Proof.
    intros H. induction Ks as [|K Ks IH]; intros Ks1 T; cbn [weakest].
    - destruct T as [(K & I & F)|(K & [] & _)]. exists K. split; auto.
      now apply in_rev in I.
    - apply IH. destruct (existsb _ Ks1) eqn:E.
      + destruct T as [T|(K0 & [<-|I] & F)]; [auto| |right; exists K0; auto].
        left. apply existsb_exists in E as (K' & I & E). exists K'. split; auto.
        rewrite Forall_forall in *. intros q Iq. rewrite forallb_forall in E.
        apply E, existsb_exists in Iq as (q' & Iq' & Q).
        exact (dup_ok δ H G q q' Q (F _ Iq')).
      + destruct T as [(K0 & I & F)|(K0 & [<-|I] & F)];
          [left; exists K0|left; exists K|right; exists K0]; simpl; auto.
  Qed.
  (** The preconditions of the property [ok]. *)
  Definition pre : list (list cnd) :=
    weakest [] (map (shrink []) (filter suffices (map fst C))).
  (** Each precondition is sufficient. *)
  Lemma pre_in K : In K pre → suffices K = true.
  Proof.
    intros I. apply weakest_in in I as [[]|I]. apply in_map_iff in I as (K0 & <- & I).
    apply filter_In in I as [_ I]. now apply shrink_ok.
  Qed.
  (** The conditions of each case with the property [ok] suffice for the property. *)
  Definition decided : bool :=
    forallb (fun p => negb (ok (snd p)) || suffices (fst p)) C.
  (** A case has the property [ok] when its conditions and a precondition are true. *)
  Lemma pre_case G W J K K' p : wfw W → In K pre → given_in G W K → In (K', p) C →
    Forall (tr_in G (seen J W)) K' → ok p = true.
  Proof.
    intros HW I HK Ip F. apply pre_in, andb_prop in I as [_ I].
    rewrite forallb_forall in I. exact (I _ (spec_in G W J K C K' p HW HK Ip F)).
  Qed.
  (** A precondition is true when the conditions of a case with the property [ok] are
      true. *)
  Lemma pre_miss G W J K p : wfw W → decided = true → In (K, p) C → ok p = true →
    Forall (tr_in G (seen J W)) K → ∃ K, In K pre ∧ given_in G W K.
  Proof.
    intros HW D I O F. unfold decided in D. rewrite forallb_forall in D.
    specialize (D _ I). cbn [fst snd] in D. rewrite O in D. cbn [negb orb] in D.
    destruct (weakest_all G (seen J W) (map (shrink []) (filter suffices (map fst C)))
      (good_seen J W HW (or_intror (ev_lift J))) []) as (K' & I' & F').
    - right. exists (shrink [] K). split.
      + apply in_map, filter_In. split; auto. now apply (in_map fst) in I.
      + rewrite Forall_forall in *. intros q Iq. apply shrink_sub in Iq as [[]|Iq]. auto.
    - exists K'. split; auto. now exists J.
  Qed.
End pre.
Notation given := (given_in weak).
(** Each condition list of [pre] is a sufficient precondition. *)
Theorem pre_ok W r μ' C ok K : wfw W → shows gcs W (Done r μ') C → In K (pre ok C) →
  given W K → ∃ p, ok p = true ∧ tells W r μ' p.
Proof.
  intros HW S I HK. destruct (shows_case W r μ' C HW S) as (J & K' & p & Ip & F & T).
  exists p. split; auto. eapply pre_case; eauto.
Qed.
(** No precondition is missing. If all conditions in [pre] are false for a run, then a
    case without the property [ok] tells its result. *)
Theorem pre_all W r μ' C ok : wfw W → shows gcs W (Done r μ') C → decided ok C = true →
  (∃ K, In K (pre ok C) ∧ given W K) ∨
  ∃ K p, In (K, p) C ∧ ok p = false ∧ tells W r μ' p.
Proof.
  intros HW S D. destruct (shows_case W r μ' C HW S) as (J & K & p & I & F & T).
  destruct (ok p) eqn:O; [left; eapply pre_miss; eauto|right; exists K, p; auto].
Qed.
(** The result is the constructor [c]. *)
Definition ends (c : cstr) (p : vl * st) : bool :=
  match fst p with vl_cstr c' _ => String.eqb c c' | _ => false end.
(** A case that ends with [c] tells that the result has the name [c]. *)
Lemma ends_ok c W r μ' p : ends c p = true → tells W r μ' p → ∃ rs, r = r_cstr c rs.
Proof.
  destruct p as [v m]. intros Q T. apply (tells_con _ _ _ _ _ T).
  destruct v; try discriminate. apply String.eqb_eq in Q as <-. eexists. reflexivity.
Qed.
(** The result of a case is known. *)
Definition known (p : vl * st) : bool :=
  match fst p with vl_cstr _ _ => true | _ => false end.
(** When the result has the name [c], a case with a known result ends with [c]. *)
Lemma known_ok c W rs μ' p : known p = true → tells W (r_cstr c rs) μ' p →
  ends c p = true.
Proof.
  destruct p as [v m]. intros Q (J & [v0 m0] & [L _] & [G _]). simpl in *.
  destruct v; try discriminate. inversion G; subst. inversion L; subst.
  apply String.eqb_refl.
Qed.
(** When the result of each case is known, 1 of the preconditions is true exactly when the
    result is the constructor [c]. *)
Theorem pre_exact k N e c ρ μ j r μ' (C := den_in (cases k N) e) :
  rwf_env anyl 0 ρ → rwf_st anyl μ → decided (ends c) C = true →
  forallb (fun q => known (snd q)) C = true → ev j e ρ μ = Some (Done r μ') →
  (∃ rs, r = r_cstr c rs) ↔ ∃ K, In K (pre (ends c) C) ∧ given (Some (ρ, μ)) K.
Proof.
  intros W1 W2 D Kn E.
  pose proof (denote_shows (cases k N) _ _ _ _ _ (cases_ops k N) ρ μ j e _ W1 W2 E) as Sh.
  split.
  - intros (rs & ->).
    destruct (pre_all (Some (ρ, μ)) _ _ _ _ (conj W1 W2) Sh D) as
      [H|(K & p & I & Q & T)]; [exact H|].
    rewrite forallb_forall in Kn. pose proof (known_ok _ _ _ _ _ (Kn _ I) T) as Q'.
    cbn [snd] in Q'. rewrite Q in Q'. discriminate Q'.
  - intros (K & I & HK).
    destruct (pre_ok (Some (ρ, μ)) _ _ _ _ K (conj W1 W2) Sh I HK) as (p & Q & T).
    exact (ends_ok _ _ _ _ _ Q T).
Qed.
(** The caller has the environment [σ] and the state [m]. Its known part removes
    conditions of the callee, and the other conditions stay as the precondition of the
    caller. *)
Definition pre_link (k : option nat) (N : nat) (σ : nv) (m : st) (ok : vl * st → bool)
  (C : cs (vl * st)) : list (list cnd) := pre ok (link_c k N σ m C).
(** Each precondition of the caller is sufficient for the callee. *)
Theorem pre_link_ok k N W0 σ m ρ μ σ' m' e ok K j r μ' : wfw W0 → means W0 σ m ρ μ →
  co_nv is_top eq σ σ' → co_st is_top eq m m' →
  In K (pre_link k N σ' m' ok (den_in (cases k N) e)) → given W0 K →
  ev j e ρ μ = Some (Done r μ') → ∃ p, ok p = true ∧ tells W0 r μ' p.
Proof.
  intros HW HM G1 G2 I HK E. eapply pre_ok; eauto.
  exact (eval_shows (fun e => e) _ _ _ _ (eval_ok _ _ _ _ _ _ (cases_ops k N))
    W0 σ m ρ μ σ' m' j e _ HW HM G1 G2 E).
Qed.
(** The caller also finds each precondition. *)
Theorem pre_link_all k N W0 σ m ρ μ σ' m' e ok j r μ' (C := den_in (cases k N) e) :
  wfw W0 → means W0 σ m ρ μ → co_nv is_top eq σ σ' → co_st is_top eq m m' →
  decided ok (link_c k N σ' m' C) = true → ev j e ρ μ = Some (Done r μ') →
  (∃ K, In K (pre_link k N σ' m' ok C) ∧ given W0 K) ∨
  ∃ K p, In (K, p) (link_c k N σ' m' C) ∧ ok p = false ∧ tells W0 r μ' p.
Proof.
  intros HW HM G1 G2 D E. eapply pre_all; eauto.
  exact (eval_shows (fun e => e) _ _ _ _ (eval_ok _ _ _ _ _ _ (cases_ops k N))
    W0 σ m ρ μ σ' m' j e _ HW HM G1 G2 E).
Qed.

(** ** The frame *)

(** The state [m] has the start state [Init] and the writes to the addresses in the
    result. *)
Fixpoint wrs (m : st) : option (list vl) :=
  match m with
  | st_ans Init => Some []
  | st_ref m _ | st_flip m | st_fork m _ => wrs m
  | st_put m b _ => match wrs m with Some l => Some (b :: l) | None => None end
  | _ => None
  end.
(** The conditions [K] say that each write to [m] has a different address than [a]. *)
Definition apart_of (K : list cnd) (a : vl) (m : st) : bool :=
  match wrs m with
  | None => false
  | Some l => forallb (fun b => existsb (dup (Cmp a b false)) K) l
  end.
(** A cell that is apart from each write keeps its value. *)
Theorem frame_ok J ρ μ K a i m0 m μ' : wfw (Some (ρ, μ)) →
  Forall (tr (seen J (Some (ρ, μ)))) K → at_ad weak J (Some (ρ, μ)) a i →
  co_st is_top eq m0 m → Rm J (Some (ρ, μ)) m0 μ' → apart_of K a m = true →
  i < List.length (cells μ) → nth_error (cells μ') i = nth_error (cells μ) i.
Proof.
  intros HW HK HA G R Q L. set (W := Some (ρ, μ)) in *. unfold apart_of in Q.
  assert (W = None ∨ EvL J) as HE by (right; apply ev_lift).
  assert (∀ m m0 μ' l, co_st is_top eq m0 m → Rm J W m0 μ' → wrs m = Some l →
    forallb (fun b => existsb (dup (Cmp a b false)) K) l = true →
    List.length (cells μ) ≤ List.length (cells μ') ∧
      nth_error (cells μ') i = nth_error (cells μ) i) as X;
    [|destruct (wrs m) as [l|] eqn:E; [|discriminate]; eapply X; eauto].
  clear m m0 μ' G R Q. intros m.
  induction m as [ω|c|m v IH|m b v IH|m IH|m v IH|m m1 IH _] using st_ind1;
    intros m0 μ' l G R E Q; cbn [wrs] in E; try discriminate.
  - destruct c; try discriminate. inversion G as [? ? X| |c ? Y| | | | |]; subst;
      [discriminate X|]. inversion Y; subst. inversion R as [|? r1 ? R3| | | | |]; subst.
    inversion R3 as [? ? E3| | | |]; subst. injection E3 as <- <-. auto.
  - inversion G as [| | |m2 ? v0 ? G1 _| | | |]; subst.
    inversion R as [| |? ? μ2 r R1 _| | | |]; subst.
    destruct (IH _ _ _ G1 R1 E Q) as [L1 E1]. simpl. rewrite length_app. split; [lia|].
    rewrite nth_error_app1 by lia. exact E1.
  - inversion G as [| | | |m2 ? b0 ? v0 ? G1 G2 G3| | |]; subst.
    inversion R as [| | |? ? ? μ2 j r R1 R2 L2 R3| | |]; subst.
    destruct (wrs m) as [l1|]; [|discriminate]. injection E as <-.
    cbn [forallb] in Q. apply andb_prop in Q as [Q1 Q2].
    destruct (IH _ _ _ G1 R1 eq_refl Q2) as [L1 E1]. simpl. rewrite PreemptRel.upd_len.
    split; [lia|]. rewrite PreemptRel.upd_ne; [exact E1|]. intros ->.
    apply existsb_exists in Q1 as (q & Iq & Q1). rewrite Forall_forall in HK.
    specialize (HK q Iq). destruct q as [x y [|]|]; try discriminate. cbn [dup eqb] in Q1.
    apply tr_cmp in HK as (i1 & j1 & X & Y & Eij).
    assert (∀ z, same_vl b z = true → at_ad weak J W b i) as Ab.
    { intros z Qz. exists b0. split; [|exact R2]. apply (strict_all none);
        [now apply up_all|]. destruct same_rank_l as (_ & _ & _ & _ & Lv & _).
      exact (Lv _ _ Qz). }
    apply orb_prop in Q1 as [Q1|Q1]; apply andb_prop in Q1 as [Q3 Q4];
      pose proof (fun j => at_same weak J W HW HE _ _ i j Q3 HA) as Xa;
      pose proof (fun j => at_same weak J W HW HE _ _ i j Q4 (Ab _ Q4)) as Xb.
    + rewrite <- (Xa _ X), <- (Xb _ Y), Nat.eqb_refl in Eij. discriminate.
    + rewrite <- (Xa _ Y), <- (Xb _ X), Nat.eqb_refl in Eij. discriminate.
  - inversion G; subst. inversion R as [| | | |? μ2 R1| |]; subst. simpl. eauto.
  - inversion G; subst. inversion R as [| | | | |? ? μ2 ? R1 _|]; subst. simpl. eauto.
Qed.
