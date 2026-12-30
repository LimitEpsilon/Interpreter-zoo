(** * The cases of a run before linking

    A group of threads runs in the order of a finite schedule. The group calls unknown
    functions. The run is a trace, and its branch nodes ask what the unknown code does. So
    the paths of the trace are the cases of the run. The conditions of the good cases tell
    what the group needs from the library.

    ** Main definitions

    - [paths t]: the cases of the trace [t]. Each case has the conditions of its branch
      nodes and a leaf. The leaf is [None] when the trace ends without a leaf.
    - [ended ok]: the run did all moves, and the last configuration has the property [ok].
    - [needs ok t]: the preconditions of the property [ok] for the run [t].

    ** Main results

    - [run_case]: each outcome of the interpreter has a case with true conditions.
    - [linked_case]: the same after linking. The trace before linking stays the same.
    - [run_needs]: each precondition is sufficient, in each world. So each library that
      satisfies it is good for the group.
    - [linked_needs]: each precondition that stays after linking is sufficient.
    - [turn_done], [turn_stop], [cell_after]: what the conditions say about the function
      of the library.

    ** Notes

    - The summary of the group is the run with a fixed fuel [N]. More fuel only extends
      this trace. So a path with a leaf stays the same with more fuel. A path without a
      leaf is a case that the analysis does not know. The analysis needs no top value.
    - A path also has no leaf when the run fails. An example is a move of a thread that is
      done. The analysis does not find the difference.
    - The conditions and the leaves of a run have the same closures as the semantics. So
      the truth of a condition uses the view [exact].
    - 1 case can have conditions that no library satisfies. For example, a thread runs
      again from its start in its second turn. The names of the 2 calls do not show that
      the second call has the same first turn. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy.
From State Require Exec.
From State Require Import Schedule Group.
From Analysis Require Import Framework Valuation Cases Precond.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Notation residual := Exec.residual.
Notation wf_mv := Exec.wf_mv.

(** ** The paths of a trace *)

(** The cases of a trace. A branch adds 1 condition, and a guard adds nothing. *)
Fixpoint paths {A} (t : trace A) : cs (option A) :=
  match t with
  | Bot => [([], None)] | Ret a => [([], Some a)] | Guard _ t => paths t
  | Match s bs => flat_map (fun b =>
      map (fun p => (Con s (fst (fst b)) (snd (fst b)) :: fst p, snd p))
        (paths (snd b))) bs
  end.
Notation holds J W K := (Forall (tr_in exact (seen J W)) K).

Section paths.
  Context {A : Type} (δ : valuation).
  (** A case of [t] for the leaf [a]: its conditions are true, and it has the leaf [a] or
      no leaf. *)
  Definition covers (t : trace A) (a : A) : Prop :=
    ∃ K o, In (K, o) (paths t) ∧ Forall (tr_in exact δ) K ∧ ∀ b, o = Some b → b = a.
  (** The path of a longer trace has a case in the shorter trace. *)
  Lemma paths_ok : ∀ t t' a, tle t t' → pth δ t' a → covers t a.
  Proof.
    apply (tree_mutind (fun t => ∀ t' a, tle t t' → pth δ t' a → covers t a)
      (fun bs => ∀ bs' a c n, all2 tle bs bs' → pth δ (sel c n bs') a →
        ∃ b, In b bs ∧ fst b = (c, n) ∧ covers (snd b) a)).
    - intros t' a _ _. exists [], None. simpl. repeat split; auto. discriminate.
    - intros a t' a' -> P. apply pth_ret in P as ->. exists [], (Some a). simpl.
      repeat split; auto. congruence.
    - intros u t IH t' a (t1 & -> & L) P. apply pth_guard in P. exact (IH t1 a L P).
    - intros s bs IH t' a (bs' & -> & L) P. apply pth_match in P as (c & n & C & P).
      destruct (IH bs' a c n L P) as (b & I & E & K & o & Ip & F & O).
      exists (Con s c n :: K), o. repeat split; auto.
      + cbn [paths]. apply in_flat_map. exists b. split; auto. apply in_map_iff.
        exists (K, o). rewrite E. auto.
      + constructor; auto. exists s. split; [exact eq_refl|exact C].
    - intros [|b bs'] a c n L P; [destruct P|destruct L].
    - intros c1 n1 t bs IHt IHb [|[p' t'] bs'] a c n L P; [destruct L|].
      destruct L as [Ep [Lt Lb]]. simpl in Ep, Lt. subst p'. cbn [sel] in P.
      destruct (String.eqb c c1 && Nat.eqb n n1)%bool eqn:B.
      + apply andb_prop in B as [B1 B2]. apply String.eqb_eq in B1.
        apply Nat.eqb_eq in B2. subst. exists (c1, n1, t). simpl. eauto.
      + destruct (IHb bs' a c n Lb P) as (b & I & E & K). exists b. simpl. auto.
  Qed.
End paths.

(** Each element of a chain has a case for the property that the chain has. *)
Lemma chain_case {A} J W (Q : A → Prop) (t : nat → trace A) N : chain t →
  from (world J W Observer.none) Q t →
  ∃ K o, In (K, o) (paths (t N)) ∧ holds J W K ∧ ∀ a, o = Some a → Q a.
Proof.
  intros C (n0 & F). specialize (F (Nat.max n0 N) (Nat.le_max_l _ _)).
  assert (wp (eye (seen J W)) Q (t (Nat.max n0 N))) as F1.
  { eapply wp_ole; [| |exact F]; auto. repeat split; simpl; auto.
    intros u (c & μ & _ & _ & []). }
  apply wp_pth in F1 as (a & P & Ha).
  destruct (paths_ok (seen J W) _ _ a (C N _ (Nat.le_max_r n0 N)) P)
    as (K & o & I & T & O). exists K, o. repeat split; auto. intros b E.
  now rewrite (O b E).
Qed.

(** ** The cases of a run *)

(** The leaf [r] has the outcome [d'] of the interpreter. *)
Definition tells_run (W : option (renv * rst)) (d' : rst * list mthread)
  (o : option residual) : Prop :=
  ∀ r, o = Some r → ∃ J N, ends_at J W N d' r.

(** The moves and the configuration of a run are well formed. *)
Lemma wf_run_in J W π π' c d : wfw W → Rr J W (π, c) (π', d) →
  Forall wf_mv π ∧ Exec.wf_cf c.
Proof.
  intros HW [Hπ Hc].
  split; [exact (Rmv_wf J W π π' HW Hπ)|exact (Rg_wf J W c d HW Hc)].
Qed.
(** Each outcome of the interpreter has a case with true conditions. *)
Theorem run_case J W π π' c d N M d' : wfw W → Rr J W (π, c) (π', d) →
  mrun M π' d = Some d' → ∃ J' K o, In (K, o) (paths (Exec.run N π c)) ∧
    holds J' W K ∧ tells_run W d' o.
Proof.
  intros HW H E. set (J1 := Nat.max J M).
  destruct (wf_run_in J W π π' c d HW H) as [Wπ Wc].
  assert (Rr J1 W (π, c) (π', d)) as H'.
  { destruct H as [Hπ Hc]. split; [|exact (Rg_up _ _ _ _ _ (Nat.le_max_l J M) Hc)].
    eapply F2_mono; [|exact Hπ]. intros ? ?. apply Rmv_up, Nat.le_max_l. }
  destruct (chain_case J1 W _ (fun n => Exec.run n π c) N (Exec.chain_run π c Wπ Wc)
    (run_fwd J1 W M HW (Nat.le_max_r J M) π π' c d d' H' E)) as (K & o & I & F & T).
  exists J1, K, o. repeat split; auto. intros r Er. exists J1, M. auto.
Qed.

Section link.
  (** The library has the environment [σ] and the state [m]. *)
  Context (W : option (renv * rst)) (HW : wfw W) (σ : nv) (m : st) (ρ : renv) (μ : rst).
  Context (HM : means W σ m ρ μ).
  (** After linking into the run, each outcome has a case with true conditions. *)
  Theorem linked_case J π π' c d N M d' : Rr J (Some (ρ, μ)) (π, c) (π', d) →
    mrun M π' d = Some d' →
    ∃ J' K o, In (K, o) (paths (link_run N σ m (Exec.run N π c))) ∧
      holds J' W K ∧ tells_run W d' o.
  Proof.
    intros H E. destruct HM as (J0 & Hσ & Hm).
    destruct (proj1 (group_link W HW J0 σ m ρ μ Hσ Hm J π π' c d H) M d' E) as (J1 & F).
    assert (wfw (Some (ρ, μ))) as WWi.
    { split; [apply (Re_wf J0 W HW _ _ Hσ)|apply (Rm_wf J0 W HW _ _ Hm)]. }
    destruct (wf_run_in J _ π π' c d WWi H) as [Wπ Wc].
    destruct (chain_case J1 W _ (fun n => link_run n σ m (Exec.run n π c)) N
      (chain_link_run σ m _ (proj1 (Re_wf J0 W HW _ _ Hσ)) (proj1 (Rm_wf J0 W HW _ _ Hm))
        (Exec.chain_run π c Wπ Wc) (fun n => Exec.wf_run n π c Wπ Wc)) F)
      as (K & o & I & T & Q).
    exists J1, K, o. repeat split; auto. intros r Er. exists J1, M. auto.
  Qed.
End link.

(** ** Preconditions *)

(** The run did all moves, and the last configuration has the property [ok]. *)
Definition ended (ok : Exec.config → bool) (o : option residual) : bool :=
  match o with Some ([], c) => ok c | _ => false end.
(** The preconditions of the property [ok]. *)
Definition needs (ok : Exec.config → bool) (t : trace residual) : list (list cnd) :=
  pre (ended ok) (paths t).
(** A case with the property [ok] has a configuration for the outcome. *)
Lemma ended_ok ok W d' o : ended ok o = true → tells_run W d' o →
  ∃ J c', ok c' = true ∧ Rg J W c' d'.
Proof.
  destruct o as [[[|a π] c']|]; try discriminate. intros O T.
  destruct (T _ eq_refl) as (J & N & _ & [π2 d2] & [H1 H2] & E). cbn [fst snd] in *.
  inversion H1; subst. injection E as ->. eauto.
Qed.
(** Each precondition is sufficient, in each world that satisfies it. The world has the
    library. So the analysis of the group does not read the library. *)
Theorem run_needs J W π π' c d N M d' ok K : wfw W → Rr J W (π, c) (π', d) →
  In K (needs ok (Exec.run N π c)) → given_in exact W K → mrun M π' d = Some d' →
  ∃ J' c', ok c' = true ∧ Rg J' W c' d'.
Proof.
  intros HW H I G E. destruct (run_case J W π π' c d N M d' HW H E)
    as (J1 & K1 & o & I1 & F & T).
  eapply ended_ok; [|exact T]. eapply pre_case; eauto.
Qed.
(** Linking removes the conditions that the library satisfies. The conditions that stay
    are about the unknown parts of the library, and they are sufficient. *)
Theorem linked_needs W σ m ρ μ J π π' c d N M d' ok K : wfw W → means W σ m ρ μ →
  Rr J (Some (ρ, μ)) (π, c) (π', d) →
  In K (needs ok (link_run N σ m (Exec.run N π c))) → given_in exact W K →
  mrun M π' d = Some d' → ∃ J' c', ok c' = true ∧ Rg J' W c' d'.
Proof.
  intros HW HM H I G E.
  destruct (linked_case W HW σ m ρ μ HM J π π' c d N M d' H E)
    as (J1 & K1 & o & I1 & F & T).
  eapply ended_ok; [|exact T]. eapply pre_case; eauto.
Qed.

(** ** The meaning of the conditions *)

Section library.
  (** The unknown function [s] is the function [fun x => e] of the library. The call gives
      the value [v] and the state [m], and they stand for [a] and [μ]. *)
  Context (J : nat) (W : option (renv * rst)) (HW : W ≠ None).
  Context (s : shdw) (v : vl) (m : st) (x : var) (e : tm) (ρ : renv) (a : rvl) (μ : rst).
  Context (Hs : Rs J W s (r_clos x e ρ)) (Hv : Rv J W v a) (Hm : Rm J W m μ).
  Notation call_ := (Call s v m).
  Notation run_ := (ev J e (rcons x (rw_v a) ρ) μ).
  (** The turn of the call is done when the function ends without a yield. *)
  Lemma turn_done r μ' : run_ = Some (Done r μ') →
    tr_in exact (seen J W) (Con (Ans (Turn call_)) "done" 0).
  Proof.
    intros E. eexists. split; [exact eq_refl|]. exists rvnil. split; [|reflexivity].
    eapply Rs_ans, Rc_done, Rc_call; eauto.
  Qed.
  (** The turn stops when the function stops at a yield without an answer. *)
  Lemma turn_stop μ' : run_ = Some (Stop μ') →
    tr_in exact (seen J W) (Con (Ans (Turn call_)) "stop" 0).
  Proof.
    intros E. eexists. split; [exact eq_refl|]. exists rvnil. split; [|reflexivity].
    eapply Rs_ans, Rc_stop; [exact HW|]. eapply Rz_call; eauto.
  Qed.
  (** A condition on the cell [b] after the call is about the last state of the
      function. *)
  Lemma cell_after r μ' b k c vs : run_ = Some (Done r μ') → Rv J W b (r_ad k) →
    nth_error (cells μ') k = Some (r_cstr c vs) →
    tr_in exact (seen J W) (Con (Deref (st_ans call_) b) c (rlen vs)).
  Proof.
    intros E Hb N. eexists. split; [exact eq_refl|]. exists vs. split; [|reflexivity].
    eapply Rs_deref; [exact HW| |exact Hb|exact N]. eapply Rm_ans, Rc_call; eauto.
  Qed.
End library.
