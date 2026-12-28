(** * The import of a separate analysis

    This file has the theorems about modules with a separate analysis. An analyst gets
    the stored table of a module, adds a fixed amount to its numbers, and links the table.
    The result covers each subterm of the 2 modules that a run enters.

    ** Main definitions

    - [relabel s t]: the stored result [t] with changed labels.
    - [proper s]: the change [s] is possible for an import.
    - [shift k]: add [k] to each number of a label.
    - [shift_proper]: the shift is possible for an import.
    - [covers_at u e ρ μ]: the table [u] covers the environment [ρ] and the result of the
      subterm [e].

    ** Main results

    - [import_ok]: the linking with a relabelled result is sound for the link of the 2
      modules.
    - [cfa_points]: the abstract linking covers each subterm that a run enters.
    - [cfa_calls]: the abstract linking has the function of each call in a run.
    - [import_points]: the theorem for the subterms of 2 modules. The table of the second
      module is a stored table with changed labels.
    - [shift_distinct]: a sufficient shift makes the numbers of 2 modules distinct.

    ** Notes

    - [import_ok] holds also when the 2 modules share labels. Then the table is sound,
      but it can be less precise. The theorems about subterms need distinct numbers for
      the functions. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List FinFun.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves Label Table Closure Shift Rename
  Points Program.
Import ListNotations.

Section import.
Context `{dp : depth}.

(** ** A larger table for the term keeps the linking sound *)
(** A larger table of the term gives a larger linked table. *)
Lemma link_incl σ m t t' p : incl t t' →
  incl (fst (cfa_link σ m (t, p))) (fst (cfa_link σ m (t', p))).
Proof.
  intros H. apply h_incl. intros u (H1 & H2 & H3 & H4). apply lfp_incl.
  split; [|split; [|split]]; auto. eapply resolves_incl; eauto.
Qed.
(** A larger table is also sound. *)
Lemma cgt_incl T t u p : incl t u → cgt T (t, p) → cgt T (u, p).
Proof. intros I. apply leaves_good, I. Qed.
(** A change of the labels that the import of a module can use. It keeps different labels
    different, and it commutes with the call strings. *)
Definition proper (s : change) : Prop := (injp s ∧ injs s) ∧ fits s ∧ keeps s.
(** The stored result for a module, with changed labels. *)
Definition relabel (s : change) (t : ares) : ares := (rt s (fst t), rp s (snd t)).
(** The linking with a stored result is sound. *)
Theorem import_ok s (P : proper s) ℓ e1 e2 n :
  cgt (denote n (er (LLink ℓ e1 (rl s e2)))) (join (cfa_den e1) (relabel s (cfa_den e2))).
Proof.
  destruct P as ([Inj Injs] & Fit & Nil).
  destruct (den_relabel s Inj Fit Nil Injs e2) as [I E].
  pose proof (join_ok ℓ e1 (rl s e2) n) as H. unfold join, relabel. rewrite <- E.
  eapply cgt_incl; [|exact H]. apply link_incl, I.
Qed.

Section run.
  Context (code : nat → option ltm).
  Notation owns := (owns code).
  (** A relabelled table has the properties of a table of the relabelled term. *)
  Lemma is_den_relabel s (P : proper s) e t : is_den e t →
    is_den (rl s e) (rt s t).
  Proof.
    destruct P as ([Inj Injs] & Fit & Nil). intros (H1 & H2 & H3 & H4).
    split; [|split; [|split; [|apply (t_obeys s Inj Fit Nil Injs), H4]]].
    - exists e. auto.
    - rewrite lab_rl. exact (t_in s t _ _ H2).
    - exists c_init. auto.
  Qed.

  (** The result of the interpreter has a description in the linked table. *)
  Lemma eval_leaf t u σ' m' σ m ρ μ e k r μ1 : is_den e t → is_link σ' m' t u →
    means None σ m ρ μ → cge σ σ' → cgm m m' → ev k (er e) ρ μ = Some (Done r μ1) →
    ∃ J v m1, (Rv J None v r ∧ Rm J None m1 μ1) ∧
      dv u no [] v (at_ u (p_out (lab e))) ∧ dm u no [] m1.
  Proof.
    intros (G & S & B & C & _) (I1 & I2 & L & Cu & _) (J & R1 & R2) G1 G2 E.
    assert (de u no [] σ (at_ u (snd σ'))) as D1.
    { eapply de_mono; [exact I1|apply nle_refl|apply dle_refl| |exact G1].
      intros a. apply I1. }
    assert (dm u no [] m) as D2.
    { eapply dm_mono; [exact I2|apply nle_refl|apply dle_refl|exact G2]. }
    assert (wfw (Some (ρ, μ))) as Wi by exact (wf_inner None I J σ m ρ μ R1 R2).
    destruct (leaf_den t C B ρ μ Wi k e r μ1 (conj G S) E)
      as (v & m1 & [H1 H2] & H3 & H4).
    destruct (link_keeps t u (snd σ') L Cu None I J no σ m ρ μ R1 R2 D1 D2 k no)
      as (_ & _ & Tv & Tm).
    destruct (Tv _ _ _ H1 H3) as (v' & K1 & K2).
    destruct (Tm _ _ H2 H4) as (m1' & K3 & K4).
    assert (∀ n, nle (fun i q => no i q ∨ no i q) no n)
      as N by (intros n i q _ [X|X]; exact X).
    exists (Nat.max J k), v', m1'. split; [auto|split].
    - eapply dv_mono; [apply incl_refl|apply N|apply dle_refl|apply sub_refl|exact K2].
    - eapply dm_mono; [apply incl_refl|apply N|apply dle_refl|exact K4].
  Qed.

  (** The table covers the environment and the result of a subterm. *)
  Definition covers_at (u : tab) (e : ltm) (ρ : renv) (μ : rst) : Prop :=
    (∀ x v, rread x ρ = Some v → ∃ q, at_ u (p_env (lab e)) (a_bd x q) ∧ covers u q v) ∧
    (∀ k v μ1, ev k (er e) ρ μ = Some (Done v μ1) → covers u (p_out (lab e)) v).
  (** A larger table also covers. *)
  Lemma covers_incl t u p r : incl t u → covers t p r → covers u p r.
  Proof.
    intros (I & _). destruct r as [[|x w ρ]|x e ρ|c vs|k]; simpl; auto.
    - intros [q H]. eauto.
    - intros (ℓ & e' & E & H). eauto 6.
    - intros [ps H]. eauto.
  Qed.
  Lemma covers_at_incl t u e ρ μ : incl t u → covers_at t e ρ μ → covers_at u e ρ μ.
  Proof.
    intros I [H1 H2]. split.
    - intros x v E. destruct (H1 x v E) as (q & A & K). exists q.
      split; [apply I, A|eapply covers_incl; eauto].
    - intros k v μ1 E. eapply covers_incl; eauto.
  Qed.

  Context (Cl : closed code).
  (** The abstract linking covers each subterm that a run enters. *)
  Theorem cfa_points e σ' m' σ m ρ μ e' ρ' μ' : uses code (fns e) → owns (fst σ') →
    owns m' → means None σ m ρ μ → cge σ σ' → cgm m m' → reach code e ρ μ e' ρ' μ' →
    covers_at (fst (cfa_link σ' m' (cfa_den e))) e' ρ' μ'.
  Proof.
    intros U O1 O2 M G1 G2 R.
    exact (points code _ _ σ' m' σ m ρ μ e e' ρ' μ' (least_den e) (least_link σ' m' _)
      (owns_den code Cl e U) (owns_link code Cl σ' m' _ O1 O2 (owns_den code Cl e U))
      M G1 G2 R).
  Qed.
  (** The table has each function that a call in a run calls. *)
  Theorem cfa_calls e σ' m' σ m ρ μ ℓ e1 e2 ρ0 μ0 k x b ρ1 μ1 : uses code (fns e) →
    owns (fst σ') → owns m' → means None σ m ρ μ → cge σ σ' → cgm m m' →
    ce code ρ → cm code μ → reach code e ρ μ (LApp ℓ e1 e2) ρ0 μ0 →
    ev k (er e1) ρ0 μ0 = Some (Done (r_clos x b ρ1) μ1) →
    ∃ ℓ' b', (x = par (pt ℓ') ∧ b = er b') ∧ code (pt ℓ') = Some (inn [] b') ∧
      at_ (fst (cfa_link σ' m' (cfa_den e))) (p_out (lab e1)) (a_clos ℓ' b').
  Proof.
    intros U O1 O2 M G1 G2 Hρ Hm R E.
    destruct (reach_ours code Cl e ρ μ _ _ _ (conj U (conj Hρ Hm)) R) as (U' & Hρ' & Hm').
    cbn [fns] in U'. apply uses_app in U' as [U' _].
    destruct (ev_code code Cl k e1 ρ0 μ0 _ U' Hρ' Hm' E)
      as [[(i & b' & [-> ->] & X) _] _].
    assert (reach code e ρ μ e1 ρ0 μ0) as R' by (eapply r_step; [exact R|constructor]).
    destruct (proj2 (cfa_points e σ' m' σ m ρ μ e1 ρ0 μ0 U O1 O2 M G1 G2 R') _ _ _ E)
      as (j & c & [E1 _] & A).
    apply par_inj in E1 as ->.
    pose proof (owns_link code Cl σ' m' (cfa_den e) O1 O2 (owns_den code Cl e U) _ _ _ A)
      as Y.
    rewrite X in Y. injection Y as ->. exists j, c.
    split; [split; [reflexivity|apply er_inn]|split; [exact X|exact A]].
  Qed.

  (** ** 2 separate modules *)
  (** A run of a link enters the subterms of the 2 modules. *)
  Lemma reach_link ℓ e1 e2 ρ μ e' ρ' μ' : reach code (LLink ℓ e1 e2) ρ μ e' ρ' μ' →
    (e' = LLink ℓ e1 e2 ∧ ρ' = ρ ∧ μ' = μ) ∨ reach code e1 ρ μ e' ρ' μ' ∨
    ∃ k ρ1 μ1, ev k (er e1) ρ μ = Some (Done (r_exp ρ1) μ1) ∧
      reach code e2 ρ1 μ1 e' ρ' μ'.
  Proof.
    induction 1 as [|e3 ρ3 μ3 e4 ρ4 μ4 H IH S]; [auto|].
    destruct IH as [(-> & -> & ->)|[R|(k & ρ1 & μ1 & E & R)]].
    - right. inversion S; subst; [left; constructor|right; eauto 6 using r_here].
    - right. left. econstructor; eauto.
    - right. right. exists k, ρ1, μ1. split; auto. econstructor; eauto.
  Qed.
  (** The table of [e2] is a stored table with changed labels. *)
  Theorem import_points s (P : proper s) ℓ e1 e2 σ' m' σ m ρ μ e' ρ' μ'
      (u1 := cfa_link σ' m' (cfa_den e1))
      (u2 := cfa_link u1 (fst u1) (relabel s (cfa_den e2))) :
    uses code (fns e1) → uses code (fns (rl s e2)) → owns (fst σ') → owns m' →
    means None σ m ρ μ → cge σ σ' → cgm m m' →
    reach code (LLink ℓ e1 (rl s e2)) ρ μ e' ρ' μ' →
    e' = LLink ℓ e1 (rl s e2) ∨ covers_at (fst u2) e' ρ' μ'.
  Proof.
    intros U1 U2 O1 O2 M G1 G2 R.
    pose proof (owns_link code Cl σ' m' _ O1 O2 (owns_den code Cl e1 U1)) as O3.
    destruct (least_link u1 (fst u1) (rt s (fst (cfa_den e2)))) as (I1 & _).
    apply reach_link in R as [(-> & _)|[R|(k & ρ1 & μ1 & E & R)]]; [auto|right|right].
    - eapply covers_at_incl; [exact I1|]. eapply cfa_points; eauto.
    - destruct (eval_leaf _ _ σ' m' σ m ρ μ e1 k _ μ1 (least_den e1) (least_link σ' m' _)
        M G1 G2 E) as (J & v & m1 & [R1 R2] & D1 & D2).
      inversion R1 as [σ1 ? Rσ|s0 ? Rs| | |]; subst;
        [|destruct (proj1 (proj2 (R_empty J)) _ _ Rs)].
      assert (owns (rt s (fst (cfa_den e2)))) as O4.
      { apply owns_incl. destruct P as ([Inj _] & Fit & Nil).
        eapply incl_trans; [apply (den_relabel_in s Inj Fit Nil e2)|].
        apply full_incl, owns_den; auto. }
      exact (points code _ _ u1 (fst u1) σ1 m1 ρ1 μ1 (rl s e2) e' ρ' μ'
        (is_den_relabel s P e2 _ (least_den e2)) (least_link u1 (fst u1) _) O4
        (owns_link code Cl u1 (fst u1) (relabel s (cfa_den e2)) O3 O3 O4)
        (ex_intro _ J (conj Rσ R2)) D1 D2 R).
  Qed.
End run.

(** ** The shift by a fixed amount *)
(** Add [k] to the number of each label, and to the numbers of its call string. *)
Definition shift (k : nat) : change := {| onp := Nat.add k; ons := map (Nat.add k) |}.
(** The shift is injective, and it fits each depth. *)
Lemma shift_inj k : injp (shift k). Proof. intros i j. simpl. lia. Qed.
Lemma shift_injs k : injs (shift k).
Proof.
  intros γ. induction γ as [|i γ IH]; intros [|j δ]; simpl; try discriminate; auto.
  intros H. injection H as H1 H2. f_equal; [lia|apply IH, H2].
Qed.
Lemma shift_fits k : fits (shift k).
Proof. intros ℓ. apply (firstn_map (Nat.add k) dep (pt ℓ :: cs ℓ)). Qed.
Lemma shift_keeps k : keeps (shift k). Proof. reflexivity. Qed.
Lemma shift_proper k : proper (shift k).
Proof.
  split; [split|split]; [apply shift_inj|apply shift_injs|apply shift_fits|reflexivity].
Qed.
End import.
(** The numbers of the functions after the change. *)
Lemma fst_fns_rl s e : map fst (fns (rl s e)) = map (onp s) (map fst (fns e)).
Proof. rewrite (proj1 (fns_rl s)), !map_map. reflexivity. Qed.
(** 2 modules with distinct numbers have distinct numbers together after the shift. *)
Lemma shift_distinct k e1 e2 : (∀ i, In i (map fst (fns e1)) → i < k) →
  NoDup (map fst (fns e1)) → NoDup (map fst (fns e2)) →
  NoDup (map fst (flat_map fns [e1; rl (shift k) e2])).
Proof.
  intros B N1 N2. simpl. rewrite app_nil_r, map_app, fst_fns_rl.
  apply NoDup_app; auto.
  - apply Injective_map_NoDup; auto. apply shift_inj.
  - intros i H1 H2. apply in_map_iff in H2 as (j & <- & _). apply B in H1.
    simpl in H1. lia.
Qed.
