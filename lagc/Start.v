(** * The first turn

    The first turn of the translated program makes the cells of the global variables and
    the module of the methods. Then it starts the main statement and stops.

    ** Main definitions

    - [index xs x]: the position of the name [x] in [xs]. The address of a global variable
      is its position.
    - [ghost0 s]: the threads after the first turn of the statement [s].

    ** Main results

    - [start_turn]: the first turn of a thread that runs a statement.
    - [setup]: the state after the first turn agrees with the start of the source program.
    *)
From Stdlib Require Import Utf8 String Bool Arith List Lia Permutation.
From State Require Import Syntax Domain Reference Names Interp Resume Schedule PreemptRel
  Chain.
From Lagc Require Import Source Translate Run Expr Methods Relate Step Pool Turns.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation len := List.length.

(** The position of a name. *)
Fixpoint index (xs : list var) (x : var) : option nat :=
  match xs with
  | [] => None | y :: xs => if String.eqb y x then Some 0 else option_map S (index xs x)
  end.
(** The names of the list have a position, and the position has the name. *)
Lemma index_in xs x : In x xs → ∃ a, index xs x = Some a ∧ a < len xs.
Proof.
  induction xs as [|y xs IH]; [intros []|]. intros H. simpl.
  destruct (String.eqb_spec y x) as [->|N]; [exists 0; split; [auto|lia]|].
  destruct H as [H|H]; [contradiction|]. destruct (IH H) as (a & -> & L).
  exists (S a). split; [auto|lia].
Qed.
Lemma index_nth xs x a : index xs x = Some a → nth_error xs a = Some x.
Proof.
  revert a. induction xs as [|y xs IH]; [discriminate|]. intros a. simpl.
  destruct (String.eqb_spec y x) as [->|N]; [intros [= <-]; auto|].
  destruct (index xs x); [|discriminate]. intros [= <-]. simpl. auto.
Qed.
(** The start state gives 0 to each global variable. *)
Lemma index_zero xs x : zero xs x = match index xs x with Some _ => Some 0 | None =>
  None end.
Proof.
  unfold zero. induction xs as [|y xs IH]; [auto|]. simpl. rewrite String.eqb_sym.
  destruct (String.eqb y x); [auto|]. simpl. rewrite IH. destruct (index xs x); auto.
Qed.
(** The identity does not change a statement. *)
Lemma ren_id s : ren (fun x => x) s = s.
Proof.
  assert (∀ a, aren (fun x => x) a = a) as A by (induction a; simpl; congruence).
  assert (∀ b, bren (fun x => x) b = b) as B
    by (induction b; simpl; rewrite ?A; congruence).
  induction s; simpl; rewrite ?A, ?B; congruence.
Qed.

(** ** The first turn *)
(** The globals are the first cells. *)
Lemma alloc_ok xs e : ∀ ρ μ, cl ρ → clean μ → ∃ ρ' μ', red (alloc xs e) ρ μ e ρ' μ' ∧
  cl ρ' ∧ clean μ' ∧ cells μ' = cells μ ++ repeat (rnum 0) (len xs) ∧ forks μ' = forks μ ∧
  (∀ y, (∀ x, y ≠ pv x) → rread y ρ' = rread y ρ) ∧
  ∀ x, NoDup xs → rread (pv x) ρ' = match index xs x with
    | Some a => Some (r_ad (len (cells μ) + a)) | None => rread (pv x) ρ end.
Proof.
  induction xs as [|x xs IH]; intros ρ μ C D; cbn [alloc].
  - exists ρ, μ. simpl. rewrite app_nil_r. split; [apply red_refl|]. auto 10.
  - set (ρ1 := rcons (pv x) (rw_v (r_ad (len (cells μ)))) ρ).
    set (μ1 := ralloc μ (rnum 0)).
    destruct (IH ρ1 μ1) as (ρ' & μ' & F & C' & D' & E1 & E2 & E3 & E4).
    { split; [exact I|exact C]. } { apply clean_alloc; [exact D|apply rnum_cl]. }
    exists ρ', μ'. split; [eapply red_trans; [apply red_let, val_ref, val_c0|exact F]|].
    split; [exact C'|]. split; [exact D'|].
    split; [rewrite E1; unfold μ1; cbn; rewrite <- app_assoc; reflexivity|].
    split; [exact E2|]. split.
    + intros y Hy. rewrite E3 by exact Hy. cbn [ρ1 rread]. unfold ρ1. cbn [rread].
      rewrite (proj2 (String.eqb_neq _ _) (Hy x)). reflexivity.
    + intros y N. inversion N as [|? ? Nx N']; subst. rewrite (E4 y N'). cbn [index].
      unfold ρ1. cbn [rread]. change (String.eqb (pv y) (pv x)) with (String.eqb y x).
      rewrite (String.eqb_sym y x). destruct (String.eqb_spec x y) as [->|Nxy].
      * destruct (index xs y) as [a|] eqn:Ei.
        -- exfalso. apply Nx, (nth_error_In _ a). apply index_nth, Ei.
        -- cbn [rforce]. rewrite Nat.add_0_r. reflexivity.
      * destruct (index xs y) as [a|]; [|reflexivity]. cbn [option_map].
        unfold μ1. cbn. rewrite length_app. simpl. do 2 f_equal. lia.
Qed.

(** The threads after the first turn of the statement [s]. *)
Definition ghost0 (s : stmt) : ghost :=
  let n := leaves s in {| gi := 0 :: rev (seq 1 (pred n)); gc := []; gn := n |}.
(** The only thread starts the statement [s]. Then the state agrees with the start of
    this statement. *)
Lemma start_turn M vM X θ ρ ρf μ c s σ : okS M X s → env vM θ X (fun x => x) ρ →
  rread "k" ρ = Some (clo (unit_, ρf)) → clean μ → agree θ σ μ → forks μ = [clo c] →
  ∃ b L μ', fin (tr true s) ρ μ μ' (Some b) ∧ forks μ' = forks μ ++ map clo L ∧
    sim M vM θ θ ([St σ], [s]) (ghost0 s) μ' (upd [Some c] 0 (Some b) ++ map Some L).
Proof.
  intros K Env Ek C0 A Fk.
  destruct (goes_tr M vM X (fun x => x) θ ρ (unit_, ρf) μ 0 s σ K Env Ek C0 A)
    as (w & L & J & μ' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  rewrite ren_id in G9. simpl in G9. rewrite app_nil_r in G9.
  pose proof (R_leaves _ _ _ _ _ _ _ _ G9) as W. rewrite Fk in *.
  change (len [clo c]) with 1 in *.
  assert (∃ b, w = Some b) as [b ->].
  { destruct w as [b|]; [eauto|]. rewrite (G2 eq_refl) in W. simpl in W.
    pose proof (leaves_pos s). lia. }
  rewrite length_app, ids_len in W. change (len (self_ 0 (Some b))) with 1 in W.
  exists b, L, μ'. split; [exact G1|]. split; [exact G4|]. split.
  - exists (self_ 0 (Some b) ++ ids 1 L), J, []. split.
    { eapply agree_eq; [exact A|]. intros x a Ea. apply G6; [|auto].
      eapply agree_lt; eauto. }
    split.
    { cbn [snd]. rewrite <- (app_nil_r (self_ _ _ ++ _)), <- (app_nil_r J).
      econstructor; [exact G9|constructor]. }
    split; [exact G7|]. split.
    { intros j x Hj Ex. apply G8 in Hj as [[]|Hj]. eapply agree_lt in Ex; [|exact A].
      lia. }
    split; [auto|]. split; [constructor|]. split.
    { eapply exact_perm; [|apply (exact_step [Some c] 0 c (Some b) L [])].
      - simpl. rewrite app_nil_r. constructor. apply Permutation_sym, ids_perm.
      - split; [repeat constructor; simpl; tauto|]. intros [|i] c'; simpl.
        + split; [intros [[= <-]|[]]; auto|intros [= <-]; auto].
        + split; [intros [[=]|[]]|]. destruct i; discriminate. }
    split.
    { unfold ghost0. cbn [gi]. rewrite map_app, ids_fst, <- W. reflexivity. }
    split; [reflexivity|]. intros p. reflexivity.
  - exact G3.
  - unfold ghost0. cbn [gn]. rewrite length_app, upd_len, length_map. simpl. lia.
  - rewrite G4, !length_app, upd_len, !length_map. reflexivity.
Qed.

(** The first turn ends in a state that agrees with the start of the source program. *)
Lemma setup P ω : okP P → ∃ vM, good_table (methods P) vM (vars P) (index (vars P)) ∧
  ∃ μ cds w L, sim (methods P) vM (index (vars P)) (index (vars P)) (lstart P)
      (ghost0 (main P)) μ cds ∧
    fin (trp P) (up rnil) (fst (rinit (trp P) ω)) μ w ∧
    forks μ = [clo (trp P, rnil)] ++ map clo L ∧
      cds = upd [Some (trp P, rnil)] 0 w ++ map Some L.
Proof.
  intros [Nd Km Ks]. set (μ0 := fst (rinit (trp P) ω)).
  assert (clean μ0) as C0 by (repeat split; simpl; repeat constructor).
  unfold trp. set (e := Let "M" _ _). 
  destruct (alloc_ok (vars P) e (up rnil) μ0)
    as (ρ1 & μ1 & F1 & C1 & D1 & E1 & E2 & E3 & E4);
    [split; [split; exact I|exact I]|exact C0|].
  destruct (table_ok (methods P) ρ1 μ1 C1 D1) as (vM & V & ρM & EM & CM & HM).
  exists vM.
  assert (∀ g, In g (vars P) → ∃ a, rread (pv g) ρ1 = Some (r_ad a) ∧
    index (vars P) g = Some a) as Gl.
  { intros g Hg. destruct (index_in _ _ Hg) as (a & Ea & La). exists a.
    rewrite (E4 g Nd), Ea. auto. }
  split.
  { intros m x s Hm. split; [eapply Ks; eauto|].
  destruct (HM m x s Hm) as (ρ' & R1 & R2 & R3 & R4).
    exists ρM, ρ'. split; [exact EM|]. split; [exact R1|]. split; [exact R2|].
    split; [exact R3|]. intros g Hg. rewrite R4 by discriminate. auto. }
  set (ρ2 := rcons "M" (rw_v vM) ρ1). set (ρ3 := rcons "k" (rw_v (clo (unit_, ρ2))) ρ2).
  assert (clv vM) as CvM by (rewrite EM; exact CM).
  assert (cl ρ2) as C2 by (split; auto).
  assert (env vM (index (vars P)) (vars P) (fun x => x) ρ3) as Env.
  { split; [split; auto|reflexivity|]. intros g Hg. unfold ρ3, ρ2. cbn [rread].
  exact (Gl g Hg). }
  assert (cells μ1 = repeat (rnum 0) (len (vars P))) as Cs by (rewrite E1; reflexivity).
  assert (agree (index (vars P)) (cur (fst (lstart P))) μ1) as A.
  { cbn [lstart fst]. unfold cur. cbn [last_st fold_left]. split.
    - intros x v. rewrite index_zero.
      destruct (index (vars P) x) as [a|] eqn:Ea; [|discriminate].
      intros [= <-]. exists a. split; auto. rewrite Cs. apply nth_error_repeat.
      apply nth_error_Some. rewrite (index_nth _ _ _ Ea). discriminate.
    - intros x a Ea. rewrite index_zero, Ea. eauto.
    - intros x y a Hx Hy. apply index_nth in Hx, Hy. congruence. }
  assert (forks μ1 = [clo (trp P, rnil)]) as Fk by (rewrite E2; reflexivity).
  destruct (start_turn (methods P) vM (vars P) _ ρ3 ρ2 μ1 (trp P, rnil) (main P) _ Km Env
    eq_refl D1 A Fk) as (b & L & μ' & G1 & G4 & S).
  rewrite Fk in G4. exists μ', (upd [Some (trp P, rnil)] 0 (Some b) ++ map Some L),
    (Some b), L.
  split; [exact S|]. split; [|split; [exact G4|reflexivity]].
  eapply red_fin; [exact F1|]. unfold e.
  eapply red_fin; [apply red_let, V|]. eapply red_fin; [apply red_let, val_fn|].
  exact G1.
Qed.
