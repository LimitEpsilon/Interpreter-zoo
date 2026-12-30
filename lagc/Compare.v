(** * The runs of the 2 semantics are the same

    For each run of the source program, the denotation of the translated program has a
    schedule with the same states. The converse is also true. A run can be finite or
    infinite.

    ** Main definitions

    - [agrees P c x]: the configuration [c] agrees with the state and the threads [x]. The
      cells have the values of the variables. The program is over exactly when each thread
      is done.
    - [sched ls]: the schedule for the labels [ls].
    - [labels th]: the labels for the schedule [th].

    ** Main results

    - [lagc_interp], [interp_lagc]: the 2 directions for the interpreter of [Resume.v] in
      [state/].
    - [lagc_den]: for each sequence of labels there is 1 schedule. After [n] steps the
      program is in a configuration. Then the denotation has a state after the first turn
      and [n] more turns, and the 2 agree.
    - [den_lagc]: for each schedule there is 1 sequence of labels with the same property.

    ** Notes

    - The schedule does not depend on the number [n] of steps. So the theorems are also
      about infinite runs.
    - A schedule can have a turn without a result, for example a turn of a thread that is
      done. Then the schedule has no state after this turn, and the theorem says nothing
      about the later turns.
    - The theorems have no assumption about the choices [ω], because the translation uses
      no choice.
    - A label of a start does not say which call starts, when 2 calls have the same method
      and the same value. The 2 threads have the same code. The proof selects the first
      thread. *)
From Stdlib Require Import Utf8 String Ascii Bool Arith List Lia Permutation.
From State Require Import Syntax Domain Reference Names Interp StandsFor Adequacy Resume
  Exec.
From State Require Import Schedule PreemptRel Chain.
From State Require PreemptAdequacy.
From Lagc Require Import Source Translate Run Expr Methods Relate Step Pool Turns Start.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Notation len := List.length.

(** ** What is compared *)

(** The value of a number. *)
Fixpoint vnum (n : nat) : vl :=
  match n with 0 => vl_cstr "Z" vnil | S n => vl_cstr "S" (vcons (vnum n) vnil) end.
(** The threads of a view. *)
Definition vforks (s : view) : list vl := let (_, _, _, fs, _) := s in fs.
(** Each thread is done. *)
Definition all_done (x : view * list (option vl)) : Prop :=
  ∀ i, i < len (vforks (fst x)) → nth i (snd x) None ≠ None.
(** The configuration [c] agrees with the state and the threads [x]. The function [θ]
    gives the address of each name. The address of a global variable is its position in
    the program. *)
Record agrees (P : prog) (c : config) (x : view * list (option vl)) : Prop := {
  as_st : ∃ θ : var → option nat, (∀ y a, index (vars P) y = Some a → θ y = Some a) ∧
    (∀ y z a, θ y = Some a → θ z = Some a → y = z) ∧
    ∀ y, match cur (fst c) y, θ y with
      | Some v, Some a => nth_error (vcells (fst x)) a = Some (vnum v)
      | None, None => True | _, _ => False end;
  as_over : over c ↔ all_done x }.

(** The value of a number and the threads of a state, in the denotation. *)
Lemma lift_num n : lift (rnum n) = vnum n.
Proof. induction n; simpl; congruence. Qed.
Lemma forks_view μ : vforks (view_of μ) = map lift (forks μ).
Proof. destruct μ. reflexivity. Qed.

(** ** Labels and threads *)

(** The thread that takes the step [l]. *)
Definition who (g : ghost) (l : label) : nat :=
  match l with
  | Run j => nth j (gi g) 0
  | Start m v _ =>
    match find (fun p => String.eqb m (fst (fst p)) && Nat.eqb v (snd (fst p))) (gc g)
      with Some p => snd p | None => 0 end
  end.
(** The position of a thread in a list. *)
Fixpoint place (i : nat) (l : list nat) : option nat :=
  match l with
  | [] => None | k :: l => if Nat.eqb k i then Some 0 else option_map S (place i l)
  end.
(** The step of the thread [i]. A method that starts gets the name [y]. *)
Definition step_of (g : ghost) (y : var) (i : nat) : label :=
  match place i (gi g) with
  | Some j => Run j
  | None => match find (fun p => Nat.eqb (snd p) i) (gc g) with
      | Some p => Start (fst (fst p)) (snd (fst p)) y | None => Run (len (gi g)) end
  end.
(** A thread of the list has a position, and the position has the thread. *)
Lemma place_in i l : In i l → ∃ j, place i l = Some j ∧ nth_error l j = Some i.
Proof.
  induction l as [|k l IH]; [intros []|]. intros H. simpl.
  destruct (Nat.eqb_spec k i) as [->|N]; [exists 0; auto|].
  destruct H as [H|H]; [contradiction|]. destruct (IH H) as (j & -> & E). exists (S j).
  auto.
Qed.
Lemma place_some i l j : place i l = Some j → nth_error l j = Some i.
Proof.
  revert j. induction l as [|k l IH]; intros j; simpl; [discriminate|].
  destruct (Nat.eqb_spec k i) as [->|N]; [intros [= <-]; auto|].
  destruct (place i l); [|discriminate]. intros [= <-]. simpl. auto.
Qed.
(** The step of a thread that can run is a step of this thread. *)
Lemma step_of_ok g y i : In i (gi g) ∨ In i (map snd (gc g)) →
  matches g (step_of g y i) i ∧
    match step_of g y i with
    | Run _ => True | Start _ _ z => z = y
    end.
Proof.
  intros H. unfold step_of. destruct (place i (gi g)) as [j|] eqn:E.
  - split; [apply place_some, E|auto].
  - destruct (find _ (gc g)) as [[[m v] k]|] eqn:F.
    + apply find_some in F as [F1 F2]. simpl in F2. apply Nat.eqb_eq in F2 as ->.
      split; [exact F1|reflexivity].
    + exfalso. destruct H as [H|H].
      * destruct (place_in _ _ H) as (j & E' & _). congruence.
      * apply in_map_iff in H as (p & <- & Hp). apply (find_none _ _ F) in Hp.
        simpl in Hp. rewrite Nat.eqb_refl in Hp. discriminate.
Qed.

(** ** The runs of the 2 semantics *)

Section whole.
  Context (P : prog) (HP : okP P) (ω : nat → bool).
  Notation M := (methods P).
  Notation e := (trp P).
  Notation θ0 := (index (vars P)).

  (** The configuration after [n] steps with the labels [ls], and its threads. *)
  Fixpoint walk (ls : nat → label) (n : nat) : option (config * ghost) :=
    match n with
    | 0 => Some (lstart P, ghost0 (main P))
    | S n => let? (c, g) := walk ls n in let? c' := gstep M (ls n) c in
      Some (c', gnext (who g (ls n)) (ls n) c c' g)
    end.
  (** The threads have no effect on the configurations. *)
  Lemma walk_run ls n : option_map fst (walk ls n) = lrun P ls n.
  Proof.
    induction n as [|n IH]; [reflexivity|]. cbn [walk lrun]. rewrite <- IH.
    destruct (walk ls n) as [[c g]|]; [|reflexivity]. cbn [option_map fst].
    destruct (gstep M (ls n) c); reflexivity.
  Qed.
  (** The schedule for the labels [ls]. *)
  Definition sched (ls : nat → label) (n : nat) : nat :=
    match n with
    | 0 => 0 | S n => match walk ls n with Some (_, g) => who g (ls n) | None => 0 end
    end.

  Context (vM : rvl) (HM : good_table M vM (vars P) θ0).
  (** After [n] steps the interpreter has a state that agrees with [c]. The fuel can be as
      large as necessary. *)
  Definition known (th : nat → nat) (n : nat) (c : config) (g : ghost) (θ : names) :
    Prop :=
    ∃ μ cds, sim M vM θ0 θ c g μ cds ∧
    ∀ b, ∃ N p, rexec N (turns th (S n)) (rinit e ω) = Some (μ, p) ∧ fits b N μ cds p.

  (** The last turn of a run. *)
  Lemma rexec_snoc N π i c : rexec N (π ++ [i]) c = let? c := rexec N π c in rstep N i c.
  Proof.
    exact (run_snoc rstep rexec (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) N π i c).
  Qed.
  Lemma turns_S th n : turns th (S n) = turns th n ++ [th n].
  Proof. unfold turns. rewrite List.seq_S, map_app. reflexivity. Qed.

  (** A step with a thread is the next turn of the schedule. Only the start of a method
      adds a name. *)
  Lemma known_S th n c g θ l : known th n c g θ → matches g l (th (S n)) →
    match l with Run _ => True | Start _ _ y => cur (fst c) y = None end →
    ∃ c' θ', gstep M l c = Some c' ∧ known th (S n) c' (gnext (th (S n)) l c c' g) θ' ∧
      ∀ z, θ z = None → match l with Run _ => True | Start _ _ y => z ≠ y end →
        θ' z = None.
  Proof.
    intros (μ & cds & S & Hb) Ma Fr.
    destruct (sim_step M vM θ0 (vars P) HM θ c g μ cds l _ S Ma Fr)
      as (c' & b0 & w & μ' & L & E & Ei & F & Fk & S').
    eexists c', _. split; [exact E|]. split.
    - eexists μ', _. split; [exact S'|]. intros b.
      destruct (turn_ok cds _ b0 w L μ μ' Ei F Fk b) as (b1 & T).
      destruct (Hb b1) as (N & p & R & Ft). destruct (T N p Ft) as (p' & E1 & Ft').
      exists N, p'. split; [|exact Ft']. rewrite turns_S, rexec_snoc, R. exact E1.
    - intros z Hz Hl. destruct l as [j|m v y]; [exact Hz|]. unfold bind_name.
      destruct (String.eqb_spec y z); congruence.
  Qed.

  (** A step that is possible has a thread. *)
  Lemma who_ok θ c g μ cds l c' : sim M vM θ0 θ c g μ cds → gstep M l c = Some c' →
    matches g l (who g l) ∧
    match l with Run _ => True | Start _ _ y => cur (fst c) y = None end.
  Proof.
    destruct c as [sh q].
    intros [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn Ln] E.
    simpl fst in *. simpl snd in *. destruct l as [j|m v y]; cbn [gstep] in E.
    - destruct (pick j (cur sh) q) as [p|] eqn:Ep; [|discriminate].
      apply pick_lt in Ep. rewrite <- (RQ_width _ _ _ _ _ _ _ HQ) in Ep. split; [|auto].
      cbn [matches who]. apply nth_error_nth'. rewrite Gi, length_map. exact Ep.
    - destruct (meth M m) as [[x s]|]; [|discriminate].
      destruct (cur sh y); [discriminate|]. split; [|reflexivity].
      destruct (Nat.ltb_spec (number (m, v) (acts sh)) (number (m, v) (calls sh)))
        as [Lt|];
        [|discriminate].
      rewrite Nu in Lt. assert (0 < number (m, v) (map fst C)) as H by lia.
      apply number_in in H. unfold matches, who.
      match goal with |- context [find ?f _] => set (h := f) end.
      destruct (find h (gc g)) as [[[m' v'] k]|] eqn:F.
      + apply find_some in F as [F1 F2]. simpl in F2. apply andb_prop in F2 as [F2 F3].
        apply String.eqb_eq in F2 as ->. apply Nat.eqb_eq in F3 as ->. exact F1.
      + exfalso. apply in_map_iff in H as (p & Ep & Hp).
        assert (In (fst p, fst (snd p)) (gc g)) as H1.
        { rewrite Gc. exact (in_map (fun p => (fst p, fst (snd p))) C p Hp). }
        apply (find_none _ _ F) in H1. rewrite Ep in H1. unfold h in H1.
        cbn [fst snd] in H1.
        rewrite String.eqb_refl, Nat.eqb_refl in H1. discriminate.
  Qed.

  (** The comparison of the states. *)
  Lemma known_agrees θ c g μ cds b N p : sim M vM θ0 θ c g μ cds → fits b N μ cds p →
    agrees P c (rsee (μ, p)).
  Proof.
    destruct c as [sh q].
    intros [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn Ln]
      [Hb Hl Ht].
    simpl fst in *. simpl snd in *. split.
    - exists θ. split; [exact Hθ|]. split; [apply (ag_inj _ _ _ A)|]. intros y.
      cbn [fst rsee].
      destruct (cur sh y) as [v|] eqn:E.
      + destruct (ag_val _ _ _ A _ _ E) as (a & -> & E1).
        rewrite PreemptAdequacy.cells_view, nth_error_map, E1. simpl. rewrite lift_num.
        auto.
      + destruct (θ y) as [a|] eqn:E1; [|auto].
        destruct (ag_dom _ _ _ A _ _ E1). congruence.
    - unfold over, all_done. cbn [fst snd rsee]. rewrite forks_view, length_map, <- Hl.
      set (f := fun t => match t with rdone v => Some (lift v) | _ => None end).
      assert (∀ i, nth i (map f p) None = f (nth i p rstart)) as Nf
        by (intros i; exact (map_nth f p rstart i)).
      split.
      + intros [-> E] i Li. rewrite Nf. specialize (Ht i).
        inversion HQ; subst. destruct C as [|p0 C].
        * destruct (nth_error cds i) as [[c|]|] eqn:Ei.
          -- apply (ex_in _ _ X) in Ei. destruct Ei.
          -- destruct Ht as [v ->]. discriminate.
          -- apply nth_error_None in Ei. lia.
        * exfalso. specialize (Nu (fst p0)). rewrite E in Nu.
          pose proof (proj2 (number_in (fst p0) (map fst (p0 :: C))) (or_introl eq_refl)).
          lia.
      + intros D. assert (I ++ map snd C = []) as Z.
        { destruct (I ++ map snd C) as [|[i c] l] eqn:Z; [auto|]. exfalso.
          assert (nth_error cds i = Some (Some c)) as Ei.
          { apply (ex_in _ _ X). left. reflexivity. }
          assert (i < len cds) as Li by (apply nth_error_Some; congruence).
          apply (D i Li). rewrite Nf. specialize (Ht i). rewrite Ei in Ht.
          unfold ready in Ht.
          destruct (nth i p rstart); [reflexivity|reflexivity|contradiction]. }
        apply app_eq_nil in Z as [-> Z]. destruct C; [|discriminate]. split.
        * pose proof (RQ_width _ _ _ _ _ _ _ HQ) as W. destruct q as [|s q]; [auto|].
          simpl in W. pose proof (leaves_pos s). lia.
        * intros r. rewrite Nu. simpl. unfold number at 2. simpl. lia.
  Qed.

  Context (Start_ok : ∀ th, th 0 = 0 → known th 0 (lstart P) (ghost0 (main P)) θ0).

  (** ** From labels to a schedule *)

  (** Each configuration of a run agrees with a state of the interpreter. *)
  Lemma walk_known ls : ∀ n c g, walk ls n = Some (c, g) → ∃ θ, known (sched ls) n c g θ.
  Proof.
    induction n as [|n IH]; intros c g.
    - intros [= <- <-]. exists θ0. apply Start_ok. reflexivity.
    - cbn [walk]. destruct (walk ls n) as [[c0 g0]|] eqn:E; [|discriminate].
      destruct (gstep M (ls n) c0) as [c1|] eqn:E1; [|discriminate]. intros [= <- <-].
      destruct (IH _ _ eq_refl) as [θ K]. pose proof K as (μ & cds & S & _).
      destruct (who_ok _ _ _ _ _ _ _ S E1) as [W1 W2].
      assert (sched ls (Datatypes.S n) = who g0 (ls n))
        as Es by (cbn [sched]; rewrite E; auto).
      rewrite <- Es in W1.
      destruct (known_S _ _ _ _ _ _ K W1 W2) as (c' & θ' & E2 & K' & _).
      rewrite Es in K'. exists θ'. congruence.
  Qed.

  (** ** From a schedule to labels *)

  (** Names that the program does not have. *)
  Fixpoint marks (n : nat) : string :=
    match n with
    | 0 => "" | S n => String "#"%char (marks n)
    end.
  Lemma marks_len n : String.length (marks n) = n.
  Proof. induction n; simpl; auto. Qed.
  (** The name number [n]. It is longer than each global variable. *)
  Definition name (n : nat) : var :=
    marks (S (list_max (map String.length (vars P))) + n).
  Lemma name_new n : θ0 (name n) = None.
  Proof.
    destruct (θ0 (name n)) as [a|] eqn:E; [|auto]. exfalso.
    apply index_nth, nth_error_In in E. apply (in_map String.length) in E.
    pose proof (proj1 (list_max_le (map String.length (vars P)) _) (le_n _)) as H.
    rewrite Forall_forall in H. apply H in E. unfold name in E. rewrite marks_len in E.
    lia.
  Qed.
  Lemma name_inj n k : name n = name k → n = k.
  Proof.
    intros E. apply (f_equal String.length) in E. unfold name in E.
    rewrite !marks_len in E. lia.
  Qed.

  (** The configuration after [n] turns of the schedule [th] that come after the first
      turn. *)
  Fixpoint trail (th : nat → nat) (n : nat) : config * ghost :=
    match n with
    | 0 => (lstart P, ghost0 (main P))
    | S n => let (c, g) := trail th n in let l := step_of g (name n) (th (S n)) in
      match gstep M l c with
      | Some c' => (c', gnext (th (S n)) l c c' g) | None => (c, g) end
    end.
  (** The labels for the schedule [th]. *)
  Definition labels (th : nat → nat) (n : nat) : label :=
    step_of (snd (trail th n)) (name n) (th (S n)).

  (** 2 runs with different fuel have the same state and threads of the same form. *)
  Definition same_th (t t' : rthread) : Prop :=
    match t, t' with
    | rstart, rstart | rlive _, rlive _ => True | rdone v, rdone v' => v = v'
    | _, _ => False
    end.
  (** The fuel has no effect on the state, and it has no effect on the form of a thread.
      *)
  Lemma rexec_same N N' π μ p μ' p' : rexec N π (rinit e ω) = Some (μ, p) →
    rexec N' π (rinit e ω) = Some (μ', p') → μ = μ' ∧
      ∀ i, same_th (nth i p rstart) (nth i p' rstart).
  Proof.
    intros E E'. set (μ0 := fst (rinit e ω)).
    assert (clean μ0) as C by (repeat split; simpl; repeat constructor).
    pose proof (exec_mid N π μ0 [] [] C (Forall2_nil _)) as X.
    pose proof (exec_mid N' π μ0 [] [] C (Forall2_nil _)) as X'.
    change (μ0, @nil rthread) with (rinit e ω) in X, X'. rewrite E in X. rewrite E' in X'.
    destruct (mexec N π (μ0, [])) as [[μ1 q]|] eqn:F; [|contradiction].
    destruct (mexec N' π (μ0, [])) as [[μ1' q']|] eqn:F'; [|contradiction].
    apply (mexec_mono N (Nat.max N N')) in F; [|lia].
    apply (mexec_mono N' (Nat.max N N')) in F'; [|lia].
    rewrite F in F'. injection F' as <- <-. destruct X as [-> X], X' as [-> X'].
    split; auto. intros i. pose proof (F2_nth _ _ _ rstart mstart X Logic.I i) as Y.
    pose proof (F2_nth _ _ _ rstart mstart X' Logic.I i) as Y'.
    destruct (nth i p rstart), (nth i p' rstart), (nth i q mstart); simpl in *;
      try contradiction; congruence || auto.
  Qed.

  (** A turn that has a result has a step. *)
  Lemma turn_live th n c g θ d : known th n c g θ →
    chain_of rexec (rinit e ω) th (S (S n)) d → In (th (S n)) (gi g) ∨
      In (th (S n)) (map snd (gc g)).
  Proof.
    intros (μ & cds & S & Hb) [N E]. rewrite turns_S, rexec_snoc in E.
    destruct (rexec N _ _) as [[μ1 p1]|] eqn:E1; [|discriminate].
    destruct (Hb 0) as (N' & p & R & Ft).
    destruct (rexec_same _ _ _ _ _ _ _ E1 R) as [-> Sm].
    set (i := th (Datatypes.S n)) in *. specialize (Sm i). cbn [rstep] in E.
    pose proof (ft_th _ _ _ _ _ Ft i) as Ht. pose proof (ft_len _ _ _ _ _ Ft) as Hl.
    destruct (nth_error cds i) as [[b|]|] eqn:Ei.
    - destruct S as [(I & J & C & A & HQ & Nd & Dj & Hθ & HC & X & Gi & Gc & Nu) Cl Gn
        Ln].
      apply (ex_in _ _ X) in Ei. apply in_app_or in Ei as [Ei|Ei].
      + left. rewrite Gi. exact (in_map fst _ _ Ei).
      + right. rewrite Gc, map_map. cbn [snd]. apply (in_map fst) in Ei.
        rewrite map_map in Ei. exact Ei.
    - exfalso. destruct Ht as [v Ht]. rewrite Ht in Sm.
      destruct (nth i p1 rstart); try contradiction. discriminate.
    - exfalso. rewrite Ht in Sm. destruct (nth i p1 rstart); try contradiction.
      rewrite (proj2 (nth_error_None _ _)) in E; [discriminate|].
      rewrite <- Hl. apply nth_error_None, Ei.
  Qed.
  (** A schedule with a state after [S n] turns has a state after [n] turns. *)
  Lemma chain_pre th n d : chain_of rexec (rinit e ω) th (S n) d →
    ∃ d', chain_of rexec (rinit e ω) th n d'.
  Proof.
    intros [N E]. rewrite turns_S, rexec_snoc in E.
    destruct (rexec N _ _) as [d'|] eqn:E1; [|discriminate]. exists d', N. exact E1.
  Qed.

  (** Each state of the schedule agrees with a configuration of the run with the labels.
      *)
  Lemma trail_known th : th 0 = 0 → ∀ n d, chain_of rexec (rinit e ω) th (S n) d →
    lrun P (labels th) n = Some (fst (trail th n)) ∧
      ∃ θ, (∀ k, n ≤ k → θ (name k) = None) ∧
      known th n (fst (trail th n)) (snd (trail th n)) θ.
  Proof.
    intros T0. induction n as [|n IH]; intros d H.
    - split; [reflexivity|]. exists θ0. split; [intros; apply name_new|].
      apply Start_ok, T0.
    - destruct (chain_pre _ _ _ H) as [d' H'].
      destruct (IH d' H') as (W & θ & Nn & K). cbn [lrun trail]. rewrite W.
      unfold labels. destruct (trail th n) as [c g]. cbn [fst snd] in *.
      pose proof (turn_live _ _ _ _ _ _ K H) as Li.
      destruct (step_of_ok g (name n) _ Li) as [Ma Sy].
      assert (match step_of g (name n) (th (S n)) with
        | Run _ => True | Start _ _ y => cur (fst c) y = None end) as Fr.
      { destruct (step_of g _ _) as [|m v y]; [auto|]. subst y.
        destruct K as (μ & cds & S & _).
        destruct S as [(I & J & C & A & _) _ _ _].
        destruct (cur (fst c) (name n)) as [v0|] eqn:E; [|auto].
        destruct (ag_val _ _ _ A _ _ E) as (a & E1 & _).
        rewrite Nn in E1; [discriminate|auto]. }
      destruct (known_S _ _ _ _ _ _ K Ma Fr) as (c' & θ' & E & K' & N').
      rewrite E. cbn [fst snd]. split; [reflexivity|].
      exists θ'. split; [|exact K']. intros k Lk. apply N'; [apply Nn; lia|].
      destruct (step_of g (name n) (th (S n))) as [|m v y]; [auto|]. subst y.
      intros Ek. apply name_inj in Ek. lia.
  Qed.
End whole.

(** ** The theorems *)
Section final.
  Context (P : prog) (HP : okP P) (ω : nat → bool).
  Notation e := (trp P).

  (** The first turn gives a state that agrees with the start of the source program. *)
  Lemma start_known : ∃ vM, good_table (methods P) vM (vars P) (index (vars P)) ∧
    ∀ th, th 0 = 0 → known P ω vM th 0 (lstart P) (ghost0 (main P)) (index (vars P)).
  Proof.
    destruct (setup P ω HP) as (vM & HM & μ & cds & w & L & S & F & Fk & ->).
    exists vM. split; [exact HM|]. intros th T0.
    exists μ, (upd [Some (e, rnil)] 0 w ++ map Some L).
    split; [exact S|]. intros b.
    destruct (turn_ok [Some (e, rnil)] 0 (e, rnil) w L (fst (rinit e ω)) μ eq_refl F Fk b)
      as (b0 & T).
    destruct (T b0 []) as (p' & E & Ft).
    { split; [auto|reflexivity|]. intros [|i]; [reflexivity|]. simpl.
      destruct i; reflexivity. }
    exists b0, p'. split; [|exact Ft]. unfold turns. cbn [List.seq map rexec]. rewrite T0.
    change (fst (rinit e ω), @nil rthread) with (rinit e ω) in E. rewrite E. reflexivity.
  Qed.

  (** For each sequence of labels there is a schedule of the interpreter with the same
      states. *)
  Theorem lagc_interp ls : ∃ θ, ∀ n c, lrun P ls n = Some c →
    ∃ d, chain_of rexec (rinit e ω) θ (S n) d ∧ agrees P c (rsee d).
  Proof.
    destruct start_known as (vM & HM & K0). exists (sched P ls).
    intros n c E. rewrite <- walk_run in E.
    destruct (walk P ls n) as [[c0 g]|] eqn:W; [|discriminate]. injection E as ->.
    destruct (walk_known P ω vM HM K0 ls n c g W) as (θ & μ & cds & S & Hb).
    destruct (Hb 0) as (N & p & R & Ft). exists (μ, p). split; [exists N; exact R|].
    eapply known_agrees; eauto.
  Qed.
  (** The first turn is a turn of the thread 0. *)
  Lemma first_turn θ n d : chain_of rexec (rinit e ω) θ (S n) d → θ 0 = 0.
  Proof.
    intros [N E]. unfold turns in E. cbn [List.seq map rexec rinit] in E.
    destruct (θ 0) as [|[|i]]; [reflexivity|discriminate|discriminate].
  Qed.
  (** For each schedule of the interpreter there is a sequence of labels with the same
      states. *)
  Theorem interp_lagc θ : ∃ ls, ∀ n d, chain_of rexec (rinit e ω) θ (S n) d →
    ∃ c, lrun P ls n = Some c ∧ agrees P c (rsee d).
  Proof.
    destruct start_known as (vM & HM & K0). exists (labels P θ).
    intros n d H. pose proof (first_turn θ n d H) as T0.
    destruct (trail_known P ω vM HM K0 θ T0 n d H) as (W & θ1 & _ & K).
    eexists. split; [exact W|]. destruct K as (μ & cds & S & Hb).
    destruct (Hb 0) as (N & p & R & Ft).
    rewrite (rexec_fun e ω θ (Datatypes.S n) d (μ, p) H (ex_intro _ N R)).
    eapply known_agrees; eauto.
  Qed.

  (** For each sequence of labels there is a schedule of the denotation with the same
      states. *)
  Theorem lagc_den ls : ∃ θ, ∀ n c, lrun P ls n = Some c →
    ∃ d x, chain_of exec (init e ω) θ (S n) d ∧ see d = Some x ∧ agrees P c x.
  Proof.
    destruct (lagc_interp ls) as (θ & H). exists θ. intros n c E.
    destruct (H n c E) as (d & D & A).
    destruct (proj1 (chain_adequate e ω θ (S n) (rsee d)) (ex_intro _ d (conj D eq_refl)))
      as (d' & D' & Sd). eauto.
  Qed.
  (** Each state of the denotation has a view. *)
  Lemma exec_seen θ n d : chain_of exec (init e ω) θ n d → ∃ x, see d = Some x.
  Proof.
    intros [k E].
    destruct (exec_bwd k _ 0 _ _ _ (Rg_init e ω) E) as (J & N & [μ q] & H & _).
    destruct d as [m p]. unfold see. rewrite (R_replay _ _ _ (proj1 H)). eauto.
  Qed.
  (** For each schedule of the denotation there is a sequence of labels with the same
      states. *)
  Theorem den_lagc θ : ∃ ls, ∀ n d, chain_of exec (init e ω) θ (S n) d →
    ∃ c x, lrun P ls n = Some c ∧ see d = Some x ∧ agrees P c x.
  Proof.
    destruct (interp_lagc θ) as (ls & H). exists ls. intros n d D.
    destruct (exec_seen θ (S n) d D) as (x & Sd).
    destruct (proj2 (chain_adequate e ω θ (S n) x) (ex_intro _ d (conj D Sd)))
      as (d' & D' & <-).
    destruct (H n d' D') as (c & E & A). eauto.
  Qed.
End final.
