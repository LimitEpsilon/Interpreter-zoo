(** * A check of a function against its contract

    This file compares the summary of a function with a contract of [Contract.v]. The body
    of the function can call unknown functions, and each unknown function has its own
    contracts. So the check needs no code of a library.

    ** Main definitions

    - [outs]: the outcomes of the computations of a path. An outcome has a kind and a
      store.
    - [kind_of], [adr]: the kind of a value and the address of a value, from these
      outcomes.
    - [may], [mays]: a condition of a summary can be true for the outcomes.
    - [run_c], [run_m]: the runs of a path in 1 turn. A run is done ([Go]), or it waits
      for the end of a yield ([Halt]).
    - [node]: a point where the function waits. It has the number of a demand, the
      outcomes before this demand, and the state of the contract of the function that
      yields.
    - [step T x b]: the outcomes of 1 turn from the point [x] and the store [b].
    - [sim n0 Γ T C R]: each outcome of the summary [T] has a segment in the contract [C].
      The list [R] relates the states of the contract and the points of the function. The
      contracts of the unknown functions are in [Γ].
    - [keeps]: the search for a list [R], and the check [sim] of this list.
    - [told J W o T]: the summary [T] describes the outcome [o] of a run in the world [W].

    ** Main results

    - [R_fun]: a comparable name stands for 1 value and 1 state.
    - [R_snoc]: a comparable name keeps its value when the script becomes longer.
    - [path_ok]: the runs of a path contain the run of the interpreter.
    - [sim_ok]: when the check is true, the function keeps the contract.

    ** Notes

    - A name is comparable when [same_comp] is true for the name and itself. A name with a
      closure is not comparable. So the check fails when a function yields and has a
      closure as an argument.
    - A later turn runs the thread again from its start, so it asks about the same names.
      The point keeps the outcomes of these names, and the check continues from there.
    - The number of points is finite, because a summary has a finite number of names. So
      the check has no bound on the number of turns. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy Resume Schedule.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases Stops
  Contract.
Import ListNotations.
Local Open Scope list_scope.

(** ** Names that the analysis can compare *)

(** A comparable name has no closure and no known empty state. It is the only name that it
    describes. *)
Lemma self_all :
  (∀ x x', co_comp is_top eq x x' → same_comp x' x' = true →
    x = x' ∧ co_comp none eq x x) ∧
  (∀ x x', co_shdw is_top eq x x' → same_shdw x' x' = true →
    x = x' ∧ co_shdw none eq x x) ∧
  (∀ x x', co_nv is_top eq x x' → same_nv x' x' = true → x = x' ∧ co_nv none eq x x) ∧
  (∀ x x', co_wvl is_top eq x x' → True) ∧
  (∀ x x', co_vl is_top eq x x' → same_vl x' x' = true → x = x' ∧ co_vl none eq x x) ∧
  (∀ x x', co_vls is_top eq x x' → same_vls x' x' = true →
    x = x' ∧ co_vls none eq x x) ∧
  (∀ x x', co_st is_top eq x x' → same_st x' x' = true → x = x' ∧ co_st none eq x x).
Proof.
  co_induct; auto; intros;
    cbn [same_comp same_shdw same_nv same_vl same_vls same_st] in *;
    repeat match goal with
      | H : is_top _ |- _ => red in H; try (injection H as ->); subst; discriminate
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
      | H : ?a = true → _ ∧ _, E : ?a = true |- _ => destruct (H E) as [-> ?];
        clear H end;
    try discriminate; try (split; [reflexivity|]; auto with cov; constructor; auto; fail);
    match goal with
      H : ?R ?T ?Q ?a ?b, F : ∀ a b, ?R ?T ?Q a b → _ |- _ =>
        apply (F a b H eq_refl eq_refl); assumption end.
Qed.

(** Compare the 2 rules of a name, and use the induction hypotheses for its parts. *)
Ltac by_rules X := inversion X; subst; clear X;
  repeat match goal with F : _ ∧ (∀ μ', ¬ Rz _ _ _ μ') |- _ => destruct F end;
  repeat match goal with
    | F : ∀ r' μ', Rc ?J ?W ?c r' μ' → _, H : Rc ?J ?W ?c _ _ |- _ => apply F in H
    | F : ∀ r', Rs ?J ?W ?c r' → _, H : Rs ?J ?W ?c _ |- _ => apply F in H
    | F : ∀ r', Re ?J ?W ?c r' → _, H : Re ?J ?W ?c _ |- _ => apply F in H
    | F : ∀ r', Rv ?J ?W ?c r' → _, H : Rv ?J ?W ?c _ |- _ => apply F in H
    | F : ∀ r', Rl ?J ?W ?c r' → _, H : Rl ?J ?W ?c _ |- _ => apply F in H
    | F : ∀ r', Rm ?J ?W ?c r' → _, H : Rm ?J ?W ?c _ |- _ => apply F in H end;
  repeat match goal with F : _ ∧ _ |- _ => destruct F end;
  try split; try congruence.
(** A comparable name stands for 1 value and 1 state. When it has a value, it does not
    stop. *)
Lemma R_fun J W :
  (∀ c r μ, Rc J W c r μ → same_comp c c = true → co_comp none eq c c →
    (∀ r' μ', Rc J W c r' μ' → r = r' ∧ μ = μ') ∧ ∀ μ', ¬ Rz J W c μ') ∧
  (∀ s r, Rs J W s r → same_shdw s s = true → co_shdw none eq s s →
    ∀ r', Rs J W s r' → r = r') ∧
  (∀ σ ρ, Re J W σ ρ → same_nv σ σ = true → co_nv none eq σ σ →
    ∀ ρ', Re J W σ ρ' → ρ = ρ') ∧
  (∀ w r, Rw J W w r → True) ∧
  (∀ v r, Rv J W v r → same_vl v v = true → co_vl none eq v v →
    ∀ r', Rv J W v r' → r = r') ∧
  (∀ vs rs, Rl J W vs rs → same_vls vs vs = true → co_vls none eq vs vs →
    ∀ rs', Rl J W vs rs' → rs = rs') ∧
  (∀ m μ, Rm J W m μ → same_st m m = true → co_st none eq m m →
    ∀ μ', Rm J W m μ' → μ = μ') ∧
  (∀ c μ, Rz J W c μ → True).
Proof.
  apply R_mutind; auto; intros;
    cbn [same_comp same_shdw same_nv same_vl same_vls same_st] in *;
    repeat match goal with
      | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
    try discriminate;
    try match goal with H : co_comp none eq _ _ |- _ => inversion H; subst; clear H
      | H : co_shdw none eq _ _ |- _ => inversion H; subst; clear H
      | H : co_nv none eq _ _ |- _ => inversion H; subst; clear H
      | H : co_vl none eq _ _ |- _ => inversion H; subst; clear H
      | H : co_vls none eq _ _ |- _ => inversion H; subst; clear H
      | H : co_st none eq _ _ |- _ => inversion H; subst; clear H end;
    try match goal with H : none _ |- _ => destruct H end.
  all: repeat match goal with
    F : ?A = true → ?P → _, E : ?A = true, G : ?P |- _ => specialize (F E G) end.
  1-3: split; [intros ? ? Y|intros ? Y]; by_rules Y.
  all: try match goal with
    | Y : Rs _ _ _ ?x |- _ = ?x => by_rules Y | Y : Re _ _ _ ?x |- _ = ?x => by_rules Y
    | Y : Rv _ _ _ ?x |- _ = ?x => by_rules Y | Y : Rl _ _ _ ?x |- _ = ?x => by_rules Y
    | Y : Rm _ _ _ ?x |- _ = ?x => by_rules Y end.
Qed.

Section longer.
  Context (ν : rst) (Hν : clean ν) (J : nat) (ρ0 : renv) (μ0 : rst).
  Let W := Some (ρ0, μ0).
  Let W' := Some (ρ0, snoc ν μ0).
  (** A comparable name keeps its value in the world with the longer script. *)
  Lemma R_snoc :
    (∀ c r μ, Rc J W c r μ → co_comp none eq c c → same_comp c c = true →
      Rc J W' c r (snoc ν μ)) ∧
    (∀ s r, Rs J W s r → co_shdw none eq s s → same_shdw s s = true → Rs J W' s r) ∧
    (∀ σ ρ, Re J W σ ρ → co_nv none eq σ σ → same_nv σ σ = true → Re J W' σ ρ) ∧
    (∀ w r, Rw J W w r → True) ∧
    (∀ v r, Rv J W v r → co_vl none eq v v → same_vl v v = true → Rv J W' v r) ∧
    (∀ vs rs, Rl J W vs rs → co_vls none eq vs vs → same_vls vs vs = true →
      Rl J W' vs rs) ∧
    (∀ m μ, Rm J W m μ → co_st none eq m m → same_st m m = true →
      Rm J W' m (snoc ν μ)) ∧
    (∀ c μ, Rz J W c μ → True).
  Proof.
    assert (W' ≠ None) as N by discriminate.
    apply R_mutind; auto; intros;
      cbn [same_comp same_shdw same_nv same_vl same_vls same_st] in *;
      repeat match goal with
        | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end;
      try discriminate;
      try match goal with H : co_comp none eq _ _ |- _ => inversion H; subst; clear H
        | H : co_shdw none eq _ _ |- _ => inversion H; subst; clear H
        | H : co_nv none eq _ _ |- _ => inversion H; subst; clear H
        | H : co_vl none eq _ _ |- _ => inversion H; subst; clear H
        | H : co_vls none eq _ _ |- _ => inversion H; subst; clear H
        | H : co_st none eq _ _ |- _ => inversion H; subst; clear H end;
      try match goal with H : none _ |- _ => destruct H end;
      try (econstructor; eauto; fail).
    - match goal with E : W = _ |- _ => injection E as <- <- end. now constructor.
    - econstructor; eauto. now apply ev_snoc.
    - eapply Rc_others; eauto. destruct (snoc_parts ν μ) as (_ & _ & _ & _ & ->).
      match goal with E : nx _ = Some _ |- _ => now rewrite E end.
    - destruct (snoc_parts ν μ) as (E & _). eapply Rs_deref; eauto. now rewrite E.
    - destruct (snoc_parts ν μ) as (<- & _). econstructor. eauto.
    - destruct (snoc_parts ν μ) as (_ & <- & <- & _). econstructor. eauto.
    - replace (snoc ν (ralloc μ r)) with (ralloc (snoc ν μ) r) by now destruct μ.
      constructor; auto.
    - replace (snoc ν (rupd μ k r)) with (rupd (snoc ν μ) k r) by now destruct μ.
      destruct (snoc_parts ν μ) as (E & _). econstructor; eauto. now rewrite E.
    - replace (snoc ν (rflip μ)) with (rflip (snoc ν μ)) by now destruct μ.
      constructor; auto.
    - replace (snoc ν (rfork μ r)) with (rfork (snoc ν μ) r) by now destruct μ.
      constructor; auto.
    - replace (snoc ν (rnext μ μ1)) with (rnext (snoc ν μ) (snoc ν μ1)) by now destruct μ.
      constructor; auto.
  Qed.
End longer.

Ltac ands := repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?] end.

(** ** Histories of a run *)

(** A function that yields gets a state at its start and a state after each yield. The
    list [h] has these states. The interpreter runs with the script [scr h]. *)
Definition scr (h : list rst) : rst := match h with [] => rvoid | μ :: s => ahead μ s end.
Definition fine (h : list rst) : Prop :=
  match h with [] => True | μ :: s => (rwf_st anyl μ ∧ nx μ = None) ∧ Forall clean s end.
(** The run [k] is the rest of the run [k0] after the states [h]. *)
Definition hist (k0 : rst → res rvl) (h : list rst) (k : rst → res rvl) : Prop :=
  ∀ ν s, feed (k ν) s = feeds k0 (h ++ ν :: s).
Lemma hist_nil k : hist k [] k. Proof. now intros ν s. Qed.
Lemma fine_snoc h ν : fine h → clean ν → h ≠ [] → fine (h ++ [ν]).
Proof.
  destruct h as [|μ s]; [easy|]. intros [H1 H2] C _. split; auto. apply Forall_app. auto.
Qed.
Lemma scr_snoc h ν : fine h → h ≠ [] → scr (h ++ [ν]) = snoc ν (scr h).
Proof. destruct h as [|μ s]; [easy|]. intros [[_ H] F] _. simpl. now rewrite snoc_ahead.
Qed.
Lemma scr_wf h : fine h → h ≠ [] → rwf_st anyl (scr h).
Proof.
  destruct h as [|μ s]; [easy|]. intros [[H _] F] _. simpl. clear - H F. revert μ H.
  induction F as [|ν s [C _] F IH]; intros μ H; simpl; [exact H|].
  apply rwf_next; auto. apply IH. eapply rwf_st_mono; [exact C|]. intros. exact I.
Qed.
(** The run [k] agrees with the interpreter in the state [ν]. *)
Lemma hist_run J e ρ h k ν : fine (h ++ [ν]) → hist (rv J e ρ) h k →
  let o := ev J e ρ (scr (h ++ [ν])) in
  match k ν with
  | Fail => o = None | Ok r μ => o = Some (Done r μ) ∧ nx μ = None
  | Pause μ k' => o = Some (Stop μ) ∧ hist (rv J e ρ) (h ++ [ν]) k'
  end.
Proof.
  intros F H o. pose proof (H ν []) as E.
  assert (same (feeds (rv J e ρ) (h ++ [ν])) o) as X.
  { subst o. destruct h as [|μ s]; destruct F as [[_ N] F]; simpl; now apply feed_rv. }
  rewrite <- E in X. destruct (k ν) as [|r μ|μ k'] eqn:K; simpl in X; auto.
  - destruct X as (X & N & _). auto.
  - split; auto. intros ν' s. rewrite <- app_assoc. simpl. rewrite <- H, K. reflexivity.
Qed.

(** ** The runs of a path in 1 turn *)

(** The outcome of a computation is the kind of its value and the store after it. *)
Definition outs := list (comp * (kind * store)).
Fixpoint find_c (c : comp) (E : outs) : option (kind * store) :=
  match E with
  | [] => None | (c', p) :: E => if same_comp c c' then Some p else find_c c E
  end.
Definition kind_of (E : outs) (v : vl) : kind :=
  match v with
  | vl_cstr c vs => KC c (vlen vs)
  | vl_sh (Ans c) => match find_c c E with Some (k, _) => k | None => KT end
  | vl_sh (Deref (st_ans c) (vl_ad i)) =>
    match find_c c E with Some (_, b) => nth i b KT | None => KT end
  | _ => KT
  end.
(** The address of a shared cell, or [Some None] for a cell that the function allocates.
    *)
Definition adr (E : outs) (a : vl) : option (option nat) :=
  match a with
  | vl_ad i => Some (Some i)
  | vl_sh (New c _) => match find_c c E with Some _ => Some None | None => None end
  | _ => None
  end.
(** A run of a path in 1 turn, with the outcomes [E] and the writes [us]. The run is done
    in the store [b], or it waits for the end of a yield. The state [q] is for the
    contract of the function that yields. *)
Inductive trk :=
  | Go (E : outs) (us : list up) (b : store) | Halt (E : outs) (q : nat) (us : list up).
Definition outs_of (t : trk) : outs := match t with Go E _ _ | Halt E _ _ => E end.
(** [Unk]: the check does not know the runs. [Past]: the computation is done in an earlier
    turn. *)
Inductive ran := Unk | Past | Now (L : list trk).
Fixpoint cat {A B} (f : A → option (list B)) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | a :: l => match f a, cat f l with Some x, Some y => Some (x ++ y) | _, _ => None end
  end.
(** The contracts of the function that a shadow stands for. *)
Definition funs := shdw → option spec.
Definition pick_s (Sp : spec) (k : kind) : option (list seg) :=
  option_map snd (find (fun p => wide1 (fst p) k) Sp).

Section track.
  Context (n0 : nat) (Γ : funs) (K : list cnd).
  (** The condition can be true for the outcomes. *)
  Definition may (E : outs) (q : cnd) : bool :=
    match q with
    | Con s c n => match kind_of E (vl_sh s) with
      | KT => true | KC c' n' => String.eqb c c' && Nat.eqb n n' end
    | Cmp a b r => match adr E a, adr E b with
      | Some (Some i), Some (Some j) => eqb r (Nat.eqb i j)
      | Some (Some i), Some None | Some None, Some (Some i) => negb (Nat.ltb i n0 && r)
      | _, _ => true end
    end%bool.
  Definition mays (E : outs) : bool := forallb (may E) K.
  Definition now (o : option (list trk)) : ran :=
    match o with None => Unk | Some L => Now (filter (fun t => mays (outs_of t)) L) end.
  (** The runs of the call [c] with the contract [C] from the state [q]. *)
  Definition enter (C : list seg) (E : outs) (c : comp) (q : nat) (us : list up)
    (b : store) : option (list trk) :=
    if speaksb C q b then Some (flat_map (fun s =>
      if Nat.eqb (sg_q s) q then match meets (sg_b s) b with
        | None => []
        | Some b2 => let us' := us ++ sg_us s in let b' := ups (sg_us s) b2 in
          match sg_f s with
          | FDone k => [Go ((c, (k, b')) :: E) us' b'] | FStop q' => [Halt E q' us']
          | FNone => [] end
        end else []) C)
    else None.
  Definition call (s : shdw) (v : vl) (c : comp) (E : outs) (q : nat) (us : list up)
    (b : store) : option (list trk) :=
    match Γ s with
    | None => None
    | Some Sp => match pick_s Sp (kind_of E v) with
      | None => None | Some C => enter C E c q us b end
    end.
  (** The turn starts in the store [b1]. The run waited for the computation [pc], the
      outcomes [pE] are from the earlier turns, and [pq] is the state of the contract. *)
  Context (pc : comp) (pE : outs) (pq : nat) (b1 : store).
  Fixpoint run_c (c : comp) : ran :=
    if same_comp c pc then
      match c with
      | Init => now (Some [Go [(Init, (KT, b1))] [] b1])
      | Others _ => now (Some [Go ((c, (KC "unit"%string 0, b1)) :: pE) [] b1])
      | Call s v _ => now (call s v c pE pq [] b1)
      | Turn _ => Unk end
    else match find_c c pE with Some _ => Past | None =>
      match c with
      | Call s v m => match run_m m with
        | Now L => now (cat (fun t => match t with
          | Go E us b => call s v c E 0 us b | Halt _ _ _ => Some [] end) L)
        | _ => Unk end
      | Others m => match run_m m with
        | Now L => Now (flat_map (fun t => match t with
          | Go E us _ => [Halt E 0 us] | Halt _ _ _ => [] end) L)
        | _ => Unk end
      | _ => Unk end end
  with run_m (m : st) : ran :=
    match m with
    | st_ans c => run_c c
    | st_ref m _ | st_flip m => run_m m
    | st_put m a v => match run_m m with
      | Now L => Now (map (fun t => match t with
        | Go E us b => match adr E a with
          | Some (Some i) => Go E (us ++ [St i (kind_of E v)]) (upd b i (kind_of E v))
          | Some None => t
          | None => Go E (us ++ [Any]) (map (fun _ => KT) b) end
        | Halt _ _ _ => t end) L)
      | r => r end
    | _ => Unk
    end.
End track.

(** ** The runs of a path contain the run of the interpreter *)

(** The name is comparable, so it is the only name that it describes. *)
Definition plain (c : comp) : Prop := same_comp c c = true ∧ co_comp none eq c c.
Lemma find_ok c E p : find_c c E = Some p → same_comp c c = true ∧ In (c, p) E.
Proof.
  induction E as [|[c' p'] E IH]; simpl; [discriminate|].
  destruct (same_comp c c') eqn:Q; [|intros H; destruct (IH H); auto].
  intros [= <-]. pose proof (proj1 same_sound _ _ Q) as <-. auto.
Qed.
(** The outcomes [E] describe the computations of the world [W]. *)
Definition true_outs (J n : nat) (W : option (renv * rst)) (E : outs) : Prop :=
  ∀ c k b, In (c, (k, b)) E → same_comp c c = true → co_comp none eq c c ∧
    ∃ r μ, Rc J W c r μ ∧ kin k r ∧ abs b μ ∧ n ≤ List.length (cells μ).
Section facts.
  Context (J n : nat) (W : option (renv * rst)) (E : outs) (HE : true_outs J n W E).
  Lemma out_ok c k b r μ : find_c c E = Some (k, b) → Rc J W c r μ →
    kin k r ∧ abs b μ ∧ n ≤ List.length (cells μ).
  Proof.
    intros [Q F]%find_ok R. destruct (HE _ _ _ F Q) as (N & r' & μ' & R' & X).
    destruct (proj1 (R_fun J W) _ _ _ R Q N) as [D _]. now destruct (D _ _ R') as [-> ->].
  Qed.
  Lemma find_same c c' p : find_c c' E = Some p → co_comp is_top eq c c' → c = c'.
  Proof. intros [Q _]%find_ok C. now apply self_all. Qed.
  (** The kind of a value describes the value. *)
  Lemma kind_ok v v' r : Rv J W v r → co_vl is_top eq v v' → kin (kind_of E v') r.
  Proof.
    intros R C. destruct v' as [σ|s|x b σ|c vs|i]; simpl; auto.
    - destruct s as [c|s x|s c i|m a|c i|c i]; simpl; auto.
      + destruct (find_c c E) as [[k b]|] eqn:F; [|exact I].
        assert (v = vl_sh (Ans c)) as ->.
        { inversion C as [? ? T| |? ? T| | |]; subst.
          - injection T as ->. apply find_ok in F as [F _]. discriminate.
          - inversion T; subst. f_equal. f_equal. eapply find_same; eauto. }
        inversion R; subst. match goal with H : Rs _ _ _ _ |- _ => inversion H; subst end.
        eapply out_ok; eauto.
      + destruct m as [| c| | | | |]; try exact I. destruct a as [| | | |i]; try exact I.
        destruct (find_c c E) as [[k b]|] eqn:F; [|exact I].
        assert (v = vl_sh (Deref (st_ans c) (vl_ad i))) as ->.
        { inversion C as [? ? T| |? ? T| | |]; subst; [discriminate T|].
          inversion T as [| | |? ? ? ? Tm Ta| |]; subst. inversion Ta; subst.
          inversion Tm; subst.
          - match goal with H : is_top _ |- _ => injection H as -> end.
            apply find_ok in F as [F _]. discriminate.
          - now rewrite (find_same _ _ _ F ltac:(eassumption)). }
        inversion R as [|? ? Rd| | |]; subst.
        inversion Rd as [| | |? ? μ k1 ? ? Rμ Ri X| |];
          subst. inversion Ri; subst. inversion Rμ; subst.
        eapply pre_nth; [|exact X]. eapply out_ok; eauto.
    - inversion C; subst. inversion R; subst. eexists. split; [reflexivity|].
      match goal with H : Rl _ _ _ _ |- _ => rewrite <- (R_len _ _ _ _ H) end.
      match goal with H : co_vls _ _ _ _ |- _ => clear - H; induction H; simpl; auto end.
  Qed.
  (** The address of a value. An allocated cell is after the shared cells. *)
  Lemma adr_ok a a' i o : Rv J W a (r_ad i) → co_vl is_top eq a a' → adr E a' = Some o →
    match o with Some j => i = j | None => n ≤ i end.
  Proof.
    intros R C H. destruct a' as [σ|s|x b σ|c vs|j]; simpl in H; try discriminate.
    - destruct s as [| | | |c j|]; try discriminate.
      destruct (find_c c E) as [[k b]|] eqn:F; [|discriminate]. injection H as <-.
      inversion C as [? ? T| |? ? T| | |]; subst; [discriminate T|]. inversion T; subst.
      rewrite (find_same _ _ _ F ltac:(eassumption)) in *. inversion R as [|? ? Rd| | |].
      subst. inversion Rd; subst.
      match goal with X : Rc _ _ _ _ _ |- _ => destruct (out_ok _ _ _ _ _ F X) end. lia.
    - injection H as <-. inversion C; subst. now inversion R.
  Qed.
  (** A true condition can be true for the outcomes. *)
  Lemma may_ok n0 q : n0 ≤ n → tr (seen J W) q → may n0 E q = true.
  Proof.
    intros L H. destruct up_none as [Uv Us]. destruct q as [a b r|s c m].
    - destruct H as (a0 & b0 & A & B & [(i & j & Ri & Rj & ->)|X] & Y); [|congruence].
      apply Uv in A as [_ A], B as [_ B]. simpl.
      pose proof (fun o => adr_ok _ _ _ o Ri A) as Fa.
      pose proof (fun o => adr_ok _ _ _ o Rj B) as Fb.
      destruct (adr E a) as [[i'|]|], (adr E b) as [[j'|]|]; auto;
        specialize (Fa _ eq_refl); specialize (Fb _ eq_refl); simpl in Fa, Fb; subst.
      + apply eqb_reflx.
      + destruct (Nat.ltb_spec i' n0); simpl; auto.
        destruct (Nat.eqb_spec i' j); auto. lia.
      + destruct (Nat.ltb_spec j' n0); simpl; auto.
        destruct (Nat.eqb_spec i j'); auto. lia.
    - destruct H as (s0 & C & vs & R & Q). apply Us in C as [_ C]. unfold may.
      pose proof (kind_ok (vl_sh s0) (vl_sh s) _ (Rv_sh _ _ _ _ R) (co_sh _ _ _ _ C)) as
        X.
      destruct (kind_of E (vl_sh s)) as [|c' m']; auto.
      destruct X as (vs' & [= <- <-] & Q').
      rewrite String.eqb_refl. apply Nat.eqb_eq. congruence.
  Qed.
End facts.
Lemma new_outs J n W E c k b : true_outs J n W E → (same_comp c c = true →
  co_comp none eq c c ∧ ∃ r μ, Rc J W c r μ ∧ kin k r ∧ abs b μ ∧
    n ≤ List.length (cells μ)) → true_outs J n W ((c, (k, b)) :: E).
Proof. intros HE H c1 k1 b2 [X|X] Q; [|eauto]. injection X as <- <- <-. auto. Qed.
Lemma cat_ok {A B} (f : A → option (list B)) l L a : cat f l = Some L → In a l →
  ∃ L', f a = Some L' ∧ incl L' L.
Proof.
  revert L. induction l as [|a' l IH]; intros L H I; [easy|]. simpl in H.
  destruct (f a') as [x|] eqn:F, (cat f l) as [y|]; try discriminate. injection H as <-.
  destruct I as [<-|I].
  - exists x. split; auto. now apply incl_appl.
  - destruct (IH _ eq_refl I) as (L' & F' & X). exists L'. split; auto.
    now apply incl_appr.
Qed.

Section path.
  Context (J n0 n : nat) (W : option (renv * rst)) (Γ : funs) (K : list cnd).
  Context (HW : wfw W) (HK : Forall (tr (seen J W)) K) (Hn : n0 ≤ n).
  (** Each function that the check knows keeps its contracts. *)
  Definition knows : Prop := ∀ s Sp, Γ s = Some Sp →
    same_shdw s s = true ∧ ∃ f, Rs J W s f ∧ offers n0 Sp f.
  Context (HΓ : knows).
  (** The computation [c] waits. The state [q] is for the contract of its function. *)
  Definition pended (c : comp) (E : outs) (q : nat) : Prop := same_comp c c = true →
    co_comp none eq c c ∧ match c with
    | Others m => ∃ μ, Rm J W m μ ∧ nx μ = None
    | Call s v m => ∃ Sp C x e ρ a h k, Γ s = Some Sp ∧ pick_s Sp (kind_of E v) = Some C ∧
        Rs J W s (r_clos x e ρ) ∧ Rv J W v a ∧ Rm J W m (scr h) ∧ fine h ∧ h ≠ [] ∧
        hist (rv J e (rcons x (rw_v a) ρ)) h k ∧ ∀ ν, clean ν →
        n ≤ List.length (cells ν) → speaks C q ν → good n C q ν (k ν)
    | _ => False end.
  Context (ν : rst).
  (** The run [t] of the check describes the run of the interpreter that ends in [μ]. *)
  Definition go_ok (μ : rst) (t : trk) : Prop := ∃ E us b, t = Go E us b ∧
    true_outs J n W E ∧ List.length b ≤ n ∧ abs b μ ∧ moves n us ν μ ∧
    n ≤ List.length (cells μ).
  Definition halt_ok (c : comp) (μ : rst) (t : trk) : Prop := ∃ E q us, t = Halt E q us ∧
    true_outs J n W E ∧ moves n us ν μ ∧ pended c E q.
  Definition ends_ok (c : comp) (o : out rvl) (L : list trk) : Prop :=
    match o with
    | Done r μ => nx μ = None ∧ ∃ t, In t L ∧ go_ok μ t
    | Stop μ => ∃ t, In t L ∧ halt_ok c μ t end.
  Lemma keep_ok c o L : ends_ok c o L →
    ends_ok c o (filter (fun t => mays n0 K (outs_of t)) L).
  Proof.
    assert (∀ E, true_outs J n W E → mays n0 K E = true) as X.
    { intros E HE. apply forallb_forall. intros q I. eapply may_ok; eauto.
      rewrite Forall_forall in HK. auto. }
    destruct o as [r μ|μ]; simpl.
    - intros (N & t & I & (E & us & b & -> & HE & Y)). split; auto.
      exists (Go E us b). split; [apply filter_In; simpl; auto|]. exists E, us, b. auto.
    - intros (t & I & (E & q & us & -> & HE & Y)).
      exists (Halt E q us). split; [apply filter_In; simpl; auto|]. exists E, q, us. auto.
  Qed.

  (** The run of a call from the state [ν0], after the states [h] of its earlier turns. *)
  Lemma call_ok s0 v0 s v m c E q us b L x e ρ a h k ν0 o :
    call Γ s v c E q us b = Some L → c = Call s v m →
    true_outs J n W E → List.length b ≤ n → abs b ν0 → moves n us ν ν0 →
    n ≤ List.length (cells ν0) →
    co_shdw is_top eq s0 s → co_vl is_top eq v0 v → Rs J W s0 (r_clos x e ρ) →
    Rv J W v0 a → fine (h ++ [ν0]) → hist (rv J e (rcons x (rw_v a) ρ)) h k →
    (∀ Sp C, Γ s = Some Sp → pick_s Sp (kind_of E v) = Some C → speaks C q ν0 →
      good n C q ν0 (k ν0)) →
    ev J e (rcons x (rw_v a) ρ) (scr (h ++ [ν0])) = Some o →
    (same_comp c c = true → co_comp none eq c c ∧ Rm J W m (scr (h ++ [ν0])) ∧
      match o with Done r μ => Rc J W c r μ | Stop _ => True end) →
    ends_ok c o L.
  Proof.
    intros H Ec HE Lb Ab Mv Ln Cs Cv Rf Ra F Hk G Eo Hc. unfold call in H.
    destruct (Γ s) as [Sp|] eqn:ES; [|discriminate].
    destruct (pick_s Sp (kind_of E v)) as [C|] eqn:EP; [|discriminate].
    unfold enter in H. destruct (speaksb C q b) eqn:Q; [|discriminate]. injection H as <-.
    specialize (G Sp C eq_refl EP (speaksb_ok _ _ _ _ Q Ab)).
    pose proof (hist_run J e _ h k ν0 F Hk) as X. cbv zeta in X. rewrite Eo in X.
    assert (∀ f μ, turns n C q ν0 f μ → ∃ sg b2, In sg C ∧ Nat.eqb (sg_q sg) q = true ∧
      meets (sg_b sg) b = Some b2 ∧ sg_f sg = f ∧ List.length (ups (sg_us sg) b2) ≤ n ∧
      abs (ups (sg_us sg) b2) μ ∧ moves n (us ++ sg_us sg) ν μ ∧
      n ≤ List.length (cells μ)) as T.
    { intros f μ (sg & I & <- & A & <- & M). destruct (meets_ok _ _ _ A Ab) as (b2 & M2 &
      A2 & L2).
      exists sg, b2. rewrite Nat.eqb_refl. repeat split; auto.
      - rewrite ups_len. lia.
      - apply M; auto. lia.
      - eapply moves_app; eauto.
      - eapply moves_app; eauto.
      - eapply moves_len; eauto. }
    destruct (k ν0) as [|r μ|μ k'] eqn:Ek; [discriminate| |]; destruct X as [X N];
      injection X as ->; simpl in G.
    - destruct G as (kd & Tn & Kr).
      destruct (T _ _ Tn) as (sg & b2 & I & Q1 & Q2 & Q3 & T1 & T2 & T3 & T4).
      split; auto. exists (Go ((c, (kd,
        ups (sg_us sg) b2)) :: E) (us ++ sg_us sg) (ups (sg_us sg) b2)).
      split.
      + apply in_flat_map. exists sg. split; auto. rewrite Q1, Q2, Q3. simpl. auto.
      + do 3 eexists. split; [reflexivity|]. split; auto.
        intros c1 k1 b3 [X|X] Qc; [|eauto].
        injection X as <- <- <-. destruct (Hc Qc) as (N1 & _ & R). split; auto.
        exists r, μ. auto.
    - destruct G as (q' & Tn & G').
      destruct (T _ _ Tn) as (sg & b2 & I & Q1 & Q2 & Q3 & T1 & T2 & T3 & T4).
      exists (Halt E q' (us ++ sg_us sg)). split.
      + apply in_flat_map. exists sg. split; auto. rewrite Q1, Q2, Q3. simpl. auto.
      + do 3 eexists. split; [reflexivity|]. split; auto. split; auto. intros Qc.
        destruct (Hc Qc) as (N1 & Rs1 & _). split; auto. subst c.
        assert (s0 = s ∧ v0 = v) as [-> ->].
        { simpl in Qc. ands. split; now apply self_all. }
        exists Sp, C, x, e, ρ, a, (h ++ [ν0]), k'. repeat split; auto.
        * now destruct h.
  Qed.

  (** The turn starts in [ν]. The run waited for [pc], with the outcomes [pE]. *)
  Context (pc : comp) (pE : outs) (pq : nat) (b1 : store).
  Context (HE : true_outs J n W pE) (Hb : List.length b1 ≤ n) (Ha : abs b1 ν).
  Context (Hl : n ≤ List.length (cells ν)) (Hx : nx ν = None).
  Context (Hpast : ∀ c p r μ, In (c, p) pE → same_comp c c = true → Rc J W c r μ →
    nx μ ≠ None).
  Definition resumes : Prop := same_comp pc pc = true → co_comp none eq pc pc ∧
    match pc with
    | Init => ∃ r, Rc J W Init r ν
    | Others m => Rc J W (Others m) runit ν
    | Call s v m => ∃ Sp C x e ρ a h k, Γ s = Some Sp ∧
      pick_s Sp (kind_of pE v) = Some C ∧
        Rs J W s (r_clos x e ρ) ∧ Rv J W v a ∧ Rm J W m (scr (h ++ [ν])) ∧
        fine (h ++ [ν]) ∧ hist (rv J e (rcons x (rw_v a) ρ)) h k ∧
        (speaks C pq ν → good n C pq ν (k ν))
    | Turn _ => True end.
  Context (Hr : resumes).
  Notation runc := (run_c n0 Γ K pc pE pq b1).
  Notation runm := (run_m n0 Γ K pc pE pq b1).
  Definition gone (μ : rst) (x : ran) : Prop :=
    match x with
    | Unk => True | Past => nx μ ≠ None
    | Now L => nx μ = None ∧ ∃ t, In t L ∧ go_ok μ t end.
  Definition stops_at (c : comp) (μ : rst) (x : ran) : Prop :=
    match x with
    | Unk => True | Past => False | Now L => ∃ t, In t L ∧ halt_ok c μ t end.
  Lemma run_c_eq c : runc c = if same_comp c pc then
      match c with
      | Init => now n0 K (Some [Go [(Init, (KT, b1))] [] b1])
      | Others _ => now n0 K (Some [Go ((c, (KC "unit"%string 0, b1)) :: pE) [] b1])
      | Call s v _ => now n0 K (call Γ s v c pE pq [] b1) | Turn _ => Unk end
    else match find_c c pE with Some _ => Past | None =>
      match c with
      | Call s v m => match runm m with
        | Now L => now n0 K (cat (fun t => match t with
          | Go E us b => call Γ s v c E 0 us b | Halt _ _ _ => Some [] end) L)
        | _ => Unk end
      | Others m => match runm m with
        | Now L => Now (flat_map (fun t => match t with
          | Go E us _ => [Halt E 0 us] | Halt _ _ _ => [] end) L)
        | _ => Unk end
      | _ => Unk end end.
  Proof. destruct c; reflexivity. Qed.
  Lemma run_top ω : runc (Others (st_mt ω)) = Unk.
  Proof.
    rewrite run_c_eq. destruct (same_comp _ pc) eqn:Q.
    { apply same_sound in Q as Q'. rewrite <- Q' in Q. discriminate. }
    destruct (find_c _ pE) eqn:F; [apply find_ok in F as [F _]; discriminate|].
    reflexivity.
  Qed.
  (** The first part of [run_c]: the computation waited, or it is done. *)
  Lemma past_ok c c' r μ p : Rc J W c r μ → co_comp is_top eq c c' →
    find_c c' pE = Some p → nx μ ≠ None.
  Proof.
    intros R C F. pose proof (find_same _ _ _ _ F C) as ->. apply find_ok in F as [Q F].
    eauto.
  Qed.
  Lemma now_ok c o x : match x with None => True | Some L => ends_ok c o L end →
    match o with Done r μ => gone μ | Stop μ => stops_at c μ end (now n0 K x).
  Proof.
    destruct x as [L|]; [|destruct o; simpl; auto]. intros H. apply keep_ok in H.
    destruct o; exact H.
  Qed.
  (** The run of a call that starts in this turn, or that waited. *)
  Lemma run_call s v m x e ρ a μ o s' v' m' : Rs J W s (r_clos x e ρ) → Rv J W v a →
    Rm J W m μ → ev J e (rcons x (rw_v a) ρ) μ = Some o →
    co_shdw is_top eq s s' → co_vl is_top eq v v' → co_st is_top eq m m' →
    gone μ (runm m') →
    match o with Done r μ' => gone μ' | Stop μ' => stops_at (Call s' v' m') μ' end
      (runc (Call s' v' m')).
  Proof.
    intros Rf Ra Rμ Eo Cs Cv Cm IH. rewrite run_c_eq.
    assert (co_comp is_top eq (Call s v m) (Call s' v' m')) as Cc by now constructor.
    destruct (same_comp (Call s' v' m') pc) eqn:Q.
    { apply same_sound in Q as Q'. rewrite <- Q' in Q.
      destruct (proj1 self_all _ _ Cc Q) as [X N]. injection X as -> -> ->.
      unfold resumes in Hr. rewrite <- Q' in Hr.
      destruct (Hr Q) as (_ & Sp & C & x1 & e1 & ρ1 & a1 & h & k &
        G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      assert (r_clos x e ρ = r_clos x1 e1 ρ1 ∧ a = a1 ∧
        μ = scr (h ++ [ν])) as (X & -> & ->).
      { pose proof Q as Q1. simpl in Q1. ands. inversion N; subst.
        destruct (R_fun J W) as (_ & Fs & _ & _ & Fv & _ & Fm).
        repeat split; [eapply Fs|eapply Fv|eapply Fm]; eauto. }
      injection X as <- <- <-. apply now_ok.
      destruct (call Γ s' v' (Call s' v' m') pE pq [] b1) as [L|] eqn:EL; [|exact I].
      eapply call_ok; eauto using moves_nil.
      - intros Sp1 C1 E1 E2. rewrite G1 in E1. injection E1 as <-. rewrite G2 in E2.
        injection E2 as <-. exact G8.
      - intros _. split; auto. split; auto. destruct o; auto. econstructor; eauto. }
    destruct (find_c _ pE) as [p|] eqn:F.
    { destruct o as [r μ'|μ']; simpl.
      - eapply (past_ok (Call s v m)); eauto. econstructor; eauto.
      - pose proof (find_same _ _ _ _ F Cc) as X. injection X as -> -> ->.
        apply find_ok in F as [Q1 F]. destruct p as [k b].
        destruct (HE _ _ _ F Q1) as (N & r & μ1 & R & _).
        apply (proj2 (proj1 (R_fun J W) _ _ _ R Q1 N) μ'). econstructor; eauto. }
    destruct (runm m') as [| |L] eqn:EL; try (destruct o; exact I).
    destruct IH as (N & t & It & E & us & b & -> & T1 & T2 & T3 & T4 & T5).
    apply now_ok. destruct (cat _ L) as [L1|] eqn:EC; [|exact I].
    destruct (cat_ok _ _ _ _ EC It) as (L2 & EL2 & IL).
    assert (ends_ok (Call s' v' m') o L2) as X.
    { eapply (call_ok s v) with (h := []) (ν0 := μ); eauto using hist_nil.
      - destruct (R_wf J W HW) as (_ & _ & _ & _ & _ & _ & Wm & _).
        split; [split; auto; eapply Wm; eauto|constructor].
      - intros Sp C E1 E2 Hs. destruct (HΓ _ _ E1) as (Q1 & f & Rf1 & Hf).
        destruct (proj1 (proj2 self_all) _ _ Cs Q1) as [-> N1].
        destruct (R_fun J W) as (_ & Fs & _).
        pose proof (Fs _ _ Rf Q1 N1 _ Rf1) as <-. unfold pick_s in E2.
        destruct (find _ Sp) as [[kd C']|] eqn:EF; [|discriminate]. injection E2 as <-.
        apply find_some in EF as [EF1 EF2].
        destruct (R_wf J W HW) as (_ & _ & _ & _ & Wv & _ & Wm & _).
        eapply Hf; eauto; [|eapply Wv; eauto|eapply Wm; eauto].
        eapply wide1_ok; eauto. eapply kind_ok; eauto.
      - intros Q1. destruct (proj1 self_all _ _ Cc Q1) as [X N1]. injection X as -> -> ->.
        split; auto. split; auto. destruct o; auto. econstructor; eauto. }
    destruct o as [r μ'|μ']; [destruct X as (N1 & t & I1 & X)|destruct X as (t & I1 & X)];
      simpl; eauto.
  Qed.
  Lemma run_ans c : runm (st_ans c) = runc c. Proof. reflexivity. Qed.
  Lemma run_ref m v : runm (st_ref m v) = runm m. Proof. reflexivity. Qed.
  Lemma run_flip m : runm (st_flip m) = runm m. Proof. reflexivity. Qed.
  Lemma run_put m a v : runm (st_put m a v) = match runm m with
      | Now L => Now (map (fun t => match t with
        | Go E us b => match adr E a with
          | Some (Some i) => Go E (us ++ [St i (kind_of E v)]) (upd b i (kind_of E v))
          | Some None => t
          | None => Go E (us ++ [Any]) (map (fun _ => KT) b) end
        | Halt _ _ _ => t end) L)
      | r => r end.
  Proof. reflexivity. Qed.
  (** A change of the state that keeps the shared cells. *)
  Lemma gone_same μ μ' x : (∀ b, abs b μ → abs b μ') →
    forks μ' = forks μ ∧ nx μ' = nx μ ∧
      List.length (cells μ) ≤ List.length (cells μ') → gone μ x → gone μ' x.
  Proof.
    intros A (F & N & L). destruct x as [| |l]; simpl; rewrite ?N; auto.
    intros (N1 & t & I1 & E & us & b & -> & T1 & T2 & T3 & [M1 M2] & T5). split; auto.
    exists (Go E us b). split; auto. exists E, us, b. split; auto. split; auto.
    split; auto.
    split; auto. split; [split; [auto|congruence]|lia].
  Qed.
  Ltac top_st C := inversion C; subst; try match goal with X : is_top _ |- _ =>
    unfold is_top, top, top_c in X; injection X as ->; rewrite run_ans, run_top;
    exact I end.
  Lemma path_ok :
    (∀ c r μ, Rc J W c r μ → ∀ c', co_comp is_top eq c c' → gone μ (runc c')) ∧
    (∀ s r, Rs J W s r → True) ∧ (∀ σ ρ, Re J W σ ρ → True) ∧
    (∀ w r, Rw J W w r → True) ∧ (∀ v r, Rv J W v r → True) ∧
    (∀ vs rs, Rl J W vs rs → True) ∧
    (∀ m μ, Rm J W m μ → ∀ m', co_st is_top eq m m' → gone μ (runm m')) ∧
    (∀ c μ, Rz J W c μ → ∀ c', co_comp is_top eq c c' → stops_at c' μ (runc c')).
  Proof.
    apply R_mutind; auto.
    - intros ρ0 μ0 E c' C. inversion C; subst c'. rewrite run_c_eq.
      destruct (same_comp Init pc) eqn:Q.
      + apply same_sound in Q as Q'. unfold resumes in Hr. rewrite <- Q' in Hr.
        destruct (Hr eq_refl) as (_ & r & R).
        assert (μ0 = ν) as -> by (inversion R; congruence).
        apply (now_ok Init (Done (r_exp ρ0) ν)). split; auto. eexists.
        split; [now left|]. do 3 eexists. split; [reflexivity|].
        split; [|auto 9 using moves_nil]. apply new_outs; [intros ? ? ? []|]. intros _.
        split; [constructor|]. exists (r_exp ρ0), ν.
        split; [exact (Rc_init _ _ _ _ E)|]. simpl. auto.
      + destruct (find_c Init pE) as [p|] eqn:F; [|exact I].
        eapply (past_ok Init); eauto. exact (Rc_init _ _ _ _ E).
    - intros s v m x e ρ a μ r μ' R1 _ R2 _ R3 IH E c' C. inversion C; subst.
      exact (run_call _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 E ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption) (IH _ ltac:(eassumption))).
    - intros m μ μ' NW R1 IH E c' C. inversion C as [| |m1 m' Cm]; subst.
      specialize (IH _ Cm). rewrite run_c_eq. destruct (same_comp (Others m') pc) eqn:Q.
      + apply same_sound in Q as Q'. unfold resumes in Hr. rewrite <- Q' in Hr, Q.
        destruct (proj1 self_all _ _ C Q) as [X N]. injection X as ->.
        destruct (Hr Q) as (_ & R). assert (Rc J W (Others m') runit μ') as R'.
        { econstructor; eauto. }
        destruct (proj1 (proj1 (R_fun J W) _ _ _ R Q N) _ _ R') as [_ <-].
        apply (now_ok (Others m') (Done runit ν)). split; auto. eexists.
        split; [now left|]. do 3 eexists. split; [reflexivity|].
        split; [|auto 9 using moves_nil]. apply new_outs; auto. intros _.
        split; auto. exists runit, ν. repeat split; auto. exists rvnil. auto.
      + destruct (find_c _ pE) as [p|] eqn:F.
        * eapply (past_ok (Others m)); eauto. econstructor; eauto.
        * destruct (runm m') as [| |L]; simpl; auto. destruct IH. congruence.
    - intros c r μ _ _ c' C. inversion C.
    - intros c μ _ _ _ c' C. inversion C.
    - intros ω m' C. top_st C. exact I.
    - intros c r μ _ IH m' C. top_st C. rewrite run_ans. auto.
    - intros m v μ r _ IH _ _ m' C. top_st C. rewrite run_ref.
      apply (gone_same μ); [| |apply IH; assumption].
      + intros b A. apply pre_app, A.
      + destruct μ; simpl. rewrite length_app. repeat split; auto. lia.
    - intros m a v μ k r _ IH Ra _ Lk Rv1 _ m' C. top_st C. rewrite run_put.
      match goal with X : co_st _ _ m ?m1 |- _ => specialize (IH _ X);
        destruct (runm m1) as [| |L]; [exact I|exact IH|] end.
      destruct IH as (N & t & I1 & E & us & b & -> & T1 & T2 & T3 & T4 & T5).
      split; [exact N|]. match goal with |- ∃ t, In t (map ?f _) ∧ _ =>
        exists (f (Go E us b)); split; [exact (in_map f _ _ I1)|] end. cbv beta iota.
      assert (∀ us' b', moves n us' μ (rupd μ k r) → List.length b' ≤ n →
        abs b' (rupd μ k r) → go_ok (rupd μ k r) (Go E (us ++ us') b')) as X.
      { intros us' b' M L1 A. pose proof (moves_app _ _ _ _ _ _ T4 M) as M1.
        pose proof (moves_len _ _ _ _ M1 Hl). do 3 eexists. split; [reflexivity|].
        auto 9. }
      match goal with X : co_vl _ _ a ?a1, Y : co_vl _ _ v ?v1 |- _ =>
        pose proof (fun o => adr_ok J n W E T1 _ _ _ o Ra X) as FA;
        pose proof (kind_ok J n W E T1 _ _ _ Rv1 Y) as FK;
        destruct (adr E a1) as [[i|]|]; try specialize (FA _ eq_refl); simpl in FA end.
      + subst i. apply X.
        * split; [|reflexivity]. intros b0 _ A. apply pre_upd; auto.
        * now rewrite PreemptRel.upd_len.
        * apply pre_upd; auto.
      + rewrite <- (app_nil_r us). apply X; auto.
        * split; [|reflexivity]. intros b0 L0 A. change (ups [] b0) with b0.
          apply pre_out; auto. lia.
        * apply pre_out; auto. lia.
      + assert (∀ b0 : store, List.length b0 ≤ n → abs (map (λ _,
          KT) b0) (rupd μ k r)) as Y.
        { intros b0 L0. apply pre_any. simpl. rewrite PreemptRel.upd_len. lia. }
        apply X; auto.
        * split; [|reflexivity]. intros b0 L0 _. apply Y, L0.
        * now rewrite length_map.
    - intros m μ _ IH m' C. top_st C. rewrite run_flip.
      apply (gone_same μ); [| |apply IH; assumption].
      + auto.
      + destruct μ; simpl. auto.
    - intros m v μ r _ _ _ _ m' C. top_st C. exact I.
    - intros m m1 μ μ1 _ _ _ _ m' C. top_st C. exact I.
    - intros s v m x e ρ a μ μ' R1 _ R2 _ R3 IH E c' C. inversion C; subst.
      exact (run_call _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 R3 E ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption) (IH _ ltac:(eassumption))).
    - intros m μ R1 IH N c' C. inversion C as [| |m1 m' Cm]; subst.
      specialize (IH _ Cm). rewrite run_c_eq. destruct (same_comp (Others m') pc) eqn:Q.
      + apply same_sound in Q as Q'. unfold resumes in Hr. rewrite <- Q' in Hr, Q.
        destruct (proj1 self_all _ _ C Q) as [X N1]. injection X as ->.
        destruct (Hr Q) as (_ & R).
        destruct (proj2 (proj1 (R_fun J W) _ _ _ R Q N1) μ). now constructor.
      + destruct (find_c _ pE) as [[k b]|] eqn:F.
        * pose proof (find_same _ _ _ _ F C) as X. injection X as ->.
          apply find_ok in F as [Q1 F]. destruct (HE _ _ _ F Q1) as (N1 & r & μ1 & R & _).
          destruct (proj2 (proj1 (R_fun J W) _ _ _ R Q1 N1) μ). now constructor.
        * destruct (runm m') as [| |L]; [exact I|exact I|].
          destruct IH as (_ & t & I1 & E & us & b & -> & T1 & T2 & T3 & T4 & T5).
          exists (Halt E 0 us). split.
          { apply in_flat_map. eexists. split; [exact I1|]. now left. }
          do 3 eexists. split; [reflexivity|]. split; auto. split; auto.
          intros Q1. destruct (proj1 self_all _ _ C Q1) as [X N1]. injection X as ->.
          eauto.
  Qed.
End path.

(** ** The points where a function waits *)

(** A point has the number of a demand of the summary and the outcomes before this demand.
    It also has the state of the contract of the function that yields. [None] is the
    start. *)
Definition node := option (nat * outs * nat).
Definition ks_eqb (p p' : kind * store) : bool :=
  ((if kind_dec (fst p) (fst p') then true else false) &&
    if store_dec (snd p) (snd p') then true else false)%bool.
Fixpoint outs_eqb (E E' : outs) : bool :=
  match E, E' with
  | [], [] => true
  | (c, p) :: E, (c', p') :: E' => same_comp c c' && ks_eqb p p' && outs_eqb E E'
  | _, _ => false end%bool.
Definition node_eqb (x y : node) : bool :=
  match x, y with
  | None, None => true
  | Some (i, E, q), Some (i', E', q') => Nat.eqb i i' && Nat.eqb q q' && outs_eqb E E'
  | _, _ => false end%bool.
(** The outcome of a turn: its writes, and the kind of the result or the next point. *)
Definition turn := (list up * (kind + node))%type.
Definition turn_eqb (o o' : turn) : bool :=
  ((if ups_dec (fst o) (fst o') then true else false) && match snd o, snd o' with
   | inl k, inl k' => if kind_dec k k' then true else false
   | inr x, inr y => node_eqb x y | _, _ => false end)%bool.
Definition pair_eqb (x y : nat * node) : bool :=
  (Nat.eqb (fst x) (fst y) && node_eqb (snd x) (snd y))%bool.
Section uniq.
  Context {T : Type} (eqb : T → T → bool).
  Definition mem (a : T) (l : list T) : bool := existsb (eqb a) l.
  Definition uniq (l : list T) : list T :=
    fold_right (fun a l => if mem a l then l else a :: l) [] l.
  Context (H : ∀ a b, eqb a b = true → a = b).
  Lemma mem_ok a l : mem a l = true → In a l.
  Proof. intros (b & I & Q)%existsb_exists. now rewrite (H _ _ Q). Qed.
  Lemma uniq_in a l : In a l → In a (uniq l).
  Proof.
    induction l as [|b l IH]; simpl; auto. intros [->|I]; destruct (mem _ _) eqn:Q; simpl;
      auto.
    now apply mem_ok.
  Qed.
End uniq.
Lemma outs_eq E : ∀ E', outs_eqb E E' = true → E = E'.
Proof.
  induction E as [|[c [k b]] E IH]; intros [|[c' [k' b']] E']; simpl; try easy.
  unfold ks_eqb. simpl. intros H. ands. destruct (kind_dec k k'), (store_dec b b');
    try discriminate. subst. f_equal; auto. f_equal. now apply same_sound.
Qed.
Lemma node_eq x y : node_eqb x y = true → x = y.
Proof.
  destruct x as [[[i E] q]|], y as [[[i' E'] q']|]; simpl; try easy. intros H. ands.
  repeat match goal with X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X end. subst.
  now rewrite (outs_eq E E').
Qed.
Lemma turn_eq o o' : turn_eqb o o' = true → o = o'.
Proof.
  destruct o as [us [k|x]], o' as [us' [k'|x']]; unfold turn_eqb; simpl;
    destruct (ups_dec us us'); try discriminate; subst; intros H.
  - now destruct (kind_dec k k'); subst.
  - now rewrite (node_eq _ _ H).
Qed.
Lemma pair_eq x y : pair_eqb x y = true → x = y.
Proof.
  destruct x, y. unfold pair_eqb. simpl. intros H. ands.
  match goal with X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X end. subst.
  f_equal. now apply node_eq.
Qed.

(** ** The check *)

(** The stores at the start of the segments of the state [q]. *)
Definition starts (C : list seg) (q : nat) : list store :=
  nodup store_dec (map sg_b (filter (fun s => Nat.eqb (sg_q s) q) C)).
Section sim.
  Context (n0 : nat) (Γ : funs) (T : cdem).
  (** The conditions, the computation, the outcomes and the state of the point. *)
  Definition pend (x : node) : list cnd * comp * outs * nat :=
    match x with
    | None => ([], Init, [], 0)
    | Some (i, E, q) => match nth_error (snd T) i with
      | Some (K, vl_sh (Ans c)) => (K, c, E, q) | _ => ([], Turn Init, E, q) end
    end.
  (** The 2 lists of conditions can be true together. *)
  Definition agree (K K' : list cnd) : bool :=
    forallb (fun q => forallb (fun q' => negb (clash q q')) K') K.
  Definition halts_of (i : nat) (L : list trk) : list turn :=
    flat_map (fun t => match t with
      | Halt E q us => [(us, inr (Some (i, E, q)))] | Go _ _ _ => [] end) L.
  Definition goes_of (v : vl) (L : list trk) : list turn :=
    flat_map (fun t => match t with
      | Go E us _ => [(us, inl (kind_of E v))] | Halt _ _ _ => [] end) L.
  (** The turns of 1 path, for its demand or for its result. *)
  Definition ask (x : node) (b : store) (K : list cnd)
    (r : list cnd → comp → outs → nat → store → ran) (f : list trk → list turn) :
    option (list turn) :=
    let '(K0, c0, E, q) := pend x in
    if agree K0 K then match r K c0 E q b with
      | Unk => None | Past => Some [] | Now L => Some (f L) end
    else Some [].
  Definition step (x : node) (b : store) : option (list turn) :=
    match
      cat (fun p => match snd (snd p) with
        | vl_sh (Ans c) => ask x b (fst (snd p))
            (fun K c0 E q b => run_c n0 Γ K c0 E q b c) (halts_of (fst p))
        | _ => Some [] end) (combine (List.seq 0 (List.length (snd T))) (snd T)),
      cat (fun p => ask x b (fst p)
        (fun K c0 E q b => run_m n0 Γ K c0 E q b (snd (snd p))) (goes_of (fst (snd p))))
        (fst T)
    with Some l1, Some l2 => Some (uniq turn_eqb (l1 ++ l2)) | _, _ => None end.
  Context (C : list seg).
  (** The segment describes the turn [o] from the state [q] and the store [b]. *)
  Definition fit (q : nat) (b : store) (o : turn) (s : seg) : bool :=
    (Nat.eqb (sg_q s) q && wide (sg_b s) b &&
      if ups_dec (sg_us s) (fst o) then true else false)%bool.
  Definition sim (R : list (nat * node)) : bool :=
    (forallb (fun s => Nat.leb (List.length (sg_b s)) n0) C && mem pair_eqb (0, None) R &&
    forallb (fun p => forallb (fun b => match step (snd p) b with
      | None => false
      | Some L => forallb (fun o => existsb (fun s => fit (fst p) b o s &&
          match sg_f s, snd o with
          | FDone k, inl k' => wide1 k k' | FStop q, inr x => mem pair_eqb (q, x) R
          | _, _ => false end) C) L end) (starts C (fst p))) R)%bool.
  (** The search for a relation [R]: the pairs that the turns from [(0, None)] need. It
      has no proof, because [sim] examines its result. *)
  Definition succs (p : nat * node) : list (nat * node) :=
    flat_map (fun b => match step (snd p) b with None => [] | Some L =>
      flat_map (fun o => match snd o with inl _ => [] | inr x =>
        flat_map (fun s => if fit (fst p) b o s then
          match sg_f s with FStop q => [(q, x)] | _ => [] end else []) C end) L end)
      (starts C (fst p)).
  Fixpoint nodes (d : nat) (todo R : list (nat * node)) : list (nat * node) :=
    match d, todo with
    | 0, _ | _, [] => R ++ todo
    | S d, _ => let R := R ++ todo in nodes d (uniq pair_eqb (filter (fun p =>
        negb (mem pair_eqb p R)) (flat_map succs todo))) R
    end.
  (** The function keeps the contract [C]. The number [F] bounds the search. *)
  Definition keeps (F : nat) : bool := sim (nodes F [(0, None)] []).
End sim.

(** ** The check is sound *)

(** The summary [T] tells the outcome [o] of a run in the world [W]. *)
Definition told (J : nat) (W : option (renv * rst)) (o : out rvl) (T : cdem) : Prop :=
  ∃ t, gds t T ∧ wp (world J W (ends o)) (leafo J W o) t.
Section next.
  (** The world with a longer script. *)
  Context (J : nat) (ρw : renv) (M ν : rst) (Hν : clean ν).
  Notation W := (Some (ρw, M)).
  Notation W' := (Some (ρw, snoc ν M)).
  (** A condition stays true when the check compares it with another condition. *)
  Lemma tr_next q q' : clash q q' = true → tr (seen J W) q → tr (seen J W') q.
  Proof.
    destruct (R_snoc ν Hν J ρw M) as (_ & Fs & _ & _ & Fv & _).
    assert (∀ s s' s0, same_shdw s s' = true → co_shdw none eq s0 s →
      s0 = s ∧ co_shdw none eq s s ∧ same_shdw s s = true) as Es.
    { intros s s' s0 Q C. pose proof (proj1 (proj2 same_sound) _ _ Q) as <-.
      apply up_none in C as [_ C]. destruct (proj1 (proj2 self_all) _ _ C Q). subst. auto.
      }
    assert (∀ a a' a0, same_vl a a' = true → co_vl none eq a0 a →
      a0 = a ∧ co_vl none eq a a ∧ same_vl a a = true) as Ev.
    { intros s s' s0 Q C. destruct same_sound as (_ & _ & _ & _ & SS & _).
      pose proof (SS _ _ Q) as <-. apply up_none in C as [_ C].
      destruct self_all as (_ & _ & _ & _ & A & _). destruct (A _ _ C Q). subst. auto. }
    destruct q as [a b r|s c n], q' as [a' b' r'|s' c' n']; simpl; try discriminate.
    - intros H (a0 & b0 & A & B & X & N). ands.
      assert (∃ a1 b1, same_vl a a1 = true ∧ same_vl b b1 = true) as (a1 & b1 & Qa & Qb).
      { match goal with Y : same2 _ _ _ _ = true |- _ => unfold same2 in Y;
          apply orb_prop in Y as [Y|Y] end; ands; eauto. }
      destruct (Ev _ _ _ Qa A) as (-> & Ca & Sa), (Ev _ _ _ Qb B) as (-> & Cb & Sb).
      exists a, b. repeat split; auto. destruct X as [(i & j & Ri & Rj & ->)|X];
        [|now right].
      left. exists i, j. auto.
    - intros H (s0 & A & vs & R & N). ands.
      match goal with Y : same_shdw _ _ = true |- _ =>
        destruct (Es _ _ _ Y A) as (-> & Ca & Sa) end.
      exists s. split; auto. exists vs. auto.
  Qed.
  Lemma agree_ok K K' : wfw W' → Forall (tr (seen J W)) K → Forall (tr (seen J W')) K' →
    agree K K' = true.
  Proof.
    intros HW F F'. rewrite Forall_forall in F, F'. apply forallb_forall. intros q I.
    apply forallb_forall. intros q' I'. destruct (clash q q') eqn:X; auto.
    destruct (clash_ok _ (good_seen J W' HW (or_intror (ev_lift J))) weak q q' X); auto.
    eapply tr_next; eauto.
  Qed.
  Lemma outs_next n E : true_outs J n W E → true_outs J n W' E ∧
    ∀ c p r μ, In (c, p) E → same_comp c c = true → Rc J W' c r μ → nx μ ≠ None.
  Proof.
    intros H. assert (∀ c k b, In (c, (k, b)) E → same_comp c c = true →
      co_comp none eq c c ∧ ∃ r μ, Rc J W' c r (snoc ν μ) ∧ kin k r ∧ abs b μ ∧
        n ≤ List.length (cells μ)) as X.
    { intros c k b I Q. destruct (H c k b I Q) as (N & r & μ & R & Y). split; auto.
      exists r, μ. split; auto. now apply (R_snoc ν Hν J ρw M). }
    split.
    - intros c k b I Q. destruct (X c k b I Q) as (N & r & μ & R & Y1 & Y2 & Y3).
      split; auto. exists r, (snoc ν μ). destruct (snoc_parts ν μ) as (E1 & _).
      unfold abs. rewrite E1. auto.
    - intros c [k b] r1 μ1 I Q R1. destruct (X c k b I Q) as (N & r & μ & R & _).
      destruct (proj1 (proj1 (R_fun J W') _ _ _ R Q N) _ _ R1) as [_ <-].
      destruct (snoc_parts ν μ) as (_ & _ & _ & _ & ->). discriminate.
  Qed.
End next.
Lemma in_combine {A} (l : list A) i a k : nth_error l i = Some a →
  In (k + i, a) (combine (List.seq k (List.length l)) l).
Proof.
  revert i k. induction l as [|b l IH]; intros [|i] k; simpl; try discriminate.
  - intros [= ->]. left. now rewrite Nat.add_0_r.
  - intros H. right. replace (k + S i) with (S k + i) by lia. auto.
Qed.

Section sound.
  (** The function runs with the fuel [N] in the environment [ρ]. Its summary is [T] in
      each world with the environment [ρw]. *)
  Context (J N n0 n : nat) (Γ : funs) (T : cdem) (C : list seg) (ρw : renv).
  Context (e : tm) (ρ : renv) (HN : N ≤ J) (Hw : rwf_env anyl 0 ρw) (Hn : n0 ≤ n).
  Context (HΓ : ∀ M, rwf_st anyl M → knows J n0 (Some (ρw, M)) Γ).
  Context (HT : ∀ M o, rwf_st anyl M → ev N e ρ M = Some o → told J (Some (ρw, M)) o T).
  (** The function waits at the point [x] after the states [h]. *)
  Definition at_node (x : node) (h : list rst) : Prop :=
    match x with
    | None => h = []
    | Some (i, E, q) => h ≠ [] ∧ fine h ∧ let W := Some (ρw, scr h) in ∃ K c,
        nth_error (snd T) i = Some (K, vl_sh (Ans c)) ∧ Forall (tr (seen J W)) K ∧
        true_outs J n W E ∧ pended J n W Γ c E q
    end.
  Lemma start_ok x h ν : at_node x h → fine (h ++ [ν]) → (h ≠ [] → clean ν) →
    nx ν = None → n ≤ List.length (cells ν) →
    let W := Some (ρw, scr (h ++ [ν])) in let '(K0, c0, E, q) := pend T x in
    (∀ K, Forall (tr (seen J W)) K → agree K0 K = true) ∧ true_outs J n W E ∧
    (∀ c p r μ, In (c, p) E → same_comp c c = true → Rc J W c r μ → nx μ ≠ None) ∧
    resumes J n W Γ ν c0 E q.
  Proof.
    intros H F Hc Hx Hl W. assert (wfw W) as HW.
    { split; auto. apply scr_wf; auto. now destruct h. }
    destruct x as [[[i E] q]|]; simpl.
    - destruct H as (H0 & Fh & K & c & -> & HK & HE & HP). specialize (Hc H0). subst W.
      rewrite scr_snoc in * by auto. destruct (outs_next J ρw _ ν Hc n E HE) as [E1 E2].
      split; [intros K'; now apply agree_ok|]. split; auto. split; auto.
      intros Q. destruct (HP Q) as (N0 & P). split; auto.
      destruct (R_snoc ν Hc J ρw (scr h)) as (_ & Fs & _ & _ & Fv & _ & Fm & _).
      destruct c as [|s v m|m|c]; try contradiction; simpl in Q; ands; inversion N0;
        subst.
      + destruct P as (Sp & C1 & x & e1 & ρ1 & a & h1 & k & P1 & P2 & P3 & P4 & P5 & P6 &
          P7
          & P8 & P9).
        exists Sp, C1, x, e1, ρ1, a, h1, k. rewrite scr_snoc by auto.
        repeat (split; [now auto using fine_snoc|]). auto.
      + destruct P as (μ & R & X). apply (Rc_others J _ m (snoc ν μ));
          [discriminate|now apply Fm|].
        destruct (snoc_parts ν μ) as (_ & _ & _ & _ & ->). now rewrite X.
    - red in H. subst h W. simpl. split; [reflexivity|]. split; [intros ? ? ? []|].
      split; [intros ? ? ? ? []|]. intros _. split; [constructor|]. exists (r_exp ρw).
      now constructor.
  Qed.

  (** The outcome of a turn is in the list of the check. *)
  Lemma step_ok x h ν b L o : at_node x h → fine (h ++ [ν]) → (h ≠ [] → clean ν) →
    nx ν = None → n ≤ List.length (cells ν) → List.length b ≤ n → abs b ν →
    step n0 Γ T x b = Some L → ev N e ρ (scr (h ++ [ν])) = Some o →
    match o with
    | Done r μ => nx μ = None → ∃ us k, In (us, inl k) L ∧ moves n us ν μ ∧ kin k r
    | Stop μ => ∃ us i E q, In (us, inr (Some (i, E, q))) L ∧ moves n us ν μ ∧
        at_node (Some (i, E, q)) (h ++ [ν])
    end.
  Proof.
    intros H F Hc Hx Hl Lb Ab EL Eo.
    assert (h ++ [ν] ≠ []) as Nh by now destruct h.
    pose proof (scr_wf _ F Nh) as Wm. set (W := Some (ρw, scr (h ++ [ν]))).
    assert (wfw W) as HW by (split; auto).
    pose proof (start_ok x h ν H F Hc Hx Hl) as X. cbv zeta in X. fold W in X.
    destruct (HT _ _ Wm Eo) as (t & G & Ft). fold W in Ft.
    unfold step in EL. destruct (cat _ (combine _ _)) as [l1|] eqn:E1; [|discriminate].
    destruct (cat _ (fst T)) as [l2|] eqn:E2; [|discriminate]. injection EL as <-.
    unfold ask in E1, E2. destruct (pend T x) as [[[K0 c0] E0] q0] eqn:EP.
    destruct X as (A & X1 & X2 & X3). destruct o as [r μ|μ].
    - intros Nx. destruct (case_at J W r μ _ t HW (proj1 G) Ft) as
        (K & [v' m'] & I1 & HK & [v m] & [Rv1 Rm1] & [Cv Cm]). simpl in *.
      destruct (cat_ok _ _ _ _ E2 I1) as (l3 & Q & I3). simpl in Q.
      rewrite (A _ HK) in Q.
      destruct (path_ok J n0 n W Γ K HW HK Hn (HΓ _ Wm) ν c0 E0 q0 b X1 Lb Ab Hl Hx X2 X3)
        as (_ & _ & _ & _ & _ & _ & Pm & _).
      specialize (Pm _ _ Rm1 _ Cm). destruct (run_m _ _ _ _ _ _ _ m') as [| |L].
      + discriminate.
      + now destruct Pm.
      + injection Q as <-.
        destruct Pm as (_ & t' & It & E & us & b' & -> & T1 & _ & _ & T4 & _).
        exists us, (kind_of E v'). split; [|split; auto; eapply kind_ok; eauto].
        apply uniq_in; [exact turn_eq|]. apply in_or_app. right. apply I3.
        apply in_flat_map. eexists. split; [exact It|]. now left.
    - destruct (stop_at J W μ _ _ HW G Ft) as (K & u' & I1 & HK & c & Rz1 & Cu).
      destruct (path_ok J n0 n W Γ K HW HK Hn (HΓ _ Wm) ν c0 E0 q0 b X1 Lb Ab Hl Hx X2 X3)
        as (_ & _ & _ & _ & _ & _ & _ & Pz).
      apply In_nth_error in I1 as (i & Ei). pose proof (in_combine _ _ _ 0 Ei) as I1.
      destruct (cat_ok _ _ _ _ E1 I1) as (l3 & Q & I3). simpl in Q.
      assert ((∃ c', u' = vl_sh (Ans c') ∧ co_comp is_top eq c c') ∨ u' = vl_sh top)
        as [(c' & -> & Cc)| ->].
      { inversion Cu as [? ? Y| |? ? Y| | |]; subst; [right; now rewrite Y|].
        inversion Y; subst. eauto. }
      2: { unfold top, top_c in Q. rewrite (A _ HK), run_top in Q. discriminate. }
      rewrite (A _ HK) in Q. specialize (Pz _ _ Rz1 _ Cc).
      destruct (run_c _ _ _ _ _ _ _ c') as [| |L]; [discriminate|destruct Pz|].
      injection Q as <-. destruct Pz as (t' & It & E & q & us & -> & T1 & T2 & T3).
      exists us, i, E, q. split; [|split; auto].
      + apply uniq_in; [exact turn_eq|]. apply in_or_app. left. apply I3.
        apply in_flat_map. eexists. split; [exact It|]. now left.
      + split; auto. split; auto. exists K, c'. auto.
  Qed.

  Context (R : list (nat * node)) (HR : sim n0 Γ T C R = true).
  Lemma starts_in q s : In s C → sg_q s = q → In (sg_b s) (starts C q).
  Proof.
    intros I <-. apply nodup_In, in_map, filter_In. split; auto. apply Nat.eqb_refl.
  Qed.
  Lemma fit_ok q b o s f ν μ : fit q b o s = true → In s C → sg_f s = f → abs b ν →
    moves n (fst o) ν μ → turns n C q ν f μ.
  Proof.
    unfold fit. intros H I E A M. destruct (ups_dec _ _) as [Eu|];
      [|now rewrite andb_false_r in H].
    ands. match goal with X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X end.
    exists s. repeat split; auto; [eapply wide_ok; eauto|rewrite Eu; apply M|apply M].
  Qed.
  (** The run from a point of [R] keeps the contract. *)
  Lemma sim_good t : ∀ q x h k ν, k ν = t → hist (rv N e ρ) h k → at_node x h →
    In (q, x) R → fine (h ++ [ν]) → (h ≠ [] → clean ν) → nx ν = None →
    n ≤ List.length (cells ν) → speaks C q ν → good n C q ν t.
  Proof.
    pose proof HR as H. unfold sim in H. ands.
    match goal with X : forallb _ C = true |- _ => rename X into HC end.
    match goal with X : forallb _ R = true |- _ => rename X into HP end.
    rewrite forallb_forall in HC, HP. clear H1.
    induction t as [|r μ|μ k' IH]; intros q x h k ν Ek Hk Hh I F Hc Hx Hl Hs;
      [exact Logic.I|..]; destruct Hs as (s & Is & Eq & Ab);
      pose proof (HC _ Is) as Lb; apply Nat.leb_le in Lb;
      pose proof (HP _ I) as H2; simpl in H2; rewrite forallb_forall in H2;
      specialize (H2 _ (starts_in _ _ Is Eq));
      destruct (step n0 Γ T x (sg_b s)) as [L|] eqn:EL; try discriminate;
      rewrite forallb_forall in H2;
      pose proof (hist_run N e ρ h k ν F Hk) as X; cbv zeta in X; rewrite Ek in X;
      destruct X as [Eo X];
      assert (List.length (sg_b s) ≤ n) as Lb1 by lia;
      pose proof (step_ok x h ν _ L _ Hh F Hc Hx Hl Lb1 Ab EL Eo) as Y; simpl in Y.
    - destruct (Y X) as (us & kd & IL & M & Kr).
      apply H2, existsb_exists in IL as (s1 & I1 & Q). ands. simpl in *.
      destruct (sg_f s1) as [|k1|] eqn:Ef; try discriminate. exists k1.
      split; [eapply fit_ok; eauto|eapply wide1_ok; eauto].
    - destruct Y as (us & i & E & q1 & IL & M & Hn1).
      apply H2, existsb_exists in IL as (s1 & I1 & Q). ands. simpl in *.
      destruct (sg_f s1) as [q'| |] eqn:Ef; try discriminate. exists q'.
      split; [eapply fit_ok; eauto|]. intros ν' C1 L1 S1.
      apply (IH ν' q' (Some (i, E, q1)) (h ++ [ν]) k' ν'); auto.
      + now apply (mem_ok _ pair_eq).
      + apply fine_snoc; auto. now destruct h.
      + apply C1.
  Qed.
  (** The function keeps the contract from each state that the contract describes. *)
  Theorem sim_ok ν : rwf_st anyl ν → nx ν = None → n ≤ List.length (cells ν) →
    speaks C 0 ν → good n C 0 ν (rv N e ρ ν).
  Proof.
    intros H1 H2 H3 H4. pose proof HR as H. unfold sim in H. ands.
    apply (sim_good _ 0 None [] (rv N e ρ) ν); auto using hist_nil.
    - reflexivity.
    - now apply (mem_ok _ pair_eq).
    - repeat split; auto.
    - easy.
  Qed.
End sound.
