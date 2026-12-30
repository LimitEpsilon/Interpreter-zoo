(** * Interfaces of libraries

    An interface describes a library for the analysis of its clients. It has the kinds of
    the shared cells and the contracts of the functions. This file checks a library
    against its interface. A program links a list of libraries and a client, and each
    library can use the library before it.

    ** Main definitions

    - [LIB], [MAIN], [ARG]: the names of the inputs. They are the module of the library,
      the function of the first thread, and the argument of a call.
    - [stat_nv], [stat_vl]: a static environment and a static value. Their names are parts
      of the library or of the function of the first thread.
    - [iface]: an interface.
    - [implements I main ρ μ]: the module [ρ] and the state [μ] of a library have the
      interface [I].
    - [start I e ω]: the run of the text [e] of a library or of a client, before linking.
    - [body_chk], [fun_chk], [lib_chk]: the check of a function body, of an exported
      function, and of a library.
    - [gives_lib I l I2]: the library [l] has the interface [I2], when the library before
      it has the interface [I].
    - [linked L e]: the program with the libraries [L] and the client [e].

    ** Main results

    - [start_ok]: the abstract result of [start] describes the state after the text ran.
    - [body_ok]: a function keeps its contract in each state, when the check is true.
    - [lib_ok]: when the check of a library is true, the library has its interface.
    - [stack_ok]: the client starts with a module and a state that have the interface of
      the last library.

    ** Notes

    - The check of a library is only 1 method to prove [gives_lib]. A proof by hand can
      give the interface of a function that calls itself.
    - The value of a static name does not depend on the state. So a function from the
      first turn has the same summary in each later turn.
    - The text of a library runs in 1 case. It does not yield or call an unknown
      function. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Adequacy Resume Exec Schedule.
From Analysis Require Import Signature Framework Leaves Top Bound Valuation Cases Stops
  Contract Simulate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** Names that keep their value *)

(** The names of the inputs: the module of the library, the function of the first thread,
    and the argument of a call. *)
Definition LIB : shdw := Read (Ans Init) "lib".
Definition MAIN : shdw := Read (Ans Init) "main".
Definition ARG : shdw := Read (Ans Init) "arg".
(** The environment that gives the values of these names. *)
Definition inputs (main : rvl) (ρ : renv) (a : rvl) : renv :=
  rcons "lib" (rw_v (r_exp ρ)) (rcons "main" (rw_v main) (rcons "arg" (rw_v a) rnil)).
Lemma names_co : co_shdw is_top eq LIB LIB ∧ co_shdw is_top eq MAIN MAIN ∧
  co_shdw is_top eq ARG ARG.
Proof. repeat split; repeat constructor. Qed.
(** A static name is a part of the library or of the first function. Its value is the same
    for each state and for each argument. *)
Fixpoint stat_s (s : shdw) : bool :=
  match s with
  | Read (Ans Init) x => String.eqb x "lib" || String.eqb x "main"
  | Read s _ | Dstr s _ _ => stat_s s | _ => false
  end%bool.
Fixpoint stat_nv (σ : nv) : bool :=
  match σ with
  | nv_mt => true | nv_sh s => stat_s s | nv_bd _ w σ => stat_w w && stat_nv σ
  end%bool
with stat_w (w : wvl) : bool :=
  match w with wvl_v v | wvl_mu v => stat_vl v | wvl_an _ => true end
with stat_vl (v : vl) : bool :=
  match v with
  | vl_exp σ | vl_clos _ _ σ => stat_nv σ | vl_sh s => stat_s s
  | vl_cstr _ vs => stat_vls vs | vl_ad _ => true
  end
with stat_vls (vs : vls) : bool :=
  match vs with vnil => true | vcons v vs => stat_vl v && stat_vls vs end%bool.

Lemma stat_init c : stat_s (Ans c) = false. Proof. reflexivity. Qed.
Lemma stat_read s x : stat_s (Read s x) = true →
  s = Ans Init ∧ (x = "lib" ∨ x = "main") ∨ stat_s s = true.
Proof.
  simpl. destruct s as [c| | | | |]; try (now right).
  destruct c; try discriminate. intros [E|E]%orb_prop; apply String.eqb_eq in E; auto.
Qed.
(** A static value is related only to static values, without the top value. *)
Lemma stat_all :
  (∀ x x', co_comp is_top eq x x' → True) ∧
  (∀ s s', co_shdw is_top eq s s' → stat_s s' = true →
    stat_s s = true ∧ co_shdw (nr false) eq s s') ∧
  (∀ σ σ', co_nv is_top eq σ σ' → stat_nv σ' = true →
    stat_nv σ = true ∧ co_nv (nr false) eq σ σ') ∧
  (∀ w w', co_wvl is_top eq w w' → stat_w w' = true →
    stat_w w = true ∧ co_wvl (nr false) eq w w') ∧
  (∀ v v', co_vl is_top eq v v' → stat_vl v' = true →
    stat_vl v = true ∧ co_vl (nr false) eq v v') ∧
  (∀ vs vs', co_vls is_top eq vs vs' → stat_vls vs' = true →
    stat_vls vs = true ∧ co_vls (nr false) eq vs vs') ∧
  (∀ m m', co_st is_top eq m m' → True).
Proof.
  co_induct; auto; intros;
    try match goal with
      | H : ?R ?T ?Q ?a ?b, X : ∀ a b, ?R ?T ?Q a b → _ |- _ =>
        solve [apply (X a b H eq_refl eq_refl); assumption]
      | H : is_top _ |- _ => red in H; subst; discriminate
      | H : stat_s (Read _ _) = true |- _ => apply stat_read in H as [[-> H]|H] end;
    cbn [stat_nv stat_w stat_vl stat_vls] in *; ands;
    repeat match goal with
      H : ?a = true → _ ∧ _, E : ?a = true |- _ => destruct (H E) as [? ?]; clear H end;
    try discriminate; try (split; [|auto with cov]; auto; fail).
  - match goal with X : co_shdw _ _ s _ |- _ => inversion X as [? ? Y| | | | |];
      subst end.
    inversion Y; subst. split; [|auto with cov].
    match goal with X : _ ∨ _ |- _ => destruct X as [-> | ->]; reflexivity end.
  - split; [|auto with cov]. destruct s as [c| | | | |]; auto; discriminate.
  - split; [now apply andb_true_intro|auto with cov].
  - split; [now apply andb_true_intro|auto with cov].
Qed.

Section transfer.
  (** The values of the static names are the same in 2 worlds with the same library and
      the same first function. *)
  Context (main : rvl) (ρ : renv) (a a1 : rvl) (M M1 : rst) (J J1 : nat).
  Lemma stat_su :
    (∀ c : comp, True) ∧ (∀ s, stat_s s = true → ∀ g k, stat_s (su_shdw g k s) = true) ∧
    (∀ σ, stat_nv σ = true → ∀ ℓ k, stat_nv (su_nv (op ℓ) k σ) = true) ∧
    (∀ w, stat_w w = true → ∀ ℓ k, stat_w (su_wvl (op ℓ) k w) = true) ∧
    (∀ v, stat_vl v = true → ∀ ℓ k, stat_vl (su_vl (op ℓ) k v) = true) ∧
    (∀ vs, stat_vls vs = true → ∀ ℓ k, stat_vls (su_vls (op ℓ) k vs) = true) ∧
    (∀ m : st, True).
  Proof.
    apply dom_mutind; auto; intros;
      try match goal with H : stat_s (Read _ _) = true |- _ =>
        apply stat_read in H as [[-> H]|H] end;
      cbn [stat_nv stat_w stat_vl stat_vls su_nv su_wvl su_vl su_vls] in *; ands; auto;
      try discriminate; rewrite ?andb_true_iff; auto.
    - match goal with X : _ ∨ _ |- _ => destruct X as [-> | ->]; reflexivity end.
    - cbn [su_shdw]. destruct s as [c| | | | |]; try discriminate; simpl; auto.
      + apply (H H0 g k).
      + apply (H H0 g k).
    - destruct a0 as [i|ℓ1]; simpl; auto. now destruct (Nat.eqb i k).
  Qed.
  Notation W := (Some (inputs main ρ a, M)).
  Notation W1 := (Some (inputs main ρ a1, M1)).
  Lemma stat_R :
    (∀ c r μ, Rc J W c r μ → True) ∧
    (∀ s r, Rs J W s r → stat_s s = true → Rs J1 W1 s r) ∧
    (∀ σ ρ', Re J W σ ρ' → stat_nv σ = true → Re J1 W1 σ ρ') ∧
    (∀ w r, Rw J W w r → stat_w w = true → Rw J1 W1 w r) ∧
    (∀ v r, Rv J W v r → stat_vl v = true → Rv J1 W1 v r) ∧
    (∀ vs rs, Rl J W vs rs → stat_vls vs = true → Rl J1 W1 vs rs) ∧
    (∀ m μ, Rm J W m μ → True) ∧ (∀ c μ, Rz J W c μ → True).
  Proof.
    destruct stat_su as (_ & _ & _ & _ & Sv & _).
    apply R_mutind; auto; intros;
      try match goal with H : stat_s (Read _ _) = true |- _ =>
        apply stat_read in H as [[-> H]|H] end;
      cbn [stat_nv stat_w stat_vl stat_vls] in *; ands; try discriminate;
      try (econstructor; eauto; fail).
    match goal with X : Rs _ _ (Ans Init) (r_exp ?ρ1), Y : rread _ ?ρ1 = _ |- _ =>
      inversion X as [? ? μ X1| | | | |]; subst; inversion X1 as [? ? Q| | | |];
      injection Q as <- <-; apply (Rs_read _ _ _ _ (inputs main ρ a1));
        [now repeat econstructor|] end.
    match goal with X : _ ∨ _ |- _ => destruct X as [-> | ->]; assumption end.
  Qed.
End transfer.

(** ** Values and states with names *)

(** The value with the kind [k] that the shadow [s] stands for. *)
Definition val_of (k : kind) (s : shdw) : vl :=
  match k with KT => vl_sh s | KC c n => vl_cstr c (vls_of (fields s c n)) end.
(** The state at the start of a program. Its cells have the kinds [b], and the first
    thread has the function [MAIN]. *)
Fixpoint cells_from (i : nat) (b : store) (m : st) : st :=
  match b with
  | [] => m
  | k :: b => cells_from (S i) b (st_ref m (val_of k (Deref M0 (vl_ad i))))
  end.
Definition skel (b : store) (ω : nat → bool) : st :=
  cells_from 0 b (st_fork (st_mt ω) (vl_sh MAIN)).

Section values.
  Context (J : nat) (W : option (renv * rst)).
  Lemma fields_ok s c rs : Rs J W s (r_cstr c rs) →
    Rl J W (vls_of (fields s c (rlen rs))) rs.
  Proof.
    intros H. unfold fields.
    assert (∀ rs1 i, (∀ j r, rnth j rs1 = Some r → rnth (i + j) rs = Some r) →
      Rl J W (vls_of (map (fun i => vl_sh (Dstr s c i)) (List.seq i (rlen rs1)))) rs1) as
        X.
    { induction rs1 as [|r rs1 IH]; intros i X; simpl; constructor.
      - constructor. econstructor; [exact H|]. rewrite <- (Nat.add_0_r i). now apply X.
      - apply IH. intros j r1 E. replace (S i + j) with (i + S j) by lia. now apply X. }
    now apply (X rs 0).
  Qed.
  Lemma val_ok k s r : Rs J W s r → kin k r → Rv J W (val_of k s) r.
  Proof.
    intros H K. destruct k as [|c n]; simpl; [now constructor|].
    destruct K as (rs & -> & <-). constructor. now apply fields_ok.
  Qed.
End values.
(** The relation "sound" contains these values and states. *)
Lemma val_co k s : co_shdw is_top eq s s → co_vl is_top eq (val_of k s) (val_of k s).
Proof.
  intros H. destruct k as [|c n]; simpl; [now constructor|]. constructor. unfold fields.
  induction (List.seq 0 n); simpl; auto with cov.
Qed.
Lemma cells_co b : ∀ i m, co_st is_top eq m m →
  co_st is_top eq (cells_from i b m) (cells_from i b m).
Proof.
  induction b as [|k b IH]; intros i m H; simpl; auto. apply IH. constructor; auto.
  apply val_co. auto 7 with cov.
Qed.
Lemma firstn_S_nth {A} i (l : list A) a : nth_error l i = Some a →
  firstn i l ++ [a] = firstn (S i) l.
Proof.
  revert l. induction i as [|i IH]; intros [|b l] E; try discriminate; simpl in *.
  - now injection E as ->.
  - f_equal. now apply IH.
Qed.
Lemma cells_R J ρw μ b : ∀ i m l, Forall2 kin b l → skipn i (cells μ) = l →
  Rm J (Some (ρw, μ)) m (mk (firstn i (cells μ)) 0 (orc μ) (forks μ) None) →
  Rm J (Some (ρw, μ)) (cells_from i b m) (mk (cells μ) 0 (orc μ) (forks μ) None).
Proof.
  induction b as [|k b IH]; intros i m l H E R; inversion H; subst; simpl.
  - rewrite <- (firstn_skipn i (cells μ)). match goal with X : []
      = _ |- _ => rewrite <- X end.
    now rewrite app_nil_r.
  - match goal with X : _ :: _ = skipn _ _ |- _ => rename X into E end.
    assert (nth_error (cells μ) i = Some y ∧ skipn (S i) (cells μ) = l') as [E1 E2].
    { revert E. generalize (cells μ) as L. clear. induction i as [|i IH]; intros [|r L] E;
        simpl in *; try discriminate; [injection E as <- <-; auto|]. now apply IH. }
    apply (IH (S i) _ l'); auto. rewrite <- (firstn_S_nth i (cells μ) y E1).
    apply (Rm_ref _ _ m _ (mk _ _ _ _ _)); [exact R|]. apply val_ok; auto.
    apply (Rs_deref _ _ _ _ μ i); auto;
      [discriminate|eapply Rm_ans, Rc_init; reflexivity|constructor].
Qed.

(** A read in a related environment without the top value. *)
Lemma read_some x σ σ' f : co_nv (nr false) eq σ σ' → read x σ' = Some f →
  read x σ ≠ None.
Proof.
  intros H. ind H; simpl; try discriminate; auto.
  - now destruct H.
  - destruct (String.eqb x x0); auto. inversion H; subst; discriminate.
Qed.

(** ** The interface of a library *)

(** The interface has the kinds of the shared cells and the contracts of the functions. *)
Record iface := Iface { i_cells : store; i_funs : list (var * spec) }.
(** The interface before the first library. *)
Definition no_lib : iface := Iface [] [].
(** The library with the module [ρ] and the state [μ] has the interface [I]. The first
    thread is not done, and it is the only thread. *)
Definition implements (I : iface) (main : rvl) (ρ : renv) (μ : rst) : Prop :=
  rwf_env dead 0 ρ ∧ clean μ ∧ cnt μ = 0 ∧ forks μ = [main] ∧
  Forall2 kin (i_cells I) (cells μ) ∧ ∀ x Sp, In (x, Sp) (i_funs I) →
    ∃ f, rread x ρ = Some f ∧ offers (List.length (i_cells I)) Sp f.
(** The check knows the functions of the interface. *)
Definition env_of (I : iface) (s : shdw) : option spec :=
  match s with
  | Read (Read (Ans Init) l) x => if String.eqb l "lib" then
      option_map snd (find (fun p => String.eqb (fst p) x) (i_funs I)) else None
  | _ => None end.

(** *** The end of the first turn *)

(** The contents of the cells and the functions of the threads, for a state without an
    unknown part. *)
Fixpoint cells_of (m : st) : option (list vl) :=
  match m with
  | st_mt _ => Some []
  | st_ref m v => option_map (fun l => l ++ [v]) (cells_of m)
  | st_put m (vl_ad i) v => option_map (fun l => upd l i v) (cells_of m)
  | st_fork m _ => cells_of m
  | _ => None end.
Fixpoint threads_of (m : st) : option (list vl) :=
  match m with
  | st_mt _ => Some [] | st_ref m _ | st_put m _ _ => threads_of m
  | st_fork m v => option_map (fun l => l ++ [v]) (threads_of m) | _ => None end.
Lemma upd_F2 {A B} (R : A → B → Prop) l l' i a b : Forall2 R l l' → R a b →
  Forall2 R (upd l i a) (upd l' i b).
Proof. intros F H. revert i. induction F; intros [|i]; simpl; constructor; auto. Qed.
(** The value [r] has a name that [v'] describes. *)
Definition named (J : nat) (W : option (renv * rst)) (v' : vl) (r : rvl) : Prop :=
  ∃ v, Rv J W v r ∧ co_vl is_top eq v v'.
Lemma parts_ok J W m' : ∀ m μ, Rm J W m μ → co_st is_top eq m m' →
  (∀ l, cells_of m' = Some l → Forall2 (named J W) l (cells μ) ∧ cnt μ = 0 ∧
    nx μ = None) ∧
  ∀ l, threads_of m' = Some l → Forall2 (named J W) l (forks μ).
Proof.
  induction m' as [ω|c|m' v' IH|m' a' v' IH|m' IH|m' v' IH|m' m1 IH IH1] using st_ind1;
    intros m μ R C; simpl; try (split; discriminate); inversion C; subst;
    inversion R; subst; simpl.
  - split; intros l [= <-]; auto.
  - match goal with X : Rm _ _ ?m0 ?μ0, Y : co_st _ _ ?m0 m' |- _ =>
      destruct (IH _ _ X Y) as [I1 I2] end. split; [|exact I2]. intros l E.
    destruct (cells_of m') as [l1|]; [|discriminate]. injection E as <-.
    destruct (I1 _ eq_refl) as (F1 & F2 & F3). split; auto. apply Forall2_app; auto.
    constructor; [|constructor]. eexists. eauto.
  - match goal with X : Rm _ _ ?m0 ?μ0, Y : co_st _ _ ?m0 m' |- _ =>
      destruct (IH _ _ X Y) as [I1 I2] end. split; [|exact I2]. intros l E.
    destruct a' as [| | | |i]; try discriminate.
    destruct (cells_of m') as [l1|]; [|discriminate]. injection E as <-.
    destruct (I1 _ eq_refl) as (F1 & F2 & F3). split; auto.
    match goal with X : co_vl _ _ _ (vl_ad i) |- _ => inversion X; subst end.
    match goal with X : Rv _ _ (vl_ad i) _ |- _ => inversion X; subst end.
    apply upd_F2; auto. eexists. eauto.
  - match goal with X : Rm _ _ ?m0 ?μ0, Y : co_st _ _ ?m0 m' |- _ =>
      destruct (IH _ _ X Y) as [I1 I2] end. split; [exact I1|]. intros l E.
    destruct (threads_of m') as [l1|]; [|discriminate]. injection E as <-.
    apply Forall2_app; auto. constructor; [|constructor]. eexists. eauto.
Qed.

Section program.
  (** The numbers [k] and [N] bound the summaries. *)
  Context (k : option nat) (N : nat).
  Definition quiet (u : vl) : bool := match u with vl_sh (Ans _) => false | _ => true end.
  (** The run of the program text [e] of the first thread, before the program is linked.
      The result has the value, the contents of the cells, and the functions of the
      threads. The run has 1 case, and it does not yield or call an unknown function. *)
  Definition start (I : iface) (e : tm) (ω : nat → bool) :
    option (vl * list vl * list vl) :=
    let r := eval (stops k N) e (nv_sh LIB) (skel (i_cells I) ω) in
    match fst r with
    | [(_, (v, m))] => if forallb (fun p => quiet (snd p)) (snd r) then
        match cells_of m, threads_of m with
        | Some cs, Some fs => Some (v, cs, fs) | _, _ => None end
      else None
    | _ => None end.
  (** The summary of the function [f] with the argument [a]. The environment of [f] has
      only static names. *)
  Definition sum_of (f a : vl) : option cdem :=
    match f with
    | vl_clos x b σ => if stat_nv σ then
        Some (link_s k N (nv_bd x (wvl_v a) σ) M0 (cases2 k (b N))) else None
    | _ => None end.

  (** The number [F] bounds the search for a simulation. *)
  Context (F : nat).
  (** The function [f] keeps the contract [C] for the argument [a]. *)
  Definition body_chk (I : iface) (n : nat) (f a : vl) (C : list seg) : bool :=
    match sum_of f a with None => false | Some T => keeps n (env_of I) T C F end.
  Definition same_spec (p p' : kind * list seg) : bool :=
    ((if kind_dec (fst p) (fst p') then true else false) &&
      if segs_dec (snd p) (snd p') then true else false)%bool.
  (** The library exports the function [f] with the contracts [Sp]. The function is in
      this library or in the library before it. *)
  Definition fun_chk (I : iface) (n : nat) (f : vl) (Sp : spec) : bool :=
    match f with
    | vl_sh s => match env_of I s with
      | None => false | Some Sp' => forallb (fun p => existsb (same_spec p) Sp') Sp end
    | _ => forallb (fun p => body_chk I n f (val_of (fst p) ARG) (snd p)) Sp end.
  (** The library with the text [e] has the interface [I2]. The interface of the library
      before it is [I]. *)
  Definition lib_chk (I : iface) (e : tm) (I2 : iface) (ω : nat → bool) : bool :=
    let n := List.length (i_cells I2) in
    match start I e ω with
    | Some (vl_exp σ, cs, [f]) => same_vl f (vl_sh MAIN) && stat_nv σ &&
        Nat.leb (List.length (i_cells I)) n && Nat.eqb (List.length cs) n &&
        wide (i_cells I2) (map (kind_of []) cs) &&
        forallb (fun p => match read (fst p) σ with
          | None => false | Some f => fun_chk I n f (snd p) end) (i_funs I2)
    | _ => false end%bool.

  Section one.
    Context (I : iface) (main : rvl) (ρ : renv) (μ : rst) (HI : implements I main ρ μ).
    Lemma inputs_wf a : rwf anyl 0 a → rwf_env anyl 0 (inputs main ρ a).
    Proof.
      destruct HI as (H1 & [H2 _] & _ & H3 & _). intros H.
      assert (rwf anyl 0 main) as Hm.
      { destruct μ as [cs c ω fs nx]. simpl in H3. subst fs. destruct H2 as (_ & H2 & _).
        inversion H2; subst. eapply rwf_mono; [eassumption|]. intros; exact Logic.I. }
      simpl. repeat split; auto. eapply rwf_mono_env; [exact H1|]. intros; exact Logic.I.
    Qed.
    Notation W a := (Some (inputs main ρ a, μ)).
    Lemma lib_R J M : Rs J (Some (inputs main ρ runit, M)) LIB (r_exp ρ).
    Proof. econstructor; [now repeat econstructor|reflexivity]. Qed.
    Lemma skel_R J : Rm J (W runit) (skel (i_cells I) (orc μ)) μ.
    Proof.
      destruct HI as (_ & [_ H1] & H2 & H3 & H4 & _).
      assert (μ = mk (cells μ) 0 (orc μ) (forks μ) None) as E.
      { destruct μ. simpl in *. now subst. }
      rewrite E at 3. eapply cells_R; [exact H4|reflexivity|]. rewrite H3. simpl.
      apply (Rm_fork _ _ _ _ (mk [] 0 (orc μ) [] None) main); [constructor|].
      constructor. econstructor; [now repeat econstructor|reflexivity].
    Qed.
    (** The first thread is done at the end of its first turn, and the abstract result
        describes its result. *)
    Lemma start_ok e v cs fs M o : start I e (orc μ) = Some (v, cs, fs) →
      ev M e ρ μ = Some o → ∃ J r μ', o = Done r μ' ∧ named J (W runit) v r ∧
        Forall2 (named J (W runit)) cs (cells μ') ∧
        Forall2 (named J (W runit)) fs (forks μ') ∧ cnt μ' = 0 ∧ clean μ' ∧ rwf dead 0 r.
    Proof.
      intros H E. assert (wfw (W runit)) as HW.
      { split; [apply inputs_wf; repeat constructor|]. destruct HI as (_ & [H1 _] & _).
        eapply rwf_st_mono; [exact H1|]. intros; exact Logic.I. }
      assert (shows gds (W runit) o (eval (stops k N) e (nv_sh LIB)
        (skel (i_cells I) (orc μ)))) as Sh.
      { eapply (eval_shows (fun e => e) _ _ _ _ (eval_ok _ _ _ _ _ _ (stops_ops k N)));
          [exact HW| | | |exact E].
        - exists 0. split; [constructor; apply lib_R|apply skel_R].
        - apply co_esh, names_co.
        - apply cells_co, co_fork; [constructor|]. apply co_sh, names_co. }
      unfold start in H. destruct (eval _ _ _ _) as [C D]. simpl in H.
      destruct C as [|[K [v1 m1]] [|]]; try discriminate.
      destruct (forallb _ D) eqn:Q; [|discriminate].
      destruct (cells_of m1) as [cs1|] eqn:E1; [|discriminate].
      destruct (threads_of m1) as [fs1|] eqn:E2; [|discriminate]. injection H as -> -> ->.
      destruct o as [r μ'|μ'].
      - destruct (shows_done _ _ _ _ HW Sh) as (J0 & K1 & p' & I1 & _ & J & p & [R1 R2]
          & [C1 C2]).
        destruct I1 as [I1|[]]. injection I1 as <- <-. simpl in C1, C2.
        destruct (parts_ok _ _ _ _ _ R2 C2) as [P1 P2].
        destruct (P1 _ E1) as (F1 & F2 & F3).
        destruct HI as (H1 & [H2 _] & _).
        destruct (ev_wf _ _ _ _ _ _ _ H1 H2 E) as [G1 G2].
        exists J, r, μ'. exact (conj eq_refl (conj (ex_intro _ _ (conj R1 C1)) (conj F1
          (conj (P2 _ E2) (conj F2 (conj (conj G2 F3) G1)))))).
      - destruct (shows_stop _ _ _ HW Sh) as (J & K1 & u' & I1 & _ & c & _ & C1).
        rewrite forallb_forall in Q. specialize (Q _ I1). simpl in Q.
        inversion C1 as [? ? Y| |? ? Y| | |]; subst; [rewrite Y in Q|inversion Y; subst];
          discriminate.
    Qed.

    (** The functions of the interface have contracts in each state. *)
    Lemma env_knows J n a M : List.length (i_cells I) ≤ n →
      knows J n (Some (inputs main ρ a, M)) (env_of I).
    Proof.
      intros L s Sp H. unfold env_of in H.
      destruct s as [|s x| | | |]; try discriminate.
      destruct s as [|s l| | | |]; try discriminate.
      destruct s as [c| | | | |]; try discriminate. destruct c; try discriminate.
      destruct (String.eqb_spec l "lib") as [->|]; [|discriminate].
      destruct (find _ _) as [[y Sp']|] eqn:X; [|discriminate]. injection H as <-.
      apply find_some in X as [F1 F2]. apply String.eqb_eq in F2. simpl in F2. subst y.
      split; [simpl; now rewrite String.eqb_refl|].
      destruct HI as (_ & _ & _ & _ & _ & H). destruct (H _ _ F1) as (f & E & O).
      exists f. split.
      - econstructor; [|exact E]. econstructor; [now repeat econstructor|reflexivity].
      - intros y e1 ρ1 k1 C a1 Ef I1 K1 W1 N1 n1 μ1 L1. eapply O; eauto. lia.
    Qed.
    (** The summary of a function describes the runs of the function. *)
    Lemma sum_ok J0 J M0' f r a0 a va T x e ρ1 N1 :
      named J0 (Some (inputs main ρ a0, M0')) f r →
      sum_of f va = Some T → r = r_clos x e ρ1 → N1 ≤ J → rwf anyl 0 a →
      (∀ M, Rv J (Some (inputs main ρ a, M)) va a) → co_vl is_top eq va va →
      ∀ M o, rwf_st anyl M → ev N1 e (rcons x (rw_v a) ρ1) M = Some o →
      told J (Some (inputs main ρ a, M)) o T.
    Proof.
      intros (f0 & R & C) H -> L Wa Rva Cva M o WM E.
      destruct f as [σ|s|y b σ|c vs|i]; try discriminate. simpl in H.
      destruct (stat_nv σ) eqn:St; [|discriminate]. injection H as <-.
      inversion C as [| | |y1 b0 b1 σ0 σ1 Cσ Cb| |]; subst.
      inversion R as [| |y1 e1 σ1 ρ2 Rσ| |]; subst.
      destruct (proj1 (proj2 (proj2 stat_all)) _ _ Cσ St) as [St0 _].
      destruct (stat_R main ρ a0 a M0' M J0 J) as (_ & _ & Tσ & _).
      specialize (Tσ _ _ Rσ St0). set (W1 := Some (inputs main ρ a, M)) in *.
      assert (wfw W1) as HW by (split; auto using inputs_wf).
      assert (Rm J W1 M0 M) as Rm0 by (eapply Rm_ans, Rc_init; reflexivity).
      destruct (proj1 (forward N1) J W1 _ M0 _ M e o HW (or_intror (ev_lift _)) L
        (Re_bd _ _ x _ _ _ _ (Rw_v _ _ _ _ (Rva M)) Tσ) Rm0 E) as (n0 & Hf).
      exists (linkb (S n0) (nv_bd x (wvl_v va) σ0) M0 (den e)). split; [|apply Hf; lia].
      rewrite linkb_S. apply (link_s_ok k N); [repeat constructor; auto|auto 7 with cov|].
      apply cases2_ok. apply body_co; auto.
    Qed.

    (** The function keeps the contract when the simulation exists. *)
    Lemma body_ok J0 n f r a0 a va M0' C : List.length (i_cells I) ≤ n →
      named J0 (Some (inputs main ρ a0, M0')) f r → body_chk I n f va C = true →
      rwf anyl 0 a → (∀ J M, Rv J (Some (inputs main ρ a, M)) va a) →
      co_vl is_top eq va va → ∃ x e ρ1, r = r_clos x e ρ1 ∧
        ∀ N1 n1 ν, n ≤ n1 → n1 ≤ List.length (cells ν) → rwf_st anyl ν → nx ν = None →
        speaks C 0 ν → good n1 C 0 ν (rv N1 e (rcons x (rw_v a) ρ1) ν).
    Proof.
      intros L Hf H Wa Rva Cva. unfold body_chk, keeps in H.
      destruct (sum_of f va) as [T|] eqn:E; [|discriminate].
      assert (∃ x e ρ1, r = r_clos x e ρ1) as (x & e & ρ1 & ->).
      { destruct Hf as (f0 & R & X). destruct f; try discriminate. inversion X; subst.
        inversion R; subst. eauto. }
      exists x, e, ρ1. split; auto. intros N1 n1 ν L1 L2 Wν Nν Hs.
      apply (sim_ok N1 N1 n n1 (env_of I) T C (inputs main ρ a)) with (R := nodes n
        (env_of I) T C F [(0, None)] []); auto.
      - now apply inputs_wf.
      - intros M _. now apply env_knows.
      - intros M o WM Eo. eapply sum_ok; eauto.
    Qed.

    Lemma named_sh J M s r : named J M (vl_sh s) r → same_shdw s s = true →
      Rs J M s r.
    Proof.
      intros (v0 & R & C) Q. inversion C as [? ? T| |? ? Cs| | |]; subst.
      - red in T. subst. discriminate.
      - destruct (proj1 (proj2 self_all) _ _ Cs Q) as [-> _]. now inversion R.
    Qed.
    Lemma fun_ok J M n f r Sp : List.length (i_cells I) ≤ n →
      named J (Some (inputs main ρ runit, M)) f r → fun_chk I n f Sp = true →
      offers n Sp r.
    Proof.
      intros L Hf H. destruct (match f with vl_sh _ => true | _ => false end) eqn:X.
      - destruct f as [σ|s|x b σ|c vs|i]; try discriminate. simpl in H. clear X.
        destruct (env_of I s) as [Sp'|] eqn:E; [|discriminate].
        destruct (env_knows J n runit M L _ _ E) as (Q & f & R & O).
        apply named_sh in Hf; auto. assert (co_shdw none eq s s) as N1.
        { unfold env_of in E. destruct s as [|s x| | | |]; try discriminate.
          destruct s as [|s l| | | |]; try discriminate.
          destruct s as [c| | | | |]; try discriminate. destruct c; try discriminate.
          repeat constructor. }
        pose proof (proj1 (proj2 (R_fun J _)) _ _ R Q N1 _ Hf) as <-.
        intros x e ρ1 k1 C a Ef I1. rewrite forallb_forall in H.
        specialize (H _ I1). apply existsb_exists in H as ([k2 C2] & I2 & X).
        unfold same_spec in X. simpl in X. destruct (kind_dec k1 k2), (segs_dec C C2);
          try discriminate. subst. eapply O; eauto.
      - assert (forallb (fun p => body_chk I n f (val_of (fst p) ARG) (snd p)) Sp = true)
          as H1 by (destruct f; [exact H|discriminate|exact H..]). clear H X.
        intros x e ρ1 k1 C a Ef I1 Ka Wa N1 n1 ν L1 L2 Wν Nν Hs.
        rewrite forallb_forall in H1. specialize (H1 _ I1). simpl in H1.
        destruct (body_ok J n f r runit a _ M C L Hf H1 Wa) as (x1 & e1 & ρ2 & E & G).
        + intros J1 M1. apply val_ok; auto.
          econstructor; [now repeat econstructor|reflexivity].
        + apply val_co, names_co.
        + rewrite Ef in E. injection E as <- <- <-. now apply G.
    Qed.
    Lemma kinds_ok J M cs l : Forall2 (named J M) cs l →
      Forall2 kin (map (kind_of []) cs) l.
    Proof.
      induction 1 as [|v r cs l (v0 & R & C) _ IH]; simpl; constructor; auto.
      eapply (kind_ok J 0 M []); eauto. intros ? ? ? [].
    Qed.
    Lemma wide_all b b' l : wide b b' = true → List.length b' = List.length b →
      Forall2 kin b' l → Forall2 kin b l.
    Proof.
      intros H E F1. revert b H E. induction F1 as [|k' r b' l K _ IH]; intros [|k1 b]
        H E;
        try discriminate; simpl in H; ands; constructor; auto. eapply wide1_ok; eauto.
    Qed.
    (** A checked library gives its interface to the rest of the program. *)
    Lemma lib_sound e I2 M o : lib_chk I e I2 (orc μ) = true → ev M e ρ μ = Some o →
      ∃ ρ2 μ2, o = Done (r_exp ρ2) μ2 ∧ implements I2 main ρ2 μ2.
    Proof.
      intros H E. unfold lib_chk in H.
      destruct (start I e (orc μ)) as [[[v cs] fs]|] eqn:St; [|discriminate].
      destruct v as [σ| | | |]; try discriminate.
      destruct fs as [|f [|]]; try discriminate.
      ands. destruct (start_ok _ _ _ _ _ _ St E) as (J & r & μ2 & -> & (v0 & R & C) & Fc
        & Ff
        & Z & Cl & Wr).
      inversion C as [|σ0 ? Cσ| | | |]; subst. inversion R as [? ρ2 Rσ| | | |]; subst.
      exists ρ2, μ2. split; auto. repeat match goal with
        | X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X
        | X : Nat.leb _ _ = true |- _ => apply Nat.leb_le in X
        | X : same_vl _ _ = true |- _ => apply same_sound in X; subst f end.
      split; [exact Wr|]. split; [exact Cl|]. split; [exact Z|]. split; [|split].
      - inversion Ff as [|? r0 ? l X Y]; subst. inversion Y; subst. f_equal.
        apply named_sh in X; [|reflexivity].
        inversion X as [|? ? ? ? X1 X2| | | |]; subst.
        inversion X1 as [? ? ? X3| | | | |]; subst. inversion X3 as [? ? Q| | | |].
        injection Q as <- <-. simpl in X2. congruence.
      - eapply wide_all; [eassumption|now rewrite length_map|]. eapply kinds_ok; eauto.
      - assert (wfw (W runit)) as HWr.
        { split; [apply inputs_wf; repeat constructor|]. destruct HI as (_ & [Y _] & _).
          eapply rwf_st_mono; [exact Y|]. intros; exact Logic.I. }
        intros x Sp I1. match goal with X : forallb _ (i_funs I2) = true |- _ =>
          rewrite forallb_forall in X; specialize (X _ I1); simpl in X;
            rename X into G end.
        destruct (read x σ) as [f|] eqn:Rx; [|discriminate].
        match goal with X : stat_nv σ = true |- _ =>
          destruct (proj1 (proj2 (proj2 stat_all)) _ _ Cσ X) as [_ Cn] end.
        pose proof (read_co false eq x _ _ Cn) as X. rewrite Rx in X.
        destruct (read x σ0) as [f0|] eqn:R0; [|now destruct (read_some _ _ _ _ Cn Rx)].
        simpl in X.
        assert (co_vl is_top eq f0 f) as Cf.
        { eapply (co_mono_all (nr false) is_top eq eq);
          [|exact X|auto]. now intros s [? _]. }
        destruct (rread x ρ2) as [r|] eqn:Rr.
        + exists r. split; auto.
          destruct (R_read J (W runit) HWr x _ _ r Rσ Rr) as (f1 & Q & Rf).
          rewrite R0 in Q. injection Q as <-. apply (fun_ok J μ _ f); auto. exists f0.
          auto.
        + exfalso. destruct (R_read_none J (W runit) x _ _ Rσ Rr) as [Q|(s & ρ3 & Q & R1
            & R2)];
            rewrite R0 in Q; [discriminate|]. injection Q as ->.
          assert (∃ s', f = vl_sh (Read s' x) ∧ co_shdw is_top eq s s') as (s1 & -> & Cs).
          { inversion Cf as [? ? T| |? ? T| | |]; subst; [|inversion T; subst; eauto].
            red in T. subst. inversion X as [? ? [? _]| |? ? T| | |]; subst;
              [discriminate|].
            inversion T. }
          cbn [fun_chk] in G. destruct (env_of I (Read s1 x)) as [Sp'|] eqn:Es;
            [|discriminate].
          destruct (env_knows J _ runit μ (le_n _) _ _ Es) as (Q1 & f & R3 & _).
          inversion R3 as [|? ? ? ? R4 R5| | | |]; subst. cbn [same_shdw] in Q1.
          apply andb_prop in Q1 as [Q1 _].
          destruct (proj1 (proj2 self_all) _ _ Cs Q1) as [-> N1].
          pose proof (proj1 (proj2 (R_fun J _)) _ _ R1 Q1 N1 _ R4) as Q2.
          congruence.
    Qed.
  End one.

  (** ** Programs *)

  (** The libraries [L] and the client [e]. Each library can use the library before it. *)
  Definition linked (L : list (tm * iface)) (e : tm) : tm :=
    fold_right (fun p e => Link (fst p) e) e L.
  (** The library with the text [l] gives the interface [I2], when the library before it
      has the interface [I]. *)
  Definition gives_lib (I : iface) (l : tm) (I2 : iface) : Prop := ∀ main ρ μ M o,
    implements I main ρ μ → ev M l ρ μ = Some o →
    ∃ ρ2 μ2, o = Done (r_exp ρ2) μ2 ∧ implements I2 main ρ2 μ2.
  Fixpoint stack (I : iface) (L : list (tm * iface)) : Prop :=
    match L with [] => True | (l, I2) :: L => gives_lib I l I2 ∧ stack I2 L end.
  (** The check of a library is sound. *)
  Theorem lib_ok I l I2 : (∀ ω, lib_chk I l I2 ω = true) → gives_lib I l I2.
  Proof. intros H main ρ μ M o HI E. eapply lib_sound; eauto. Qed.
  (** The interface that the client uses. *)
  Definition last_of (I : iface) (L : list (tm * iface)) : iface :=
    fold_left (fun _ p => snd p) L I.
  Lemma stack_ok e main L : ∀ I ρ μ M o, implements I main ρ μ → stack I L →
    ev M (linked L e) ρ μ = Some o →
    ∃ ρ2 μ2 M2, implements (last_of I L) main ρ2 μ2 ∧ ev M2 e ρ2 μ2 = Some o.
  Proof.
    induction L as [|[l I2] L IH]; intros I ρ μ M o HI HL E; [exists ρ, μ, M; auto|].
    destruct M as [|M]; [discriminate|]. simpl in E. destruct HL as [H1 H2].
    destruct (ev M l ρ μ) as [o1|] eqn:E1; [|discriminate].
    destruct (H1 _ _ _ _ _ HI E1) as (ρ2 & μ2 & -> & H3).
    exact (IH I2 ρ2 μ2 M o H3 H2 E).
  Qed.
End program.
