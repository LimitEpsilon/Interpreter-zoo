(** * An analysis of threads for each schedule

    The analysis combines the threads of a client before the client is linked. It uses
    only the interface of the library. An unknown call is an action of its thread, and the
    contract of the called function tells this action.

    ** Main definitions

    - [reach As n Q]: the stores from [Q] through the actions [As].
    - [expl]: the points of a thread and the turns from each point.
    - [iter]: the actions of all threads. Each round adds the actions that the threads do
      in the states of the last round.
    - [search]: a contract and a table for each thread.
    - [threads_chk]: the check of the threads. [client_chk]: the check of a client.
    - [analyze]: the analysis of a client for an interface.

    ** Main results

    - [client_ok]: when the check is true, it describes each state of each schedule, with
      each library that has the interface.
    - [analyze_ok]: the same theorem for the result of the analysis.

    ** Notes

    - The search has no proof, because the checks examine its results.
    - The check of a thread uses its own contract. The check of the group uses the
      contracts, and it does not use the code of the threads. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf StandsFor
  Resume Exec Schedule.
From Analysis Require Import Signature Bound Cases Stops Contract Simulate Interface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The search for contracts *)

Section reach.
  Context (As : list act).
  Definition nexts (Q : list store) : list store :=
    flat_map (fun b => flat_map (fun a =>
      match apply a b with Some b' => [b'] | None => [] end) As) Q.
  (** The stores from [Q] through the actions [As], after at most [n] rounds. *)
  Fixpoint reach (n : nat) (Q : list store) : option (list store) :=
    let more := filter (fun b => negb (covs Q b)) (nexts Q) in
    match more, n with
    | [], _ => Some Q | _, 0 => None
    | _, S n => reach n (nodup store_dec (Q ++ more)) end.
End reach.

Section threads.
  Context (n0 : nat) (Γ : funs) (F : nat).
  (** A point of a thread and the store at the start of a turn. *)
  Definition visit := (node * store)%type.
  Definition visit_eqb (a a' : visit) : bool :=
    ((if store_dec (snd a) (snd a') then true else false) &&
      node_eqb (fst a) (fst a'))%bool.
  (** A turn with its start. *)
  Definition row := (visit * turn)%type.
  Section one.
    (** 1 thread with the summary [T]. The other threads have the actions [As]. *)
    Context (T : cdem) (As : list act).
    (** The turns from the visits [todo], and from the visits after these turns. *)
    Fixpoint expl (d : nat) (todo V : list visit) (R : list row) :
      list visit * list row :=
      match d, todo with
      | 0, _ | _, [] => (V ++ todo, R)
      | S d, _ =>
        let R1 := flat_map (fun v => match step n0 Γ T (fst v) (snd v) with
          | None => [] | Some L => map (pair v) L end) todo in
        let next := flat_map (fun r => match r with
          | (v, (us, inr x)) => match reach As F [ups us (snd v)] with
            | Some Q => map (pair x) Q | None => [] end
          | _ => [] end) R1 in
        let V := V ++ todo in
        expl d (uniq visit_eqb (filter (fun v => negb (mem visit_eqb v V)) next)) V
          (R ++ R1)
      end.
    (** The visits and the turns of the thread, for the start store [b0]. *)
    Definition rows_of (b0 : store) : list visit * list row :=
      match reach As F [b0] with
      | None => ([], []) | Some Q => expl F (map (pair None) Q) [] [] end.
  End one.
  (** The actions of the turns, and the actions of the threads other than [j]. *)
  Definition acts_of (R : list row) : list act :=
    map (fun '(v, o) => (snd v, fst o)) R.
  Definition oths (AA : list (list act)) (j : nat) : list act :=
    flat_map (fun i => if Nat.eqb i j then [] else nth i AA [])
      (List.seq 0 (List.length AA)).
  (** The actions of the threads with the summaries [Ts], after [s] rounds from [AA]. *)
  Fixpoint iter (Ts : list cdem) (b0 : store) (s : nat) (AA : list (list act)) :
    list (list act) :=
    match s with
    | 0 => AA
    | S s => iter Ts b0 s (map (fun j =>
        let R := snd (rows_of (nth j Ts ([], [])) (oths AA j) b0) in
        nodup act_dec (nth j AA [] ++ acts_of R)) (List.seq 0 (List.length Ts)))
    end.
  (** The points of the visits. The number of a point in this list is a state of the
      contract. *)
  Definition keys (V : list visit) : list node :=
    None :: filter (fun x => match x with None => false | _ => true end)
      (uniq node_eqb (map fst V)).
  Fixpoint idx (x : node) (l : list node) : nat :=
    match l with [] => 0 | y :: l => if node_eqb x y then 0 else S (idx x l) end.
  (** The contract with 1 segment for each turn. A visit without a turn gives a segment
      without an outcome. *)
  Definition contract_of (p : list visit * list row) : list seg :=
    let ks := keys (fst p) in
    map (fun '(v, o) => Seg (idx (fst v) ks) (snd v) (fst o)
      match snd o with inl k => FDone k | inr x => FStop (idx x ks) end) (snd p) ++
    flat_map (fun v => if existsb (fun '(v', _) => visit_eqb v v') (snd p) then []
      else [Seg (idx (fst v) ks) (snd v) [] FNone]) (fst p).
  (** The table with the stores of each point. *)
  Definition tab_of (p : list visit * list row) : list (list store) :=
    map (fun x => nodup store_dec (map snd
      (filter (fun v => node_eqb x (fst v)) (fst p)))) (keys (fst p)).
  (** The contracts and the tables of all threads, after [s] rounds. The first thread is
      done, so it has no contract. *)
  Definition search (s : nat) (Ts : list cdem) (b0 : store) :
    list (list seg) * list (list (list store)) :=
    let AA := iter Ts b0 s [] in
    let Rs := map (fun j => rows_of (nth j Ts ([], [])) (oths AA j) b0)
      (tl (List.seq 0 (List.length Ts))) in
    ([] :: map contract_of Rs, [] :: map tab_of Rs).
End threads.

(** ** The check of a client *)

Lemma F2_pre b l : Forall2 kin b l → pre b l.
Proof. induction 1; simpl; auto. Qed.
Lemma combine_nth {A B} (l : list A) (l' : list B) j a b : nth_error l (S j) = Some a →
  nth_error l' (S j) = Some b → In (a, b) (combine (tl l) (tl l')).
Proof.
  destruct l as [|a0 l], l' as [|b0 l']; try discriminate. simpl. revert l l'.
  induction j as [|j IH]; intros [|a1 l] [|b1 l']; simpl; try discriminate; auto.
  intros [= ->] [= ->]. auto.
Qed.

Section program.
  (** The numbers [k] and [N] bound the summaries, and [F] bounds the searches. *)
  Context (k : option nat) (N F : nat).
  Notation start := (Interface.start k N).
  Notation sum_of := (Interface.sum_of k N).
  Notation body_chk := (Interface.body_chk k N F).
  (** The cells have the contents [cs], and the threads have the functions [fs]. The
      threads keep the contracts [Cs], and the check of the group is true for [Q]. *)
  Definition threads_chk (I : iface) (cs fs : list vl) (Cs : list (list seg))
    (tabs : list (list (list store))) (okv : nat → kind → bool) (Q : list store) : bool :=
    let b0 := map (kind_of []) cs in let n := List.length b0 in
    (Nat.leb (List.length (i_cells I)) n &&
      Nat.eqb (List.length fs) (List.length Cs) &&
      forallb (fun p => body_chk I n (fst p) vunit (snd p)) (combine (tl fs) (tl Cs)) &&
      group_chk n Cs tabs okv b0 Q)%bool.
  Definition client_chk (I : iface) (e : tm) (Cs : list (list seg))
    (tabs : list (list (list store))) (okv : nat → kind → bool) (Q : list store)
    (ω : nat → bool) : bool :=
    match start I e ω with
    | Some (_, cs, fs) => threads_chk I cs fs Cs tabs okv Q | None => false end.
  (** Each state of each schedule is in [Q], and the result of each thread has its
      property. *)
  Theorem client_ok L e okv Q ω n π μ p :
    stack no_lib L →
    (∀ ω, ∃ Cs tabs, client_chk (last_of no_lib L) e Cs tabs okv Q ω = true) →
    rexec n π (rinit (linked L e) ω) = Some (μ, p) → π ≠ [] →
    holds Q μ ∧ ∀ j v, nth (S j) p rstart = rdone v → post okv (S j) v.
  Proof.
    intros HL HC E Hπ. destruct π as [|i π]; [congruence|]. clear Hπ. cbn [rexec] in E.
    destruct (rstep n i _) as [c1|] eqn:E1; [|discriminate].
    assert (i = 0) as -> by (destruct i as [|[|i]]; [reflexivity|discriminate..]).
    set (main := r_clos "_" (linked L e) rnil) in *.
    set (μi := fst (rinit (linked L e) ω)).
    set (ρi := rcons "_" (rw_v runit) rnil).
    assert (implements no_lib main ρi μi) as HI.
    { repeat split; simpl; repeat constructor. intros x Sp []. }
    destruct HI as (Wρ & Cμ & HI).
    pose proof (hist_run n (linked L e) ρi [] _ μi (conj (conj (rwf_st_mono _ _ _
      (proj1 Cμ) (fun _ _ => Logic.I)) (proj2 Cμ)) (Forall_nil _)) (hist_nil _)) as X.
    cbv zeta in X. simpl app in X. unfold scr, ahead in X.
    change (rstep n 0 (rinit (linked L e) ω)) with (match rv n (linked L e) ρi μi with
      | Fail => None | Ok v μ' => Some (μ', [rdone v])
      | Pause μ' k => Some (μ', [rlive k]) end) in E1.
    assert (∀ o, ev n (linked L e) ρi μi = Some o → ∃ ρ2 μ2 M2 Cs tabs,
      implements (last_of no_lib L) main ρ2 μ2 ∧ ev M2 e ρ2 μ2 = Some o ∧
      client_chk (last_of no_lib L) e Cs tabs okv Q (orc μ2) = true) as Y.
    { intros o Eo. destruct (stack_ok e main L no_lib ρi μi n o) as (ρ2 & μ2 & M2 & G1 &
        G2); auto. { split; auto. }
      destruct (HC (orc μ2)) as (Cs & tabs & G). exists ρ2, μ2, M2, Cs, tabs. auto. }
    destruct (rv n (linked L e) ρi μi) as [|v0 μ0|μ1 k1]; [discriminate| |];
      destruct X as [Eo X]; destruct (Y _ Eo) as (ρ2 & μ2 & M2 & Cs & tabs & G1 & G2 &
        G3);
      unfold client_chk, threads_chk in G3;
      destruct (start _ e (orc μ2)) as [[[v cs] fs]|] eqn:St; try discriminate;
      destruct (start_ok k N _ main ρ2 μ2 G1 e v cs fs M2 _ St G2)
        as (J & r & μ' & Q1 & _ & Fc & Ff & Z & Cl & _); [|discriminate].
    injection Q1 as <- <-. injection E1 as <-. cbv zeta in G3. ands.
    repeat match goal with
      | X : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in X
      | X : Nat.leb _ _ = true |- _ => apply Nat.leb_le in X end.
    set (b0 := map (kind_of []) cs) in *. pose proof (Forall2_length Ff) as Lf.
    assert (abs b0 μ0) as A0 by (apply F2_pre; eapply kinds_ok; eauto).
    apply (group_ok Cs tabs okv b0 Q n π μ0 v0 μ p); auto; [lia|].
    intros j f ν Ef Cν Lν Hs.
    pose proof (F2_err _ _ _ Ff (S j)) as X1. rewrite Ef in X1.
    destruct (nth_error fs (S j)) as [f'|] eqn:Ef'; [|contradiction].
    destruct (nth_error Cs (S j)) as [C|] eqn:EC.
    2: { apply nth_error_None in EC. assert (nth_error fs (S j) ≠ None) as X2 by
      congruence.
      apply nth_error_Some in X2. lia. }
    rewrite (nth_error_nth _ _ _ EC) in *.
    match goal with Y : forallb _ (combine _ _) = true |- _ => rewrite forallb_forall in
      Y;
      specialize (Y (f', C) (combine_nth _ _ _ _ _ Ef' EC)); simpl in Y;
      destruct (body_ok k N F _ main ρ2 μ2 G1 J (List.length b0) f' f runit runit vunit
          μ2 C ltac:(assumption) X1 Y)
        as (x & e1 & ρ1 & -> & G) end; try (repeat constructor; fail).
    apply G; auto; try apply Cν. eapply rwf_st_mono; [apply Cν|]. intros; exact Logic.I.
  Qed.

  (** *** The analysis *)

  (** The analysis of the client [e] for the interface [I]. The number [s] bounds the
      rounds of the search. When the checks are true, the result is the list of the
      abstract stores of all states. *)
  Definition analyze (s : nat) (I : iface) (e : tm) (okv : nat → kind → bool)
    (ω : nat → bool) : option (list store) :=
    match start I e ω with
    | None => None
    | Some (_, cs, fs) =>
      let b0 := map (kind_of []) cs in let n := List.length b0 in let Γ := env_of I in
      let sum f := match sum_of f vunit with Some T => T | None => ([], []) end in
      let Ts := ([], []) :: map sum (tl fs) in
      let '(Cs, tabs) := search n Γ F s Ts b0 in
      match reach (flat_map (acts Cs) (List.seq 0 (List.length Cs))) F [b0] with
      | None => None
      | Some Q => if threads_chk I cs fs Cs tabs okv Q then Some Q else None end
    end.
  (** The analysis runs without the code of the libraries. It tells the states and the
      results of each schedule, for each program with these libraries. *)
  Theorem analyze_ok s L e okv Q ω n π μ p :
    stack no_lib L →
    (∀ ω, analyze s (last_of no_lib L) e okv ω = Some Q) →
    rexec n π (rinit (linked L e) ω) = Some (μ, p) → π ≠ [] →
    holds Q μ ∧ ∀ j v, nth (S j) p rstart = rdone v → post okv (S j) v.
  Proof.
    intros HL HA. apply client_ok; auto. intros ω1. specialize (HA ω1).
    unfold analyze in HA. unfold client_chk.
    destruct (start _ e ω1) as [[[v cs] fs]|]; [|discriminate]. cbv zeta in HA.
    destruct (search _ _ _ _ _ _) as [Cs tabs]. exists Cs, tabs.
    destruct (reach _ _ _) as [Q1|]; [|discriminate].
    destruct (threads_chk _ _ _ _ _ _ _) eqn:H; [|discriminate]. now injection HA as ->.
  Qed.
End program.
