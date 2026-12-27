(** * A solver for the closure analysis

    This file computes the tables of the closure analysis. A table is a finite list of
    facts. The solver adds the facts that the rules need until no fact is missing.

    ** Main definitions

    - [fact], [tab_of]: a fact, and the table of a list of facts.
    - [n_step], [n_resolves]: the facts that the rules need.
    - [solve]: add the necessary facts, for a limited number of rounds.
    - [solved]: the test that no fact is missing.

    ** Main results

    - [den_solved], [link_solved], [eval_solved]: a list that passes the test is a table
      with the property of the analysis.
    - [solved_result]: 2 lists that pass the test cover the result of the interpreter.
    - [solved_points]: 2 lists that pass the test cover each subterm that a run enters.
    - The examples import a stored table with a shift of its labels, and they show the
      loss of precision without the shift.

    ** Notes

    - The file does not prove that the solver stops, and it does not prove that its
      table is the smallest table. The test is sufficient for soundness. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference StandsFor.
From Analysis Require Import Framework Label Table Closure Shift Points Program Import.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Equality is decidable. *)
Lemma ltm_dec : ∀ a b : ltm, {a = b} + {a ≠ b}
with ltms_dec : ∀ a b : ltms, {a = b} + {a ≠ b}
with lbrs_dec : ∀ a b : lbrs, {a = b} + {a ≠ b}.
Proof.
  - decide equality; try apply string_dec; apply Nat.eq_dec.
  - decide equality.
  - decide equality; [apply (list_eq_dec string_dec)|apply string_dec].
Defined.
Lemma place_dec (a b : place) : {a = b} + {a ≠ b}.
Proof. decide equality; try apply string_dec; apply Nat.eq_dec. Defined.
Lemma acomp_dec (a b : acomp) : {a = b} + {a ≠ b}.
Proof. decide equality; apply place_dec. Defined.
Lemma ashd_dec (a b : ashd) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply place_dec; try apply string_dec; try apply acomp_dec;
    apply Nat.eq_dec.
Defined.
Lemma atom_dec (a b : atom) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply string_dec; try apply ltm_dec; try apply place_dec;
    try apply ashd_dec; try apply Nat.eq_dec. apply (list_eq_dec place_dec).
Defined.

(** The facts of a table. *)
Inductive fact := f_at (p : place) (a : atom) | f_base (c : acomp) | f_go (e : ltm)
  | f_pad (p : place).
Lemma fact_dec (a b : fact) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply atom_dec; try apply place_dec; try apply acomp_dec;
    apply ltm_dec.
Defined.

(** The table of a list of facts. *)
Definition tab_of (l : list fact) : tab :=
  {| at_ p a := In (f_at p a) l; base c := In (f_base c) l; go e := In (f_go e) l;
     pad p := In (f_pad p) l |}.

(** ** The facts that a rule needs *)

(** The facts that each rule needs in the table [l]. The names are the names of the
    rules with the prefix [n_]. *)
Section need.
  Context (l : list fact).
  Definition atoms (p : place) : list atom :=
    flat_map (fun f => match f with
      | f_at q a => if place_dec q p then [a] else [] | _ => [] end) l.
  Definition cp (p q : place) : list fact := map (f_at q) (atoms p).
  Definition isopn : bool := existsb (fun f => match f with
    | f_base _ => true
    | f_pad p => existsb (fun a => match a with a_ad => false | _ => true end) (atoms p)
    | _ => false end) l.
  Definition if_open (f : fact) : list fact := if isopn then [f] else [].
  Definition n_enters (p q : place) : list fact := flat_map (fun a => match a with
    | a_clos x e => f_go e :: f_at (p_env (lab e)) (a_bd (par x) q) :: cp (p_env x)
      (p_env (lab e))
    | a_sh _ => [f_base (c_call p q)] | _ => [] end) (atoms p).
  Definition n_gives (p q r : place) : list fact := flat_map (fun a => match a with
    | a_clos _ e => cp (p_out (lab e)) r | a_sh _ => [f_at r (a_sh (s_ans (c_call p q)))]
    | _ => [] end) (atoms p).
  Definition n_reads (p : place) (x : var) (r : place) : list fact :=
    flat_map (fun a => match a with
    | a_bd y q => if String.eqb x y then cp q r else []
    | a_sh _ => [f_at r (a_sh (s_read p x))] | _ => [] end) (atoms p).
  Definition n_flds (p : place) (c : cstr) (i : nat) (r : place) : list fact :=
    flat_map (fun a => match a with
    | a_con c' ps => if String.eqb c c' then
        match nth_error ps i with Some q => cp q r | None => [] end else []
    | a_sh _ => [f_at r (a_sh (s_fld p c i))] | _ => [] end) (atoms p).
  Definition n_derefs (r : place) : list fact :=
    cp p_cell r ++ if_open (f_at r (a_sh s_deref)).
  Definition n_news (r : place) : list fact :=
    f_at r a_ad :: if_open (f_at r (a_sh s_new)).
  Definition n_picks (r : place) : list fact :=
    f_at r (a_con "true" []) :: f_at r (a_con "false" []) :: if_open
      (f_at r (a_sh s_pick)).
  Definition n_waits (r : place) : list fact :=
    [f_at r (a_con "unit" []); f_at r (a_sh (s_ans c_others))].
  Definition n_here (E e : ltm) : list fact :=
    f_go e :: cp (p_env (lab E)) (p_env (lab e)).
  Fixpoint n_xs (e e' : ltm) (c : cstr) (i : nat) (xs : list var) : list fact :=
    match xs with
    | [] => []
    | x :: xs => f_at (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ::
        n_flds (p_out (lab e)) c i (p_fld (lab e) c i) ++ n_xs e e' c (S i) xs
    end.
  (** The facts that the rule for a term needs. *)
  Definition n_step (E : ltm) : list fact :=
    let out := p_out (lab E) in
    match E with
    | LVar _ x => n_reads (p_env (lab E)) x out
    | LFn ℓ e => [f_at (p_out ℓ) (a_clos ℓ e)]
    | LApp _ e1 e2 => n_here E e1 ++ n_here E e2 ++
        n_enters (p_out (lab e1)) (p_out (lab e2)) ++
        n_gives (p_out (lab e1)) (p_out (lab e2)) out
    | LLink _ e1 e2 => n_here E e1 ++ f_go e2 :: cp (p_out (lab e1)) (p_env (lab e2)) ++
        cp (p_out (lab e2)) out
    | LMt _ => [f_at out a_mt]
    | LBind _ x e1 e2 => n_here E e1 ++ n_here E e2 ++
        f_at (p_env (lab e1)) (a_bd x (p_out (lab e1))) ::
        f_at (p_env (lab e2)) (a_bd x (p_out (lab e1))) :: cp (p_out (lab e2)) out ++
        [f_at out (a_bd x (p_out (lab e1)))]
    | LCstr _ c es => flat_map (n_here E) (ltms_list es) ++
        [f_at out (a_con c (map (fun e => p_out (lab e)) (ltms_list es)))]
    | LCase _ e bs => n_here E e ++ flat_map (fun '(c, xs, e') => n_here E e' ++
        cp (p_out (lab e')) out ++ n_xs e e' c 0 xs) (lbrs_list bs)
    | LRef _ e => n_here E e ++ cp (p_out (lab e)) p_cell ++ n_news out
    | LGet _ e => n_here E e ++ n_derefs out
    | LPut _ e1 e2 => n_here E e1 ++ n_here E e2 ++ f_pad (p_out (lab e1)) ::
        cp (p_out (lab e2)) p_cell ++ cp (p_out (lab e2)) out
    | LFlip _ => n_picks out
    | LFork _ e => n_here E e ++ cp (p_out (lab e)) p_thr ++
        [f_at out (a_con "unit" [])]
    | LYield _ => f_base c_others :: n_waits out
    end.
  Definition n_obeys : list fact :=
    flat_map (fun f => match f with f_go E => n_step E | _ => [] end) l.
  Definition n_runs_c (c : acomp) : list fact :=
    match c with
    | c_init => [] | c_call p q => n_enters p q | c_others => [f_base c_others]
    end.
  Definition n_val_c (r0 : place) (c : acomp) (r : place) : list fact :=
    match c with
    | c_init => cp r0 r | c_call p q => n_gives p q r | c_others => n_waits r
    end.
  Definition n_resolve (r0 : place) (a : atom) (r : place) : list fact :=
    match a with
    | a_sh s =>
      match s with
      | s_ans c => n_val_c r0 c r | s_read p x => n_reads p x r | s_fld p c i =>
        n_flds p c i r
      | s_deref => n_derefs r | s_new => n_news r | s_pick => n_picks r
      end
    | _ => [f_at r a]
    end.
  Definition n_resolves (r0 : place) (t : list fact) : list fact := flat_map (fun f =>
    match f with
    | f_at p a => n_resolve r0 a p | f_base c => n_runs_c c | f_pad p => [f_pad p]
      | f_go _ => []
    end) t.
End need.
(** The facts of a list, without the terms. *)
Definition n_incl (t : list fact) : list fact :=
  filter (fun f => match f with f_go _ => false | _ => true end) t.

(** ** The rules hold when the facts are in the table *)

(** The atoms of a place are the facts at this place. *)
Lemma in_atoms l p a : In a (atoms l p) ↔ In (f_at p a) l.
Proof.
  unfold atoms. rewrite in_flat_map. split.
  - intros (f & H & K). destruct f; try destruct K. destruct (place_dec p0 p) as [->|];
      [|destruct K]. destruct K as [->|[]]. exact H.
  - intros H. exists (f_at p a). split; auto.
    destruct (place_dec p p); [left; auto|tauto].
Qed.
Notation "a ⊑ b" := (List.incl a b) (at level 70).
(** Each rule holds in a table that has its necessary facts. *)
Section holds.
  Context (l : list fact).
  Local Notation T := (tab_of l).
  Lemma app_l (a b c : list fact) : a ++ b ⊑ c → a ⊑ c ∧ b ⊑ c.
  Proof. intros H. split; intros x K; apply H, in_or_app; auto. Qed.
  Lemma cons_l (a : fact) b c : a :: b ⊑ c → In a c ∧ b ⊑ c.
  Proof. intros H. split; [apply H; left; auto|]. intros x K. apply H. right. auto. Qed.
  Lemma flat_l {A} (f : A → list fact) m c : flat_map f m ⊑ c → ∀ a, In a m → f a ⊑ c.
  Proof. intros H a K x Hx. apply H, in_flat_map. eauto. Qed.
  Lemma cp_ok p q : cp l p q ⊑ l → flows T p q.
  Proof. intros H a K. apply H, in_map, in_atoms, K. Qed.
  Lemma opn_ok : opn T → isopn l = true.
  Proof.
    intros [[c H]|(q & a & H1 & H2 & H3)]; apply existsb_exists.
    - exists (f_base c). auto.
    - exists (f_pad q). split; auto. apply existsb_exists. exists a. split.
      + apply in_atoms, H2.
      + destruct a; auto.
  Qed.
  Lemma open_ok f : if_open l f ⊑ l → opn T → In f l.
  Proof. unfold if_open. intros H K. rewrite (opn_ok K) in H. apply H. left. auto. Qed.
  Lemma enters_ok p q : n_enters l p q ⊑ l → enters T p q.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split.
    - intros x e A. specialize (K _ (proj2 (in_atoms _ _ _) A)). simpl in K.
      apply cons_l in K as [K1 K]. apply cons_l in K as [K2 K]. auto using cp_ok.
    - intros [s A]. apply (K _ (proj2 (in_atoms _ _ _) A)). left. auto.
  Qed.
  Lemma gives_ok p q r : n_gives l p q r ⊑ l → gives T p q r.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split.
    - intros x e A. specialize (K _ (proj2 (in_atoms _ _ _) A)). auto using cp_ok.
    - intros [s A]. apply (K _ (proj2 (in_atoms _ _ _) A)). left. auto.
  Qed.
  Lemma reads_ok p x r : n_reads l p x r ⊑ l → reads T p x r.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split.
    - intros q A. specialize (K _ (proj2 (in_atoms _ _ _) A)). simpl in K.
      rewrite String.eqb_refl in K. auto using cp_ok.
    - intros [s A]. apply (K _ (proj2 (in_atoms _ _ _) A)). left. auto.
  Qed.
  Lemma flds_ok p c i r : n_flds l p c i r ⊑ l → flds T p c i r.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split.
    - intros ps q A N. specialize (K _ (proj2 (in_atoms _ _ _) A)). simpl in K.
      rewrite String.eqb_refl, N in K. auto using cp_ok.
    - intros [s A]. apply (K _ (proj2 (in_atoms _ _ _) A)). left. auto.
  Qed.
  Lemma derefs_ok r : n_derefs l r ⊑ l → derefs T r.
  Proof.
    intros H. apply app_l in H as [H1 H2]. split; [apply cp_ok, H1|apply open_ok, H2].
  Qed.
  Lemma news_ok r : n_news l r ⊑ l → news T r.
  Proof. intros H. apply cons_l in H as [H1 H2]. split; [exact H1|apply open_ok, H2]. Qed.
  Lemma picks_ok r : n_picks l r ⊑ l → picks T r.
  Proof.
    intros H. apply cons_l in H as [H1 H]. apply cons_l in H as [H2 H3].
    split; [exact H1|split; [exact H2|apply open_ok, H3]].
  Qed.
  Lemma waits_ok r : n_waits r ⊑ l → waits T r.
  Proof.
    intros H. apply cons_l in H as [H1 H]. apply cons_l in H as [H2 _]. split; auto.
  Qed.
  Lemma here_ok E e : n_here l E e ⊑ l → here T E e.
  Proof. intros H. apply cons_l in H as [H1 H2]. split; [exact H1|apply cp_ok, H2]. Qed.
  Lemma xs_ok e e' c xs : ∀ j, n_xs l e e' c j xs ⊑ l → ∀ i x, nth_error xs i = Some x →
    at_ T (p_env (lab e')) (a_bd x (p_fld (lab e) c (j + i))) ∧
      flds T (p_out (lab e)) c (j + i) (p_fld (lab e) c (j + i)).
  Proof.
    induction xs as [|y xs IH]; intros j H [|i] x N; try discriminate; simpl in H, N;
      apply cons_l in H as [H1 H]; apply app_l in H as [H2 H3].
    - injection N as ->. rewrite Nat.add_0_r. auto using flds_ok.
    - rewrite Nat.add_succ_r. apply (IH (S j) H3 i x N).
  Qed.
  Ltac cut_l := repeat match goal with
    | H : _ ++ _ ⊑ _ |- _ => apply app_l in H as [? ?]
    | H : _ :: _ ⊑ _ |- _ => apply cons_l in H as [? ?]
    end.
  Lemma step_ok E : n_step l E ⊑ l → step T E.
  Proof.
    destruct E; cbn [n_step step]; intros H; cut_l;
      repeat match goal with |- _ ∧ _ => split end;
      auto using reads_ok, here_ok, enters_ok, gives_ok, cp_ok, news_ok, derefs_ok,
        picks_ok,
        waits_ok.
    - intros e He. apply here_ok. exact (flat_l _ _ _ H e He).
    - intros c xs e' Hi. pose proof (flat_l _ _ _ H0 _ Hi) as K. cbn beta iota in K.
      cut_l.
      split; [apply here_ok; auto|split; [apply cp_ok; auto|]].
      intros i x N. apply (xs_ok _ _ _ _ 0 H3 i x N).
  Qed.
  Lemma obeys_ok : n_obeys l ⊑ l → obeys T.
  Proof. intros H E G. apply step_ok. exact (flat_l _ _ _ H (f_go E) G). Qed.
  Lemma resolve_ok r0 a r : n_resolve l r0 a r ⊑ l → resolve T r0 a r.
  Proof.
    destruct a as [| | | | |[[]| | | | |]]; simpl; auto using cp_ok, gives_ok, waits_ok,
      reads_ok, flds_ok, derefs_ok, news_ok, picks_ok; intros H; apply H; left; auto.
  Qed.
  Lemma resolves_ok r0 t : n_resolves l r0 t ⊑ l → resolves (tab_of t) T r0.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split; [|split].
    - intros p a A. apply resolve_ok, (K (f_at p a)), A.
    - intros [|p q|] A; simpl; auto.
      + apply enters_ok, (K (f_base (c_call p q))), A.
      + apply (K _ A). left. auto.
    - intros p A. apply (K _ A). left. auto.
  Qed.
  Lemma incl_ok t : n_incl t ⊑ l → incl (tab_of t) T.
  Proof. intros H. repeat split; intros; apply H, filter_In; auto. Qed.
End holds.

(** ** The solver *)

(** The test for a fact in a list. *)
Definition mem (f : fact) (l : list fact) : bool := if in_dec fact_dec f l then
  true else false.
(** Add the facts that are not in the list. *)
Definition add (fs l : list fact) : list fact :=
  fold_left (fun l f => if mem f l then l else l ++ [f]) fs l.
(** Add the facts that [need] gives, for at most [n] rounds. *)
Fixpoint solve (n : nat) (need : list fact → list fact) (l : list fact) : list fact :=
  match n with
  | 0 => l | S n => let l' := add (need l) l in
      if Nat.eqb (List.length l') (List.length l) then l else solve n need l'
  end.
(** The test that no necessary fact is missing. *)
Definition solved (need : list fact → list fact) (l : list fact) : bool :=
  forallb (fun f => mem f l) (need l).
(** The test is correct. *)
Lemma solved_ok need l : solved need l = true → need l ⊑ l.
Proof.
  unfold solved. rewrite forallb_forall. intros H f K. specialize (H f K).
  unfold mem in H.
  destruct (in_dec fact_dec f l); [auto|discriminate].
Qed.

(** The facts that the 3 functions need. *)
Definition n_den (e : ltm) (l : list fact) : list fact :=
  f_go e :: f_at (p_env (lab e)) (a_sh (s_ans c_init)) :: f_base c_init :: n_obeys l.
Definition n_link (t0 : list fact) (r0 : place) (m t l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ n_resolves l r0 t ++ n_obeys l.
Definition n_eval (e : ltm) (t0 : list fact) (r0 : place) (m l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ f_go e :: cp l r0 (p_env (lab e)) ++ n_obeys l.
(** A list that passes the test has the property of the function. *)
Lemma den_solved e l : solved (n_den e) l = true → is_den e (tab_of l).
Proof.
  intros H. apply solved_ok in H. apply cons_l in H as [H1 H].
  apply cons_l in H as [H2 H].
  apply cons_l in H as [H3 H]. split; [|split; [|split]]; auto using obeys_ok.
Qed.
Lemma link_solved t0 r0 m t l : solved (n_link t0 r0 m t) l = true →
  is_link (tab_of t0, r0) (tab_of m) (tab_of t) (tab_of l).
Proof.
  intros H. apply solved_ok in H. apply app_l in H as [H1 H]. apply app_l in H as [H2 H].
  apply app_l in H as [H3 H]. split; [|split; [|split]]; simpl;
    auto using obeys_ok, incl_ok, resolves_ok.
Qed.
Lemma eval_solved e t0 r0 m l : solved (n_eval e t0 r0 m) l = true →
  is_eval e (tab_of t0, r0) (tab_of m) (tab_of l).
Proof.
  intros H. apply solved_ok in H. apply app_l in H as [H1 H]. apply app_l in H as [H2 H].
  apply cons_l in H as [H3 H]. apply app_l in H as [H4 H].
  split; [|split; [|split; [|split]]]; simpl; auto using obeys_ok, incl_ok, cp_ok.
Qed.

(** The tables that the solver computes. *)
Definition den_run (e : ltm) : list fact := solve 40 (n_den e) [].
Definition link_run (t0 : list fact) (r0 : place) (m t : list fact) : list fact :=
  solve 40 (n_link t0 r0 m t) [].
Definition eval_run (e : ltm) (t0 : list fact) (r0 : place) (m : list fact) : list fact :=
  solve 40 (n_eval e t0 r0 m) [].
(** The 2 tables of a separate analysis cover the result of the interpreter. *)
Theorem solved_result t0 r0 m0 l1 l σ m ρ μ k e r μ' : means None σ m ρ μ →
  cge σ (tab_of t0, r0) → cgm m (tab_of m0) → solved (n_den e) l1 = true →
  solved (n_link t0 r0 m0 l1) l = true → ev k (er e) ρ μ = Some (Done r μ') →
  covers (tab_of l) (p_out (lab e)) r.
Proof.
  intros M H1 H2 S1 S2 E.
  exact (cfa_result _ _ σ m ρ μ _ _ k e r μ' M H1 H2 (den_solved _ _ S1)
    (link_solved _ _ _ _ _ S2)
    E).
Qed.

(** The functions of a list of facts are functions of the program. *)
Definition owned (code : nat → option ltm) (l : list fact) : bool :=
  forallb (fun f => match f with
    | f_at _ (a_clos i b) =>
      match code i with Some c => if ltm_dec c b then true else false | None => false end
    | _ => true end) l.
Lemma owned_ok code l : owned code l = true → owns code (tab_of l).
Proof.
  unfold owned. rewrite forallb_forall. intros H p i b K. specialize (H _ K). simpl in H.
  destruct (code i) as [c|]; [|discriminate]. destruct (ltm_dec c b) as [->|]; auto.
  discriminate.
Qed.
(** The 2 tables of a separate analysis cover each subterm that a run enters. *)
Theorem solved_points code e t0 r0 m0 l1 l σ m ρ μ e' ρ' μ' : means None σ m ρ μ →
  cge σ (tab_of t0, r0) → cgm m (tab_of m0) → solved (n_den e) l1 = true →
  solved (n_link t0 r0 m0 l1) l = true → owned code l1 = true → owned code l = true →
  reach code e ρ μ e' ρ' μ' → covers_at (tab_of l) e' ρ' μ'.
Proof.
  intros M H1 H2 S1 S2 O1 O2 R.
  exact (points code _ _ _ _ σ m ρ μ e e' ρ' μ' (den_solved _ _ S1)
    (link_solved _ _ _ _ _ S2) (owned_ok _ _ O1) (owned_ok _ _ O2) M H1 H2 R).
Qed.

(** ** Examples *)

(** The labelled term of a source term. The labels start at 0. *)
Definition number (e : tm) : ltm := fst (num [] 0 e).
(** The relabelled facts of a list. *)
Definition rf (s : nat → nat) (f : fact) : fact :=
  match f with
  | f_at p a => f_at (rp s p) (ra s a) | f_base c => f_base (rc s c)
  | f_go e => f_go (rl s e) | f_pad p => f_pad (rp s p)
  end.
(** A constructor without fields. *)
Definition con0 (c : cstr) : tm := Cstr c tnil.
(** The client is a pair. The first part reads [x] from a module that it has. The
    second part calls the unknown function [h]. *)
Definition client : ltm := number (Cstr "pair" (tcons
  (Link (Bind "x" (con0 "C1") Mt) (Var "x"))
  (tcons (App (Var "h") (con0 "C2")) tnil))).
(** The labels of the client. The label 1 is the first part, and the label 6 is the
    second part. *)
Example client_is : client = LCstr 0 "pair" (lcons
  (LLink 1 (LBind 2 "x" (LCstr 3 "C1" lnil) (LMt 4)) (LVar 5 "x"))
  (lcons (LApp 6 (LVar 7 "h") (LCstr 8 "C2" lnil)) lnil)).
Proof. reflexivity. Qed.
(** The library binds [h] to the identity. Its labels also start at 0. *)
Definition library : ltm := number (Bind "h" (Fn "x" (Var "x")) Mt).
Example library_is : library = LBind 0 "h" (LFn 1 (LVar 2 (par 1))) (LMt 3).
Proof. reflexivity. Qed.
(** The table of the client does not use the library. The function [h] is unknown, so
    its call is an abstract shadow. *)
Definition client_tab : list fact := Eval vm_compute in den_run client.
Example client_ok : solved (n_den client) client_tab = true ∧
  atoms client_tab (p_out 1) = [a_con "C1" []] ∧
  atoms client_tab (p_out 6) = [a_sh (s_ans (c_call (p_out 7) (p_out 8)))].
Proof. vm_compute. auto. Qed.
(** The table of the library does not use the client. The library starts in the empty
    environment. *)
Definition empty_tab : list fact := [f_at (p_env 0) a_mt].
Definition library_tab : list fact :=
  Eval vm_compute in eval_run library empty_tab (p_env 0) [].
Example library_ok :
  solved (n_eval library empty_tab (p_env 0) []) library_tab = true ∧
  atoms library_tab (p_out 1) = [a_clos 1 (LVar 2 (par 1))].
Proof. vm_compute. auto. Qed.
(** The import of the library. The client has 9 labels, so the shift is 9. The linking
    then gives the result of the call, and the first part keeps its 1 constructor. *)
Definition moved_tab : list fact := Eval vm_compute in map (rf (shift 9)) library_tab.
Definition linked_tab : list fact :=
  Eval vm_compute in link_run moved_tab (p_out 9) moved_tab client_tab.
Example linked_ok :
  solved (n_link moved_tab (p_out 9) moved_tab client_tab) linked_tab = true ∧
  atoms linked_tab (p_out 1) = [a_con "C1" []] ∧
  atoms linked_tab (p_out 6) = [a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The analysis of the client with the known library gives the same facts for the 2
    parts. *)
Definition whole_tab : list fact :=
  Eval vm_compute in eval_run client moved_tab (p_out 9) moved_tab.
Example whole_ok :
  solved (n_eval client moved_tab (p_out 9) moved_tab) whole_tab = true ∧
  atoms whole_tab (p_out 1) = [a_con "C1" []] ∧
  atoms whole_tab (p_out 6) = [a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** Without the shift, the 2 modules share the labels 0 to 3. The linked table then
    mixes their places. Its result has all facts of the correct result, but it is less
    precise. *)
Definition mixed_tab : list fact :=
  Eval vm_compute in link_run library_tab (p_out 0) library_tab client_tab.
Example mixed_ok :
  solved (n_link library_tab (p_out 0) library_tab client_tab) mixed_tab = true ∧
  atoms mixed_tab (p_out 1) = [a_clos 1 (LVar 2 (par 1)); a_con "C1" []] ∧
  atoms mixed_tab (p_out 6) = [a_bd "x" (p_out 3); a_mt; a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The functions of the 2 modules have distinct labels after the shift. *)
Example distinct_ok : NoDup (map fst (flat_map fns [client; rl (shift 9) library])) ∧
  owned (assoc (flat_map fns [client; rl (shift 9) library])) linked_tab = true.
Proof. vm_compute. split; [repeat constructor; simpl; tauto|reflexivity]. Qed.
(** The table does not say that a parameter hides an unknown binding. So the result of
    this open term has an unknown value also. *)
Definition hides : ltm := number (App (Fn "x" (Var "x")) (con0 "C1")).
Example hides_ok : solved (n_den hides) (den_run hides) = true ∧
  atoms (den_run hides) (p_out 0) =
    [a_con "C1" []; a_sh (s_read (p_env 2) (par 1))].
Proof. vm_compute. auto. Qed.
(** 2 different terms can have the same trace at each fuel. So a denotation does not
    give its program point. *)
Example same_trace x n : denote n (Link Mt (Var x)) = Bot.
Proof. cbn. destruct n; [apply linkb_0|]. rewrite linkb_S. reflexivity. Qed.
