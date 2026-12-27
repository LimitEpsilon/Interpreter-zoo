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
    - The examples show a separate analysis that is more precise than the analysis of
      the whole program.

    ** Notes

    - The file does not prove that the solver stops, and it does not prove that its
      table is the smallest table. The test is sufficient for soundness. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference StandsFor.
From Analysis Require Import Framework Table Closure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Equality is decidable. *)
Lemma tm_dec : ∀ a b : tm, {a = b} + {a ≠ b}
with tms_dec : ∀ a b : tms, {a = b} + {a ≠ b}
with brs_dec : ∀ a b : branches, {a = b} + {a ≠ b}.
Proof.
  - decide equality; apply string_dec.
  - decide equality.
  - decide equality; [apply (list_eq_dec string_dec)|apply string_dec].
Defined.
Lemma place_dec (a b : place) : {a = b} + {a ≠ b}.
Proof. decide equality; try apply tm_dec; [apply Nat.eq_dec|apply string_dec]. Defined.
Lemma acomp_dec (a b : acomp) : {a = b} + {a ≠ b}.
Proof. decide equality; apply place_dec. Defined.
Lemma ashd_dec (a b : ashd) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply place_dec; try apply string_dec; try apply acomp_dec;
    apply Nat.eq_dec.
Defined.
Lemma atom_dec (a b : atom) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply string_dec; try apply tm_dec; try apply place_dec;
    try apply ashd_dec. apply (list_eq_dec place_dec).
Defined.

(** The facts of a table. *)
Inductive fact := f_at (p : place) (a : atom) | f_base (c : acomp) | f_go (e : tm)
  | f_pad (p : place).
Lemma fact_dec (a b : fact) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply atom_dec; try apply place_dec; try apply acomp_dec;
    apply tm_dec.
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
    | a_clos x e => f_go e :: f_at (p_env e) (a_bd x q) :: cp (p_env (Fn x e)) (p_env e)
    | a_sh _ => [f_base (c_call p q)] | _ => [] end) (atoms p).
  Definition n_gives (p q r : place) : list fact := flat_map (fun a => match a with
    | a_clos _ e => cp (p_out e) r | a_sh _ => [f_at r (a_sh (s_ans (c_call p q)))]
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
  Definition n_here (E e : tm) : list fact := f_go e :: cp (p_env E) (p_env e).
  Fixpoint n_xs (e e' : tm) (c : cstr) (i : nat) (xs : list var) : list fact :=
    match xs with
    | [] => []
    | x :: xs => f_at (p_env e') (a_bd x (p_fld e c i)) ::
        n_flds (p_out e) c i (p_fld e c i) ++ n_xs e e' c (S i) xs
    end.
  (** The facts that the rule for a term needs. *)
  Definition n_step (E : tm) : list fact :=
    match E with
    | Var x => n_reads (p_env E) x (p_out E)
    | Fn x e => [f_at (p_out E) (a_clos x e)]
    | App e1 e2 => n_here E e1 ++ n_here E e2 ++ n_enters (p_out e1) (p_out e2) ++
        n_gives (p_out e1) (p_out e2) (p_out E)
    | Link e1 e2 => n_here E e1 ++ f_go e2 :: cp (p_out e1) (p_env e2) ++
        cp (p_out e2) (p_out E)
    | Mt => [f_at (p_out E) a_mt]
    | Bind x e1 e2 => n_here E e1 ++ n_here E e2 ++ f_at (p_env e1) (a_bd x (p_out e1)) ::
        f_at (p_env e2) (a_bd x (p_out e1)) :: cp (p_out e2) (p_out E) ++
        [f_at (p_out E) (a_bd x (p_out e1))]
    | Cstr c es => flat_map (n_here E) (tms_list es) ++
        [f_at (p_out E) (a_con c (map p_out (tms_list es)))]
    | Case e bs => n_here E e ++ flat_map (fun '(c, xs, e') => n_here E e' ++
        cp (p_out e') (p_out E) ++ n_xs e e' c 0 xs) (brs_list bs)
    | Ref e => n_here E e ++ cp (p_out e) p_cell ++ n_news (p_out E)
    | Get e => n_here E e ++ n_derefs (p_out E)
    | Put e1 e2 => n_here E e1 ++ n_here E e2 ++ f_pad (p_out e1) ::
        cp (p_out e2) p_cell ++ cp (p_out e2) (p_out E)
    | Flip => n_picks (p_out E)
    | Fork e => n_here E e ++ cp (p_out e) p_thr ++ [f_at (p_out E) (a_con "unit" [])]
    | Yield => f_base c_others :: n_waits (p_out E)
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
    at_ T (p_env e') (a_bd x (p_fld e c (j + i))) ∧
      flds T (p_out e) c (j + i) (p_fld e c (j + i)).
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
Definition n_den (e : tm) (l : list fact) : list fact :=
  f_go e :: f_at (p_env e) (a_sh (s_ans c_init)) :: f_base c_init :: n_obeys l.
Definition n_link (t0 : list fact) (r0 : place) (m t l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ n_resolves l r0 t ++ n_obeys l.
Definition n_eval (e : tm) (t0 : list fact) (r0 : place) (m l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ f_go e :: cp l r0 (p_env e) ++ n_obeys l.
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
Definition den_run (e : tm) : list fact := solve 40 (n_den e) [].
Definition link_run (t0 : list fact) (r0 : place) (m t : list fact) : list fact :=
  solve 40 (n_link t0 r0 m t) [].
Definition eval_run (e : tm) (t0 : list fact) (r0 : place) (m : list fact) : list fact :=
  solve 40 (n_eval e t0 r0 m) [].
(** The 2 tables of a separate analysis cover the result of the interpreter. *)
Theorem solved_result t0 r0 m0 l1 l σ m ρ μ k e r μ' : means None σ m ρ μ →
  cge σ (tab_of t0, r0) → cgm m (tab_of m0) → solved (n_den e) l1 = true →
  solved (n_link t0 r0 m0 l1) l = true → ev k e ρ μ = Some (Done r μ') →
  covers (tab_of l) (p_out e) r.
Proof.
  intros M H1 H2 S1 S2 E.
  exact (cfa_result _ _ σ m ρ μ _ _ k e r μ' M H1 H2 (den_solved _ _ S1)
    (link_solved _ _ _ _ _ S2)
    E).
Qed.

(** ** Examples *)

(** A constructor without fields. *)
Definition con0 (c : cstr) : tm := Cstr c tnil.
(** The first part reads [x] from a module that it has. The second part calls the
    unknown function [h]. *)
Definition part1 : tm := Link (Bind "x" (con0 "C1") Mt) (Var "x").
Definition part2 : tm := App (Var "h") (con0 "C2").
Definition two : tm := Cstr "pair" (tcons part1 (tcons part2 tnil)).
(** The table of the open term. The function [h] is unknown, so its call is an
    abstract shadow. *)
Definition two_open : list fact := Eval vm_compute in den_run two.
Example two_open_ok : solved (n_den two) two_open = true ∧
  atoms two_open (p_out part1) = [a_con "C1" []] ∧
  atoms two_open (p_out part2) =
    [a_sh (s_ans (c_call (p_out (Var "h")) (p_out (con0 "C2"))))].
Proof. vm_compute. auto. Qed.
(** An environment that binds [h] to the identity. Its place is [p_out Mt]. *)
Definition idf : tm := Fn "x" (Var "x").
Definition env_h : list fact :=
  [f_at (p_out Mt) (a_bd "h" (p_out idf)); f_at (p_out Mt) a_mt;
   f_at (p_out idf) (a_clos "x" (Var "x")); f_at (p_env idf) a_mt].
(** The linking gives the result of the call. The first part keeps 1 constructor. *)
Definition two_linked : list fact :=
  Eval vm_compute in link_run env_h (p_out Mt) [] two_open.
Example two_linked_ok : solved (n_link env_h (p_out Mt) [] two_open) two_linked = true ∧
  atoms two_linked (p_out part1) = [a_con "C1" []] ∧
  atoms two_linked (p_out part2) = [a_con "C1" []; a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The analysis of the whole program is less precise. The body of [h] and the first
    part have the same subterm [Var "x"], so the 2 values of [x] go to both parts. *)
Definition two_whole : list fact :=
  Eval vm_compute in eval_run two env_h (p_out Mt) [].
Example two_whole_ok : solved (n_eval two env_h (p_out Mt) []) two_whole = true ∧
  atoms two_whole (p_out part1) = [a_con "C1" []; a_con "C2" []] ∧
  atoms two_whole (p_out part2) = [a_con "C1" []; a_con "C2" []].
Proof. vm_compute. auto. Qed.
(** The table does not say that a parameter hides an unknown binding. So the result of
    this open term has an unknown value also. *)
Definition hides : tm := App idf (con0 "C1").
Example hides_ok : solved (n_den hides) (den_run hides) = true ∧
  atoms (den_run hides) (p_out hides) =
    [a_con "C1" []; a_sh (s_read (p_env (Var "x")) "x")].
Proof. vm_compute. auto. Qed.
(** 2 different terms can have the same trace at each fuel. So a denotation does not
    give its program point. *)
Example same_trace x n : denote n (Link Mt (Var x)) = Bot.
Proof. cbn. destruct n; [apply linkb_0|]. rewrite linkb_S. reflexivity. Qed.
