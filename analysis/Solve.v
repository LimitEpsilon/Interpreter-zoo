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
    - [den_run_least], [link_run_least], [eval_run_least]: this table is the smallest
      table.
    - [prog_solved], [link2_solved]: the same facts for a program with threads, and for 2
      linked modules.
    - [solved_result]: 2 lists that pass the test cover the result of the interpreter.
    - [solved_points]: 2 lists that pass the test cover each subterm that a run enters.

    ** Notes

    - The solver has a limited number of rounds. The file does not prove that this number
      is sufficient. The test says that it is sufficient for a given term. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference StandsFor.
From Analysis Require Import Framework Label Table Closure Shift Points Program Import
  Threads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Equality is decidable. *)
Lemma lbl_dec (a b : lbl) : {a = b} + {a ≠ b}.
Proof. decide equality; [apply (list_eq_dec Nat.eq_dec)|apply Nat.eq_dec]. Defined.
Lemma ltm_dec : ∀ a b : ltm, {a = b} + {a ≠ b}
with ltms_dec : ∀ a b : ltms, {a = b} + {a ≠ b}
with lbrs_dec : ∀ a b : lbrs, {a = b} + {a ≠ b}.
Proof.
  - decide equality; try apply string_dec; apply lbl_dec.
  - decide equality.
  - decide equality; [apply (list_eq_dec string_dec)|apply string_dec].
Defined.
Lemma place_dec (a b : place) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply string_dec; try apply lbl_dec; apply Nat.eq_dec.
Defined.
Lemma acomp_dec (a b : acomp) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply place_dec; apply (list_eq_dec Nat.eq_dec).
Defined.
Lemma ashd_dec (a b : ashd) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply place_dec; try apply string_dec; try apply acomp_dec;
    apply Nat.eq_dec.
Defined.
Lemma atom_dec (a b : atom) : {a = b} + {a ≠ b}.
Proof.
  decide equality; try apply string_dec; try apply ltm_dec; try apply place_dec;
    try apply ashd_dec; try apply lbl_dec;
    first [apply (list_eq_dec place_dec)|apply (list_eq_dec string_dec)].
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
  Definition isopn : bool := existsb (fun f => match f with
    | f_base _ => true
    | f_pad p => existsb (fun a => match a with a_ad => false | _ => true end) (atoms p)
    | _ => false end) l.
  Definition isunk (p : place) : bool :=
    existsb (fun a => match a with a_sh _ _ => true | _ => false end) (atoms p).
  Definition isunkv (p : place) (x : var) : bool := existsb (fun a => match a with
    | a_sh _ X => negb (existsb (String.eqb x) X) | _ => false end) (atoms p).
  Definition when (b : bool) (a : atom) : list atom := if b then [a] else [].
  (** The atom [a] is at [q] below bindings of the names [X]. *)
  Definition n_under (X : list var) (q : place) (a : atom) : list fact :=
    match a with
    | a_bd x _ => if existsb (String.eqb x) X then [] else [f_at q a]
    | a_sh s Y => [f_at q (a_sh s (add X Y))] | _ => [f_at q a]
    end.
  Definition n_moves (X : list var) (p q : place) : list fact :=
    flat_map (n_under X q) (atoms p).
  Definition n_flows (p q : place) : list fact := map (f_at q) (atoms p).
  Definition n_enters (γ : list nat) (p q : place) : list fact :=
    flat_map (fun a => match a with
    | a_clos ℓ b => let e := inn γ b in
      f_go e :: f_at (p_env (lab e)) (a_bd (par (pt ℓ)) q) ::
      n_moves [par (pt ℓ)] (p_env ℓ) (p_env (lab e))
    | a_sh _ _ => [f_base (c_call γ p q)] | _ => [] end) (atoms p).
  (** The atoms of a shadow. *)
  Definition n_vals (r0 : place) (s : ashd) : list atom :=
    match s with
    | s_ans c_init => atoms r0
    | s_ans (c_call γ p q) => flat_map (fun a => match a with
        | a_clos _ b => atoms (p_out (lab (inn γ b))) | _ => [] end) (atoms p) ++
        when (isunk p) (a_sh s [])
    | s_ans c_others => [a_con "unit" []; a_sh s []]
    | s_read p x => flat_map (fun a => match a with
        | a_bd y q => if String.eqb x y then atoms q else [] | _ => [] end) (atoms p) ++
        when (isunkv p x) (a_sh s [])
    | s_fld p c i => flat_map (fun a => match a with
        | a_con c' ps => if String.eqb c c' then
            match nth_error ps i with Some q => atoms q | None => [] end else []
        | _ => [] end) (atoms p) ++ when (isunk p) (a_sh s [])
    | s_deref _ => atoms p_cell ++ when isopn (a_sh s [])
    | s_new => a_ad :: when isopn (a_sh s [])
    | s_pick => a_con "true" [] :: a_con "false" [] :: when isopn (a_sh s [])
    end.
  Definition n_gets (s : ashd) (r : place) : list fact := map (f_at r) (n_vals r s).
  Definition n_here (X : list var) (E e : ltm) : list fact :=
    f_go e :: n_moves X (p_env (lab E)) (p_env (lab e)).
  Fixpoint n_xs (e e' : ltm) (c : cstr) (i : nat) (xs : list var) : list fact :=
    match xs with
    | [] => []
    | x :: xs => f_at (p_env (lab e')) (a_bd x (p_fld (lab e) c i)) ::
        n_gets (s_fld (p_out (lab e)) c i) (p_fld (lab e) c i) ++ n_xs e e' c (S i) xs
    end.
  (** The facts that the rule for a term needs. *)
  Definition n_step `{dp : depth} (E : ltm) : list fact :=
    let out := p_out (lab E) in
    match E with
    | LVar ℓ x => n_gets (s_read (p_env ℓ) x) out
    | LFn ℓ e => [f_at (p_out ℓ) (a_clos ℓ e)]
    | LApp _ e1 e2 => n_here [] E e1 ++ n_here [] E e2 ++
        n_enters (call (lab E)) (p_out (lab e1)) (p_out (lab e2)) ++
        n_gets (s_ans (c_call (call (lab E)) (p_out (lab e1)) (p_out (lab e2)))) out
    | LLink _ e1 e2 => n_here [] E e1 ++ f_go e2 ::
        n_flows (p_out (lab e1)) (p_env (lab e2)) ++ n_flows (p_out (lab e2)) out
    | LMt _ => [f_at out a_mt]
    | LBind _ x e1 e2 => n_here [x] E e1 ++ n_here [x] E e2 ++
        f_at (p_env (lab e1)) (a_bd x (p_out (lab e1))) ::
        f_at (p_env (lab e2)) (a_bd x (p_out (lab e1))) ::
        n_moves [x] (p_out (lab e2)) out ++ [f_at out (a_bd x (p_out (lab e1)))]
    | LCstr _ c es => flat_map (n_here [] E) (ltms_list es) ++
        [f_at out (a_con c (map (fun e => p_out (lab e)) (ltms_list es)))]
    | LCase _ e bs => n_here [] E e ++ flat_map (fun '(c, xs, e') => n_here xs E e' ++
        n_flows (p_out (lab e')) out ++ n_xs e e' c 0 xs) (lbrs_list bs)
    | LRef _ e => n_here [] E e ++ n_flows (p_out (lab e)) p_cell ++ n_gets s_new out
    | LGet _ e => n_here [] E e ++ n_gets (s_deref (p_out (lab e))) out
    | LPut _ e1 e2 => n_here [] E e1 ++ n_here [] E e2 ++ f_pad (p_out (lab e1)) ::
        n_flows (p_out (lab e2)) p_cell ++ n_flows (p_out (lab e2)) out
    | LFlip _ => n_gets s_pick out
    | LFork _ e => n_here [] E e ++ n_flows (p_out (lab e)) p_thr ++
        [f_at out (a_con "unit" [])]
    | LYield _ => f_base c_others :: n_gets (s_ans c_others) out
    end.
  Definition n_obeys `{dp : depth} : list fact := f_at p_unit (a_con "unit" []) ::
    n_enters [] p_thr p_unit ++
    flat_map (fun f => match f with f_go E => n_step E | _ => [] end) l.
  Definition n_runs_c (c : acomp) : list fact :=
    match c with
    | c_init => [] | c_call γ p q => n_enters γ p q | c_others => [f_base c_others]
    end.
  Definition n_resolve (r0 : place) (a : atom) (r : place) : list fact :=
    match a with a_sh s X => flat_map (n_under X r) (n_vals r0 s) | _ => [f_at r a] end.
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
  Lemma flows_ok p q : n_flows l p q ⊑ l → flows T p q.
  Proof. intros H a K. apply H, in_map, in_atoms, K. Qed.
  Lemma under_ok X q a : n_under X q a ⊑ l → under X (at_ T q) a.
  Proof.
    destruct a; simpl; intros H; try (apply H; left; reflexivity). intros N.
    destruct (existsb _ _) eqn:E; [|apply H; left; reflexivity]. destruct N.
    apply existsb_exists in E as (y & K & E). apply String.eqb_eq in E as ->. exact K.
  Qed.
  Lemma moves_ok X p q : n_moves l X p q ⊑ l → moves T X p q.
  Proof.
    intros H a K. apply under_ok, (flat_l _ _ _ H), in_atoms, K.
  Qed.
  Lemma opn_ok : opn T → isopn l = true.
  Proof.
    intros [[c H]|(q & a & H1 & H2 & H3)]; apply existsb_exists.
    - exists (f_base c). auto.
    - exists (f_pad q). split; auto. apply existsb_exists. exists a. split.
      + apply in_atoms, H2.
      + destruct a; auto.
  Qed.
  Lemma unk_ok p : unk T p → isunk l p = true.
  Proof.
    intros (s & X & H). apply existsb_exists. exists (a_sh s X). split; auto.
    apply in_atoms, H.
  Qed.
  Lemma unkv_ok p x : unkv T p x → isunkv l p x = true.
  Proof.
    intros (s & X & H & N). apply existsb_exists. exists (a_sh s X).
    split; [apply in_atoms, H|]. apply negb_true_iff. destruct (existsb _ _) eqn:E; auto.
    destruct N. apply existsb_exists in E as (y & K & E). apply String.eqb_eq in E as ->.
    exact K.
  Qed.
  Lemma vals_ok r0 s a : vals T r0 s a → In a (n_vals l r0 s).
  Proof.
    pose proof opn_ok as O. pose proof unk_ok as U. pose proof unkv_ok as V.
    assert (∀ p b, at_ T p b → In b (atoms l p)) as A by (intros; apply in_atoms; auto).
    destruct s as [[|γ p q|]|p x|p c i| | |]; cbn [vals n_vals]; intros H;
      repeat match goal with H : _ ∨ _ |- _ => destruct H | H : _ ∧ _ |- _ => destruct H
        | H : ∃ _, _ |- _ => destruct H end; subst; simpl; auto;
      try (apply in_or_app; left; auto; fail);
      try (apply in_or_app; right; rewrite ?O, ?U, ?V by auto; left; auto; fail);
      try (rewrite O by auto; simpl; auto; fail);
      apply in_or_app; left; apply in_flat_map; eexists;
      (split; [apply A; eassumption|]); simpl; auto; rewrite String.eqb_refl; auto.
    rewrite H0. auto.
  Qed.
  Lemma gets_ok s r : n_gets l s r ⊑ l → gets T s r.
  Proof. intros H a K. apply H, in_map, vals_ok, K. Qed.
  Lemma enters_ok γ p q : n_enters l γ p q ⊑ l → enters T γ p q.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split.
    - intros x e A. specialize (K _ (proj2 (in_atoms _ _ _) A)). simpl in K.
      apply cons_l in K as [K1 K]. apply cons_l in K as [K2 K]. auto using moves_ok.
    - intros (s & X & A). apply (K _ (proj2 (in_atoms _ _ _) A)). left. auto.
  Qed.
  Lemma here_ok X E e : n_here l X E e ⊑ l → here T X E e.
  Proof.
    intros H. apply cons_l in H as [H1 H2]. split; [exact H1|apply moves_ok, H2].
  Qed.
  Lemma xs_ok e e' c xs : ∀ j, n_xs l e e' c j xs ⊑ l → ∀ i x, nth_error xs i = Some x →
    at_ T (p_env (lab e')) (a_bd x (p_fld (lab e) c (j + i))) ∧
      gets T (s_fld (p_out (lab e)) c (j + i)) (p_fld (lab e) c (j + i)).
  Proof.
    induction xs as [|y xs IH]; intros j H [|i] x N; try discriminate; simpl in H, N;
      apply cons_l in H as [H1 H]; apply app_l in H as [H2 H3].
    - injection N as ->. rewrite Nat.add_0_r. auto using gets_ok.
    - rewrite Nat.add_succ_r. apply (IH (S j) H3 i x N).
  Qed.
  Ltac cut_l := repeat match goal with
    | H : _ ++ _ ⊑ _ |- _ => apply app_l in H as [? ?]
    | H : _ :: _ ⊑ _ |- _ => apply cons_l in H as [? ?]
    end.
  Lemma step_ok `{dp : depth} E : n_step l E ⊑ l → step T E.
  Proof.
    destruct E; cbn [n_step step lab]; intros H; cut_l;
      repeat match goal with |- _ ∧ _ => split end;
      auto using gets_ok, here_ok, enters_ok, flows_ok, moves_ok.
    - intros e He. apply here_ok. exact (flat_l _ _ _ H e He).
    - intros c xs e' Hi. pose proof (flat_l _ _ _ H0 _ Hi) as K. cbn beta iota in K.
      cut_l.
      split; [apply here_ok; auto|split; [apply flows_ok; auto|]].
      intros i x N. apply (xs_ok _ _ _ _ 0 H3 i x N).
  Qed.
  Lemma obeys_ok `{dp : depth} : n_obeys l ⊑ l → obeys T.
  Proof.
    intros H. apply cons_l in H as [H1 H]. apply app_l in H as [H2 H3].
    split; [|split; [exact H1|apply enters_ok, H2]]. intros E G. apply step_ok.
    exact (flat_l _ _ _ H3 (f_go E) G).
  Qed.
  Lemma resolve_ok r0 a r : n_resolve l r0 a r ⊑ l → resolve T r0 a (at_ T r).
  Proof.
    destruct a; simpl; intros H; try (apply H; left; reflexivity). intros b V.
    apply under_ok. exact (flat_l _ _ _ H _ (vals_ok _ _ _ V)).
  Qed.
  Lemma resolves_ok r0 t : n_resolves l r0 t ⊑ l → resolves (tab_of t) T r0.
  Proof.
    intros H. pose proof (flat_l _ _ _ H) as K. split; [|split].
    - intros p a A. apply resolve_ok, (K (f_at p a)), A.
    - intros [|γ p q|] A; simpl; auto.
      + apply enters_ok, (K (f_base (c_call γ p q))), A.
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
Definition adds (fs l : list fact) : list fact :=
  fold_left (fun l f => if mem f l then l else l ++ [f]) fs l.
(** Add the facts that [need] gives, for at most [n] rounds. *)
Fixpoint solve (n : nat) (need : list fact → list fact) (l : list fact) : list fact :=
  match n with
  | 0 => l | S n => let l' := adds (need l) l in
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

(** ** Each fact is necessary *)

(** The table has the fact. *)
Definition has (u : tab) (f : fact) : Prop :=
  match f with
  | f_at p a => at_ u p a | f_base c => base u c | f_go e => go u e | f_pad p => pad u p
  end.
(** The table has each fact of a list. *)
Definition all (u : tab) (l : list fact) : Prop := ∀ f, In f l → has u f.
(** Let the table [u] have the facts of the list [l], and let [u] obey a rule. Then [u]
    also has the facts that this rule needs for [l]. *)
Section least.
  Context (u : tab) (l : list fact) (A : all u l).
  Lemma all_app a b : all u a → all u b → all u (a ++ b).
  Proof. intros H1 H2 f H. apply in_app_or in H as []; auto. Qed.
  Lemma all_cons a b : has u a → all u b → all u (a :: b).
  Proof. intros H1 H2 f [<-|H]; auto. Qed.
  Lemma all_nil : all u []. Proof. intros f []. Qed.
  Lemma all_flat {B} (g : B → list fact) m : (∀ b, In b m → all u (g b)) →
    all u (flat_map g m).
  Proof. intros H f K. apply in_flat_map in K as (b & K1 & K2). exact (H b K1 f K2). Qed.
  Lemma all_atoms p a : In a (atoms l p) → at_ u p a.
  Proof. intros H. apply in_atoms in H. exact (A _ H). Qed.
  Lemma all_under X q a : under X (at_ u q) a → all u (n_under X q a).
  Proof.
    destruct a; simpl; intros H; try (apply all_cons; [exact H|apply all_nil]).
    destruct (existsb _ _) eqn:E; [apply all_nil|]. apply all_cons; [|apply all_nil].
    apply H. intros K. rewrite <- not_true_iff_false in E. apply E, existsb_exists.
    exists x. rewrite String.eqb_refl. auto.
  Qed.
  Lemma all_flows p q : flows u p q → all u (n_flows l p q).
  Proof.
    intros H f K. apply in_map_iff in K as (a & <- & K). apply H, all_atoms, K.
  Qed.
  Lemma all_moves X p q : moves u X p q → all u (n_moves l X p q).
  Proof. intros H. apply all_flat. intros a K. apply all_under, H, all_atoms, K. Qed.
  Lemma has_unk p : isunk l p = true → unk u p.
  Proof.
    intros H. apply existsb_exists in H as (a & K & E). destruct a; try discriminate.
    exists s, X. apply all_atoms, K.
  Qed.
  Lemma has_unkv p x : isunkv l p x = true → unkv u p x.
  Proof.
    intros H. apply existsb_exists in H as (a & K & E). destruct a; try discriminate.
    exists s, X. split; [apply all_atoms, K|]. intros N. apply negb_true_iff in E.
    rewrite <- not_true_iff_false in E. apply E, existsb_exists. exists x.
    rewrite String.eqb_refl. auto.
  Qed.
  Lemma has_opn : isopn l = true → opn u.
  Proof.
    intros H. apply existsb_exists in H as (f & K & E). destruct f; try discriminate.
    - left. exists c. exact (A _ K).
    - apply existsb_exists in E as (a & K1 & E). right. exists p, a.
      split; [exact (A _ K)|split; [apply all_atoms, K1|]]. intros ->. discriminate.
  Qed.
  Lemma in_when b a c : In a (when b c) → b = true ∧ a = c.
  Proof. destruct b; simpl; [|tauto]. intros [<-|[]]. auto. Qed.
  Lemma all_vals r0 s a : In a (n_vals l r0 s) → vals u r0 s a.
  Proof.
    pose proof has_unk. pose proof has_unkv. pose proof has_opn.
    destruct s as [[|γ p q|]|p x|p c i| | |]; cbn [vals n_vals]; intros K;
      try (apply in_app_or in K as [K|K]);
      try (apply in_flat_map in K as (b & K1 & K2); apply all_atoms in K1);
      try (apply in_when in K as [K ->]; auto; fail).
    - apply all_atoms, K.
    - destruct b; try destruct K2. left. eauto using all_atoms.
    - destruct K as [<-|[<-|[]]]; auto.
    - destruct b; try destruct K2.
      destruct (String.eqb_spec x x0) as [->|]; [|destruct K2].
      left. eauto using all_atoms.
    - destruct b as [|c' ps| | | |]; try destruct K2.
      destruct (String.eqb_spec c c') as [->|]; [|destruct K2].
      destruct (nth_error ps i) as [q|] eqn:N; [|destruct K2].
      left. exists ps, q. eauto using all_atoms.
    - left. apply all_atoms, K.
    - destruct K as [<-|K]; auto. apply in_when in K as [K ->]. auto.
    - destruct K as [<-|[<-|K]]; auto. apply in_when in K as [K ->]. auto.
  Qed.
  Lemma all_gets s r : gets u s r → all u (n_gets l s r).
  Proof.
    intros H f K. apply in_map_iff in K as (a & <- & K). apply H, all_vals, K.
  Qed.
  Lemma all_enters γ p q : enters u γ p q → all u (n_enters l γ p q).
  Proof.
    intros [H1 H2]. apply all_flat. intros a K. apply all_atoms in K.
    destruct a; try apply all_nil.
    - destruct (H1 _ _ K) as (G & M & B).
      apply all_cons; [exact G|apply all_cons; [exact B|apply all_moves, M]].
    - apply all_cons; [|apply all_nil]. apply H2. eexists _, _. exact K.
  Qed.
  Lemma all_here X E e : here u X E e → all u (n_here l X E e).
  Proof. intros [G M]. apply all_cons; [exact G|apply all_moves, M]. Qed.
  Lemma all_xs e e' c xs : ∀ j, (∀ i x, nth_error xs i = Some x →
      at_ u (p_env (lab e')) (a_bd x (p_fld (lab e) c (j + i))) ∧
      gets u (s_fld (p_out (lab e)) c (j + i)) (p_fld (lab e) c (j + i))) →
    all u (n_xs l e e' c j xs).
  Proof.
    induction xs as [|x xs IH]; intros j H; simpl; [apply all_nil|].
    destruct (H 0 x eq_refl) as [H1 H2]. rewrite Nat.add_0_r in H1, H2.
    apply all_cons; [exact H1|apply all_app; [apply all_gets, H2|apply IH]].
    intros i y N. specialize (H (S i) y N). rewrite Nat.add_succ_r in H. exact H.
  Qed.
  Lemma all_step `{dp : depth} E : step u E → all u (n_step l E).
  Proof.
    destruct E; cbn [n_step step lab]; intros H;
      repeat match goal with H : _ ∧ _ |- _ => destruct H end;
      repeat match goal with
      | |- all _ (_ ++ _) => apply all_app | |- all _ (_ :: _) => apply all_cons
      | |- all _ [] => apply all_nil end;
      auto using all_gets, all_here, all_enters, all_flows, all_moves.
    - apply all_flat. auto using all_here.
    - apply all_flat. intros [[c xs] e'] Hi. destruct (H0 _ _ _ Hi) as (K1 & K2 & K3).
      apply all_app; [apply all_here, K1|apply all_app; [apply all_flows, K2|]].
      apply all_xs. exact K3.
  Qed.
  Lemma all_obeys `{dp : depth} : obeys u → all u (n_obeys l).
  Proof.
    intros (H1 & H2 & H3). apply all_cons; [exact H2|].
    apply all_app; [apply all_enters, H3|]. apply all_flat. intros f K.
    destruct f; try apply all_nil. apply all_step, H1, (A _ K).
  Qed.
  Lemma all_incl t : incl (tab_of t) u → all u (n_incl t).
  Proof.
    intros (H1 & H2 & H3) f K. apply filter_In in K as [K E].
    destruct f; try discriminate; simpl; auto.
  Qed.
  Lemma all_resolves r0 t : resolves (tab_of t) u r0 → all u (n_resolves l r0 t).
  Proof.
    intros (H1 & H2 & H3). apply all_flat. intros f K. destruct f; simpl.
    - specialize (H1 p a K). destruct a;
        try (apply all_cons; [exact H1|apply all_nil]).
      apply all_flat. intros b Hb. apply all_under, H1, all_vals, Hb.
    - specialize (H2 c K). destruct c; simpl; [apply all_nil|apply all_enters, H2|].
      apply all_cons; [exact H2|apply all_nil].
    - apply all_nil.
    - apply all_cons; [exact (H3 p K)|apply all_nil].
  Qed.
End least.
(** The solver adds only facts that each table [u] has. *)
Lemma solve_least u need : (∀ l, all u l → all u (need l)) → ∀ n l, all u l →
  all u (solve n need l).
Proof.
  intros H n. induction n as [|n IH]; simpl; intros l A; auto.
  assert (∀ fs l, all u fs → all u l → all u (adds fs l)) as K.
  { induction fs as [|f fs IHf]; intros l' F L'; simpl; auto.
    apply IHf; [intros g G; apply F; right; exact G|]. destruct (mem f l'); auto.
    apply all_app; auto. apply all_cons; [apply F; left; auto|apply all_nil]. }
  destruct (Nat.eqb _ _); auto.
Qed.

(** The relabelled facts of a list. They are the facts of the relabelled table. *)
Definition rf (s : change) (f : fact) : fact :=
  match f with
  | f_at p a => f_at (rp s p) (ra s a) | f_base c => f_base (rc s c)
  | f_go e => f_go (rl s e) | f_pad p => f_pad (rp s p)
  end.
Lemma rf_ok s l : incl (rt s (tab_of l)) (tab_of (map (rf s) l)).
Proof.
  split; [|split].
  - intros p a (p0 & a0 & [-> ->] & H). exact (in_map (rf s) _ _ H).
  - intros c (c0 & -> & H). exact (in_map (rf s) _ _ H).
  - intros p (p0 & -> & H). exact (in_map (rf s) _ _ H).
Qed.

Section runs.
Context `{dp : depth}.

(** The facts that the 3 functions need. *)
Definition n_den (e : ltm) (l : list fact) : list fact :=
  f_go e :: f_at (p_env (lab e)) (a_sh (s_ans c_init) []) :: f_base c_init :: n_obeys l.
Definition n_link (t0 : list fact) (r0 : place) (m t l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ n_resolves l r0 t ++ n_obeys l.
Definition n_eval (e : ltm) (t0 : list fact) (r0 : place) (m l : list fact) : list fact :=
  n_incl t0 ++ n_incl m ++ f_go e :: n_flows l r0 (p_env (lab e)) ++ n_obeys l.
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
  split; [|split; [|split; [|split]]]; simpl; auto using obeys_ok, incl_ok, flows_ok.
Qed.

(** The tables that the solver computes. *)
Definition den_run (e : ltm) : list fact := solve 40 (n_den e) [].
Definition link_run (t0 : list fact) (r0 : place) (m t : list fact) : list fact :=
  solve 40 (n_link t0 r0 m t) [].
Definition eval_run (e : ltm) (t0 : list fact) (r0 : place) (m : list fact) : list fact :=
  solve 40 (n_eval e t0 r0 m) [].
(** The table [t] and the list [l] have the same facts. *)
Definition same (t : tab) (l : list fact) : Prop := incl t (tab_of l) ∧ incl (tab_of l) t.
(** Facts that each table with the property [P] has. *)
Lemma all_lfp P l : (∀ u, P u → all u l) → incl (tab_of l) (lfp P).
Proof.
  intros H. repeat split; simpl.
  - intros p a K u Hu. exact (H u Hu _ K). - intros c K u Hu. exact (H u Hu _ K).
  - intros p K u Hu. exact (H u Hu _ K).
Qed.
(** The tables of the 3 functions of the analysis. *)
Theorem den_run_least e : solved (n_den e) (den_run e) = true →
  same (fst (cfa_den e)) (den_run e).
Proof.
  intros H. split; [apply lfp_incl, den_solved, H|]. apply all_lfp.
  intros u (G & S & B & C). apply solve_least; [|apply all_nil]. intros l A.
  apply all_cons; [exact G|apply all_cons; [exact S|apply all_cons; [exact B|]]].
  apply all_obeys; auto.
Qed.
Theorem link_run_least t0 r0 m t (l := link_run t0 r0 m t) :
  solved (n_link t0 r0 m t) l = true →
  ∀ p, same (fst (cfa_link (tab_of t0, r0) (tab_of m) (tab_of t, p))) l.
Proof.
  intros H p. split; [apply lfp_incl, link_solved, H|]. apply all_lfp.
  intros u (I1 & I2 & L & C). apply solve_least; [|apply all_nil]. intros l' A.
  repeat apply all_app; auto using all_incl, all_resolves, all_obeys.
Qed.
Theorem eval_run_least e t0 r0 m (l := eval_run e t0 r0 m) :
  solved (n_eval e t0 r0 m) l = true →
  same (fst (cfa_eval e (tab_of t0, r0) (tab_of m))) l.
Proof.
  intros H. split; [apply lfp_incl, eval_solved, H|]. apply all_lfp.
  intros u (I1 & I2 & G & F & C). apply solve_least; [|apply all_nil]. intros l' A.
  apply all_app; [apply all_incl; auto|apply all_app; [apply all_incl; auto|]].
  apply all_cons; [exact G|apply all_app; [apply all_flows; auto|apply all_obeys; auto]].
Qed.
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
    | f_at _ (a_clos ℓ b) =>
      match code (pt ℓ) with
      | Some c => if ltm_dec c (inn [] b) then true else false | None => false end
    | _ => true end) l.
Lemma owned_ok code l : owned code l = true → owns code (tab_of l).
Proof.
  unfold owned. rewrite forallb_forall. intros H p i b K. specialize (H _ K). simpl in H.
  destruct (code (pt i)) as [c|]; [|discriminate].
  destruct (ltm_dec c (inn [] b)) as [->|]; auto.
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

(** ** Programs with threads *)

(** The facts that the table of a program needs, and the facts that the table of 2 linked
    modules needs. *)
Definition n_top (r0 : place) : list fact :=
  [f_at r0 (a_bd (par 0) p_unit); f_at r0 a_mt].
Definition n_whole (e : ltm) (l : list fact) : list fact :=
  f_go e :: n_top (p_env (lab e)) ++ n_obeys l.
Definition n_linked (ℓ : nat) (e1 : ltm) (t1 : list fact) (e2 : ltm) (t2 : list fact)
  (l : list fact) : list fact :=
  n_top (p_env ℓ) ++ n_resolves l (p_env ℓ) t1 ++ n_resolves l (p_out (lab e1)) t2 ++
    n_flows l (p_out (lab e2)) (p_out ℓ) ++ n_obeys l.
(** The solver for a program, and for 2 linked modules. *)
Definition prog_run (e : ltm) : list fact := solve 40 (n_whole e) [].
Definition link2_run ℓ e1 t1 e2 t2 : list fact := solve 40 (n_linked ℓ e1 t1 e2 t2) [].
(** A list that passes the test is the smallest table. *)
Theorem prog_solved e : solved (n_whole e) (prog_run e) = true →
  same (cfa_prog e) (prog_run e).
Proof.
  intros H. split.
  - apply lfp_incl. apply solved_ok in H. apply cons_l in H as [H1 H].
    apply cons_l in H as [H2 H]. apply cons_l in H as [H3 H].
    split; [exact H1|split; [split; auto|apply obeys_ok, H]].
  - apply all_lfp. intros u (G & [T1 T2] & C). apply solve_least; [|apply all_nil].
    intros l A. do 3 (apply all_cons; [assumption|]). apply all_obeys; auto.
Qed.
Theorem link2_solved ℓ e1 t1 e2 t2 (l := link2_run ℓ e1 t1 e2 t2) :
  solved (n_linked ℓ e1 t1 e2 t2) l = true →
  same (cfa_link2 ℓ e1 (tab_of t1) e2 (tab_of t2)) l.
Proof.
  intros H. split.
  - apply lfp_incl. apply solved_ok in H. apply cons_l in H as [H1 H].
    apply cons_l in H as [H2 H]. apply app_l in H as [H3 H]. apply app_l in H as [H4 H].
    apply app_l in H as [H5 H].
    split; [split; auto|]. auto using resolves_ok, flows_ok, obeys_ok.
  - apply all_lfp. intros u ([T1 T2] & L1 & L2 & F & C).
    apply solve_least; [|apply all_nil]. intros l' A.
    do 2 (apply all_cons; [assumption|]).
    repeat apply all_app; auto using all_resolves, all_flows, all_obeys.
Qed.
End runs.
