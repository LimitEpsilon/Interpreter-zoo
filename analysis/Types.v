(** * Types as interfaces

    This file gives an analysis for the method of interfaces. The abstract value of an
    open term is a set of pairs. A pair has an interface and a type of the term in this
    interface. The interface gives a type to each free variable. The abstract linking is
    the composition of 2 sets of pairs. It compares the types of the environment with the
    interface. It does not use a shadow again, and it enters no body.

    ** Main definitions

    - [atm], [ty]: the atoms, and the types. A type is a list of atoms. A value with this
      type has the property of each atom, so a type is an intersection.
    - [dead]: a branch that the type of the scrutinee excludes.
    - [tl]: a property of each leaf that is not in a dead branch.
    - [hc], [hs], [hn], [hw], [hv], [hl], [hm]: the 7 types of the domain have their types
      in an interface. The definition is 1 recursion on the domain. It also enters the
      bodies of functions.
    - [ht]: a trace has a type in an interface.
    - [link_ty]: the abstract linking.
    - [types]: the instance of the signature. [typed Γ e τ] is its denotation.
    - [rhas]: a value of the interpreter has the property of an atom.

    ** Main results

    - [h_link]: linking keeps the types.
    - [link_ty_ok], [types_ok]: the abstract linking and each operation are sound.
    - [t_sub], [t_var] to [t_fork]: the typing rules. They follow from the definitions of
      the operations. [t_link] is the rule for the linking of 2 modules.
    - [typed_result], [typed_closed]: a type describes the result of the interpreter.
    - [interface]: the client has 1 analysis for an interface. The result holds for each
      module that has the types of this interface.

    ** Notes

    - The parameters are the constructors of each data type and the type [κ] of all
      cells.
    - A function atom has a set of parameter names. The function is 1 of the functions
      with these names. So the types also give the control flow.
    - The file has no inference of types. The denotation is the set of all pairs that the
      rules give. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List.
From State Require Import Syntax Domain Semantics Reference Names Interp Wf Order Equiv
  StandsFor Ops Unique Observer Forward Backward Adequacy.
From Analysis Require Import Signature Framework Leaves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The types *)

(** The atoms. They are a function, a data type, a field of an environment and an address.
    The atom [fn F a r] has the set [F] of parameter names, the argument type [a] and the
    result type [r]. *)
Inductive atm :=
  | fn (F : var → Prop) (a r : list atm) | data (D : string)
  | fld (x : var) (τ : list atm) | adr.
(** A type is an intersection of atoms. The empty list is the type of each value. *)
Definition ty := list atm.
(** The type of an environment without its field [x]. *)
Definition hide (x : var) (Γ : ty) : ty := filter (fun α =>
  match α with fld y _ => negb (String.eqb x y) | _ => false end) Γ.
(** The atoms of [hide x Γ]. *)
Lemma in_hide x Γ α : In α (hide x Γ) ↔ In α Γ ∧ ∃ y τ, α = fld y τ ∧ x ≠ y.
Proof.
  unfold hide. rewrite filter_In. destruct α as [| |y τ|]; split; intros [H K];
    try discriminate; try (destruct K as (? & ? & [=] & _); fail).
  - split; auto. exists y, τ. split; auto.
    destruct (String.eqb_spec x y); auto; discriminate.
  - split; auto. destruct K as (y' & τ' & [= <- <-] & N).
    destruct (String.eqb_spec x y); auto; contradiction.
Qed.
(** The type of an environment with the field [x]. *)
Definition put_fld (x : var) (τ Γ : ty) : ty := fld x τ :: hide x Γ.

(** ** The leaves that a run can select *)
Section leaves.
  Context (sg : string → cstr → option (list ty)).
  (** The data type [D] has no constructor [c] with [n] fields. *)
  Definition dead (D : string) (c : cstr) (n : nat) : Prop :=
    ∀ τs, sg D c = Some τs → List.length τs ≠ n.
  Section fix_leaves.
    Context {A : Type} (R : shdw → atm → Prop) (P : A → Prop).
    (** Each leaf of the trace has the property [P], or it is in a dead branch. The
        relation [R] gives the types of the shadows. *)
    Fixpoint tl (t : trace A) : Prop :=
      match t with
      | Bot => True | Ret a => P a | Guard _ t => tl t
      | Match s bs => (fix go bs := match bs with
          | [] => True
          | (c, n, t) :: bs => (tl t ∨ ∃ D, R s (data D) ∧ dead D c n) ∧ go bs
          end) bs
      end.
  End fix_leaves.
End leaves.

Section types.
  Context (sg : string → cstr → option (list ty)) (κ : ty).
  (** The atoms of the unit value and of a boolean. *)
  Definition isunit (α : atm) : Prop := ∃ D, α = data D ∧ sg D "unit" = Some [].
  Definition isbool (α : atm) : Prop :=
    ∃ D, α = data D ∧ sg D "true" = Some [] ∧ sg D "false" = Some [].
  (** No name has a type. *)
  Definition no (ℓ : nat) (α : atm) : Prop := False.

  (** The object has the atom in the interface [Γ]. The relation [Φ] gives the types of
      the names, and the list [Δ] gives the types of the indexes. A shadow gets its type
      from the interface. A function has the type of its body, in the environment of the
      function with 1 more field. The denotation of a term has no computation [Turn c],
      so this computation has no type. *)
  Fixpoint hc (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (c : comp) (A : ty) {struct c}
    : Prop :=
    match c with
    | Init => ∀ α, In α A → In α Γ
    | Call s v m => ∃ F τ1 τ2, hs Γ Φ Δ s (fn F τ1 τ2) ∧
        (∀ β, In β τ1 → hv Γ Φ Δ v β) ∧ hm Γ Φ Δ m ∧ ∀ α, In α A → In α τ2
    | Others m => hm Γ Φ Δ m ∧ ∀ α, In α A → isunit α
    | Turn _ => False
    end
  with hs (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (s : shdw) (α : atm) {struct s}
    : Prop :=
    match s with
    | Ans c => hc Γ Φ Δ c [α]
    | Read s x => ∃ τ, hs Γ Φ Δ s (fld x τ) ∧ In α τ
    | Dstr s c i => ∃ D τs τ, hs Γ Φ Δ s (data D) ∧ sg D c = Some τs ∧
        nth_error τs i = Some τ ∧ In α τ
    | Deref m _ => hm Γ Φ Δ m ∧ In α κ
    | New _ _ => α = adr
    | Pick _ _ => isbool α
    end
  with hn (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (σ : nv) (α : atm) {struct σ}
    : Prop :=
    match σ with
    | nv_mt => False | nv_sh s => hs Γ Φ Δ s α
    | nv_bd x w σ => (∃ τ, α = fld x τ ∧ ∀ β, In β τ → hw Γ Φ Δ w β) ∨
        ((∃ y τ, α = fld y τ ∧ x ≠ y) ∧ hn Γ Φ Δ σ α)
    end
  with hw (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (w : wvl) (α : atm) {struct w}
    : Prop :=
    match w with
    | wvl_v v => hv Γ Φ Δ v α
    | wvl_mu v => ∃ τ, In α τ ∧ ∀ β, In β τ → hv Γ Φ (τ :: Δ) v β
    | wvl_an a => match a with
        | B i => ∃ τ, nth_error Δ i = Some τ ∧ In α τ | F ℓ => ℓ = 0 ∨ Φ ℓ α end
    end
  with hv (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (v : vl) (α : atm) {struct v}
    : Prop :=
    match v with
    | vl_exp σ => hn Γ Φ Δ σ α | vl_sh s => hs Γ Φ Δ s α
    | vl_clos x b σ => ∃ F τ1 τ2 ρ, α = fn F τ1 τ2 ∧ F x ∧
        (∀ β, In β ρ → hn Γ Φ Δ σ β) ∧
        ∀ n, tl sg (hs (put_fld x τ1 ρ) no []) (fun p => match p with (v, m) =>
          (∀ β, In β τ2 → hv (put_fld x τ1 ρ) no [] v β) ∧ hm (put_fld x τ1 ρ) no [] m
          end) (b n)
    | vl_cstr c vs => ∃ D τs, α = data D ∧ sg D c = Some τs ∧ hl Γ Φ Δ vs τs
    | vl_ad _ => α = adr
    end
  with hl (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (vs : vls) (τs : list ty)
    {struct vs} : Prop :=
    match vs, τs with
    | vnil, [] => True
    | vcons v vs, τ :: τs => (∀ β, In β τ → hv Γ Φ Δ v β) ∧ hl Γ Φ Δ vs τs
    | _, _ => False
    end
  with hm (Γ : ty) (Φ : nat → atm → Prop) (Δ : list ty) (m : st) {struct m} : Prop :=
    match m with
    | st_mt _ => True | st_ans c => hc Γ Φ Δ c []
    | st_ref m v => hm Γ Φ Δ m ∧ ∀ β, In β κ → hv Γ Φ Δ v β
    | st_put m _ v => hm Γ Φ Δ m ∧ ∀ β, In β κ → hv Γ Φ Δ v β
    | st_flip m => hm Γ Φ Δ m
    | st_fork m v => hm Γ Φ Δ m ∧
        ∃ F U τ, sg U "unit" = Some [] ∧ hv Γ Φ Δ v (fn F [data U] τ)
    | st_next m m1 => hm Γ Φ Δ m ∧ hm Γ Φ Δ m1
    end.
End types.

(** ** The rules for the leaves *)
Section tl.
  Context (sg : string → cstr → option (list ty)).
  Local Notation tl := (tl sg).
  (** The branch has the property [Q], or it is dead. *)
  Definition ok_br {A} (R : shdw → atm → Prop) (Q : trace A → Prop) s
    (b : cstr * nat * trace A) : Prop :=
    Q (snd b) ∨ ∃ D, R s (data D) ∧ dead sg D (fst (fst b)) (snd (fst b)).
  (** The property for the branches of a match. *)
  Lemma tl_match {A} R (P : A → Prop) s bs :
    tl R P (Match s bs) ↔ Forall (ok_br R (tl R P) s) bs.
  Proof.
    simpl. induction bs as [|[[c n] t] bs IH]; [split; auto|]. split.
    - intros [K1 K2]. constructor; [exact K1|apply IH, K2].
    - intros F. inversion F as [|? ? K1 K2]. split; [exact K1|apply IH, K2].
  Qed.
  (** The induction on the leaves. *)
  Lemma tl_ind {A} R (P : A → Prop) (Q : trace A → Prop) :
    Q Bot → (∀ a, P a → Q (Ret a)) → (∀ u t, Q t → Q (Guard u t)) →
    (∀ s bs, Forall (ok_br R Q s) bs → Q (Match s bs)) → ∀ t, tl R P t → Q t.
  Proof.
    intros H1 H2 H3 H4. fix IH 1. intros t. destruct t as [|a|u t|s bs]; intros H.
    - exact H1.
    - apply H2, H.
    - apply H3, IH, H.
    - apply H4. apply tl_match in H. revert bs H. fix IHb 1.
      intros [|[[c n] t] bs] H; [constructor|]. constructor.
      + inversion H as [|? ? K]. destruct K as [K|K]; [left; apply IH, K|right; exact K].
      + apply IHb. inversion H. auto.
  Qed.
  (** The rules for a map on the branches, for [bind] and for [tmap]. *)
  Lemma tl_map {A B} (R R' : shdw → atm → Prop) (Q : trace B → Prop)
    (h : trace A → trace B)
    s s' bs : (∀ α, R s α → R' s' α) → Forall (ok_br R (fun t => Q (h t)) s) bs →
    Forall (ok_br R' Q s') (map (fun b => (fst b, h (snd b))) bs).
  Proof.
    intros H F. apply Forall_map. eapply Forall_impl; [|exact F].
    intros [[c n] t] [K|(D & K1 & K2)]; [left; exact K|right; eauto].
  Qed.
  Lemma tl_bind {A B} R (P : A → Prop) (Q : B → Prop) (k : A → trace B) t :
    tl R P t → (∀ a, P a → tl R Q (k a)) → tl R Q (bind t k).
  Proof.
    intros H K. revert t H.
    apply (tl_ind R P (fun t => tl R Q (bind t k)));
      [exact I|exact K|intros u t IH; exact IH|].
    intros s bs F. apply (tl_match R Q s (map _ bs)).
    apply (tl_map R R (tl R Q) (fun t => bind t k) s); auto.
  Qed.
  Lemma tl_tmap {A B} R R' (P : A → Prop) (Q : B → Prop) g gs (h : A → B) t :
    (∀ s α, R s α → R' (gs s) α) → tl R P t → (∀ a, P a → Q (h a)) →
    tl R' Q (tmap g gs h t).
  Proof.
    intros G H K. revert t H.
    apply (tl_ind R P (fun t => tl R' Q (tmap g gs h t)));
      [exact I|exact K|intros u t IH; exact IH|].
    intros s bs F. apply (tl_match R' Q (gs s) (map _ bs)).
    apply (tl_map R R' (tl R' Q) (tmap g gs h) s); auto.
  Qed.
  (** Each trace has the property that is always true. *)
  Lemma tl_any {A} R (t : trace A) : tl R (fun _ => True) t.
  Proof.
    revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto.
    induction bs as [|[[c n] t] bs IHb]; auto.
  Qed.
  (** A larger relation and a larger property. *)
  Lemma tl_rel {A} (R R' : shdw → atm → Prop) (P Q : A → Prop) t :
    (∀ s α, R s α → R' s α) → (∀ a, P a → Q a) → tl R P t → tl R' Q t.
  Proof.
    intros G H. revert t. apply tl_ind; [exact I|exact H|intros u t IH; exact IH|].
    intros s bs F. apply tl_match. eapply Forall_impl; [|exact F].
    intros b [K|(D & K1 & K2)]; [left; exact K|right; eauto].
  Qed.
  Lemma tl_imp {A} R (P Q : A → Prop) t : (∀ a, P a → Q a) → tl R P t → tl R Q t.
  Proof. apply tl_rel. auto. Qed.
  (** 2 properties, and a list of properties. *)
  Lemma tl_and {A} R (P Q : A → Prop) t : tl R P t → tl R Q t →
    tl R (fun a => P a ∧ Q a) t.
  Proof.
    intros H. revert t H. apply (tl_ind R P (fun t => tl R Q t → tl R _ t));
      [auto|intros a H1 H2; split; auto|intros u t IH; exact IH|].
    intros s bs F G. apply tl_match in G. apply tl_match.
    induction F as [|[[c n] t] bs K F IH]; constructor; inversion G as [|? ? K1 G1]; auto.
    destruct K as [K|K]; [|right; exact K]. destruct K1 as [K1|K1]; [|right; exact K1].
    left. exact (K K1).
  Qed.
  Lemma tl_all {A B} R (P : B → A → Prop) t (l : list B) :
    (∀ b, In b l → tl R (P b) t) → tl R (fun a => ∀ b, In b l → P b a) t.
  Proof.
    induction l as [|b l IH]; intros H.
    - eapply tl_imp; [|apply tl_any]. intros a _ b [].
    - eapply tl_imp; [|apply (tl_and R (P b) (fun a => ∀ b, In b l → P b a))].
      + intros a [H1 H2] b' [<-|K]; auto.
      + apply H. left. auto.
      + apply IH. intros b' K. apply H. right. auto.
  Qed.
  (** The rules for [demand] and for an optional value. *)
  Lemma tl_demand {A} R (P : A → Prop) v t : tl R P t → tl R P (demand v t).
  Proof. unfold demand. destruct (isopen v); auto. Qed.
  Lemma tl_oret {A} R (P : A → Prop) o : (∀ a, o = Some a → P a) →
    tl R P (oret o : trace A).
  Proof. destruct o; simpl; auto. Qed.
  (** The names of the types that make branches dead. *)
  Lemma dead_list {A} R (Q : trace A → Prop) s bs : Forall (ok_br R Q s) bs →
    ∃ l, (∀ α, In α l → R s α) ∧ Forall (ok_br (fun _ α => In α l) Q s) bs.
  Proof.
    induction 1 as [|b bs K _ (l & H1 & H2)]; [exists []; split; [intros ? []|auto]|].
    destruct K as [K|(D & K1 & K2)].
    - exists l. split; auto. constructor; [left|]; auto.
    - exists (data D :: l). split; [intros α [<-|]; auto|]. constructor.
      + right. exists D. split; [left|]; auto.
      + eapply Forall_impl; [|exact H2]. intros b' [X|(D' & X1 & X2)]; [left; auto|].
        right. exists D'. split; [right|]; auto.
  Qed.
End tl.

(** ** Changes of the places of the names *)
Definition nle (Φ Ψ : nat → atm → Prop) n := ∀ ℓ α, ℓ ≤ n → Φ ℓ α → Ψ ℓ α.
Definition dle (Δ Δ' : list ty) := ∀ i τ, nth_error Δ i = Some τ →
  nth_error Δ' i = Some τ.
(** Each atom of [A] is an atom of [B]. *)
Definition sub (A B : ty) := ∀ α, In α A → In α B.
(** The rules for these 3 relations. *)
Lemma nle_l Φ Ψ a b : nle Φ Ψ (Nat.max a b) → nle Φ Ψ a.
Proof. intros H ℓ p L. apply H. lia. Qed.
Lemma nle_r Φ Ψ a b : nle Φ Ψ (Nat.max a b) → nle Φ Ψ b.
Proof. intros H ℓ p L. apply H. lia. Qed.
Lemma dle_cons q Δ Δ' : dle Δ Δ' → dle (q :: Δ) (q :: Δ').
Proof. intros H [|i] p; simpl; auto. Qed.
Lemma dle_refl Δ : dle Δ Δ. Proof. intros i p. auto. Qed.
Lemma dle_nil Δ : dle [] Δ. Proof. intros [|i] p; discriminate. Qed.
Lemma nle_refl Φ n : nle Φ Φ n. Proof. intros ℓ p _. auto. Qed.
Lemma sub_trans A B C : sub A B → sub B C → sub A C.
Proof. intros H K a. auto. Qed.
Lemma nle_no Φ n : nle no Φ n. Proof. intros ℓ p _ []. Qed.
Lemma sub_refl A : sub A A. Proof. intros a. auto. Qed.
Create HintDb ty.
Global Hint Resolve nle_refl nle_l nle_r nle_no dle_cons dle_refl dle_nil sub_refl : ty.

Section facts.
  Context (sg : string → cstr → option (list ty)) (κ : ty).
  Local Notation hc := (hc sg κ). Local Notation hs := (hs sg κ).
  Local Notation hn := (hn sg κ). Local Notation hw := (hw sg κ).
  Local Notation hv := (hv sg κ). Local Notation hl := (hl sg κ).
  Local Notation hm := (hm sg κ).

  (** Solve 1 case of an induction on the domain. *)
  Ltac tcase := match goal with
    | |- _ → _ => intro | |- _ ∧ _ => split
    | H : _ ∧ _ |- _ => destruct H | H : ∃ _, _ |- _ => destruct H
    | H : False |- _ => destruct H
    end.
  Ltac tgo := repeat tcase; eauto 12 with ty.

  (** The types stay when there are more types for the names and more indexes. *)
  Lemma h_mono Γ Φ Ψ :
    (∀ c Δ Δ' A A', nle Φ Ψ (sup_comp c) → dle Δ Δ' → sub A' A → hc Γ Φ Δ c A →
      hc Γ Ψ Δ' c A') ∧
    (∀ s Δ Δ' α, nle Φ Ψ (sup_shdw s) → dle Δ Δ' → hs Γ Φ Δ s α → hs Γ Ψ Δ' s α) ∧
    (∀ σ Δ Δ' α, nle Φ Ψ (sup_nv σ) → dle Δ Δ' → hn Γ Φ Δ σ α → hn Γ Ψ Δ' σ α) ∧
    (∀ w Δ Δ' α, nle Φ Ψ (sup_wvl w) → dle Δ Δ' → hw Γ Φ Δ w α → hw Γ Ψ Δ' w α) ∧
    (∀ v Δ Δ' α, nle Φ Ψ (sup_vl v) → dle Δ Δ' → hv Γ Φ Δ v α → hv Γ Ψ Δ' v α) ∧
    (∀ vs Δ Δ' τs, nle Φ Ψ (sup_vls vs) → dle Δ Δ' → hl Γ Φ Δ vs τs → hl Γ Ψ Δ' vs τs) ∧
    (∀ m Δ Δ', nle Φ Ψ (sup_st m) → dle Δ Δ' → hm Γ Φ Δ m → hm Γ Ψ Δ' m).
  Proof.
    apply dom_mutind; simpl; intros;
      try match goal with a : anc |- _ => destruct a end;
      try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
      try (tgo; fail).
    - destruct H5 as (F & τ1 & τ2 & K1 & K2 & K3 & K4). exists F, τ1, τ2.
      split; [eauto with ty|split; [|split; [eauto with ty|]]].
      + intros β B. eauto with ty.
      + intros α A1. apply K4, H4, A1.
    - match goal with H : _ ∨ _ |- _ => destruct H as [(τ & -> & K)|[K1 K2]] end.
      + left. exists τ. split; auto. intros β B. eauto with ty.
      + right. split; auto. eauto with ty.
    - match goal with H : _ ∨ _ |- _ => destruct H as [K|K]; auto end.
  Qed.
  (** A replacement of the anchors keeps the types when it keeps the types of each
      anchor. *)
  Lemma h_su Γ Φ Ψ g Δ Δ' (G : ∀ E a α, hw Γ Φ (E ++ Δ) (wvl_an a) α →
      hw Γ Ψ (E ++ Δ') (g (List.length E) a) α) :
    (∀ c E A, hc Γ Φ (E ++ Δ) c A → hc Γ Ψ (E ++ Δ') (su_comp g (List.length E) c) A) ∧
    (∀ s E α, hs Γ Φ (E ++ Δ) s α → hs Γ Ψ (E ++ Δ') (su_shdw g (List.length E) s) α) ∧
    (∀ σ E α, hn Γ Φ (E ++ Δ) σ α → hn Γ Ψ (E ++ Δ') (su_nv g (List.length E) σ) α) ∧
    (∀ w E α, hw Γ Φ (E ++ Δ) w α → hw Γ Ψ (E ++ Δ') (su_wvl g (List.length E) w) α) ∧
    (∀ v E α, hv Γ Φ (E ++ Δ) v α → hv Γ Ψ (E ++ Δ') (su_vl g (List.length E) v) α) ∧
    (∀ vs E τs, hl Γ Φ (E ++ Δ) vs τs →
      hl Γ Ψ (E ++ Δ') (su_vls g (List.length E) vs) τs) ∧
    (∀ m E, hm Γ Φ (E ++ Δ) m → hm Γ Ψ (E ++ Δ') (su_st g (List.length E) m)).
  Proof.
    apply dom_mutind; simpl; intros;
      try match goal with H : match ?ps with _ => _ end |- _ => destruct ps end;
      try (tgo; fail).
    - match goal with H : _ ∨ _ |- _ => destruct H as [(τ & -> & K)|[K1 K2]] end; eauto 8.
    - match goal with H : ∃ _, _ |- _ => destruct H as (τ & K1 & K2) end.
      exists τ. split; auto. intros β B. exact (H (τ :: E) β (K2 β B)).
    - apply (G E (B i) α). exact H.
  Qed.
  (** [h_mono] for each type of the domain. *)
  Lemma hv_mono Γ Φ Ψ Δ Δ' v α : nle Φ Ψ (sup_vl v) → dle Δ Δ' → hv Γ Φ Δ v α →
    hv Γ Ψ Δ' v α.
  Proof. apply (h_mono Γ Φ Ψ). Qed.
  Lemma hs_mono Γ Φ Ψ Δ Δ' s α : nle Φ Ψ (sup_shdw s) → dle Δ Δ' → hs Γ Φ Δ s α →
    hs Γ Ψ Δ' s α.
  Proof. apply (h_mono Γ Φ Ψ). Qed.
  Lemma hn_mono Γ Φ Ψ Δ Δ' σ α : nle Φ Ψ (sup_nv σ) → dle Δ Δ' → hn Γ Φ Δ σ α →
    hn Γ Ψ Δ' σ α.
  Proof. apply (h_mono Γ Φ Ψ). Qed.
  Lemma hw_mono Γ Φ Ψ Δ Δ' w α : nle Φ Ψ (sup_wvl w) → dle Δ Δ' → hw Γ Φ Δ w α →
    hw Γ Ψ Δ' w α.
  Proof. apply (h_mono Γ Φ Ψ). Qed.
  Lemma hm_mono Γ Φ Ψ Δ Δ' m : nle Φ Ψ (sup_st m) → dle Δ Δ' → hm Γ Φ Δ m →
    hm Γ Ψ Δ' m.
  Proof. apply (h_mono Γ Φ Ψ). Qed.

  (** ** The functions of the domain *)
  (** The last index of a list. *)
  Lemma nth_last (E : list ty) q i p : nth_error (E ++ [q]) i = Some p →
    (i = List.length E ∧ p = q) ∨ (i <> List.length E ∧ nth_error E i = Some p).
  Proof.
    destruct (Nat.lt_trichotomy i (List.length E)) as [L|[L|L]]; intros H.
    - right. rewrite nth_error_app1 in H; auto. split; auto; lia.
    - left. subst i. rewrite nth_error_app2, Nat.sub_diag in H; auto. injection H. auto.
    - rewrite (proj2 (nth_error_None _ _)) in H; [discriminate|].
      rewrite length_app. simpl. lia.
  Qed.
  (** The functions that change the anchors keep the types. *)
  Lemma h_unroll Γ Φ v τ : (∀ α, In α τ → hv Γ Φ [τ] v α) →
    ∀ α, In α τ → hv Γ Φ [] (unroll v) α.
  Proof.
    intros H α A. unfold unroll.
    refine (proj1 (proj2 (proj2 (proj2 (proj2 (h_su Γ Φ Φ (un v) [τ] [] _)))))
      v [] _ (H α A)).
    intros E [i|ℓ] β; simpl; auto. intros (τ' & N & B).
    apply nth_last in N as [[-> ->]|[L N]].
    - rewrite Nat.eqb_refl. simpl. exists τ. split; auto. intros β' B'.
      eapply hv_mono; [| |exact (H β' B')]; auto with ty.
    - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. eauto.
  Qed.
  Lemma h_open Γ Φ ℓ v α τ : (∀ β, In β τ → Φ ℓ β) → hv Γ Φ [τ] v α →
    hv Γ Φ [] (su_vl (op ℓ) 0 v) α.
  Proof.
    intros K H.
    refine (proj1 (proj2 (proj2 (proj2 (proj2 (h_su Γ Φ Φ (op ℓ) [τ] [] _))))) v [] _ H).
    intros E [i|ℓ'] β; simpl; auto. intros (τ' & N & B).
    apply nth_last in N as [[-> ->]|[L N]].
    - rewrite Nat.eqb_refl. simpl. auto.
    - rewrite (proj2 (Nat.eqb_neq _ _) L). simpl. rewrite app_nil_r. eauto.
  Qed.
  Lemma h_close Γ Φ Ψ ℓ v α τ : ℓ ≠ 0 → (∀ β, Φ ℓ β → In β τ) →
    (∀ ℓ' β, ℓ' ≠ ℓ → Φ ℓ' β → Ψ ℓ' β) →
    hv Γ Φ [] v α → hv Γ Ψ [τ] (su_vl (cl ℓ) 0 v) α.
  Proof.
    intros Z K1 K2 H.
    refine (proj1 (proj2 (proj2 (proj2 (proj2 (h_su Γ Φ Ψ (cl ℓ) [] [τ] _))))) v [] _ H).
    intros E [i|ℓ'] β; simpl.
    - rewrite app_nil_r. intros (τ' & N & B). exists τ'. split; auto.
      rewrite nth_error_app1; auto. apply nth_error_Some. rewrite N. discriminate.
    - destruct (Nat.eqb_spec ℓ' ℓ) as [->|L]; simpl.
      + intros [X|X]; [tauto|]. exists τ. split; [|auto].
        rewrite nth_error_app2, Nat.sub_diag; auto.
      + intros [X|X]; auto.
  Qed.
  Lemma h_plug Γ Φ Ψ ℓ w m τ : (∀ ℓ' β, Φ ℓ' β → ℓ' = ℓ ∧ In β τ) → ℓ ≠ 0 →
    (∀ β, In β τ → hw Γ Ψ [] w β) → hm Γ Φ [] m →
    hm Γ Ψ [] (su_st (nm (Domain.sub ℓ w)) 0 m).
  Proof.
    intros K Z W H.
    refine (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (h_su Γ Φ Ψ
      (nm (Domain.sub ℓ w)) [] [] _)))))) m [] H).
    intros E [i|ℓ'] β; simpl; auto. unfold Domain.sub.
    destruct (Nat.eqb_spec ℓ' ℓ) as [->|L]; simpl.
    - intros [X|X]; [tauto|]. destruct (K _ _ X) as [_ B].
      eapply hw_mono; [| |exact (W β B)]; auto with ty.
    - intros [X|X]; auto. destruct (K _ _ X) as [X' _]. tauto.
  Qed.
  Lemma h_kill Γ Φ Ψ ℓ s α : (∀ ℓ' β, ℓ' ≠ ℓ → Φ ℓ' β → Ψ ℓ' β) → hs Γ Φ [] s α →
    hs Γ Ψ [] (su_shdw (nm (rn (kap ℓ))) 0 s) α.
  Proof.
    intros K H.
    refine (proj1 (proj2 (h_su Γ Φ Ψ (nm (rn (kap ℓ))) [] [] _)) s [] _ H).
    intros E [i|ℓ'] β; simpl; auto. unfold kap.
    destruct (Nat.eqb_spec ℓ' ℓ) as [->|L]; auto. intros [X|X]; auto.
  Qed.

  (** A read of a field, and a read of a part of a constructor value. *)
  Lemma h_read Γ Φ σ x τ v : hn Γ Φ [] σ (fld x τ) → read x σ = Some v →
    ∀ β, In β τ → hv Γ Φ [] v β.
  Proof.
    induction σ as [|s|y w σ IH] using nv_ind1; simpl; intros H E β B.
    - discriminate.
    - injection E as <-. simpl. eauto.
    - destruct H as [(τ' & [= <- <-] & H)|[(y' & τ' & [= <- <-] & N) H]].
      + rewrite String.eqb_refl in E. specialize (H β B).
        destruct w as [v'|v'|a]; simpl in E; [| |discriminate]; injection E as <-.
        * exact H.
        * simpl in H. destruct H as (τ1 & B1 & H). exact (h_unroll _ _ _ _ H _ B1).
      + destruct (String.eqb_spec x y); [congruence|]. auto.
  Qed.
  Lemma h_nth Γ Φ i vs v : ∀ τs, hl Γ Φ [] vs τs → vnth i vs = Some v →
    ∃ τ, nth_error τs i = Some τ ∧ ∀ β, In β τ → hv Γ Φ [] v β.
  Proof.
    revert i. induction vs as [|v' vs IH] using vls_ind1; intros i [|τ τs]; simpl;
      try tauto; try discriminate.
    intros [H1 H2] E. destruct i as [|i]; simpl; [injection E as <-; eauto|eauto].
  Qed.
  (** The number of the fields. *)
  Lemma h_len Γ Φ vs : ∀ τs, hl Γ Φ [] vs τs → List.length τs = vlen vs.
  Proof.
    induction vs as [|v vs IH] using vls_ind1; intros [|p ps]; simpl; try tauto.
    intros [_ H]. f_equal. auto.
  Qed.
  (** A value as an environment. *)
  Lemma h_to_nv Γ Φ v σ α : hv Γ Φ [] v α → to_nv v = Some σ → hn Γ Φ [] σ α.
  Proof. destruct v; simpl; try discriminate; intros H E; injection E as <-; exact H. Qed.
  (** The types of a new address, of a choice and of the unit value. *)
  Lemma h_new Γ Φ m k : hv Γ Φ [] (new_at m k) adr.
  Proof. revert k. induction m using st_ind1; simpl; auto. Qed.
  Lemma h_pick Γ Φ m k α : isbool sg α → hv Γ Φ [] (pick_at m k) α.
  Proof.
    intros H. revert k. induction m using st_ind1; simpl; auto. intros k.
    destruct H as (D & -> & H1 & H2). exists D, []. split; auto.
    split; [destruct (ω k); auto|exact I].
  Qed.
  Lemma h_unit Γ Φ Δ α : isunit sg α → hv Γ Φ Δ vunit α.
  Proof. intros (D & -> & H). exists D, []. simpl. auto. Qed.
  (** A read of a cell, and the state after a [yield]. *)
  Lemma h_look Γ Φ a m : hm Γ Φ [] m → match look m a with
    | Known v => ∀ β, In β κ → hv Γ Φ [] v β
    | Wait s => ∀ β, In β κ → hs Γ Φ [] s β | Wrong => True end.
  Proof.
    intros H. assert (match walk m a with
      | Known v => ∀ β, In β κ → hv Γ Φ [] v β
      | Wait s => ∀ β, In β κ → hs Γ Φ [] s β | Wrong => True end) as K.
    { induction m using st_ind1; simpl; auto; try (apply IHm, H).
      - simpl in H. destruct (acmp a (new_at m 0)) as [[]|]; [apply H|apply IHm, H|].
        intros β B. split; [exact H|exact B].
      - simpl in H. destruct (acmp a a0) as [[]|]; [apply H|apply IHm, H|].
        intros β B. split; [exact H|exact B].
      - apply IHm1, H. }
    destruct a; simpl; auto.
  Qed.
  Lemma h_next Γ Φ m m1 : hm Γ Φ [] m → next m = Some m1 → hm Γ Φ [] m1.
  Proof.
    induction m using st_ind1; simpl; try discriminate; try tauto.
    intros H E. injection E as <-. tauto.
  Qed.
End facts.

(** ** Linking *)
Section link.
  Context (sg : string → cstr → option (list ty)) (κ : ty).
  Local Notation hc := (hc sg κ). Local Notation hs := (hs sg κ).
  Local Notation hn := (hn sg κ). Local Notation hw := (hw sg κ).
  Local Notation hv := (hv sg κ). Local Notation hl := (hl sg κ).
  Local Notation hm := (hm sg κ). Local Notation tl := (tl sg).
  (** The value and the state of a leaf. *)
  Definition lf (Γ : ty) (Φ : nat → atm → Prop) (τ : ty) (p : vl * st) : Prop :=
    match p with (v, m) => (∀ β, In β τ → hv Γ Φ [] v β) ∧ hm Γ Φ [] m end.
  (** The trace [t] has the type [τ] in the interface [Γ]. *)
  Definition ht (Γ : ty) (t : trace (vl * st)) (τ : ty) : Prop :=
    tl (hs Γ no []) (lf Γ no τ) t.
  (** The environment [σ] has each atom of [Γ1]. *)
  Definition hns Γ Φ σ (Γ1 : ty) : Prop := ∀ β, In β Γ1 → hn Γ Φ [] σ β.

  (** The 2 functions that enter a body and that link again. The environment of the
      linking has the types [Γ] in the interface [Γ0]. *)
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  Context (Γ0 Γ : ty).
  Context (Hen : ∀ Φ σ m b Γ1 τ, hns Γ0 Φ σ Γ1 → hm Γ0 Φ [] m → (∀ n, ht Γ1 (b n) τ) →
    tl (hs Γ0 Φ []) (lf Γ0 Φ τ) (en σ m b)).
  Context (Hlk : ∀ Φ σ m v τ, hns Γ0 Φ σ Γ → hm Γ0 Φ [] m →
    (∀ β, In β τ → hv Γ Φ [] v β) →
    tl (hs Γ0 Φ []) (fun v => ∀ β, In β τ → hv Γ0 Φ [] v β) (lk σ m v)).

  (** The environment of a call. *)
  Lemma h_bd G Φ x w σ τ ρ : (∀ β, In β τ → hw G Φ [] w β) → hns G Φ σ ρ →
    hns G Φ (nv_bd x w σ) (put_fld x τ ρ).
  Proof.
    intros H1 H2 β [<-|B]; simpl; [eauto|]. apply in_hide in B as [B K]. auto.
  Qed.
  (** A call gives a value of the result type. *)
  Lemma h_ap Φ f a m F τ1 τ2 A : hv Γ0 Φ [] f (fn F τ1 τ2) →
    (∀ β, In β τ1 → hv Γ0 Φ [] a β) → hm Γ0 Φ [] m → (∀ β, In β A → In β τ2) →
    tl (hs Γ0 Φ []) (lf Γ0 Φ A) (Semantics.ap en f a m).
  Proof.
    intros Hf Ha Hm HA. destruct f as [σ|s|x b σ|c vs|k]; simpl; auto.
    - split.
      + intros β B. exists F, τ1, τ2. repeat split; auto.
        intros β' [<-|[]]. auto.
      + exists F, τ1, τ2. repeat split; auto. intros β' [].
    - destruct Hf as (F' & τ1' & τ2' & ρ & [= <- <- <-] & _ & Hσ & Hb).
      eapply tl_imp; [|apply (Hen Φ _ _ _ (put_fld x τ1 ρ) τ2)]; auto.
      + intros [v m'] [K1 K2]. split; auto.
      + apply h_bd; auto.
  Qed.

  Context (Φ : nat → atm → Prop) (σ0 : nv) (m0 : st).
  Context (Hσ : hns Γ0 Φ σ0 Γ) (Hm : hm Γ0 Φ [] m0).
  Local Notation tl0 := (tl (hs Γ0 Φ [])).
  (** Linking keeps the types of the 7 types of the domain. *)
  Lemma h_link :
    (∀ c A, hc Γ Φ [] c A → tl0 (lf Γ0 Φ A) (link_comp en lk σ0 m0 c)) ∧
    (∀ s α, hs Γ Φ [] s α → tl0 (fun v => hv Γ0 Φ [] v α) (link_shdw en lk σ0 m0 s)) ∧
    (∀ σ α, hn Γ Φ [] σ α → tl0 (fun σ => hn Γ0 Φ [] σ α) (link_nv en lk σ0 m0 σ)) ∧
    (∀ w α, hw Γ Φ [] w α → tl0 (fun w => hw Γ0 Φ [] w α) (link_wvl en lk σ0 m0 w)) ∧
    (∀ v α, hv Γ Φ [] v α → tl0 (fun v => hv Γ0 Φ [] v α) (link_vl en lk σ0 m0 v)) ∧
    (∀ vs τs, hl Γ Φ [] vs τs → tl0 (fun vs => hl Γ0 Φ [] vs τs)
      (link_vls en lk σ0 m0 vs)) ∧
    (∀ m, hm Γ Φ [] m → tl0 (fun m => hm Γ0 Φ [] m) (link_st en lk σ0 m0 m)).
  Proof.
    apply dom_mutind; simpl.
    - intros A H. split; [intros β B; apply Hσ, H, B|exact Hm].
    - intros s IHs v IHv m IHm A (F & τ1 & τ2 & H1 & H2 & H3 & H4).
      eapply tl_bind; [apply (IHs _ H1)|]. intros f Hf.
      eapply tl_bind; [apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β) _ τ1); auto|].
      intros a Ha. eapply tl_bind; [apply (IHm H3)|]. intros m' Hm'.
      exact (h_ap Φ f a m' F τ1 τ2 A Hf Ha Hm' H4).
    - intros m IHm A [H1 H2]. eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      unfold resume. simpl. destruct (next m') as [m1|] eqn:E; simpl.
      + split; [intros β B; apply (h_unit sg κ Γ0 Φ []); auto|].
        eapply h_next; eauto.
      + split; [intros β B|]; split; auto; [intros β' [<-|[]]; auto|intros β' []].
    - intros c _ A [].
    - intros c IH α H. eapply tl_bind; [apply (IH _ H)|]. intros [v m] [K _]. simpl.
      apply K. left. auto.
    - intros s IH x α (τ & H & B). eapply tl_bind; [apply (IH _ H)|]. intros v Hv.
      destruct v; simpl; auto.
      + apply tl_oret. intros v E. exact (h_read _ _ _ _ _ _ _ _ Hv E α B).
      + exists τ. auto.
    - intros s IH c i α (D & τs & τ & H & H1 & H2 & B).
      eapply tl_bind; [apply (IH _ H)|]. intros v Hv. destruct v; simpl; auto.
      + exists D, τs, τ. auto.
      + destruct (String.eqb_spec c c0) as [->|]; simpl; auto. apply tl_oret.
        intros v E. destruct Hv as (D' & τs' & [= <-] & H1' & Hl).
        rewrite H1 in H1'. injection H1' as <-.
        destruct (h_nth _ _ _ _ _ _ _ _ Hl E) as (τ' & N & K). rewrite H2 in N.
        injection N as <-. auto.
    - intros m IHm a IHa α [H1 H2]. eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply tl_bind; [apply tl_any|]. intros a' _. unfold dr.
      pose proof (h_look sg κ Γ0 Φ a' m' Hm') as K. destruct (look m' a'); simpl; auto.
    - intros c IH k α ->. eapply tl_bind; [apply tl_any|]. intros [v m] _. simpl.
      apply h_new.
    - intros c IH k α H. eapply tl_bind; [apply tl_any|]. intros [v m] _. simpl.
      apply h_pick, H.
    - intros α [].
    - intros s IH α H. eapply tl_bind; [apply (IH _ H)|]. intros v Hv.
      apply tl_oret. intros σ E. exact (h_to_nv _ _ _ _ _ _ _ Hv E).
    - intros x w IHw σ IHσ α [(τ & -> & H)|[K H]].
      + eapply tl_bind; [apply (tl_all sg _ (fun β w => hw Γ0 Φ [] w β) _ τ); auto|].
        intros w' Hw'. eapply tl_bind; [apply tl_any|]. intros σ' _. simpl. eauto.
      + eapply tl_bind; [apply tl_any|]. intros w' _.
        eapply tl_bind; [apply (IHσ _ H)|]. intros σ' Hσ'. simpl. auto.
    - intros v IH α H. eapply tl_bind; [apply (IH _ H)|]. simpl. auto.
    - intros v IH α (τ & B & H). set (ℓ := fresh σ0 m0 v).
      set (Φ' := fun ℓ' β => (ℓ' ≠ ℓ ∧ Φ ℓ' β) ∨ (ℓ' = ℓ ∧ In β τ)).
      assert (∀ n, n < ℓ → nle Φ Φ' n) as M.
      { intros n Hn ℓ' q Hl HΦ. left. split; auto. lia. }
      assert (sup_nv σ0 < ℓ ∧ sup_st m0 < ℓ ∧ sup_vl v < ℓ) as (F1 & F2 & F3).
      { unfold ℓ, fresh. lia. }
      eapply tl_bind with (P := fun v => ∀ β, In β τ → hv Γ0 Φ' [] v β).
      + unfold killg.
        apply (tl_tmap sg (hs Γ0 Φ' []) _ (fun v => ∀ β, In β τ → hv Γ0 Φ' [] v β));
          [|apply Hlk|auto].
        * intros s β. apply h_kill. intros ℓ' β' N [[_ X]|[X _]]; [exact X|tauto].
        * intros β B'. eapply hn_mono; [| |exact (Hσ β B')]; auto with ty.
        * eapply hm_mono; [| |exact Hm]; auto with ty.
        * intros β B'. apply (h_open _ _ _ _ _ _ _ τ).
          { intros β' X. right. auto. }
          eapply hv_mono; [| |exact (H β B')]; auto with ty.
      + intros v' Hv'. simpl. exists τ. split; [exact B|]. intros β B'.
        eapply h_close; [| | |exact (Hv' β B')].
        * unfold ℓ, fresh. lia.
        * intros q [[X _]|[_ X]]; tauto.
        * intros ℓ' q X [[_ Y]|[Y _]]; tauto.
    - intros [i|ℓ] α H; simpl; auto.
    - intros σ IH α H. eapply tl_bind; [apply (IH _ H)|]. simpl. auto.
    - intros s IH α H. apply (IH _ H).
    - intros x b σ IH α (F & τ1 & τ2 & ρ & -> & HF & H & Hb).
      eapply tl_bind; [apply (tl_all sg _ (fun β σ => hn Γ0 Φ [] σ β) _ ρ); auto|].
      intros σ' Hσ'. simpl. exists F, τ1, τ2, ρ. auto.
    - intros c vs IH α (D & τs & -> & H1 & H2). eapply tl_bind; [apply (IH _ H2)|].
      intros vs' Hvs'. simpl. eauto.
    - intros k α H. exact H.
    - intros τs H. exact H.
    - intros v IHv vs IHvs [|τ τs] H; [tauto|]. destruct H as [H1 H2].
      eapply tl_bind; [apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β) _ τ); auto|].
      intros v' Hv'. eapply tl_bind; [apply (IHvs _ H2)|]. intros vs' Hvs'.
      split; [exact Hv'|exact Hvs'].
    - intros ω _. exact I.
    - intros c IH H. eapply tl_bind; [apply (IH _ H)|]. intros [v m] [_ K]. exact K.
    - intros m IHm v IHv [H1 H2]. eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply tl_bind; [apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β) _ κ); auto|].
      intros v' Hv'. split; [exact Hm'|exact Hv'].
    - intros m IHm a IHa v IHv [H1 H2]. eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply tl_bind; [apply tl_any|]. intros a' _.
      eapply tl_bind; [apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β) _ κ); auto|].
      intros v' Hv'. split; [exact Hm'|exact Hv'].
    - intros m IHm H. eapply tl_bind; [apply (IHm H)|]. intros m' Hm'. exact Hm'.
    - intros m IHm v IHv [H1 (F & U & τ & H2 & H3)].
      eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply tl_bind; [apply (IHv _ H3)|]. intros v' Hv'. split; [exact Hm'|].
      exists F, U, τ. split; [exact H2|exact Hv'].
    - intros m IHm m1 IHm1 [H1 H2]. eapply tl_bind; [apply (IHm H1)|]. intros m' Hm'.
      eapply tl_bind; [apply (IHm1 H2)|]. intros m1' Hm1'.
      split; [exact Hm'|exact Hm1'].
  Qed.
  (** The same fact for a type of a value, and for a trace. *)
  Lemma h_link_vl v τ : (∀ β, In β τ → hv Γ Φ [] v β) →
    tl0 (fun v => ∀ β, In β τ → hv Γ0 Φ [] v β) (link_vl en lk σ0 m0 v).
  Proof.
    intros H. apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β)). intros β B.
    apply h_link, H, B.
  Qed.
  Lemma h_link_tr τ T : tl (hs Γ Φ []) (lf Γ Φ τ) T →
    tl0 (lf Γ0 Φ τ) (link_tr en lk σ0 m0 T).
  Proof.
    revert T. apply tl_ind.
    - exact I.
    - intros [v m1] [H1 H2]. simpl. eapply tl_bind; [apply (h_link_vl _ _ H1)|].
      intros v' Hv'. eapply tl_bind; [apply h_link, H2|]. intros m' Hm'. split; auto.
    - intros g T IH. simpl. eapply tl_bind; [apply tl_any|]. intros g' _.
      apply tl_demand, IH.
    - intros s bs F. simpl. destruct (dead_list sg _ _ _ _ F) as (l & H1 & H2).
      eapply tl_bind; [apply (tl_all sg _ (fun β v => hv Γ0 Φ [] v β) _ l)|].
      { intros β B. apply h_link, H1, B. }
      intros v Hv. destruct v; simpl; auto.
      + apply (tl_match sg _ _ s0
          (map (fun b => (fst b, link_tr en lk σ0 m0 (snd b))) bs)).
        apply (tl_map sg (fun _ α => In α l) _ _ (link_tr en lk σ0 m0) s); auto.
      + clear F. induction H2 as [|[[c' n'] T] bs' HT _ IH]; simpl; auto.
        destruct (String.eqb_spec c c') as [->|]; simpl; [|apply IH].
        destruct (Nat.eqb_spec (vlen vs) n') as [E|]; simpl; [|apply IH].
        destruct HT as [HT|(D & K1 & K2)]; [exact HT|]. exfalso.
        destruct (Hv _ K1) as (D' & τs & [= <-] & K3 & K4). apply (K2 _ K3). simpl.
        rewrite <- E. eapply h_len, K4.
  Qed.
End link.

(** ** The 2 conditions of the framework *)
Section fuel.
  Context (sg : string → cstr → option (list ty)) (κ : ty).
  Local Notation hs := (hs sg κ). Local Notation hv := (hv sg κ).
  Local Notation hm := (hm sg κ). Local Notation hns := (hns sg κ).
  Local Notation lf := (lf sg κ). Local Notation ht := (ht sg κ).
  (** The 2 functions of the linking keep the types at each fuel. *)
  Lemma h_linkv n : (∀ Φ Γ0 Γ σ m b τ, hns Γ0 Φ σ Γ → hm Γ0 Φ [] m →
      (∀ k, ht Γ (b k) τ) → tl sg (hs Γ0 Φ []) (lf Γ0 Φ τ) (linkb n σ m b)) ∧
    (∀ Φ Γ0 Γ σ m v τ, hns Γ0 Φ σ Γ → hm Γ0 Φ [] m → (∀ β, In β τ → hv Γ Φ [] v β) →
      tl sg (hs Γ0 Φ []) (fun v => ∀ β, In β τ → hv Γ0 Φ [] v β) (linkv n σ m v)).
  Proof.
    induction n as [|n [IH1 IH2]].
    - split; intros; [rewrite linkb_0|rewrite linkv_0]; exact I.
    - split; intros Φ Γ0 Γ σ m b τ Hσ Hm H.
      + rewrite linkb_S. apply (h_link_tr sg κ (linkb n) (linkv n) Γ0 Γ); auto.
        * intros Ψ σ' m' b' Γ1 τ' K1 K2 K3. exact (IH1 Ψ Γ0 Γ1 σ' m' b' τ' K1 K2 K3).
        * intros Ψ σ' m' v τ' K1 K2 K3. exact (IH2 Ψ Γ0 Γ σ' m' v τ' K1 K2 K3).
        * eapply tl_rel; [| |exact (H n)].
          -- intros s α. apply hs_mono; auto with ty.
          -- intros [v m1] [K1 K2]. split; [intros β B; eapply hv_mono;
               [| |exact (K1 β B)]|eapply hm_mono; [| |exact K2]]; auto with ty.
      + rewrite linkv_S. apply (h_link_vl sg κ (linkb n) (linkv n) Γ0 Γ); auto.
        * intros Ψ σ' m' b' Γ1 τ' K1 K2 K3. exact (IH1 Ψ Γ0 Γ1 σ' m' b' τ' K1 K2 K3).
        * intros Ψ σ' m' v τ' K1 K2 K3. exact (IH2 Ψ Γ0 Γ σ' m' v τ' K1 K2 K3).
  Qed.
End fuel.

(** ** The analysis *)
(** The subterms of a list, and the branches. *)
Fixpoint tms_list (es : tms) : list tm :=
  match es with tnil => [] | tcons e es => e :: tms_list es end.
Fixpoint brs_list (bs : branches) : list (cstr * list var * tm) :=
  match bs with brnil => [] | brcons c xs e bs => (c, xs, e) :: brs_list bs end.
(** The abstract value with 1 type in 1 interface. The abstract state with 1 interface. *)
Definition one (Γ τ : ty) : ty → ty → Prop := fun Γ' τ' => Γ' = Γ ∧ sub τ' τ.
Definition here (Γ : ty) : ty → Prop := fun Γ' => Γ' = Γ.
Section analysis.
  Context (sg : string → cstr → option (list ty)) (κ : ty).
  (** The abstract values are sets of pairs. The operations are the typing rules. *)
  Definition rel := ty → ty → Prop.
  Definition types : sig := {|
    V := rel; E := rel; W := rel; M := ty → Prop; T := rel;
    e0 Γ ρ := sub ρ Γ;
    m0 Γ := True;
    emp Γ ρ := ρ = [];
    bd x w σ Γ ρ := ∃ τ ρ1, w Γ τ ∧ σ Γ ρ1 ∧ sub ρ (put_fld x τ ρ1);
    ent w := w;
    md σ := σ;
    clos x e t Γ τ := ∀ α, In α τ → ∃ F τ1 τ2, α = fn F τ1 τ2 ∧ F x ∧
      t (put_fld x τ1 Γ) τ2;
    con c vs Γ τ := ∀ α, In α τ → ∃ D τs, α = data D ∧ sg D c = Some τs ∧
      Forall2 (fun v τ => v Γ τ) vs τs;
    addr m Γ τ := ∀ α, In α τ → α = adr;
    alloc m v Γ := m Γ ∧ v Γ κ;
    coin m Γ τ := ∀ α, In α τ → isbool sg α;
    toss m := m;
    spawn m v Γ := m Γ ∧ ∃ F U τ, sg U "unit" = Some [] ∧ v Γ [fn F [data U] τ];
    ret v m Γ τ := v Γ τ ∧ m Γ;
    seq t k Γ τ := ∃ τ1, t Γ τ1 ∧ k (one Γ τ1) (here Γ) Γ τ;
    run σ m _ t Γ τ := ∃ Γ1, σ Γ Γ1 ∧ m Γ ∧ t Γ1 τ;
    rd x Γ τ := ∃ τ1, In (fld x τ1) Γ ∧ sub τ τ1;
    ap f a m Γ τ := ∃ F τ1 τ2, f Γ [fn F τ1 τ2] ∧ a Γ τ1 ∧ m Γ ∧ sub τ τ2;
    enter v k Γ τ := ∃ ρ, v Γ ρ ∧ k (one Γ ρ) Γ τ;
    knot x _ t k Γ τ := ∃ τ1, t (put_fld x τ1 Γ) τ1 ∧ k (one Γ τ1) (here Γ) Γ τ;
    sw v bs Γ τ := ∃ D, v Γ [data D] ∧ ∀ c n k τs, In (c, n, k) bs →
      sg D c = Some τs → List.length τs = n → k (map (one Γ) τs) Γ τ;
    get v m Γ τ := m Γ ∧ sub τ κ;
    put a v m Γ τ := m Γ ∧ v Γ κ ∧ v Γ τ;
    yld Γ τ := ∀ α, In α τ → isunit sg α |}.
  (** The abstract linking. The environment has the types [Γ1] in the interface [Γ]. The
      open term has the type [τ] in the interface [Γ1]. *)
  Definition link_ty (σ : rel) (m : ty → Prop) (t : rel) : rel :=
    fun Γ τ => ∃ Γ1, σ Γ Γ1 ∧ m Γ ∧ t Γ1 τ.

  (** The relation "sound". Each pair of the set is correct. *)
  Definition gv (v : vl) (V : rel) : Prop :=
    ∀ Γ τ, V Γ τ → ∀ β, In β τ → hv sg κ Γ no [] v β.
  Definition gw (w : wvl) (V : rel) : Prop :=
    ∀ Γ τ, V Γ τ → ∀ β, In β τ → hw sg κ Γ no [] w β.
  Definition ge (σ : nv) (V : rel) : Prop := ∀ Γ ρ, V Γ ρ → hns sg κ Γ no σ ρ.
  Definition gm (m : st) (V : ty → Prop) : Prop := ∀ Γ, V Γ → hm sg κ Γ no [] m.
  Definition gt (t : trace (vl * st)) (V : rel) : Prop := ∀ Γ τ, V Γ τ → ht sg κ Γ t τ.

  (** The empty trace has each type. *)
  Lemma gt_bot a : gt Bot a. Proof. intros Γ τ _. exact I. Qed.
  (** The abstract linking is sound. *)
  Theorem link_ty_ok : link_sound ge gm gt link_ty.
  Proof.
    intros n σ m t σ' m' t' Hσ Hm Ht Γ τ (Γ1 & K1 & K2 & K3).
    apply (h_link_tr sg κ (linkb n) (linkv n) Γ Γ1).
    - intros Φ σ1 m1 b Γ2 τ' H1 H2 H3.
      exact (proj1 (h_linkv sg κ n) Φ Γ Γ2 σ1 m1 b τ' H1 H2 H3).
    - intros Φ σ1 m1 v τ' H1 H2 H3.
      exact (proj2 (h_linkv sg κ n) Φ Γ Γ1 σ1 m1 v τ' H1 H2 H3).
    - exact (Hσ _ _ K1).
    - exact (Hm _ K2).
    - exact (Ht _ _ K3).
  Qed.

  (** The rules for an abstract value with 1 type, for the unknown environment and for the
      unknown state. *)
  Lemma gv_one Γ τ v : (∀ β, In β τ → hv sg κ Γ no [] v β) → gv v (one Γ τ).
  Proof. intros H Γ' τ' [-> S] β B. apply H, S, B. Qed.
  Lemma gm_here Γ m : hm sg κ Γ no [] m → gm m (here Γ).
  Proof. intros H Γ' ->. exact H. Qed.
  Lemma hE0 Γ ρ : sub ρ Γ → hns sg κ Γ no E0 ρ.
  Proof. intros S β B. simpl. intros α [<-|[]]. auto. Qed.
  Lemma hM0 Γ Φ : hm sg κ Γ Φ [] M0. Proof. simpl. intros α []. Qed.

  (** Each operation is sound. *)
  Theorem types_ok : ops_sound types gv ge gw gm gt.
  Proof.
    constructor.
    - intros Γ ρ S. apply hE0, S.
    - intros Γ _. apply hM0.
    - intros Γ ρ -> β [].
    - intros x w w' σ σ' Hw Hσ Γ ρ (τ & ρ1 & K1 & K2 & S) β B.
      exact (h_bd sg κ Γ no x w σ τ ρ1 (Hw _ _ K1) (Hσ _ _ K2) β (S _ B)).
    - intros v v' H Γ τ K β B. exact (H _ _ K _ B).
    - intros σ σ' H Γ τ K β B. exact (H _ _ K _ B).
    - intros x e t' H Γ τ K β B. destruct (K β B) as (F & τ1 & τ2 & -> & HF & Ht).
      exists F, τ1, τ2, Γ. split; [auto|split; [auto|split]].
      + apply hE0, sub_refl.
      + intros n. exact (H n _ _ Ht).
    - intros c vs vs' F Γ τ K β B. destruct (K β B) as (D & τs & -> & H & F2).
      exists D, τs. split; [auto|split; [auto|]]. clear K B H.
      revert τs F2. induction F as [|v v' vs vs' Hv _ IH]; intros τs F2;
        inversion F2; subst; [exact I|].
      split; [eapply Hv; eassumption|apply IH; assumption].
    - intros m m' _ Γ τ K β B. rewrite (K β B). apply h_new.
    - intros m m' _ Γ τ K β B. apply h_pick, (K β B).
    - intros m m' v v' Hm Hv Γ [K1 K2]. split; [exact (Hm _ K1)|exact (Hv _ _ K2)].
    - intros m m' Hm Γ K. exact (Hm _ K).
    - intros m m' v v' Hm Hv Γ [K1 (F & U & τ & K2 & K3)]. split; [exact (Hm _ K1)|].
      exists F, U, τ. split; [exact K2|]. apply (Hv _ _ K3). left. auto.
    - intros v m v' m' Hv Hm Γ τ [K1 K2]. split; [exact (Hv _ _ K1)|exact (Hm _ K2)].
    - intros n t t' k k' Ht Hk Γ τ (τ1 & K1 & K2).
      eapply tl_bind; [exact (Ht _ _ K1)|]. intros [v m] [Hv Hm].
      exact (Hk v m _ _ (gv_one _ _ _ Hv) (gm_here _ _ Hm) _ _ K2).
    - exact (run_link _ _ gt link_ty gt_bot link_ty_ok).
    - intros n x Γ τ (τ1 & K1 & K2). cbn. split; [|exact (hM0 Γ no)].
      intros β B. exists τ1. split; [|exact (K2 β B)]. intros α [<-|[]]. exact K1.
    - intros n f f' a a' m m' Hf Ha Hm Γ τ (F & τ1 & τ2 & K1 & K2 & K3 & K4).
      cbn. unfold app. eapply tl_bind.
      + apply (h_ap sg κ (linkb n) Γ) with (F := F) (τ1 := τ1) (τ2 := τ2) (A := τ).
        * intros Φ σ1 m1 b Γ2 τ' H1 H2 H3.
          exact (proj1 (h_linkv sg κ n) Φ Γ Γ2 σ1 m1 b τ' H1 H2 H3).
        * apply (Hf _ _ K1). left. auto.
        * exact (Ha _ _ K2).
        * exact (Hm _ K3).
        * exact K4.
      + intros [v m1] H. destruct f; try exact H. apply tl_demand. exact H.
    - intros n v v' k k' Hv Hk Γ τ (ρ & K1 & K2). cbn.
      eapply tl_bind with (P := fun σ => ∀ β, In β ρ → hn sg κ Γ no [] σ β).
      { apply tl_oret. intros σ E β B. exact (h_to_nv sg κ _ _ _ _ β (Hv _ _ K1 β B) E). }
      intros σ Hσ. apply tl_demand. refine (Hk σ _ _ _ _ K2).
      intros Γ' ρ' [-> S] β B. apply Hσ, S, B.
    - intros n x e t t' k k' Ht Hk Γ τ (τ1 & K1 & K2). cbn.
      set (Φ := fun (i : nat) β => i = 1 ∧ In β τ1).
      eapply tl_bind with (P := lf sg κ Γ Φ τ1).
      { unfold killg. apply (tl_tmap sg (hs sg κ Γ Φ []) _ (lf sg κ Γ Φ τ1)); [| |auto].
        - intros s β. apply h_kill. intros i β' N [X _]. tauto.
        - apply (proj1 (h_linkv sg κ n) Φ Γ (put_fld x τ1 Γ)); [|apply hM0|].
          + apply h_bd; [intros β B; right; split; auto|].
            intros β B. simpl. intros α [<-|[]]. exact B.
          + intros j. exact (Ht j _ _ K1). }
      intros [v m] [Hv Hm]. cbv zeta.
      assert (∀ β, In β τ1 → hw sg κ Γ no [] (wvl_mu (su_vl (cl 1) 0 v)) β) as Hu.
      { intros β B. exists τ1. split; auto. intros β' B'.
        eapply h_close; [| | |exact (Hv β' B')]; [discriminate|intros q [_ X]; exact X|].
        intros i q X [Y _]. tauto. }
      refine (Hk _ _ _ _ _ _ _ _ K2).
      + intros Γ' τ' [-> S] β B. apply Hu, S, B.
      + apply gm_here. eapply h_plug; [|discriminate|exact Hu|exact Hm].
        intros i q X. exact X.
    - intros n v v' bs bs' Hv F Γ τ (D & K1 & K2).
      specialize (Hv _ _ K1 _ (or_introl eq_refl)). cbn.
      destruct v as [σ|s|x b σ|c vs|k]; try exact I.
      + apply tl_match. induction F as [|[[c n1] k] [[c' n'] k'] bs bs' [E K] _ IH];
          constructor;
          [|exact (IH (fun c n k τs X => K2 c n k τs (or_intror X)))].
        simpl in E, K. injection E as <- <-. unfold ok_br. cbn [fst snd].
        destruct (sg D c) as [τs|] eqn:Es.
        2:{ right. exists D. split; [exact Hv|]. intros τs X. congruence. }
        destruct (Nat.eq_dec (List.length τs) n1) as [<-|N].
        2:{ right. exists D. split; [exact Hv|]. intros τs' X. congruence. }
        left. refine (K _ _ _ _ _ (K2 c _ k' τs (or_introl eq_refl) Es eq_refl)).
        unfold fields. assert (∀ l i,
          (∀ j τ', nth_error l j = Some τ' → nth_error τs (i + j) = Some τ') →
          Forall2 gv (map (fun i => vl_sh (Dstr s c i)) (List.seq i (List.length l)))
            (map (one Γ) l)) as X.
        { induction l as [|τ' l IHl]; intros i Hl; simpl; constructor.
          - apply gv_one. intros β B. exists D, τs, τ'. specialize (Hl 0 τ' eq_refl).
            rewrite Nat.add_0_r in Hl. auto.
          - apply IHl. intros j τ1 N. rewrite Nat.add_succ_comm. apply Hl, N. }
        exact (X τs 0 (fun j τ' N => N)).
      + destruct Hv as (D' & τs & [= <-] & Es & Hl).
        induction F as [|[[c1 n1] k] [[c' n'] k'] bs bs' [E K] _ IH]; simpl; [exact I|].
        simpl in E, K. injection E as <- <-. rewrite of_len.
        destruct (String.eqb_spec c c1) as [->|]; simpl;
          [|exact (IH (fun c n k τs X => K2 c n k τs (or_intror X)))].
        destruct (Nat.eqb_spec (vlen vs) n1) as [N|]; simpl;
          [|exact (IH (fun c n k τs X => K2 c n k τs (or_intror X)))].
        refine (K _ _ _ _ _ (K2 c1 _ k' τs (or_introl eq_refl) Es _)).
        2:{ rewrite <- N. eapply h_len, Hl. }
        clear - Hl. revert τs Hl. induction vs as [|v vs IH] using vls_ind1;
          intros [|τ τs] H; simpl in *; try tauto; constructor.
        * apply gv_one, H.
        * apply IH, H.
    - intros n a m a' m' _ Hm Γ τ [K1 K2]. cbn. unfold dr.
      pose proof (h_look sg κ Γ no a m (Hm _ K1)) as K. destruct (look m a);
        cbn [bind]; [|apply tl_demand|exact I]; (split; [|exact (Hm _ K1)]);
        intros β B; apply K, K2, B.
    - intros n a a' v v' m m' _ Hv Hm Γ τ (K1 & K2 & K3). cbn.
      eapply tl_bind; [apply tl_any|]. intros v1 _.
      assert (lf sg κ Γ no τ (v, st_put m a v)) as K.
      { split; [exact (Hv _ _ K3)|]. split; [exact (Hm _ K1)|exact (Hv _ _ K2)]. }
      destruct (look m a); try apply tl_demand; exact K.
    - intros n Γ τ K. cbn. split.
      + intros β B. split; [exact (hM0 Γ no)|]. intros α [<-|[]]. auto.
      + split; [exact (hM0 Γ no)|]. intros α [].
  Qed.

  (** ** The typing rules *)
  (** The term [e] has the type [τ] in the interface [Γ]. *)
  Definition typed (Γ : ty) (e : tm) (τ : ty) : Prop := den_in types e Γ τ.
  (** The denotation has this type at each fuel. *)
  Theorem typed_ok Γ e τ n : typed Γ e τ → ht sg κ Γ (denote n e) τ.
  Proof. exact (denote_sound types gv ge gw gm gt types_ok e n Γ τ). Qed.

  (** The type itself, and a run in the unknown environment. *)
  Lemma one_refl Γ τ : one Γ τ Γ τ. Proof. split; [reflexivity|apply sub_refl]. Qed.
  Lemma run_refl Γ e (t : rel) τ : t Γ τ → run types (e0 types) (here Γ) e t Γ τ.
  Proof. intros H. exists Γ. split; [apply sub_refl|split; [reflexivity|exact H]]. Qed.
  (** A term with a type also has each smaller type. *)
  Definition down (t : rel) : Prop := ∀ Γ τ τ', t Γ τ → sub τ' τ → t Γ τ'.
  Lemma down_seq t k : (∀ Γ τ, down (k (one Γ τ) (here Γ))) → down (seq types t k).
  Proof.
    intros K Γ τ τ' (τ1 & H1 & H2) S. exists τ1. split; [exact H1|eapply K; eauto].
  Qed.
  Lemma down_run σ m e t : down t → down (run types σ m e t).
  Proof.
    intros K Γ τ τ' (Γ1 & H1 & H2 & H3) S. exists Γ1.
    split; [exact H1|split; [exact H2|eapply K; eauto]].
  Qed.
  Lemma down_ret v m : down v → down (ret types v m).
  Proof. intros K Γ τ τ' [H1 H2] S. split; [eapply K; eauto|exact H2]. Qed.
  Lemma t_sub e : down (fun Γ => typed Γ e).
  Proof.
    enough ((∀ e, down (den_in types e)) ∧
      (∀ es m k, (∀ vs m, down (k vs m)) → down (args_in types es m k)) ∧
      (∀ bs m c n k vs, In (c, n, k) (brs_in types bs m) → down (k vs))) as [H _]
      by apply H.
    clear e. apply tm_mutind; cbn [den_in args_in brs_in].
    - intros x Γ τ τ' (τ1 & H1 & H2) S. exists τ1.
      split; [exact H1|exact (sub_trans _ _ _ S H2)].
    - intros x e _. apply down_ret. intros Γ τ τ' H S α A. exact (H α (S α A)).
    - intros e1 _ e2 _. apply down_seq. intros G1 f. apply down_seq.
      intros G2 a Γ τ τ' (F & τ1 & τ2 & H1 & H2 & H3 & H4) S. exists F, τ1, τ2.
      repeat (split; [assumption|]). exact (sub_trans _ _ _ S H4).
    - intros e1 _ e2 IH. apply down_seq. intros G v Γ τ τ' (ρ & H1 & H2) S. exists ρ.
      split; [exact H1|exact (down_run _ _ e2 _ IH _ _ _ H2 S)].
    - apply down_ret. intros Γ τ τ' H S. cbn in *. subst τ.
      destruct τ' as [|α τ']; [reflexivity|destruct (S α (or_introl eq_refl))].
    - intros x e1 _ e2 _ Γ τ τ' (τ1 & H1 & ρ & H2 & ρ1 & H3 & H) S.
      exists τ1. split; [exact H1|]. exists ρ. split; [exact H2|]. exists ρ1.
      split; [exact H3|]. revert H S. apply down_ret.
      intros G t1 t2 (τ2 & ρ2 & K1 & K2 & K3) S. exists τ2, ρ2.
      split; [exact K1|split; [exact K2|exact (sub_trans _ _ _ S K3)]].
    - intros c es IH. apply IH. intros vs m. apply down_ret. intros Γ τ τ' H S α A.
      exact (H α (S α A)).
    - intros e _ bs IH. apply down_seq. intros G v Γ τ τ' (D & H1 & H2) S. exists D.
      split; [exact H1|]. intros c n k τs Hi E L.
      exact (IH _ c n k _ Hi _ _ _ (H2 c n k τs Hi E L) S).
    - intros e _. apply down_seq. intros v m. apply down_ret. intros Γ τ τ' H S α A.
      exact (H α (S α A)).
    - intros e _. apply down_seq. intros G v Γ τ τ' [H1 H2] S.
      split; [exact H1|exact (sub_trans _ _ _ S H2)].
    - intros e1 _ e2 _. apply down_seq. intros G1 a. apply down_seq.
      intros G2 v Γ τ τ' (H1 & H2 & H3 & H4) S.
      split; [exact H1|split; [exact H2|split; [exact H3|exact (sub_trans _ _ _ S H4)]]].
    - apply down_ret. intros Γ τ τ' H S α A. exact (H α (S α A)).
    - intros e _. apply down_seq. intros v m. apply down_ret. intros Γ τ τ' H S α A.
      exact (H α (S α A)).
    - intros Γ τ τ' H S α A. exact (H α (S α A)).
    - intros m k K. apply K.
    - intros e _ es IH m k K. apply down_seq. intros v m1. apply IH.
      intros vs m2. apply K.
    - intros m c n k vs [].
    - intros c xs e IH1 bs IH2 m c' n k vs [E|H]; [|exact (IH2 _ _ _ _ _ H)].
      injection E as <- <- <-. exact (down_run _ _ e _ IH1).
  Qed.
  (** The rules for a variable, for a function and for a call. *)
  Lemma t_var Γ x τ1 τ : In (fld x τ1) Γ → sub τ τ1 → typed Γ (Var x) τ.
  Proof. intros H S. exists τ1. auto. Qed.
  Lemma t_fn Γ x e τ : (∀ α, In α τ → ∃ F τ1 τ2, α = fn F τ1 τ2 ∧ F x ∧
    typed (put_fld x τ1 Γ) e τ2) → typed Γ (Fn x e) τ.
  Proof. intros H. split; [exact H|exact I]. Qed.
  Lemma t_app Γ e1 e2 F τ1 τ2 τ : typed Γ e1 [fn F τ1 τ2] → typed Γ e2 τ1 → sub τ τ2 →
    typed Γ (App e1 e2) τ.
  Proof.
    intros H1 H2 S. exists [fn F τ1 τ2]. split; [exact H1|]. exists τ1.
    split; [apply run_refl, H2|]. exists F, τ1, τ2.
    split; [apply one_refl|split; [apply one_refl|split; [reflexivity|exact S]]].
  Qed.
  (** The linking of 2 modules is the composition of 2 typings. *)
  Lemma t_link Γ e1 e2 ρ τ : typed Γ e1 ρ → typed ρ e2 τ → typed Γ (Link e1 e2) τ.
  Proof.
    intros H1 H2. exists ρ. split; [exact H1|]. exists ρ.
    split; [apply one_refl|]. exists ρ.
    split; [apply one_refl|split; [reflexivity|exact H2]].
  Qed.
  (** The rules for the empty module and for a binding. *)
  Lemma t_mt Γ : typed Γ Mt [].
  Proof. split; [reflexivity|exact I]. Qed.
  Lemma t_bind Γ x e1 e2 τ1 ρ τ : typed (put_fld x τ1 Γ) e1 τ1 →
    typed (put_fld x τ1 Γ) e2 ρ → sub τ (put_fld x τ1 ρ) → typed Γ (Bind x e1 e2) τ.
  Proof.
    intros H1 H2 S. exists τ1. split; [exact H1|]. exists ρ. split.
    - exists (put_fld x τ1 Γ). split; [|split; [reflexivity|exact H2]].
      exists τ1, Γ. split; [apply one_refl|split; apply sub_refl].
    - exists ρ. split; [apply one_refl|]. split; [|reflexivity].
      exists τ1, ρ. split; [apply one_refl|split; [apply one_refl|exact S]].
  Qed.
  (** The arguments of a constructor. *)
  Lemma t_args Γ es τs (k : list rel → (ty → Prop) → rel) τ : ∀ m : ty → Prop, m Γ →
    Forall2 (typed Γ) (tms_list es) τs →
    (∀ vs m, Forall2 (fun (v : rel) τ => v Γ τ) vs τs → m Γ → k vs m Γ τ) →
    args_in types es m k Γ τ.
  Proof.
    revert τs k. induction es as [|e es IH]; intros τs k m Hm F K; simpl in F;
      inversion F as [|? τ1 ? τs' H1 H2]; subst; cbn [args_in].
    - apply K; auto.
    - exists τ1. split; [exists Γ; split; [apply sub_refl|split; [exact Hm|exact H1]]|].
      apply (IH τs'); auto; [reflexivity|]. intros vs m2 F2 Hm2. apply K; auto.
      constructor; auto. apply one_refl.
  Qed.
  (** The rule for a constructor. *)
  Lemma t_cstr Γ c es D τs : sg D c = Some τs → Forall2 (typed Γ) (tms_list es) τs →
    typed Γ (Cstr c es) [data D].
  Proof.
    intros H F. apply (t_args Γ es τs); [exact I|exact F|]. intros vs m F2 Hm.
    split; [|exact Hm]. intros α [<-|[]]. eauto.
  Qed.
  (** The environment of a branch. *)
  Fixpoint put_flds (xs : list var) (τs : list ty) (Γ : ty) : ty :=
    match xs, τs with
    | x :: xs, τ :: τs => put_fld x τ (put_flds xs τs Γ) | _, _ => Γ
    end.
  (** The bindings of a branch give this environment. *)
  Lemma t_binds Γ xs : ∀ τs,
    binds types xs (map (one Γ) τs) (e0 types) Γ (put_flds xs τs Γ).
  Proof.
    induction xs as [|x xs IH]; intros [|τ τs]; simpl; try apply sub_refl.
    exists τ, (put_flds xs τs Γ). split; [apply one_refl|].
    split; [apply IH|apply sub_refl].
  Qed.
  (** The rule for a [case] has a condition only for the constructors of the type. *)
  Lemma t_case Γ e bs D τ : typed Γ e [data D] →
    (∀ c xs e' τs, In (c, xs, e') (brs_list bs) → sg D c = Some τs →
      List.length τs = List.length xs → typed (put_flds xs τs Γ) e' τ) →
    typed Γ (Case e bs) τ.
  Proof.
    intros H1 H2. exists [data D]. split; [exact H1|]. exists D.
    split; [apply one_refl|]. intros c n k τs Hi Es El.
    assert (∃ xs e', In (c, xs, e') (brs_list bs) ∧ n = List.length xs ∧
      k = fun vs => run types (binds types xs vs (e0 types)) (here Γ) e'
        (den_in types e')) as (xs & e' & Hi' & -> & ->).
    { clear - Hi. induction bs as [|c' xs e' bs IH]; simpl in *; [destruct Hi|].
      destruct Hi as [E|Hi]; [injection E as <- <- <-; eauto 6|].
      destruct (IH Hi) as (xs1 & e1 & K & K1). eauto. }
    exists (put_flds xs τs Γ). split; [apply t_binds|split; [reflexivity|]].
    exact (H2 c xs e' τs Hi' Es El).
  Qed.
  (** The rules for the cells. The argument of [Get] can have any type. *)
  Lemma t_ref Γ e : typed Γ e κ → typed Γ (Ref e) [adr].
  Proof.
    intros H. exists κ. split; [exact H|]. split; [intros α [<-|[]]; reflexivity|].
    split; [reflexivity|apply one_refl].
  Qed.
  Lemma t_get Γ e τ τ1 : typed Γ e τ1 → sub τ κ → typed Γ (Get e) τ.
  Proof. intros H S. exists τ1. split; [exact H|]. split; [reflexivity|exact S]. Qed.
  Lemma t_put Γ e1 e2 τ1 τ2 τ : typed Γ e1 τ1 → typed Γ e2 τ2 → sub κ τ2 → sub τ τ2 →
    typed Γ (Put e1 e2) τ.
  Proof.
    intros H1 H2 S1 S2. exists τ1. split; [exact H1|]. exists τ2.
    split; [apply run_refl, H2|].
    split; [reflexivity|split; (split; [reflexivity|assumption])].
  Qed.
  (** The rules for a choice and for the threads. *)
  Lemma t_flip Γ α : isbool sg α → typed Γ Flip [α].
  Proof. intros H. split; [|exact I]. intros β [<-|[]]. exact H. Qed.
  Lemma t_yield Γ α : isunit sg α → typed Γ Yield [α].
  Proof. intros H β [<-|[]]. exact H. Qed.
  Lemma t_fork Γ e F U τ : sg U "unit" = Some [] → typed Γ e [fn F [data U] τ] →
    typed Γ (Fork e) [data U].
  Proof.
    intros H1 H2. exists [fn F [data U] τ]. split; [exact H2|]. split.
    - intros α [<-|[]]. exists U, []. auto.
    - split; [reflexivity|]. exists F, U, τ. split; [exact H1|apply one_refl].
  Qed.

  (** ** The result of the interpreter *)
  (** The environment binds [x]. *)
  Fixpoint bound (x : var) (ρ : renv) : Prop :=
    match ρ with rnil => False | rcons y _ ρ => x = y ∨ bound x ρ end.
  (** The value has the property of the atom. The atom of a module says only that the
      field is bound. The atom of a function gives only the parameter names. *)
  Fixpoint rhas (r : rvl) (α : atm) : Prop :=
    match r, α with
    | r_exp ρ, fld x _ => bound x ρ
    | r_clos x _ _, fn Fs _ _ => Fs x
    | r_cstr c rs, data D => ∃ τs, sg D c = Some τs ∧ rhasl rs τs
    | r_ad _, adr => True
    | _, _ => False
    end
  with rhasl (rs : rvls) (τs : list ty) : Prop :=
    match rs, τs with
    | rvnil, [] => True
    | rvcons r rs, τ :: τs => (∀ α, In α τ → rhas r α) ∧ rhasl rs τs
    | _, _ => False
    end.
  (** An object of the domain and the value that it stands for have the same atoms. *)
  Lemma hv_rhas J Γ Φ : (∀ r v α, Rv J None v r → hv sg κ Γ Φ [] v α → rhas r α) ∧
    (∀ ρ σ x τ, Re J None σ ρ → hn sg κ Γ Φ [] σ (fld x τ) → bound x ρ) ∧
    (∀ w : rwvl, True) ∧
    (∀ rs vs τs, Rl J None vs rs → hl sg κ Γ Φ [] vs τs → rhasl rs τs).
  Proof.
    destruct (R_empty J) as (_ & Es & _).
    apply rvl_mutind; auto.
    - intros ρ IH v α R H. inversion R as [σ ? R'|s ? R'| | |]; subst;
        [|destruct (Es _ _ R')]. simpl in H.
      assert (∃ x τ, α = fld x τ) as (x & τ & ->).
      { inversion R' as [|s ? R1|x w w' σ' ρ' R1 R2]; subst; simpl in H;
          [destruct H|destruct (Es _ _ R1)|].
        destruct H as [(τ & -> & _)|[(y & τ & -> & _) _]]; eauto. }
      exact (IH _ _ _ R' H).
    - intros x e ρ _ v α R H. inversion R as [|s ? R'|? ? ? ? R'| |]; subst;
        [destruct (Es _ _ R')|].
      destruct H as (F & τ1 & τ2 & ρ1 & -> & HF & _). exact HF.
    - intros c rs IH v α R H. inversion R as [|s ? R'| |? ? ? R'|]; subst;
        [destruct (Es _ _ R')|].
      destruct H as (D & τs & -> & E & Hl). simpl. eauto.
    - intros k v α R H. inversion R as [|s ? R'| | |]; subst; [destruct (Es _ _ R')|].
      simpl in H. subst α. exact I.
    - intros σ x τ R H. inversion R as [|s ? R1|]; subst; [destruct H|].
      destruct (Es _ _ R1).
    - intros y w _ ρ IH σ x τ R H. inversion R as [|s ? R1|? w' ? σ' ? R1 R2]; subst;
        [destruct (Es _ _ R1)|]. simpl in H |- *.
      destruct H as [(τ' & [= <- <-] & _)|[_ H]]; [left; auto|right; eauto].
    - intros vs τs R H. inversion R; subst. destruct τs; [exact I|destruct H].
    - intros r IH1 rs IH2 vs τs R H. inversion R as [|v vs' ? ? R1 R2]; subst.
      destruct τs as [|τ τs]; [destruct H|]. destruct H as [H1 H2]. simpl. eauto.
  Qed.

  (** The type of an open term describes its result in each environment that has the
      types of the interface. *)
  Theorem typed_result Γ e τ σ m ρ μ k r μ' : typed Γ e τ → means None σ m ρ μ →
    hns sg κ [] no σ Γ → hm sg κ [] no [] m → ev k e ρ μ = Some (Done r μ') →
    ∀ α, In α τ → rhas r α.
  Proof.
    intros T M H1 H2 E α A.
    destruct (eval_shows (fun e => e) ge gm gt (eval types) (eval_ok types gv ge gw gm gt
      types_ok) None σ m ρ μ (one [] Γ) (here []) k e (Done r μ') I M) as (t & G & J & F);
      [intros ? ? [-> S] β B; apply H1, S, B|intros ? ->; exact H2|exact E|].
    apply wp_empty in F as [([v m1] & -> & [L _])|(? & ? & ? & _ & _ & _ & [])].
    assert (eval types e (one [] Γ) (here []) [] τ) as K.
    { exists Γ. split; [apply one_refl|split; [reflexivity|exact T]]. }
    destruct (G _ _ K) as [K1 _]. exact (proj1 (hv_rhas J [] no) r v α L (K1 α A)).
  Qed.
  (** The result of a closed term in the empty state. *)
  Corollary typed_closed e τ k ω r μ : typed [] e τ →
    ev k e rnil (mk [] 0 ω [] None) = Some (Done r μ) → ∀ α, In α τ → rhas r α.
  Proof.
    intros T. apply (typed_result [] e τ nv_mt (st_mt ω)); auto.
    - exists 0. split; constructor.
    - intros β [].
    - exact I.
  Qed.
  (** The method of interfaces. The client [e2] has 1 analysis for the interface [I]. The
      result holds for each module [e1] that has the types of [I]. *)
  Corollary interface e1 e2 I τ k ω r μ : typed [] e1 I → typed I e2 τ →
    ev k (Link e1 e2) rnil (mk [] 0 ω [] None) = Some (Done r μ) →
    ∀ α, In α τ → rhas r α.
  Proof. intros H1 H2. apply typed_closed, (t_link [] e1 e2 I τ H1 H2). Qed.
End analysis.
