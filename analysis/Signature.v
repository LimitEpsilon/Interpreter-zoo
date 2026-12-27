(** * The signature of the semantic operations

    This file writes the denotation over a signature of semantic operations. An
    instance of the signature gives a semantics. The shadow semantics is 1
    instance, and an analysis is another instance.

    ** Main definitions

    - [sig]: an instance of the signature.
    - [den_in S e]: the denotation of the term [e] in the instance [S].
    - [free n]: the free instance, that is the shadow semantics at the fuel [n].

    ** Main results

    - [free_denote]: the denotation in the free instance is [denote] of
      [Semantics.v].

    ** Notes

    - [den_in] is a structural recursion on the term. So an analysis reads only the
      term, and all fixed points are inside its operations.
    - The free instance needs the denotation of a subterm at each fuel. So it uses the
      subterm, and it ignores the denotation at 1 fuel. An analysis uses this
      denotation, for example as the summary in an abstract closure.
    - An instance has no operation on anchors. [knot] hides them. *)
From Stdlib Require Import Utf8 String Arith List.
From State Require Import Syntax Domain Semantics.
Import ListNotations.

(** An instance of the signature has 5 types and 1 function for each semantic
    operation. An operation on a subterm gets the subterm and its denotation.

    - The types are the values [V], the environments [E], the entries [W], the
      states [M] and the traces [T].
    - [e0], [m0]: the unknown environment and the unknown state.
    - [emp], [bd]: the empty environment, and an environment with 1 more entry.
    - [ent], [md]: a value as an entry, and an environment as a module.
    - [clos], [con]: a closure in the unknown environment, and a constructor value.
    - [addr], [alloc]: the address of the next cell, and the state after this
      allocation.
    - [coin], [toss]: the next answer of the oracle, and the state after it.
    - [spawn]: the state after the start of a thread.
    - [ret], [seq]: a leaf, and the continuation of each leaf.
    - [run]: run a subterm in an environment and a state.
    - [rd], [ap]: the read of a free variable, and the application.
    - [enter]: use a value as an environment.
    - [knot]: the recursive entry for a right side, and the state after it.
    - [sw]: the selection of a branch. A branch gets the values of the fields.
    - [get], [put], [yld]: the read of a cell, the write of a cell, and the yield. *)
Record sig := {
  V : Type; E : Type; W : Type; M : Type; T : Type;
  e0 : E; m0 : M; emp : E; bd : var → W → E → E; ent : V → W; md : E → V;
  clos : var → tm → T → V; con : cstr → list V → V;
  addr : M → V; alloc : M → V → M; coin : M → V; toss : M → M; spawn : M → V → M;
  ret : V → M → T; seq : T → (V → M → T) → T; run : E → M → tm → T → T;
  rd : var → T; ap : V → V → M → T; enter : V → (E → T) → T;
  knot : var → tm → T → (W → M → T) → T;
  sw : V → list (cstr * nat * (list V → T)) → T;
  get : V → M → T; put : V → V → M → T; yld : T }.

(** ** The denotation in an instance *)

Section denote.
  Context (S : sig).
  (** Bind the pattern variables [xs] to the values [vs]. *)
  Fixpoint binds (xs : list var) (vs : list (V S)) (σ : E S) : E S :=
    match xs, vs with
    | x :: xs, v :: vs => bd S x (ent S v) (binds xs vs σ) | _, _ => σ
    end.
  (** The denotation of a term, of a list of terms and of a list of branches. *)
  Fixpoint den_in (e : tm) : T S :=
    match e with
    | Var x => rd S x
    | Fn x e => ret S (clos S x e (den_in e)) (m0 S)
    | App e1 e2 => seq S (den_in e1) (fun f m1 =>
        seq S (run S (e0 S) m1 e2 (den_in e2)) (fun a m2 => ap S f a m2))
    | Link e1 e2 => seq S (den_in e1) (fun v m1 =>
        enter S v (fun σ => run S σ m1 e2 (den_in e2)))
    | Mt => ret S (md S (emp S)) (m0 S)
    | Bind x e1 e2 => knot S x e1 (den_in e1) (fun w m1 =>
        seq S (run S (bd S x w (e0 S)) m1 e2 (den_in e2)) (fun v2 m2 =>
          enter S v2 (fun σ => ret S (md S (bd S x w σ)) m2)))
    | Cstr c es => args_in es (m0 S) (fun vs m => ret S (con S c vs) m)
    | Case e bs => seq S (den_in e) (fun v m => sw S v (brs_in bs m))
    | Ref e => seq S (den_in e) (fun v m => ret S (addr S m) (alloc S m v))
    | Get e => seq S (den_in e) (get S)
    | Put e1 e2 => seq S (den_in e1) (fun a m1 =>
        seq S (run S (e0 S) m1 e2 (den_in e2)) (fun v m2 => put S a v m2))
    | Flip => ret S (coin S (m0 S)) (toss S (m0 S))
    | Fork e => seq S (den_in e) (fun v m => ret S (con S "unit"%string []) (spawn S m v))
    | Yield => yld S
    end
  with args_in (es : tms) (m : M S) (k : list (V S) → M S → T S) : T S :=
    match es with
    | tnil => k [] m
    | tcons e es => seq S (run S (e0 S) m e (den_in e)) (fun v m1 =>
        args_in es m1 (fun vs m2 => k (v :: vs) m2))
    end
  with brs_in (bs : branches) (m : M S) : list (cstr * nat * (list (V S) → T S)) :=
    match bs with
    | brnil => []
    | brcons c xs e bs =>
      (c, List.length xs, fun vs => run S (binds xs vs (e0 S)) m e (den_in e))
        :: brs_in bs m
    end.
End denote.

(** ** The free instance *)

(** The 2 forms of a list of values. *)
Fixpoint vls_of (vs : list vl) : vls :=
  match vs with [] => vnil | v :: vs => vcons v (vls_of vs) end.
Fixpoint of_vls (vs : vls) : list vl :=
  match vs with vnil => [] | vcons v vs => v :: of_vls vs end.

(** Select the branch with the constructor name [c]. *)
Fixpoint pick_br {A} (c : cstr) (vs : list vl)
  (bs : list (cstr * nat * (list vl → trace A))) : trace A :=
  match bs with
  | [] => Bot
  | (c', n, k) :: bs =>
    if String.eqb c c' && Nat.eqb (List.length vs) n then k vs else pick_br c vs bs
  end%bool.
(** The fields of the shadow [s], as shadows. *)
Definition fields (s : shdw) (c : cstr) (n : nat) : list vl :=
  map (fun i => vl_sh (Dstr s c i)) (List.seq 0 n).

(** The free instance at the fuel [n]. The equations are those of [denote]. *)
Definition free (n : nat) : sig := {|
  V := vl; E := nv; W := wvl; M := st; T := trace (vl * st);
  e0 := E0; m0 := M0; emp := nv_mt; bd := nv_bd; ent := wvl_v; md := vl_exp;
  clos x e _ := vl_clos x (den e) E0;
  con c vs := vl_cstr c (vls_of vs);
  addr m := new_at m 0; coin m := pick_at m 0;
  alloc := st_ref; toss := st_flip; spawn := st_fork;
  ret v m := Ret (v, m);
  seq t k := let* (v, m) := t in k v m;
  run σ m e _ := linkb n σ m (den e);
  rd x := demand (vl_sh (Read (Ans Init) x)) (Ret (vl_sh (Read (Ans Init) x), M0));
  ap f a m := app n f a m;
  enter v k := let* σ := oret (to_nv v) in demand (vl_exp σ) (k σ);
  knot x e _ k :=
    let* (v, m) := killg 1 (linkb n (nv_bd x (wvl_an (F 1)) E0) M0 (den e)) in
    let u := wvl_mu (su_vl (cl 1) 0 v) in k u (su_st (nm (sub 1 u)) 0 m);
  sw v bs :=
    match v with
    | vl_cstr c vs => pick_br c (of_vls vs) bs
    | vl_sh s => Match s (map (fun '(c, i, k) => ((c, i), k (fields s c i))) bs)
    | _ => Bot
    end;
  get a m := let* v := dr m a in
    match look m a with Wait _ => demand v (Ret (v, m)) | _ => Ret (v, m) end;
  put a v m := let* v' := dr m a in
    match look m a with
    | Wait _ => demand v' (Ret (v, st_put m a v)) | _ => Ret (v, st_put m a v)
    end;
  yld := demand (vl_sh (Ans (Others M0))) (Ret (answer (Others M0))) |}.

(** ** The free instance is the denotation *)

(** The laws of [bind] that the proof uses. *)
Lemma bind_assoc {G S A B C} (t : tree G S A) (k : A → tree G S B) (h : B → tree G S C) :
  bind (bind t k) h = bind t (fun a => bind (k a) h).
Proof.
  revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto.
  - f_equal. apply IH.
  - f_equal. rewrite map_map. induction bs as [|[p t] bs IHb]; simpl; auto.
    rewrite IH. f_equal. apply IHb.
Qed.
Lemma bind_ext {G S A B} (t : tree G S A) (k h : A → tree G S B) : (∀ a, k a = h a) →
  bind t k = bind t h.
Proof.
  intros K. revert t. fix IH 1. intros [|a|u t|s bs]; simpl; auto.
  - f_equal. apply IH.
  - f_equal. induction bs as [|[p t] bs IHb]; simpl; auto. rewrite IH. f_equal. apply IHb.
Qed.

(** The facts about the 2 forms of a list. *)
Lemma of_len vs : List.length (of_vls vs) = vlen vs.
Proof. induction vs; simpl; auto. Qed.
Lemma vls_of_of vs : vls_of (of_vls vs) = vs.
Proof. induction vs; simpl; congruence. Qed.
(** The pattern variables of a known value and of a shadow. *)
Lemma binds_V n xs vs σ : binds (free n) xs (of_vls vs) σ = bindV xs vs σ.
Proof.
  revert vs. induction xs as [|x xs IH]; intros [|v vs]; simpl; auto. now rewrite IH.
Qed.
Lemma binds_D n xs s c i σ :
  binds (free n) xs (map (fun i => vl_sh (Dstr s c i)) (List.seq i (List.length xs))) σ =
  bindD xs s c i σ.
Proof. revert i. induction xs as [|x xs IH]; intros i; simpl; auto. now rewrite IH. Qed.

(** The denotation in the free instance is the shadow semantics. *)
Theorem free_denote n :
  (∀ e, den_in (free n) e = denote n e) ∧
  (∀ es m k, args_in (free n) es m k =
    (let* (vs, m) := denote_list n es m in k (of_vls vs) m)) ∧
  (∀ bs m,
    (∀ s, map (fun '(c, i, k) => ((c, i), k (fields s c i))) (brs_in (free n) bs m) =
      denote_brs n s m bs) ∧
    ∀ c vs, pick_br c (of_vls vs) (brs_in (free n) bs m) = denote_sel n c vs m bs).
Proof.
  assert (∀ A (t : trace (vl * st)) (k h : vl → st → trace A), (∀ v m, k v m = h v m) →
    (let* (v, m) := t in k v m) = let* (v, m) := t in h v m) as X.
  { intros. apply bind_ext. intros []. auto. }
  apply tm_mutind.
  - auto.
  - auto.
  - intros e1 H1 e2 H2. simpl. rewrite H1. auto.
  - intros e1 H1 e2 H2. simpl. rewrite H1. apply X. intros v m. destruct (to_nv v); auto.
  - auto.
  - intros x e1 H1 e2 H2. simpl. apply X. intros v m. apply X. intros v2 m2.
    destruct (to_nv v2); auto.
  - intros c es H. simpl. rewrite H. apply bind_ext. intros [vs m]. simpl.
    now rewrite vls_of_of.
  - intros e H bs Hb. simpl. rewrite H. apply X. intros v m. destruct (Hb m) as [A1 A2].
    destruct v; auto. now rewrite A1.
  - intros e H. simpl. rewrite H. auto.
  - intros e H. simpl. rewrite H. auto.
  - intros e1 H1 e2 H2. simpl. rewrite H1. auto.
  - auto.
  - intros e H. simpl. rewrite H. auto.
  - auto.
  - auto.
  - intros e H es Hs m k. simpl. rewrite bind_assoc. apply bind_ext. intros [v m1].
    rewrite Hs, bind_assoc. apply bind_ext. intros [vs m2]. auto.
  - simpl. auto.
  - intros c xs e H bs Hb m. destruct (Hb m) as [A1 A2]. split.
    + intros s. simpl. rewrite A1. unfold fields. now rewrite binds_D.
    + intros c' vs. simpl. now rewrite of_len, A2, binds_V.
Qed.
