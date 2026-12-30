(** * Semantic domain

    This file defines the values, the shadows, the states and the traces of
    the semantics. A denotation has 2 unknowns, that is an environment and a
    state. The unknown computation [Init] gives them together.

    ** Main definitions

    - [tree]: traces, as a type with parameters for the guards, the
      scrutinees and the leaves.
    - [comp]: unknown computations. Each gives a value and a state.
    - [shdw]: shadows, that is unknown values.
    - [nv], [wvl], [vl]: environments, weak values and values.
    - [st]: states. A state is a history of operations on a start state.
    - [su_vl]: replace the anchors of a value with a function.
    - [read]: read a variable of an environment.
    - [new_at], [pick_at], [look]: the 3 questions that a term can ask about a
      state.
    - [resume]: the value and the state after a yield.
    - [cut]: run a trace up to the end of its turn. The computation [Turn c] marks this
      operation on an unknown computation.

    ** Notes

    - Addresses. The address of an allocation is a function of the state, that
      is [New c k] after an unknown computation [c]. Thus linking computes
      each address, and it renames no address.
    - Aliases. A read of a cell compares 2 addresses. When the answer is not
      known, the shadow [Deref m a] keeps the state [m]. Thus the traces need
      no branch node for addresses.
    - Choices. The answer of a choice is also a function of the state. Thus 2
      copies of 1 shadow always get the same answer.
    - Threads. A state records the threads that start. The computation
      [Others m] is the run of the other threads from the state [m]. The state
      [st_next m m1] has the state [m1] for the next yield.
    - Turns. The run of an unknown computation [c] has 2 possible outcomes. It is done,
      or it stops at a yield. [Ans c] and [st_ans c] name the parts of the first outcome.
      [Ans (Turn c)] tells which outcome occurs, and [st_ans (Turn c)] is the state of the
      stop.
    - Anchors. A weak value [wvl_mu v] binds the index [B 0] in [v]. The name
      0 is the dead anchor. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax.

(** ** Trees *)

(** A trace. [Bot] gives no information. [Ret a] is a leaf. Linking must
    resolve [u] before the rest of [Guard u t] counts. [Match s bs] has 1 trace
    for each branch of a match on [s]. *)
Inductive tree (G S A : Type) :=
  | Bot
  | Ret (a : A)
  | Guard (u : G) (t : tree G S A)
  | Match (s : S) (bs : list (cstr * nat * tree G S A)).
Arguments Bot {G S A}. Arguments Ret {G S A}. Arguments Guard {G S A}.
Arguments Match {G S A}.

(** The branches of a branch node, each with a constructor name and its number
    of fields. *)
Notation brs G S A := (list (cstr * nat * tree G S A)).

(** The induction on traces and on lists of branches together. *)
Lemma tree_mutind {G S A} (P : tree G S A → Prop) (Q : brs G S A → Prop)
  (HBot : P Bot) (HRet : ∀ a, P (Ret a)) (HGuard : ∀ u t, P t → P (Guard u t))
    (HMatch : ∀ s bs, Q bs → P (Match s bs))
  (Hnil : Q nil) (Hcons : ∀ c n t bs, P t → Q bs → Q ((c, n, t) :: bs)%list) :
    (∀ t, P t) ∧ (∀ bs, Q bs).
Proof.
  assert (∀ t, P t) as H.
  { fix IH 1. intros [|a|u t|s bs]; [exact HBot|apply HRet|apply HGuard, IH|].
  apply HMatch.
    induction bs as [|[[c n] t] bs IHbs]; [exact Hnil|].
    apply Hcons; [apply IH|exact IHbs]. }
  split; [exact H|]. induction bs as [|[[c n] t] bs IHbs]; auto.
Qed.

(** Continue each leaf of a trace with [k]. *)
Fixpoint bind {G S A B} (t : tree G S A) (k : A → tree G S B) : tree G S B :=
  match t with
  | Bot => Bot | Ret a => k a | Guard u t => Guard u (bind t k)
  | Match s bs => Match s (map (fun b => (fst b, bind (snd b) k)) bs)
  end.

(** Apply [g] to the guards, [gs] to the scrutinees and [h] to the leaves. *)
Fixpoint tmap {G S A B} (g : G → G) (gs : S → S) (h : A → B) (t : tree G S A) : tree G S
  B :=
  match t with
  | Bot => Bot | Ret a => Ret (h a) | Guard u t => Guard (g u) (tmap g gs h t)
  | Match s bs => Match (gs s) (map (fun b => (fst b, tmap g gs h (snd b))) bs)
  end.

(** [let* p := t in u] continues each leaf [p] of [t] with [u]. *)
Notation "'let*' p ':=' t 'in' u" :=
  (bind t (fun p => u)) (at level 200, p pattern, t at level 200, u at level 200).

(** A leaf when a value exists, and [Bot] when no value exists. *)
Definition oret {G S A} (o : option A) : tree G S A :=
  match o with Some a => Ret a | None => Bot end.

(** ** The domain *)

(** The name of a free anchor. *)
Definition loc := nat.

(** Anchors. [B i] is an index, and [F ℓ] is a name. *)
Inductive anc := B (i : nat) | F (ℓ : loc).

(** The semantic domain. The types are these:

    - [comp]: an unknown computation. It is the unknown start [Init], or the
      call of the shadow [s] at the argument [v] in the state [m]. [Turn c] is
      the run of [c] up to its end or to its first yield without an answer.
    - [shdw]: a shadow, that is an unknown value. [Ans c] is the value of [c].
      [Read s x] reads [x] from the module [s]. [Dstr s c i] is field [i] of
      [s]. [Deref m a] is the value of the cell [a] in [m]. [New c k] is the
      address of allocation number [k] after [c]. [Pick c k] is the answer of
      choice number [k] after [c].
    - [nv]: an environment. It is a list of entries that ends with the empty
      environment or with the module that a shadow gives.
    - [wvl]: a weak value, that is a value, a recursive value or an anchor.
    - [vl]: a value. It is a module, a shadow, a closure, a constructor value
      or an address.
    - [vls]: a list of values.
    - [st]: a state. [st_mt ω] is the empty store with the oracle [ω].
      [st_ans c] is the state after [c]. [st_ref m v] adds a cell with the
      value [v]. [st_put m a v] writes [v] to [a]. [st_flip m] makes 1 choice. *)
Inductive comp :=
  | Init | Call (s : shdw) (v : vl) (m : st) | Others (m : st) | Turn (c : comp)
with shdw :=
  | Ans (c : comp) | Read (s : shdw) (x : var) | Dstr (s : shdw) (c : cstr) (i : nat)
  | Deref (m : st) (a : vl) | New (c : comp) (k : nat) | Pick (c : comp) (k : nat)
with nv :=
  | nv_mt | nv_sh (s : shdw) | nv_bd (x : var) (w : wvl) (σ : nv)
with wvl :=
  | wvl_v (v : vl) | wvl_mu (v : vl) | wvl_an (a : anc)
with vl :=
  | vl_exp (σ : nv) | vl_sh (s : shdw)
  | vl_clos (x : var) (b : nat → tree vl shdw (vl * st)) (σ : nv)
  | vl_cstr (c : cstr) (vs : vls) | vl_ad (k : nat)
with vls :=
  | vnil | vcons (v : vl) (vs : vls)
with st :=
  | st_mt (ω : nat → bool) | st_ans (c : comp) | st_ref (m : st) (v : vl)
  | st_put (m : st) (a v : vl) | st_flip (m : st)
  | st_fork (m : st) (v : vl) | st_next (m m1 : st).

(** The traces of the semantics. A guard holds a value, and a scrutinee is a
    shadow. *)
Notation trace := (tree vl shdw).

(** The body of a closure, that is 1 trace for each fuel. A leaf holds a value
    and a state. *)
Definition body := nat → trace (vl * st).

Scheme comp_ind' := Induction for comp Sort Prop
  with shdw_ind' := Induction for shdw Sort Prop
  with nv_ind' := Induction for nv Sort Prop with wvl_ind' := Induction for wvl Sort Prop
  with vl_ind' := Induction for vl Sort Prop with vls_ind' := Induction for vls Sort Prop
  with st_ind' := Induction for st Sort Prop.
Combined Scheme dom_mutind from comp_ind', shdw_ind', nv_ind', wvl_ind', vl_ind',
  vls_ind', st_ind'.

(** ** Operations on anchors *)

(** Replace each anchor [a] under [k] recursive values by [g k a]. All
    operations on anchors are instances of this function. *)
Fixpoint su_comp (g : nat → anc → wvl) (k : nat) (c : comp) : comp :=
  match c with
  | Init => Init | Call s v m => Call (su_shdw g k s) (su_vl g k v) (su_st g k m)
  | Others m => Others (su_st g k m) | Turn c => Turn (su_comp g k c)
  end
with su_shdw g k s :=
  match s with
  | Ans c => Ans (su_comp g k c) | Read s x => Read (su_shdw g k s) x
  | Dstr s c i => Dstr (su_shdw g k s) c i
  | Deref m a => Deref (su_st g k m) (su_vl g k a) | New c i => New (su_comp g k c) i
  | Pick c i => Pick (su_comp g k c) i
  end
with su_nv g k σ :=
  match σ with
  | nv_mt => nv_mt | nv_sh s => nv_sh (su_shdw g k s)
  | nv_bd x w σ => nv_bd x (su_wvl g k w) (su_nv g k σ)
  end
with su_wvl g k w :=
  match w with
  | wvl_v v => wvl_v (su_vl g k v) | wvl_mu v => wvl_mu (su_vl g (S k) v)
  | wvl_an a => g k a
  end
with su_vl g k v :=
  match v with
  | vl_exp σ => vl_exp (su_nv g k σ) | vl_sh s => vl_sh (su_shdw g k s)
  | vl_clos x b σ => vl_clos x b (su_nv g k σ)
  | vl_cstr c vs => vl_cstr c (su_vls g k vs) | vl_ad i => vl_ad i
  end
with su_vls g k vs :=
  match vs with
  | vnil => vnil | vcons v vs => vcons (su_vl g k v) (su_vls g k vs)
  end
with su_st g k m :=
  match m with
  | st_mt ω => st_mt ω | st_ans c => st_ans (su_comp g k c)
  | st_ref m v => st_ref (su_st g k m) (su_vl g k v)
  | st_put m a v => st_put (su_st g k m) (su_vl g k a) (su_vl g k v)
  | st_flip m => st_flip (su_st g k m)
  | st_fork m v => st_fork (su_st g k m) (su_vl g k v)
  | st_next m m1 => st_next (su_st g k m) (su_st g k m1)
  end.

(** Open: the index of the outer recursive value becomes the name [ℓ]. *)
Definition op (ℓ : loc) (k : nat) (a : anc) : wvl :=
  match a with
  | B i => if Nat.eqb i k then wvl_an (F ℓ) else wvl_an a | F _ => wvl_an a
  end.

(** Close: the name [ℓ] becomes the index of the outer recursive value. *)
Definition cl (ℓ : loc) (k : nat) (a : anc) : wvl :=
  match a with
  | F ℓ' => if Nat.eqb ℓ' ℓ then wvl_an (B k) else wvl_an a | B _ => wvl_an a
  end.

(** Replace each name with [h]. *)
Definition nm (h : loc → wvl) (_ : nat) (a : anc) : wvl :=
  match a with
  | F ℓ => h ℓ | B _ => wvl_an a
  end.

(** Replace the index of the outer recursive value by the recursive value [u]. *)
Definition un (u : vl) (k : nat) (a : anc) : wvl :=
  match a with B i => if Nat.eqb i k then wvl_mu u else wvl_an a | F _ => wvl_an a end.

(** The renaming [ξ], as a function for [nm]. *)
Definition rn (ξ : loc → loc) (ℓ : loc) : wvl := wvl_an (F (ξ ℓ)).

(** Replace the name [ℓ] by the weak value [w]. *)
Definition sub (ℓ : loc) (w : wvl) (ℓ' : loc) : wvl := if Nat.eqb ℓ' ℓ then
  w else wvl_an (F ℓ').

(** Kill the name [ℓ], that is rename it to the dead anchor 0. *)
Definition kap (ℓ ℓ' : loc) : loc := if Nat.eqb ℓ' ℓ then 0 else ℓ'.

(** The unrolling of the recursive value with the body [v]. *)
Definition unroll (v : vl) : vl := su_vl (un v) 0 v.

(** The largest name of a value. *)
Fixpoint sup_comp (c : comp) : nat :=
  match c with
  | Init => 0 | Call s v m => Nat.max (sup_shdw s) (Nat.max (sup_vl v) (sup_st m))
  | Others m => sup_st m | Turn c => sup_comp c
  end
with sup_shdw s :=
  match s with
  | Ans c => sup_comp c | Read s _ => sup_shdw s | Dstr s _ _ => sup_shdw s
  | Deref m a => Nat.max (sup_st m) (sup_vl a) | New c _ => sup_comp c
  | Pick c _ => sup_comp c
  end
with sup_nv σ :=
  match σ with
  | nv_mt => 0 | nv_sh s => sup_shdw s | nv_bd _ w σ => Nat.max (sup_wvl w) (sup_nv σ)
  end
with sup_wvl w :=
  match w with
  | wvl_v v => sup_vl v | wvl_mu v => sup_vl v
  | wvl_an a => match a with F ℓ => ℓ | B _ => 0 end
  end
with sup_vl v :=
  match v with
  | vl_exp σ => sup_nv σ | vl_sh s => sup_shdw s | vl_clos _ _ σ => sup_nv σ
  | vl_cstr _ vs => sup_vls vs | vl_ad _ => 0
  end
with sup_vls vs :=
  match vs with
  | vnil => 0 | vcons v vs => Nat.max (sup_vl v) (sup_vls vs)
  end
with sup_st m :=
  match m with
  | st_mt _ => 0 | st_ans c => sup_comp c | st_ref m v => Nat.max (sup_st m) (sup_vl v)
  | st_put m a v => Nat.max (sup_st m) (Nat.max (sup_vl a) (sup_vl v))
  | st_flip m => sup_st m | st_fork m v => Nat.max (sup_st m) (sup_vl v)
  | st_next m m1 => Nat.max (sup_st m) (sup_st m1)
  end.

(** A name that is fresh for an environment, a state and a value. It is never
    the dead anchor. *)
Definition fresh (σ : nv) (m : st) (v : vl) : loc :=
  S (Nat.max (sup_nv σ) (Nat.max (sup_st m) (sup_vl v))).

(** ** Environments *)

(** The value of a weak value. An anchor gives no value. *)
Definition force (w : wvl) : option vl :=
  match w with wvl_v v => Some v | wvl_mu v => Some (unroll v) | wvl_an _ => None end.

(** The value of the variable [x]. A module that a shadow gives makes a read
    shadow. *)
Fixpoint read (x : var) (σ : nv) : option vl :=
  match σ with
  | nv_mt => None | nv_sh s => Some (vl_sh (Read s x))
  | nv_bd y w σ => if String.eqb x y then force w else read x σ
  end.

(** Field number [i] of a list of values. *)
Fixpoint vnth (i : nat) (vs : vls) {struct vs} : option vl :=
  match vs with
  | vnil => None | vcons v vs => match i with 0 => Some v | S i => vnth i vs end
  end.

(** The length of a list of values. *)
Fixpoint vlen (vs : vls) : nat := match vs with vnil => 0 | vcons _ vs => S (vlen vs) end.

(** Bind the pattern variables [xs] to the fields [vs]. *)
Fixpoint bindV (xs : list var) (vs : vls) (σ : nv) : nv :=
  match xs, vs with
  | x :: xs, vcons v vs => nv_bd x (wvl_v v) (bindV xs vs σ) | _, _ => σ
  end.

(** Bind the pattern variables [xs] to the fields of the shadow [s], from field
    [i]. *)
Fixpoint bindD (xs : list var) (s : shdw) (c : cstr) (i : nat) (σ : nv) : nv :=
  match xs with
  | nil => σ | x :: xs => nv_bd x (wvl_v (vl_sh (Dstr s c i))) (bindD xs s c (S i) σ)
  end.

(** The environment of a module. A shadow gives the environment that it stands
    for. *)
Definition to_nv (v : vl) : option nv :=
  match v with vl_exp σ => Some σ | vl_sh s => Some (nv_sh s) | _ => None end.

(** ** States *)

(** Equality of the syntax. It is [false] on closures and on entries, because a
    body is a function. The answer [true] is always correct. The answer [false]
    says nothing. *)
Fixpoint same_comp (c c' : comp) : bool :=
  match c, c' with
  | Init, Init => true
  | Call s v m, Call s' v' m' => same_shdw s s' && (same_vl v v' && same_st m m')
  | Others m, Others m' => same_st m m' | Turn c, Turn c' => same_comp c c'
  | _, _ => false
  end
with same_shdw s s' :=
  match s, s' with
  | Ans c, Ans c' => same_comp c c'
  | Read s x, Read s' x' => same_shdw s s' && String.eqb x x'
  | Dstr s c i, Dstr s' c' i' => same_shdw s s' && (String.eqb c c' && Nat.eqb i i')
  | Deref m a, Deref m' a' => same_st m m' && same_vl a a'
  | New c k, New c' k' => same_comp c c' && Nat.eqb k k'
  | Pick c k, Pick c' k' => same_comp c c' && Nat.eqb k k' | _, _ => false
  end
with same_nv σ σ' :=
  match σ, σ' with
  | nv_mt, nv_mt => true | nv_sh s, nv_sh s' => same_shdw s s' | _, _ => false
  end
with same_vl v v' :=
  match v, v' with
  | vl_exp σ, vl_exp σ' => same_nv σ σ' | vl_sh s, vl_sh s' => same_shdw s s'
  | vl_cstr c vs, vl_cstr c' vs' => String.eqb c c' && same_vls vs vs'
  | vl_ad k, vl_ad k' => Nat.eqb k k' | _, _ => false
  end
with same_vls vs vs' :=
  match vs, vs' with
  | vnil, vnil => true | vcons v vs, vcons v' vs' => same_vl v v' && same_vls vs vs'
  | _, _ => false
  end
with same_st m m' :=
  match m, m' with
  | st_ans c, st_ans c' => same_comp c c'
  | st_ref m v, st_ref m' v' => same_st m m' && same_vl v v'
  | st_put m a v, st_put m' a' v' => same_st m m' && (same_vl a a' && same_vl v v')
  | st_flip m, st_flip m' => same_st m m'
  | st_fork m v, st_fork m' v' => same_st m m' && same_vl v v'
  | st_next m m1, st_next m' m1' => same_st m m' && same_st m1 m1' | _, _ => false
  end.

(** Compare 2 addresses. The answer is equal, different, or not known ([None]).
    2 allocations after the same computation are different when their numbers
    are different. *)
Definition acmp (a a' : vl) : option bool :=
  match a, a' with
  | vl_ad i, vl_ad j => Some (Nat.eqb i j)
  | vl_sh (New c i), vl_sh (New c' j) =>
    if same_comp c c' then Some (Nat.eqb i j) else None
  | vl_sh s, vl_sh s' => if same_shdw s s' then Some true else None
  | _, _ => None
  end.

(** The address of allocation number [k] after the state [m]. *)
Fixpoint new_at (m : st) (k : nat) : vl :=
  match m with
  | st_mt _ => vl_ad k | st_ans c => vl_sh (New c k) | st_ref m _ => new_at m (S k)
  | st_put m _ _ => new_at m k | st_flip m => new_at m k
  | st_fork m _ => new_at m k | st_next m _ => new_at m k
  end.

(** The constructor value of a boolean. *)
Definition vbool (b : bool) : vl := vl_cstr (if b then "true" else "false")%string vnil.

(** The answer of choice number [k] after the state [m]. *)
Fixpoint pick_at (m : st) (k : nat) : vl :=
  match m with
  | st_mt ω => vbool (ω k) | st_ans c => vl_sh (Pick c k) | st_ref m _ => pick_at m k
  | st_put m _ _ => pick_at m k | st_flip m => pick_at m (S k)
  | st_fork m _ => pick_at m k | st_next m _ => pick_at m k
  end.

(** The answer to a read of a cell: a value, a shadow that waits for the state,
    or an error. *)
Inductive ans := Known (v : vl) | Wait (s : shdw) | Wrong.

(** Search the history of [m] for the last write to [a]. The search omits each
    write to a different address, and it stops when the comparison is not
    known. *)
Fixpoint walk (m : st) (a : vl) : ans :=
  match m with
  | st_mt _ => Wrong | st_ans _ => Wait (Deref m a) | st_flip m => walk m a
  | st_fork m _ => walk m a | st_next m _ => walk m a
  | st_ref m' v =>
    match acmp a (new_at m' 0) with
    | Some true => Known v | Some false => walk m' a | None => Wait (Deref m a)
    end
  | st_put m' b v =>
    match acmp a b with
    | Some true => Known v | Some false => walk m' a | None => Wait (Deref m a)
    end
  end.

(** Read the cell [a] of the state [m]. Only an address or a shadow can name a
    cell. *)
Definition look (m : st) (a : vl) : ans :=
  match a with vl_ad _ | vl_sh _ => walk m a | _ => Wrong end.

(** The state at the end of the next yield. A state does not have it when no
    other thread gave an answer, or when the start state is unknown. *)
Fixpoint next (m : st) : option st :=
  match m with
  | st_mt _ | st_ans _ => None | st_next _ m1 => Some m1 | st_ref m _ => next m
  | st_put m _ _ => next m | st_flip m => next m | st_fork m _ => next m
  end.

(** The value of a term that has no other value to give. *)
Definition vunit : vl := vl_cstr "unit"%string vnil.

(** The value and the state that stand for the computation [c]. *)
Definition answer (c : comp) : vl * st := (vl_sh (Ans c), st_ans c).

(** The value and the state after a yield in the state [m]. *)
Definition resume (m : st) : vl * st :=
  match next m with Some m1 => (vunit, m1) | None => answer (Others m) end.

(** ** The end of a turn *)

(** The start of the history [m] is known, and the history has no state for a yield. *)
Fixpoint spent (m : st) : bool :=
  match m with
  | st_mt _ => true | st_ans _ | st_next _ _ => false
  | st_ref m _ | st_put m _ _ | st_flip m | st_fork m _ => spent m
  end.

(** The value of [Turn c] when [c] is done, and when it stops. *)
Definition vdone : vl := vl_cstr "done"%string vnil.
Definition vstop : vl := vl_cstr "stop"%string vnil.
(** The empty store. It is the state of [Turn c] when [c] is done, because [st_ans c]
    is then the name of the state. *)
Definition void : st := st_mt (fun _ => false).
(** The computation [c] stops. It is a yield, and no answer is left. *)
Definition at_stop (c : comp) : bool := match c with Others m => spent m | _ => false end.
(** The state in which the computation [c] stops. *)
Definition stop_st (c : comp) : st :=
  match c with Others m => m | _ => st_ans (Turn c) end.

Section cut.
  Context {B : Type} (fd : vl * st → B) (fs : st → B).
  (** Run a trace up to its end or to its first yield without an answer. The result is
      [fd] of the leaf, or [fs] of the state of the yield. For an unknown computation, the
      trace has 1 branch for each of the 2 cases. *)
  Fixpoint cut (t : trace (vl * st)) : trace B :=
    match t with
    | Bot => Bot | Ret p => Ret (fd p)
    | Guard u t =>
      match u with
      | vl_sh (Ans c) => if at_stop c then Ret (fs (stop_st c)) else Match (Ans (Turn c))
          (("done"%string, 0, cut t) :: ("stop"%string, 0, Ret (fs (stop_st c))) :: nil)
      | _ => Guard u (cut t)
      end
    | Match s bs => Match s (map (fun b => (fst b, cut (snd b))) bs)
    end%list.
End cut.
(** The outcome of a leaf. The leaf can be the answer of an unknown computation. *)
Definition leaf_of (p : vl * st) : vl * st :=
  match p with
  | (vl_sh (Ans c), st_ans c') => (if at_stop c then vstop else vl_sh (Ans (Turn c)),
      if at_stop c' then stop_st c' else st_ans (Turn c'))
  | _ => (vdone, void)
  end.

(** ** Induction on 1 type *)

(** The induction on environments only. *)
Lemma nv_ind1 (P : nv → Prop) (H1 : P nv_mt) (H2 : ∀ s, P (nv_sh s)) (H3 : ∀ x w σ, P σ →
  P (nv_bd x w σ)) σ : P σ.
Proof. revert σ. fix IH 1. intros [|s|x w σ]; [exact H1|apply H2|apply H3, IH]. Qed.
(** The induction on lists of values only. *)
Lemma vls_ind1 (P : vls → Prop) (H1 : P vnil) (H2 : ∀ v vs, P vs → P (vcons v vs)) vs : P
  vs.
Proof. revert vs. fix IH 1. intros [|v vs]; [exact H1|apply H2, IH]. Qed.
(** The induction on states only. *)
Lemma st_ind1 (P : st → Prop) (H1 : ∀ ω, P (st_mt ω)) (H2 : ∀ c, P (st_ans c))
  (H3 : ∀ m v, P m → P (st_ref m v))
  (H4 : ∀ m a v, P m → P (st_put m a v)) (H5 : ∀ m, P m → P (st_flip m))
  (H6 : ∀ m v, P m → P (st_fork m v)) (H7 : ∀ m m1, P m → P m1 → P (st_next m m1)) m :
  P m.
Proof.
  revert m. fix IH 1.
  intros [ω|c|m v|m a v|m|m v|m m1]; [apply H1|apply H2|apply H3, IH|apply H4, IH|
    apply H5, IH|apply H6, IH|apply H7; apply IH].
Qed.
