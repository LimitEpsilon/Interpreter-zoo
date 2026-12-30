(** * Linking and the denotational semantics

    This file defines the denotation of a term, and the linking of an
    environment and a state into a trace. [denote n e] is the trace of [e] at
    the fuel [n]. It takes no environment and no state.

    ** Main definitions

    - [isopen], [demand]: the values whose demand can fail, and the guard for
      such a value.
    - [link_vl], [link_st], [link_tr]: link an environment and a state into a
      value, into a state and into a trace.
    - [linkb], [linkv]: link into a body and into a value, with fuel.
    - [denote], [den]: the denotation of a term.
    - [outcome]: the value and the state of a trace, or the state at which the
      thread stops.

    ** Notes

    - Guards. A guard is necessary only for a demand that can have no answer.
      There are 5 such demands. The first 3 are the read of a variable, the call
      and the read of a cell. The other 2 are the use of a value as a module and
      the yield. An allocation, a choice and the start of a thread always have an
      answer.
    - Threads. The denotation of a thread has no step of another thread. A yield
      demands the computation [Others m]. A thread stops at this guard when
      linking has no answer for it.
    - Linking drops a guard when the demand has an answer. Thus the trace of a
      whole program is a leaf without guards, or it starts with the guard of a
      yield.
    - The second part of an application starts in the state after the first
      part. [denote] links this state into the denotation of the second part.
    - Bindings. The right side can write its anchor to the store. Thus the
      recursive value replaces the anchor in the state after the right side.
      [denote] kills the anchor in the spine only. *)
From Stdlib Require Import Utf8 String Bool Arith List.
From State Require Import Syntax Domain.

(** A value whose demand can fail. It is the read of a variable, the value of a
    computation, the read of a cell, or a module that a shadow gives. *)
Definition isopen (v : vl) : bool :=
  match v with
  | vl_sh (Read _ _) | vl_sh (Ans _) | vl_sh (Deref _ _) | vl_exp (nv_sh _) => true
  | _ => false
  end.

(** Demand the value [v]. The result has a guard when the demand can fail. *)
Definition demand {A} (v : vl) (t : trace A) : trace A :=
  if isopen v then Guard v t else t.

(** Kill the anchor [ℓ] in the spine of a trace. *)
Definition killg {A} (ℓ : loc) (t : trace A) : trace A :=
  tmap (su_vl (nm (rn (kap ℓ))) 0) (su_shdw (nm (rn (kap ℓ))) 0) (fun a => a) t.

Section link.
  Context (en : nv → st → body → trace (vl * st)) (lk : nv → st → vl → trace vl).
  (** Apply [f] to [a] in the state [m]. A shadow gives the value and the state
      of the call. A closure enters its body. *)
  Definition ap (f a : vl) (m : st) : trace (vl * st) :=
    match f with
    | vl_sh s => Ret (answer (Call s a m))
    | vl_clos x b σ => en (nv_bd x (wvl_v a) σ) m b
    | _ => Bot
    end.

  (** Read the variable [x] of the module [v]. *)
  Definition rd (x : var) (v : vl) : trace vl :=
    match v with
    | vl_exp σ => oret (read x σ) | vl_sh s => Ret (vl_sh (Read s x)) | _ => Bot
    end.

  (** Take field [i] of the constructor value [v], when its name is [c]. *)
  Definition ds (c : cstr) (i : nat) (v : vl) : trace vl :=
    match v with
    | vl_sh s => Ret (vl_sh (Dstr s c i))
    | vl_cstr c' vs => if String.eqb c c' then oret (vnth i vs) else Bot | _ => Bot
    end.

  (** Read the cell [a] of the state [m]. *)
  Definition dr (m : st) (a : vl) : trace vl :=
    match look m a with Known v => Ret v | Wait s => Ret (vl_sh s) | Wrong => Bot end.
  Context (σ0 : nv) (m0 : st).
  (** Link the environment [σ0] and the state [m0] into each type of the
      domain. They take the place of [Init], and linking runs each shadow. The
      body of a closure does not change. For a recursive value, linking opens
      it with a fresh anchor, links with [lk], and closes it. *)
  Fixpoint link_comp (c : comp) : trace (vl * st) :=
    match c with
    | Init => Ret (vl_exp σ0, m0)
    | Call s v m =>
      let* f := link_shdw s in let* a := link_vl v in let* m' := link_st m in ap f a m'
    | Others m => let* m' := link_st m in Ret (resume m')
    | Turn c => cut leaf_of (fun m => (vstop, m)) (link_comp c)
    end
  with link_shdw (s : shdw) : trace vl :=
    match s with
    | Ans c => let* (v, _) := link_comp c in Ret v
    | Read s x => let* v := link_shdw s in rd x v
    | Dstr s c i => let* v := link_shdw s in ds c i v
    | Deref m a => let* m' := link_st m in let* a' := link_vl a in dr m' a'
    | New c k => let* (_, m') := link_comp c in Ret (new_at m' k)
    | Pick c k => let* (_, m') := link_comp c in Ret (pick_at m' k)
    end
  with link_nv (σ : nv) : trace nv :=
    match σ with
    | nv_mt => Ret nv_mt
    | nv_sh s => let* v := link_shdw s in oret (to_nv v)
    | nv_bd x w σ => let* w' := link_wvl w in let* σ' := link_nv σ in Ret (nv_bd x w' σ')
    end
  with link_wvl (w : wvl) : trace wvl :=
    match w with
    | wvl_v v => let* v' := link_vl v in Ret (wvl_v v')
    | wvl_mu v =>
      let ℓ := fresh σ0 m0 v in
      let* v' := killg ℓ (lk σ0 m0 (su_vl (op ℓ) 0 v)) in Ret (wvl_mu (su_vl (cl ℓ) 0 v'))
    | wvl_an _ => Ret w
    end
  with link_vl (v : vl) : trace vl :=
    match v with
    | vl_exp σ => let* σ' := link_nv σ in Ret (vl_exp σ')
    | vl_sh s => link_shdw s
    | vl_clos x b σ => let* σ' := link_nv σ in Ret (vl_clos x b σ')
    | vl_cstr c vs => let* vs' := link_vls vs in Ret (vl_cstr c vs')
    | vl_ad k => Ret (vl_ad k)
    end
  with link_vls (vs : vls) : trace vls :=
    match vs with
    | vnil => Ret vnil
    | vcons v vs => let* v' := link_vl v in let* vs' := link_vls vs in Ret (vcons v' vs')
    end
  with link_st (m : st) : trace st :=
    match m with
    | st_mt ω => Ret (st_mt ω)
    | st_ans c => let* (_, m') := link_comp c in Ret m'
    | st_ref m v => let* m' := link_st m in let* v' := link_vl v in Ret (st_ref m' v')
    | st_put m a v =>
      let* m' := link_st m in let* a' := link_vl a in let* v' := link_vl v in
      Ret (st_put m' a' v')
    | st_flip m => let* m' := link_st m in Ret (st_flip m')
    | st_fork m v => let* m' := link_st m in let* v' := link_vl v in Ret (st_fork m' v')
    | st_next m m1 =>
      let* m' := link_st m in let* m1' := link_st m1 in Ret (st_next m' m1')
    end.

  (** The trace of the branch with the constructor name [c] and [n] fields. *)
  Fixpoint sel {A} (c : cstr) (n : nat) (bs : brs vl shdw A) : trace A :=
    match bs with
    | nil => Bot
    | (c', n', t) :: bs => if String.eqb c c' && Nat.eqb n n' then t else sel c n bs
    end%list.

  (** Select a branch with the value [v]. A shadow gives a branch node. *)
  Definition branch {A} (v : vl) (bs : brs vl shdw A) : trace A :=
    match v with
    | vl_sh s => Match s bs | vl_cstr c vs => sel c (vlen vs) bs | _ => Bot
    end.

  (** Link into a trace. A guard stays only when the linked value is still a
      demand that can fail. The function [lf] links into a leaf. *)
  Fixpoint link_tree {A B} (lf : A → trace B) (t : trace A) : trace B :=
    match t with
    | Bot => Bot
    | Ret a => lf a
    | Guard u t => let* u' := link_vl u in demand u' (link_tree lf t)
    | Match s bs =>
      let* v := link_shdw s in branch v (map (fun b => (fst b, link_tree lf (snd b))) bs)
    end.

  (** Link into a value with a state, and into a trace with these leaves. *)
  Definition link_out (p : vl * st) : trace (vl * st) :=
    let (v, m) := p in let* v' := link_vl v in let* m' := link_st m in Ret (v', m').
  Definition link_tr : trace (vl * st) → trace (vl * st) := link_tree link_out.
End link.

(** Link into the body [b], and link into the value [v]. A call and a recursive
    value use 1 unit of fuel. *)
Fixpoint linkb (n : nat) : nv → st → body → trace (vl * st) :=
  match n with
  | 0 => fun _ _ _ => Bot | S n => fun σ m b => link_tr (linkb n) (linkv n) σ m (b n)
  end
with linkv (n : nat) : nv → st → vl → trace vl :=
  match n with
  | 0 => fun _ _ _ => Bot | S n => fun σ m v => link_vl (linkb n) (linkv n) σ m v
  end.

(** 1 step of [linkb] and [linkv]. *)
Lemma linkb_S n σ m b : linkb (S n) σ m b = link_tr (linkb n) (linkv n) σ m (b n).
Proof. reflexivity. Qed.
Lemma linkv_S n σ m v : linkv (S n) σ m v = link_vl (linkb n) (linkv n) σ m v.
Proof. reflexivity. Qed.
Lemma linkb_0 σ m b : linkb 0 σ m b = Bot. Proof. reflexivity. Qed.
Lemma linkv_0 σ m v : linkv 0 σ m v = Bot. Proof. reflexivity. Qed.

(** ** The denotation *)

(** The unknown environment. *)
Notation E0 := (nv_sh (Ans Init)).

(** The unknown state. *)
Notation M0 := (st_ans Init).

(** Apply a function in a denotation. The call of a shadow is a demand. *)
Definition app (n : nat) (f a : vl) (m : st) : trace (vl * st) :=
  let* (v, m') := ap (linkb n) f a m in
  match f with vl_sh _ => demand v (Ret (v, m')) | _ => Ret (v, m') end.

(** The denotation of the term [e] at the fuel [n]. The first subterm runs in
    the unknown state. Each later subterm runs in the state after the subterm
    before it, so [linkb] links this state into its denotation. *)
Fixpoint denote (n : nat) (e : tm) {struct e} : trace (vl * st) :=
  match e with
  | Var x => let v := vl_sh (Read (Ans Init) x) in demand v (Ret (v, M0))
  | Fn x e => Ret (vl_clos x (fun k => denote k e) E0, M0)
  | App e1 e2 =>
    let* (f, m1) := denote n e1 in
    let* (a, m2) := linkb n E0 m1 (fun k => denote k e2) in app n f a m2
  | Link e1 e2 =>
    let* (v, m1) := denote n e1 in let* σ := oret (to_nv v) in
    demand (vl_exp σ) (linkb n σ m1 (fun k => denote k e2))
  | Mt => Ret (vl_exp nv_mt, M0)
  | Bind x e1 e2 =>
    let* (v1, m1) := killg 1
      (linkb n (nv_bd x (wvl_an (F 1)) E0) M0 (fun k => denote k e1)) in
    let u := wvl_mu (su_vl (cl 1) 0 v1) in
    let* (v2, m2) := linkb n (nv_bd x u E0) (su_st (nm (sub 1 u)) 0 m1)
      (fun k => denote k e2) in
    let* σ := oret (to_nv v2) in demand (vl_exp σ) (Ret (vl_exp (nv_bd x u σ), m2))
  | Cstr c es => let* (vs, m) := denote_list n es M0 in Ret (vl_cstr c vs, m)
  | Case e bs =>
    let* (v, m) := denote n e in
    match v with
    | vl_cstr c vs => denote_sel n c vs m bs | vl_sh s => Match s (denote_brs n s m bs)
    | _ => Bot
    end
  | Ref e => let* (v, m) := denote n e in Ret (new_at m 0, st_ref m v)
  | Get e => let* (a, m) := denote n e in let* v := dr m a in
      match look m a with Wait _ => demand v (Ret (v, m)) | _ => Ret (v, m) end
  | Put e1 e2 =>
    let* (a, m1) := denote n e1 in let* (v, m2) := linkb n E0 m1 (fun k => denote k e2) in
    let* v' := dr m2 a in
      match look m2 a with
      | Wait _ => demand v' (Ret (v, st_put m2 a v)) | _ => Ret (v, st_put m2 a v)
      end
  | Flip => Ret (pick_at M0 0, st_flip M0)
  | Fork e => let* (v, m) := denote n e in Ret (vunit, st_fork m v)
  | Yield => demand (vl_sh (Ans (Others M0))) (Ret (answer (Others M0)))
  end
with denote_list (n : nat) (es : tms) (m : st) {struct es} : trace (vls * st) :=
  match es with
  | tnil => Ret (vnil, m)
  | tcons e es =>
    let* (v, m1) := linkb n E0 m (fun k => denote k e) in
    let* (vs, m2) := denote_list n es m1 in Ret (vcons v vs, m2)
  end
with denote_sel (n : nat) (c : cstr) (vs : vls) (m : st) (bs : branches) {struct bs} :
  trace (vl * st) :=
  match bs with
  | brnil => Bot
  | brcons c' xs e bs =>
    if String.eqb c c' && Nat.eqb (vlen vs) (List.length xs)
    then linkb n (bindV xs vs E0) m (fun k => denote k e) else denote_sel n c vs m bs
  end
with denote_brs (n : nat) (s : shdw) (m : st) (bs : branches) {struct bs} :
  brs vl shdw (vl * st) :=
  match bs with
  | brnil => nil
  | brcons c xs e bs =>
    ((c, List.length xs), linkb n (bindD xs s c 0 E0) m (fun k => denote k e)) ::
      denote_brs n s m bs
  end%list.

(** The denotation of the term [e], as a body. *)
Definition den (e : tm) : body := fun n => denote n e.
Global Opaque linkb linkv.

(** ** Outcomes *)

(** The outcome of a trace without unknowns: a value and a state, or only the
    state that a thread gives to the other threads. *)
Definition outcome (t : trace (vl * st)) : option (option vl * st) :=
  match t with
  | Ret (v, m) => Some (Some v, m)
  | Guard (vl_sh (Ans (Others m))) _ => Some (None, m) | _ => None
  end.
