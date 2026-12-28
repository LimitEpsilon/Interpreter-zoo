(** * Adequacy for infinite schedules

    An infinite schedule gives the thread of each turn, and it has no last turn. Its run
    is the chain of the runs of its finite prefixes. This file proves that the semantics
    and the interpreter of [Resume.v] have the same chain of states.

    ** Main definitions

    - [turns θ n]: the first [n] turns of the infinite schedule [θ].
    - [chain_of run c0 θ n c]: the run of the first [n] turns of [θ] goes from [c0] to
      [c]. The parameter [run] is [exec], [rexec] or [mexec].

    ** Main results

    - [step_up], [exec_up]: more fuel keeps a turn and a run of the semantics.
    - [exec_chain]: in the semantics, 1 turn gives the next element of the chain.
    - [exec_fun]: in the semantics, the chain has at most 1 element for each number of
      turns.
    - [chain_adequate]: for each program and each infinite schedule, the semantics and the
      interpreter have the same states after each number of turns.
    - [whole_adequate]: for each property of a sequence of states, the semantics has a run
      with this property exactly when the interpreter has such a run.
    - [rexec_fun]: the chain of the interpreter has at most 1 state for each number of
      turns.

    ** Notes

    - Each prefix can need its own fuel. So 1 fuel is not sufficient for all elements of a
      chain, and a chain is a relation.
    - A chain ends when a turn has no result. Then no later prefix has an element. A turn
      that has no end has no result.
    - The property of [whole_adequate] can depend on the schedule. Fairness is an example.
      It says that a thread that starts and is not done gets a later turn.
    - A pause of [rexec] has a function that depends on the fuel. So 2 elements for the
      same prefix can have different functions. [rexec_fun] is about their states and the
      values of their threads. *)
From Stdlib Require Import Utf8 Bool Arith List Lia.
From State Require Import Syntax Domain Semantics Reference Interp StandsFor Adequacy.
From State Require Import Resume Exec Schedule.
Import ListNotations.

(** The first [n] turns of the infinite schedule [θ]. *)
Definition turns (θ : nat → nat) (n : nat) : list nat := map θ (List.seq 0 n).

(** The element number [n] of the chain of [θ] is [c]. The chain starts at [c0]. *)
Definition chain_of {C : Type} (run : nat → list nat → C → option C) (c0 : C)
  (θ : nat → nat) (n : nat) (c : C) : Prop := ∃ N, run N (turns θ n) c0 = Some c.

(** ** The laws of a chain *)

Section chain.
  (** The run [run] repeats the turn [step]. More fuel keeps the result of a turn from an
      element in [ok], and each turn stays in [ok]. *)
  Context {C : Type} (step : nat → nat → C → option C)
    (run : nat → list nat → C → option C) (ok : C → Prop).
  Context (run_nil : ∀ N c, run N [] c = Some c).
  Context (run_cons : ∀ N i π c, run N (i :: π) c = let? c := step N i c in run N π c).
  Context (step_ok : ∀ N i c c', ok c → step N i c = Some c' → ok c').
  Context (step_le : ∀ N M i c c', ok c → N ≤ M → step N i c = Some c' →
    step M i c = Some c').

  (** A run stays in [ok]. *)
  Lemma run_ok N π : ∀ c c', ok c → run N π c = Some c' → ok c'.
  Proof.
    induction π as [|i π IH]; intros c c' H; [rewrite run_nil|rewrite run_cons].
    - intros [= <-]. exact H.
    - destruct (step N i c) as [c1|] eqn:E; [|discriminate]. eauto.
  Qed.
  (** More fuel keeps the result of a run. *)
  Lemma run_le N M π : N ≤ M → ∀ c c', ok c → run N π c = Some c' → run M π c = Some c'.
  Proof.
    intros L. induction π as [|i π IH]; intros c c' H; [rewrite !run_nil; auto|].
    rewrite !run_cons. destruct (step N i c) as [c1|] eqn:E; [|discriminate].
    rewrite (step_le _ _ _ _ _ H L E). eauto.
  Qed.
  (** 1 more turn at the end of a run. *)
  Lemma run_snoc N π i : ∀ c, run N (π ++ [i]) c = let? c := run N π c in step N i c.
  Proof.
    induction π as [|j π IH]; intros c; cbn [List.app]; rewrite ?run_nil, !run_cons.
    - destruct (step N i c); auto.
    - destruct (step N j c); auto.
  Qed.

  (** The first element of a chain is its start. *)
  Lemma chain_0 c0 θ c : chain_of run c0 θ 0 c ↔ c = c0.
  Proof.
    unfold chain_of. cbn. split; [intros [N E]|intros ->; exists 0; apply run_nil].
    rewrite run_nil in E. congruence.
  Qed.
  (** Each element of a chain comes from the element before it by 1 turn. *)
  Lemma chain_S c0 θ n c' : ok c0 → chain_of run c0 θ (S n) c' ↔
    ∃ c, chain_of run c0 θ n c ∧ ∃ N, step N (θ n) c = Some c'.
  Proof.
    intros H. unfold chain_of, turns. rewrite List.seq_S, map_app. cbn [map Nat.add].
    split.
    - intros [N E]. rewrite run_snoc in E.
      destruct (run N _ _) as [c|] eqn:E1; [|discriminate]. eauto.
    - intros (c & [N E] & M & E1). exists (Nat.max N M).
      rewrite run_snoc, (run_le N (Nat.max N M) _ ltac:(lia) _ _ H E).
      apply (step_le M); [exact (run_ok _ _ _ _ H E)|lia|exact E1].
  Qed.
  (** A chain has at most 1 element for each number of turns. *)
  Lemma chain_fun c0 θ n c c' : ok c0 → chain_of run c0 θ n c → chain_of run c0 θ n c' →
    c = c'.
  Proof.
    intros H [N E] [M E']. apply (run_le N (Nat.max N M)) in E; [|lia|exact H].
    apply (run_le M (Nat.max N M)) in E'; [|lia|exact H]. congruence.
  Qed.
End chain.

(** ** The chain of the semantics *)

(** The state and the threads [c] are related to a state of the interpreter. *)
Definition fits (c : st * list thread) : Prop := ∃ J d, Rg J c d.

(** Each turn keeps this relation. *)
Lemma step_fits n i c c' : fits c → step n i c = Some c' → fits c'.
Proof.
  intros (J & d & H) E. destruct (step_bwd J n i c d c' H E) as (J' & _ & d' & H' & _).
  exists J', d'. exact H'.
Qed.

(** More fuel keeps the result of a turn. *)
Lemma step_up n n' i c c' : fits c → n ≤ n' → step n i c = Some c' →
  step n' i c = Some c'.
Proof.
  destruct c as [m p]. intros (J & [μ q] & H) L. unfold step.
  pose proof (R_pick J m p μ q i H) as X.
  destruct (match nth i p start with start => _ | _ => _ end) as [[f s]|];
    [|discriminate].
  destruct (match nth i q mstart with mstart => _ | _ => _ end) as [[f' s']|];
    [|contradiction].
  destruct X as [Hf Hs]. pose proof (R_script J s s' Hs m μ (proj1 H)) as Hm.
  destruct (outcome (ap (linkb n) f vunit (script s m))) as [o|] eqn:E; [|discriminate].
  rewrite (call_up J f f' _ _ n n' o Hf Hm L E). auto.
Qed.

(** More fuel keeps the result of a run. *)
Lemma exec_up n n' π c c' : fits c → n ≤ n' → exec n π c = Some c' →
  exec n' π c = Some c'.
Proof.
  intros H L. exact (run_le step exec fits (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
    step_fits step_up n n' π L c c' H).
Qed.

(** The start of a program is related to a state of the interpreter. *)
Lemma init_fits e ω : fits (init e ω).
Proof. exists 0. eexists. apply Rg_init. Qed.

(** In the semantics, each element of the chain comes from the element before it by 1
    turn. *)
Theorem exec_chain e ω θ n c' : chain_of exec (init e ω) θ (S n) c' ↔
  ∃ c, chain_of exec (init e ω) θ n c ∧ ∃ k, step k (θ n) c = Some c'.
Proof.
  exact (chain_S step exec fits (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) step_fits
    step_up _ θ n c' (init_fits e ω)).
Qed.

(** In the semantics, the chain has at most 1 element for each number of turns. *)
Theorem exec_fun e ω θ n c c' : chain_of exec (init e ω) θ n c →
  chain_of exec (init e ω) θ n c' → c = c'.
Proof.
  exact (chain_fun step exec fits (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) step_fits
    step_up _ θ n c c' (init_fits e ω)).
Qed.

(** ** The theorem *)

(** For each program and each infinite schedule, the semantics and the interpreter have
    the same states after each number of turns. *)
Theorem chain_adequate e ω θ n x :
  (∃ c, chain_of rexec (rinit e ω) θ n c ∧ rsee c = x) ↔
  (∃ c, chain_of exec (init e ω) θ n c ∧ see c = Some x).
Proof.
  pose proof (schedule_adequate e ω (turns θ n) x) as [H1 H2]. unfold chain_of. split.
  - intros (c & [N E] & Hx). destruct H1 as (k & c' & ? & ?); eauto.
  - intros (c & [k E] & Hx). destruct H2 as (N & c' & ? & ?); eauto.
Qed.

(** The sequence [o] has the states of a run in which each turn has a result. For each
    property [P], the semantics and the interpreter agree on a run with [P]. *)
Corollary whole_adequate e ω θ (P : (nat → view * list (option vl)) → Prop) :
  (∃ o, (∀ n, ∃ c, chain_of rexec (rinit e ω) θ n c ∧ rsee c = o n) ∧ P o) ↔
  (∃ o, (∀ n, ∃ c, chain_of exec (init e ω) θ n c ∧ see c = Some (o n)) ∧ P o).
Proof.
  split; intros (o & H & HP); exists o; split; auto; intros n; apply chain_adequate; auto.
Qed.

(** The interpreter has at most 1 state for each number of turns. *)
Corollary rexec_fun e ω θ n c c' : chain_of rexec (rinit e ω) θ n c →
  chain_of rexec (rinit e ω) θ n c' → rsee c = rsee c'.
Proof.
  intros H H'. pose proof (fun x => proj1 (chain_adequate e ω θ n x)) as A.
  destruct (A _ (ex_intro _ c (conj H eq_refl))) as (d & D & E).
  destruct (A _ (ex_intro _ c' (conj H' eq_refl))) as (d' & D' & E').
  rewrite (exec_fun _ _ _ _ _ _ D D') in E. congruence.
Qed.
