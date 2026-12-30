(** * A lock with a function that waits

    The function [spin] calls itself after a yield until the lock is free. So it can yield
    each number of times. Each summary of this function has an unknown demand, so the
    check of [Interface.v] does not hold. This file proves the interface of the library by
    hand, and the analysis of the client does not change.

    ** Main definitions

    - [spin]: the function that waits for the lock.
    - [lock_s]: the interface of a lock without the answer ["no"].

    ** Main results

    - [spin_lib]: the library with [spin] has the interface [lock_s].
    - [spin_own]: in each schedule, a thread with a result has its own value. The answer
      ["busy"] is not possible.

    ** Notes

    - The proof is an induction on the fuel. The contract is the induction hypothesis, and
      its loop describes the yield before the recursive call.
    - The theorem says nothing about a thread that waits in each turn.
    - [spin_check] uses the bound 1 on the rank of a shadow. For the bounds 2, 3, 4 and
      10, the computation did not end in 25 seconds. *)
From Stdlib Require Import Utf8 String Bool Arith Lia List Wf_nat.
From State Require Import Syntax Domain Semantics Reference Names Interp Examples Resume
  Exec Schedule.
From Analysis Require Import Signature Contract Simulate Interface Interfere
  ThreadExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The library and its interface *)

(** Take the lock, or yield and try again. *)
Definition spin_body : tm := try_ (Seq Yield (App (Var "acq") (Var "i"))).
Definition spin : tm := Fn "i" spin_body.
(** The function answers ["yes"] when the lock is free. Otherwise it yields and continues
    at its start. *)
Definition acq_s (i : cstr) : list seg :=
  Seg 0 [k0 "free"] [St 0 (k0 i)] (FDone (k0 "yes")) ::
  map (fun j => Seg 0 [k0 j] [] (FStop 0)) ["1"; "2"; "3"].
Definition lock_s : iface := Iface [k0 "free"]
  [("acq", map (fun i => (k0 i, acq_s i)) ["1"; "2"; "3"]); ("rel", [(KT, rel_g)])].

(** The check of the library does not hold. *)
Example spin_check ω : lib_chk (Some 1) 6 20 no_lib (lock_lib spin) lock_s ω = false.
Proof. now vm_compute. Qed.

(** ** The client *)

(** The result of thread [j] is its own value. *)
Definition mine (j : nat) (k : kind) : bool :=
  one_of [nth j ["0"; "1"; "2"; "3"] "?"] k.
Example spin_states ω : see (states lock_s mine locked_open_client ω) = Some locked_Q.
Proof. now vm_compute. Qed.

(** ** The proof of the interface *)

(** A replacement does not change an environment without a name. *)
Lemma fix_env ρ g j : rwf_env dead 0 ρ → (∀ k i, i < k → g (k + j) (B i) = rw_an (B i)) →
  (∀ k, g k (F 0) = rw_an (F 0)) → rsu_env g j ρ = ρ.
Proof.
  intros H H1 H2. apply (rsu_id_env dead g 0 j ρ H). intros k [i|ℓ] Ha; simpl in Ha.
  - apply H1. lia.
  - rewrite Ha. apply H2.
Qed.
Lemma fix_run ρ v j : rwf_env dead 0 ρ → rsu_env (run_ v) j ρ = ρ.
Proof.
  intros H. apply fix_env; auto. intros k i L. simpl.
  destruct (Nat.eqb_spec i (k + j)); auto. lia.
Qed.
Lemma fix_cl ρ ℓ j : rwf_env dead 0 ρ → rsu_env (rcl (S ℓ)) j ρ = ρ.
Proof. intros H. now apply fix_env. Qed.
Lemma fix_val v ℓ w j : rwf dead 0 v → rsu (rnm (rsub (S ℓ) w)) j v = v.
Proof.
  intros H. apply (rsu_id dead _ 0 j v H). intros k [i|x] Ha; simpl in Ha; auto.
  now rewrite Ha.
Qed.

(** The values of the 2 functions, and the environment after [acq]. *)
Definition acq_v (ρ : renv) : rvl :=
  r_clos "i" spin_body (rcons "acq" (rw_an (B 0)) (rcons "l" (rw_mu (r_ad 0)) ρ)).
Definition acq_env (ρ : renv) : renv :=
  rcons "acq" (rw_mu (acq_v ρ)) (rcons "l" (rw_mu (r_ad 0)) ρ).
Definition rel_v (ρ : renv) : rvl :=
  r_clos "_" (Put (Var "l") (C0 "free")) (rcons "rel" (rw_an (B 0)) (acq_env ρ)).

(** The recursive call runs the body in the same environment, with less fuel. *)
Lemma call_eq b i ρ N ν : rwf_env dead 0 ρ →
  let r := r_clos "i" b (rcons "acq" (rw_an (B 0)) (rcons "l" (rw_mu (r_ad 0)) ρ)) in
  let ρ1 := rcons "acq" (rw_mu r) (rcons "l" (rw_mu (r_ad 0)) ρ) in
  let v := rw_v (r_cstr i rvnil) in
  rv (S (S N)) (App (Var "acq") (Var "i")) (rcons "_" (rw_v runit) (rcons "i" v ρ1)) ν =
  rv (S N) b (rcons "i" v ρ1) ν.
Proof. intros H r ρ1 v. cbn. now rewrite ?fix_run. Qed.
(** The function [spin] keeps its contract. *)
Lemma spin_good i ρ (Hρ : rwf_env dead 0 ρ) N : ∀ n μ, 1 ≤ n →
  n ≤ List.length (cells μ) → speaks (acq_s i) 0 μ → good n (acq_s i) 0 μ
    (rv N spin_body (rcons "i" (rw_v (r_cstr i rvnil)) (acq_env ρ)) μ).
Proof.
  induction N as [N IH] using lt_wf_ind. intros n μ L1 L2 Hs.
  assert (∃ j cs, cells μ = r_cstr j rvnil :: cs ∧ In j ["free"; "1"; "2"; "3"])
    as (j & cs & E & Ij).
  { destruct Hs as (s & I1 & _ & A). unfold abs in A.
    destruct (cells μ) as [|r cs]; [simpl in *; lia|]. simpl in I1.
    destruct I1 as [<-|[<-|[<-|[<-|[]]]]]; destruct A as [(vs & -> & Lv) _];
      destruct vs; try discriminate; do 2 eexists; (split; [reflexivity|]); simpl; auto. }
  destruct μ as [cells0 c ω fs nx0]. simpl in E. subst cells0. cbn [cells] in L2.
  destruct Ij as [<-|Ij].
  - do 4 (destruct N as [|N]; [exact I|]). cbn. exists (k0 "yes").
    split; [|exists rvnil; auto]. eexists. split; [now left|]. repeat split; simpl; auto.
    + exists rvnil. auto.
    + intros b _ A. apply (pre_upd b (r_cstr "free" rvnil :: cs) 0 (k0 i)); auto.
      exists rvnil. auto.
  - assert (In (Seg 0 [k0 j] [] (FStop 0)) (acq_s i)) as Is.
    { right. now apply (in_map (fun j => Seg 0 [k0 j] [] (FStop 0))). }
    do 3 (destruct N as [|N]; [exact I|]).
    assert (∀ ν : rst, clean ν → n ≤ List.length (cells ν) → speaks (acq_s i) 0 ν →
      good n (acq_s i) 0 ν (rv (S N) (App (Var "acq") (Var "i"))
        (rcons "_" (rw_v runit) (rcons "i" (rw_v (r_cstr i rvnil)) (acq_env ρ))) ν)) as K.
    { intros ν Cν Lν Sν. destruct N as [|N]; [exact I|]. unfold acq_env, acq_v.
      rewrite call_eq by exact Hρ. apply IH; auto. }
    simpl in Ij. destruct Ij as [<-|[<-|[<-|[]]]]; exists 0;
      (split; [|exact K]); eexists; (split; [exact Is|]); repeat split; simpl; auto;
      exists rvnil; auto.
Qed.
(** The function [rel] keeps its contract. *)
Lemma rel_good ρ N (v w w' : rwvl) n μ : 1 ≤ n → n ≤ List.length (cells μ) →
  good n rel_g 0 μ (rv N (Put (Var "l") (C0 "free"))
    (rcons "_" v (rcons "rel" w (rcons "acq" w' (rcons "l" (rw_mu (r_ad 0)) ρ)))) μ).
Proof.
  destruct μ as [cs c ω fs nx0]. intros L1 L2. do 2 (destruct N as [|N]; [exact I|]).
  destruct cs as [|r cs]; [simpl in *; lia|]. cbn. exists KT. split; [|exact I].
  eexists. split; [now left|]. repeat split; simpl; auto. intros b _ A.
  apply (pre_upd b (r :: cs) 0 (k0 "free")); auto. exists rvnil. auto.
Qed.

(** 1 binding of the library, in an environment without a name. *)
Lemma bind_1 n x e1 e2 ρ μ v v' μ1 μ1' ρ2 μ2 : rwf_env dead 0 ρ → rwf_st dead μ →
  ev n e1 (rcons x (rw_an (F 1)) ρ) μ = Some (Done v μ1) → rsu (rcl 1) 0 v = v' →
  rsu_st (rnm (rsub 1 (rw_mu v'))) μ1 = μ1' →
  ev n e2 (rcons x (rw_mu v') ρ) μ1' = Some (Done (r_exp ρ2) μ2) →
  ev (S n) (Bind x e1 e2) ρ μ = Some (Done (r_exp (rcons x (rw_mu v') ρ2)) μ2).
Proof.
  intros H1 H2 E1 <- <- E2. cbn.
  assert (rfresh ρ μ = 1) as ->.
  { unfold rfresh. now rewrite (proj1 (proj2 dead_sup) _ _ H1), dead_sup_st. }
  rewrite E1. cbn. now rewrite E2.
Qed.
(** The module and the state of the library. *)
Lemma spin_ev ρ main ω : rwf_env dead 0 ρ → rwf dead 0 main →
  ev 8 (lock_lib spin) ρ (mk [] 0 ω [main] None) = Some (Done (r_exp (rcons "l"
    (rw_mu (r_ad 0)) (rcons "acq" (rw_mu (acq_v ρ)) (rcons "rel" (rw_mu (rel_v ρ))
      rnil))))
    (mk [r_cstr "free" rvnil] 0 ω [main] None)).
Proof.
  intros Wρ Wm. unfold lock_lib, spin, rel.
  assert (rwf_st dead (mk [r_cstr "free" rvnil] 0 ω [main] None)) as W1
    by (repeat split; repeat constructor; auto).
  assert (rwf_env dead 0 (rcons "l" (rw_mu (r_ad 0)) ρ)) as W2 by (split; simpl; auto).
  assert (rwf_env dead 0 (acq_env ρ)) as W3.
  { split; [|exact W2]. simpl. repeat split; auto.
    exact ((proj1 (proj2 (rwf_mono_all dead dead (fun _ H => H)))) ρ 0 1 Wρ
      (le_S _ _ (le_n 0))). }
  assert (∀ w, rsu_st (rnm (rsub 1 w)) (mk [r_cstr "free" rvnil] 0 ω [main] None) =
    mk [r_cstr "free" rvnil] 0 ω [main] None) as Q by (intros w; cbn;
      now rewrite fix_val).
  eapply bind_1; [exact Wρ|repeat split; repeat constructor; auto|reflexivity|reflexivity
    |apply Q|].
  eapply bind_1; [exact W2|exact W1|reflexivity|cbn; now rewrite fix_cl|apply Q|].
  eapply bind_1; [exact W3|exact W1|reflexivity|cbn; now rewrite !fix_cl|apply Q|].
  reflexivity.
Qed.
Theorem spin_lib : gives_lib no_lib (lock_lib spin) lock_s.
Proof.
  intros main ρ [cs c ω fs nx0] M o HI E. destruct HI as (Wρ & Cμ & Z & Hf & Fc & _).
  simpl in Z, Hf, Fc. subst. inversion Fc; subst. clear Fc.
  destruct Cμ as [[W1 [W2 W3]] N1]. simpl in N1, W2. subst.
  inversion W2 as [|? ? Wm _]; subst.
  pose proof (ev_det _ _ _ _ _ _ _ E (spin_ev ρ main ω Wρ Wm)) as ->.
  do 2 eexists. split; [reflexivity|]. split; [|split; [|split; [|split; [|split]]]].
  - assert (∀ k, rwf_env dead k ρ) as Wk.
    { intros k. exact ((proj1 (proj2 (rwf_mono_all dead dead (fun _ H => H)))) ρ 0 k Wρ
        (Nat.le_0_l k)). }
    unfold rel_v, acq_env, acq_v. repeat split; simpl; auto; apply Wk.
  - split; [|reflexivity]. repeat split; repeat constructor; auto.
  - reflexivity.
  - reflexivity.
  - repeat constructor. now exists rvnil.
  - intros x Sp [[= <- <-]|[[= <- <-]|[]]]; eexists; (split; [reflexivity|]);
      intros x e ρ1 k C a Ef Ik Ka Wa N n μ L1 L2 Wμ Nμ Hs; injection Ef as <- <- <-.
    + rewrite fix_run by exact Wρ.
      assert (∃ i, k = k0 i ∧ C = acq_s i) as (i & -> & ->)
        by (destruct Ik as [[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]; eauto).
      destruct Ka as (vs & -> & Lv). destruct vs; [|discriminate].
      apply (spin_good i ρ Wρ N); auto.
    + destruct Ik as [[= <- <-]|[]]. rewrite !fix_run by exact Wρ. apply rel_good; auto.
Qed.

(** ** The program *)

(** In each schedule, a thread with a result has its own value. *)
Theorem spin_own ω n π μ p j v :
  rexec n π (rinit (Link (lock_lib spin) locked_open_client) ω) = Some (μ, p) →
  nth (S j) p rstart = rdone v →
  ∃ vs, v = r_cstr (nth (S j) ["0"; "1"; "2"; "3"] "?") vs.
Proof.
  intros E H. assert (∃ Q, ∀ ω, states lock_s mine locked_open_client ω = Some Q)
    as [Q HQ] by (eexists; intros ?; vm_compute; reflexivity).
  destruct π as [|i π]; [injection E as <- <-; destruct j; discriminate|].
  assert (stack no_lib [(lock_lib spin, lock_s)]) as HL by (split;
    [exact spin_lib|exact I]).
  destruct (analyze_ok _ _ _ _ _ _ mine Q ω n (i :: π) μ p HL HQ E ltac:(discriminate))
    as [_ R].
  destruct (R j v H) as ([|c m] & O & K); [discriminate|]. destruct K as (vs & -> & _).
  exists vs. unfold mine, one_of in O. cbn [existsb] in O. rewrite orb_false_r in O.
  now apply String.eqb_eq in O as ->.
Qed.
(** Thread 2 waits in 2 turns while thread 1 has the lock, and then it takes the lock. *)
Example spin_run :
  match rexec 60 [0; 1; 2; 2; 1; 2; 2]
    (rinit (Link (lock_lib spin) locked_open_client) (fun _ => false)) with
  | Some (_, p) => nth 1 p rstart = rdone (r_cstr "1" rvnil) ∧
      nth 2 p rstart = rdone (r_cstr "2" rvnil) | None => False end.
Proof. now vm_compute. Qed.
