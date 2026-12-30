# A denotational semantics with an unknown store and threads

This directory extends the semantics of [../denot/](../denot/) with a store, a choice and threads. It
defines a computable denotational semantics for an open term, before an environment and a store
exist. It proves that the semantics agrees with an interpreter. The proofs are in Rocq 9. They
use no axiom, no coinductive type and no library other than the standard library.

```sh
make -j4    # about 20 seconds
```

The terms are in [glossary.md](glossary.md) and in [../denot/glossary.md](../denot/glossary.md).
The definitions are also in the document [../doc/main.pdf](../doc/main.pdf).

## The language

```
e ::= x | λx.e | e e          variable, function, application
    | e ⋊ e | ε | x = e; e    link term, empty module, binding
    | C e … e                 constructor
    | match e { C x … x → e | … }
    | ref e | !e | e := e     allocation, read of a cell, write
    | ?                       choice
    | fork e | yield          start of a thread, yield
```

Addresses are values. Functions and modules can also be in the store. A choice gives `true` or
`false`, and an oracle gives the answer of each choice.

The value of `e` in `fork e` is a function. A thread calls this function with the unit value. A
thread runs up to its next `yield`, and then a different thread can run. So a part of a thread
without a yield is atomic.

## The semantics

The denotation of a term has 2 unknowns, that is an environment and a state. The unknown
computation `Init` gives them together. There are 3 other unknown computations:

- `Call s v m` is the call of an unknown function `s` in the state `m`.
- `Others m` is the run of the other threads from the state `m`.
- `Turn c` is the run of the computation `c` up to its end or its next yield. Only the run of a
  group of threads makes it. Its value is `done` or `stop`, and its state is the state of the stop.

A computation gives a value and a state.

| Question about an unknown | Shadow |
|---|---|
| What is the value of the computation `c`? | `Ans c` |
| What is the variable `x` of the module `s`? | `Read s x` |
| What is field `i` of the constructor value `s`? | `Dstr s c i` |
| What is in the cell `a` of the state `m`? | `Deref m a` |
| What is the address of allocation number `k` after `c`? | `New c k` |
| What is the answer of choice number `k` after `c`? | `Pick c k` |

A state is a history. It is a list of allocations, writes, choices and starts of threads. Below
the list is the empty store or the state after an unknown computation. The state `st_next m m1` is
the state `m` with the state `m1` for the next yield.

Linking puts an environment and a state in the place of `Init` and runs each shadow. It renames
no address, because it computes each address from the state.

### Aliases

A read compares its address with the address of each write in the history. The answer can be
"equal", "different" or "not known". When it is not known, the shadow `Deref m a` keeps the
history, and linking does the comparison later. So the denotation of the swap of `x` and `y` is 1
trace. It is correct for 2 cells and also for 1 cell with 2 names.

### Guards

A guard says that a demand must have an answer before the rest of the trace counts. The
semantics makes a guard only for the 5 demands that can have no answer:

- the read of a variable of an unknown module,
- the call of an unknown function,
- the read of a cell or the write to a cell, at an address that the history does not decide,
- the use of an unknown value as a module,
- a yield.

An allocation, a choice and the start of a thread always have an answer, so they have no guard.
Linking drops a guard when the demand has an answer. The proof of the backward direction uses
exactly the first 4 demands, the outcome of `Turn c` and the selection of a branch. They are fields
of `sound` in `Backward.v`. A yield without an answer stops the thread.

### Recursive bindings and the store

In `x = e1; e2`, the term `e1` can write a function that reads `x` to the store. Then the state
after `e1` holds the anchor of `x`. The recursive value of `x` replaces the anchor in this state.
So a later call of the function reads the value of `x`.

### Threads

The denotation of a thread does not include the other threads. A yield is a demand on `Others m`.
When linking has no answer for this demand, the trace starts with its guard. Then the thread stops,
and `m` is the state that it gives to the other threads.

`Exec.v` runs a program for a schedule, that is a finite list of thread numbers. A turn runs 1
thread up to its next yield. It runs the thread again from its start, with the states of all its
turns as a script. The semantics has 1 result for each input, so the thread gets to the same
yields.

### Groups of threads

A group is a state with a list of threads (`config`). The state and the threads can have unknown
parts, so a group is a part of a program. A move of a group is 1 of these 2 steps (`move`):

- `mv_go i` is a turn of the thread `i`.
- `mv_put a v` is a write by a thread outside the group.

`run` in `Exec.v` runs a list of moves. The call `c` of an unknown function can stop inside this
function. Then the turn has 1 branch for each outcome:

- `Ans (Turn c)` is `done`. The turn continues with the value `Ans c` and the state `st_ans c`.
- `Ans (Turn c)` is `stop`. The thread stops, and the next move starts from `st_ans (Turn c)`.

So the run does all moves before the library is known. The function `cut` in `Domain.v` ends a trace
at the end of a turn. Linking also uses it for `Turn c`.

Unknown code can start threads, and the group does not have their functions. At a move of such a
thread, `run` gives a residual, that is the moves that remain and the group before them. `link_run`
in `Group.v` links an environment and a state into a residual, and then the run continues.

### Preemption

`preempt e` in `Preempt.v` puts a yield immediately before each read and each write of a cell. So
another thread can run between 2 memory operations. This is the model of threads that a scheduler
can stop at each point, with 1 store that all threads share. The semantics does not change, so the
theorems below also apply to `preempt e`.

- **Recursive bindings.** A yield in the right side of `x = e1; e2` shows an anchor without a value
  to the other threads. A term is quiet when its run has no read, write, call or yield. When `e1`
  is quiet, `preempt` keeps the binding. When `e1` is not quiet, `preempt` runs `e1` before the
  binding. If `x` occurs in `e1`, the value goes to a cell, and a read of `x` in `e1` waits for
  this value. So no yield runs in the right side of a binding of `preempt e`.
- **Why other bindings keep the anchor.** An unknown call or a yield can change a cell, but it
  cannot change a binding. So the denotation knows a recursive function after an unknown call only
  when the function is a binding (`binding_known`).
- **Modules.** `preempt` of a link is the link of the translations. So each module has its own
  translation.
- **Atomic functions.** A module without a translation can read and write a cell in 1 step. `Atomic`
  has 1 such function, `update`.

## What is proved

`ev k e ρ μ` is the interpreter. It has an environment, a state and fuel, and no shadows, no traces
and no linking. Its outcome is `Done r μ` or `Stop μ`. A cell is a position in a list.
`linkb n σ m (den e)` links the environment `σ` and the state `m` into the denotation of `e` at the
fuel `n`.

The first theorem is about a concrete environment and a concrete state. `outcome t` is the leaf
of a trace, or the state of the yield that has no answer. `view_out` and `seen` give the parts of
the 2 outcomes in the same form.

```coq
Theorem adequacy ρ μ e x : rwf_env anyl 0 ρ → rwf_st anyl μ →
  (∃ k o, ev k e ρ μ = Some o ∧ view_out o = x) ↔
  (∃ n p, outcome (linkb n (lift_env ρ) (lift_st μ) (den e)) = Some p ∧ seen p = Some x).
```

The second theorem is about a program with threads. `rexec` is an interpreter that stops a thread
at a yield and continues it later. It runs no part of a thread 2 times.

```coq
Theorem schedule_adequate e ω π x :
  (∃ N c, rexec N π (rinit e ω) = Some c ∧ rsee c = x) ↔
  (∃ n c, exec n π (init e ω) = Some c ∧ see c = Some x).
```

The third theorem is about an infinite schedule `θ`, that is a function from numbers to threads. Its
run is the chain of the runs of its finite prefixes. `chain_of run c0 θ n c` says that `run` goes
from `c0` to `c` in the first `n` turns of `θ`. Each prefix can need its own fuel. The definition
uses no coinduction.

```coq
Theorem chain_adequate e ω θ n x :
  (∃ c, chain_of rexec (rinit e ω) θ n c ∧ rsee c = x) ↔
  (∃ c, chain_of exec (init e ω) θ n c ∧ see c = Some x).
```

So a fact about the sequence of all states holds in the semantics exactly when it holds in the
interpreter (`whole_adequate`). Fairness is a fact of this kind. 2 other facts say that the chain of
the semantics is a run:

- `exec_chain`: each element of the chain comes from the element before it by 1 turn.
- `exec_fun`: the chain has at most 1 element for each number of turns.

The fourth theorem is about the translation of a program. When `e` has a result for a schedule,
`preempt e` has the same result for a schedule that repeats the turns.

```coq
Theorem preempt_adequate n π e ω c x : exec n π (init e ω) = Some c → see c = Some x →
  ∃ n' π' c' x' β, stretch π π' ∧ exec n' π' (init (preempt e) ω) = Some c' ∧
    see c' = Some x' ∧ agree β x x'.
```

`stretch π π'` says that `π'` has each turn of `π` 1 or more times. `agree β x x'` says that 2 facts
hold:

- Each cell of `e` has its own cell in the run of `preempt e`, with a value that is alike.
- The same threads are done, and their values are alike.

2 values are alike when they have the same constructors. `β` gives the new address of each address.
2 values that have only constructors are alike only when they are equal (`alike_data`). The converse
of the theorem is false, because `preempt e` can stop at more points (`preempt_race`).

The fifth theorem is about a group of threads with unknowns. Linking into the run of a group gives
the same result as linking into the group and then the run.

```coq
Theorem group_commutes J K σ m ρ μ : Re J None σ ρ → Rm J None m μ →
  ∀ π π' c d, Rr K (Some (ρ, μ)) (π, c) (π', d) → ∀ x,
  (∃ n c', link_run n σ m (run n π c) = Ret ([], c') ∧ see c' = Some x) ↔
  (∃ n c', link_run n σ m (Ret (π, c)) = Ret ([], c') ∧ see c' = Some x).
```

`Rr` says that the moves and the group stand for moves and a group of the interpreter. The theorem
has no condition on the code, so an unknown function can start threads and can yield. 2 more general
facts give it:

- `group_link`: linking into the run has the outcome of the interpreter in each world, and no other
  outcome. So the result of the linking can have unknowns.
- `group_closed`: when the linking leaves no unknown, the result is 1 leaf and no move remains.

Before the linking, `run_open` is the fact about the group. When the group has the function of each
thread that runs, no move remains. In each world the run has the outcome of the interpreter, and no
other outcome.

`schedule_adequate` is the case of a group without unknowns.

The other theorems use a relation "stands for" between a value with unknowns and a value of the
interpreter. The relation depends on a world, that is an environment and a state for `Init`.

- `denote_adequate`: a term has an outcome in a world exactly when its denotation has a result in
  this world.
- `denote_done`: the same fact for a term that is done.
- `adequacy_fwd` and `adequacy_bwd`: the same fact for linking, when the environment and the
  state still have unknowns.
- `link_link`: 2 linkings have the outcome of the interpreter, as 1 linking has.

In `link_link` an outer world gives a value to each unknown that remains. The lemma of
[../denot/](../denot/) is stronger at this point, because it needs no outer world.

The proof of adequacy is 1 induction for each direction. The fact about 2 linkings is an instance
of the same statement, and it needs no separate proof about traces.

`Alias.v` has 2 facts for an analysis that splits the cases of aliases:

- `split_exact`: `split m a K` lists the cases of a read of the cell `a` in the state `m`. Each
  case has conditions on addresses. In each world exactly 1 case has true conditions, and its
  value is the value of the cell.
- `own_apart`: 2 allocations of a term give 2 different cells, also with unknown calls between
  them. The condition is that no computation in the history makes the store smaller. By
  `grows_seq` a history without a yield has this property.

### Limits

- **A yield before a recursive binding is complete.** In `x = e1; e2`, let `e1` yield. At this
  time `x` has no value. So a copy of `x` in the store or in a started thread becomes the dead
  anchor. It stays dead after the binding is complete, and a read of `x` through this copy fails.
  This is also true for a program with 1 thread. The 2 interpreters of this directory agree here.

  An interpreter that writes the recursive value to a shared place later can have a result for such
  a program. See `dead_anchor`, `knot_yield` and `stored_anchor` in `Examples.v`. All other copies
  of `x` get the recursive value. So `x = f (λ_. x)` is a correct definition for an unknown `f`,
  and linking completes it (`knot_const`, `knot_fork`). `preempt` replaces each binding that can
  yield too early.
- **Preemption.** `preempt_adequate` is about a finite schedule that has a result for `e`. When `e`
  fails for a schedule, the theorem says nothing about `preempt e`. `preempt e` can also fail for a
  schedule that stops `e` between 2 memory operations.
- **A turn that waits.** Unknown code can start threads, and a group does not have their functions.
  So a move of such a thread stays in the residual with all later moves.
- **2 turns of 1 thread.** A turn runs the thread again from its start. So the second turn asks for
  the outcome of `Call s v (st_next m0 m1)` after the first turn asks for the outcome of
  `Call s v m0`. When the first call is done, the second call has the same value. The 2 names do not
  show this, so the run before the linking has cases that cannot occur.
- **Failure.** A run that fails and a run that needs more fuel have the same result, that is no
  result. So a turn that has no end also has no result, and the chain ends before this turn.

## Tests

`Examples.v` runs these terms in the semantics and in the interpreter:

- a call of an unknown function that can write to a cell,
- the swap of 2 cells, and of 1 cell with 2 names,
- a module and a client that run apart and link later,
- 2 copies of a call that makes a choice,
- a binding that writes its anchor to the store,
- a copy of a cell between 2 writes of another thread,
- a call of an unknown function that starts a thread and yields,
- a parallel composition that waits for its 2 results,
- a group of 2 threads with an unknown function, before and after the linking of 2 functions,
- the translation of a race, of an atomic function, and of bindings that yield too early.

A program outside this directory ran random programs with random schedules. It compared 3 runs
after each turn: the semantics, the interpreter with pauses, and a separate interpreter in OCaml.
It ran 1,109,246 programs with 3,457,639 turns. The semantics and the interpreter with pauses
always agreed. The OCaml interpreter was different only at the first limit above.

A second check ran `preempt` on 15 small programs in the interpreter, for each schedule up to a
length of 5 to 14 turns. No run failed. 3 of these programs fail without the translation.

## Layout

| File | Content |
|---|---|
| `Syntax.v` | terms |
| `Domain.v` | shadows, values, states and traces, and the operations on them |
| `Semantics.v` | linking, and the denotation |
| `Reference.v` | the interpreter |
| `Names.v` | well-formed values, and the laws of the operations on anchors |
| `Interp.v` | laws of the interpreter |
| `Wf.v` | linking keeps well-formed values |
| `Order.v` | more fuel extends a trace |
| `Equiv.v` | linking and the renaming of anchors |
| `StandsFor.v` | the relation "stands for", and the lift |
| `Ops.v` | the operations on values that stand for a value |
| `Unique.v` | uniqueness, and the read of a cell |
| `Observer.v` | when a trace has a result |
| `Forward.v` | an outcome of the interpreter is an outcome of linking |
| `Backward.v` | an outcome of linking is an outcome of the interpreter |
| `Adequacy.v` | the theorems for 1 thread |
| `Alias.v` | 2 facts about aliases for an analysis |
| `Resume.v` | the interpreter for a program with threads |
| `Exec.v` | the run of a group of threads in the semantics |
| `Schedule.v` | the theorem for the run of a group, and for a program with threads |
| `Group.v` | linking commutes with the run of a group |
| `Chain.v` | the theorem for an infinite schedule |
| `Preempt.v` | the translation that lets a thread stop before each memory operation |
| `PreemptRel.v` | the relation between the values of a term and of its translation |
| `PreemptRun.v` | when the run of a translation simulates a run |
| `PreemptSim.v` | the translation simulates each term |
| `PreemptAdequacy.v` | the theorem for the translation of a program |
| `Examples.v` | the examples |
| `glossary.md` | the terms that this directory adds |

Each file starts with a header that tells what the file is for.
