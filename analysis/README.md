# The framework for modular analyses

This directory says what a sound modular analysis is. The key definition is a sound abstraction of
the linking of [../state/](../state/). Linking applies to open terms, because a shadow holds each
unknown part. So the abstract linking also applies to open terms, and an analysis can link the
parts of a program before the program is complete. The proofs use no axiom.

## Build

Run `make` in this directory with Rocq 9. It also builds `../state`.

## Files

| File | Content |
|---|---|
| `Signature.v` | the semantic operations, the denotation in an instance, the free instance |
| `Framework.v` | the conditions of a sound analysis, and the theorems |
| `Leaves.v` | a property of all leaves of a trace |
| `Worst.v` | the worst-case analysis, as an instance |
| `Label.v` | the terms with a label at each subterm, and the changes of the labels |
| `Table.v` | the closure analysis: the tables, the rules, and the theorem about precision |
| `Closure.v` | the soundness of the closure analysis for the result of a term |
| `Shift.v` | a change of the labels in a table |
| `Rename.v` | a change of the labels keeps the runs of the interpreter |
| `Points.v` | the soundness for each subterm that a run enters |
| `Program.v` | the functions of a program with distinct numbers |
| `Import.v` | the theorems about modules with a separate analysis |
| `Number.v` | the labels keep the meaning of a source program |
| `Threads.v` | the soundness for each thread and each schedule, and the theorems about source programs |
| `Solve.v` | a solver for the closure analysis |
| `Summary.v` | function summaries: a call links its inputs into the summary of the body |
| `Calls.v` | call strings, and the linking that uses a stored summary for each call |
| `CallExamples.v` | a solver for this linking, and examples with call strings |
| `Examples.v` | examples for the closure analysis |
| `Types.v` | types as interfaces, as an instance: the linking compares types and uses no shadow |
| `TypeExamples.v` | 1 analysis of a client for 2 libraries, and a cell that an unknown function gets |
| `Simplify.v` | the simplification of a table to its reachable places |
| `SimplifyExamples.v` | a library with a local call, before and after the simplification |
| `Top.v` | the top value, the rank of a shadow, and the abstract linking on the domain of `state/` |
| `Bound.v` | the analysis with a bound on the rank of shadows, as an instance |
| `BoundExamples.v` | programs with separate parts, for the bounds 0 to 3, and 2 terms with the same outcomes |
| `Valuation.v` | answers to the questions about shadows, before and after linking |
| `Cases.v` | the analysis with cases, as an instance, and assumptions about aliases |
| `TypeState.v` | the type-state analysis: summaries, linking, a swap and a yield |
| `Precond.v` | preconditions from the cases, for a term and for a caller, and the frame |
| `PrecondExamples.v` | the preconditions of `open x; close y` |
| `Abduce.v` | the search for the inputs to link with, for a summary with other start inputs |
| `AbduceExamples.v` | the search for 2 objects, and for a list cell with a library |
| `Stops.v` | the analysis with cases and demands, as an instance |
| `Contract.v` | contracts for the turns of a function, and the check of a group of threads |
| `Simulate.v` | the check of a function against its contract, with unknown functions in its body |
| `Interface.v` | interfaces of libraries, and the check of a library |
| `Interfere.v` | the search for the contracts of threads, and the theorem for each schedule |
| `ThreadExamples.v` | threads with a lock, clients without its code, and 5 libraries for the lock |
| `SpinLock.v` | a function that waits for the lock, with a contract that has a proof by hand |
| `Explore.v` | the cases of the run of a group before linking, and what the group needs |
| `ExploreExamples.v` | an unknown function between 2 threads, and 4 definitions of it |

[glossary.md](glossary.md) gives the terms.

## The conditions

An analysis has abstract environments, abstract states and abstract traces. It has a relation
"sound" for each of these types. It has 2 functions:

1. The abstract denotation `denote♯ e` is sound for the denotation of `e` at each fuel.
2. The abstract linking is sound (`link_sound`). That is, `link♯ σ♯ m♯ t♯` is sound for the trace of
   linking `σ` and `m` into `t`, when the 3 inputs are sound. The inputs can have unknowns.

The abstract evaluation is then `eval♯ e σ♯ m♯ = link♯ σ♯ m♯ (denote♯ e)`. It is sound by the
theorem `link_key`. An analysis can also give a different sound evaluation (`eval_sound`).

## The theorems

- `modular`: assume that `eval♯` and `link♯` are sound. Then `link♯ σ₀♯ m₀♯ (eval♯ e σ♯ m♯)`
  describes the outcome of `e` in the interpreter. The proof uses `link_link` of `state/`, which
  loses nothing. So a loss of precision comes only from the abstraction.
- `orders`: an analysis can first link the inputs, or it can first run the term. The 2 results
  describe the same outcome.
- `linked`: an analysis can analyze the 2 parts of a linked program separately.
- `denote_shows`: the abstract denotation of an open term describes its outcome in each
  environment and in each state.

## Function summaries

A summary of a function is the abstract denotation of its body. The parameter is a free variable of
the body. A call links the argument and the environment of the function into the summary.

- `call_link`: in the shadow semantics, a call is this linking.
- `call_exact`: a summary in the shadow semantics loses nothing.
- `call_sound`, `call_shows`: for an analysis with a sound linking, the abstract linking into a
  summary describes the outcome of the call.

1 summary is sufficient for all calls, and each call has its own result. In `add_calls`, 2 calls of
1 function keep their arguments separate. The closure analysis of the whole term with the depth 0
mixes them (`add_mixed`). The section "Call strings" has the 2 results in 1 table.

## An analysis as an instance

`den_in` is the denotation over a signature of semantic operations. The theorem `free_denote` says
that the denotation in the free instance is `denote`. An analysis gives an instance with abstract
values. Then 1 condition for each operation is sufficient (`ops_sound`, `denote_sound`).

- **No fixed point in the denotation.** `den_in` is a structural recursion on the term. A fixed
  point of an analysis is inside its linking.
- **Closures.** The operation for a function gets the term of the body and its abstract
  denotation. So an abstract closure can hold a summary, a term or a program point.
- **No anchors.** The operation `knot` gives the entry of a recursive binding. An abstract value
  holds no anchor.

`Worst.v` shows that the conditions are possible to satisfy. The theorem `worst_result` is an
example of a fact about all contexts. When the abstract denotation of an open term is a constructor
name, the interpreter gives this constructor in each environment and in each state.

## The 4 methods

A modular analysis is a sound abstraction of the linking. Section 6 of [main.pdf](../doc/main.pdf)
derives the 4 known methods from this definition:

| Method | Abstraction of an open term | Work of the linking | Files |
|---|---|---|---|
| worst case | no information about a shadow | none | `Worst.v` |
| interfaces | a type in each interface | compares the environment with the interface | `Types.v` |
| symbolic relational | the shadows | does each shadow | `Closure.v`, `Calls.v` |
| simplification | the reachable part of a table | does the abstract shadows of this part | `Simplify.v` |

### Types as interfaces

The abstract value of an open term is a set of pairs of an interface and a type. The abstract
linking is the composition of 2 sets of pairs (`link_ty`). So it uses no shadow and enters no body.

- `link_ty_ok`, `types_ok`: the linking and each operation are sound.
- `t_var` to `t_fork`, `t_sub`: the typing rules are lemmas about the instance.
- `typed_result`: a type describes the result of the interpreter.
- `interface`: a client has 1 analysis for all modules with the types of its interface. The theorem
  `client_result` is an example.

A type is an intersection of atoms. The atom of a function has a set of parameter names, so a type
also gives the control flow. The rule for a `case` has no condition for a branch that the type of
the scrutinee excludes. All cells have 1 type.

### Simplification

A linking reads a stored table only at some places. It starts at the place of the result and at the
places of the state. Then it follows the places that the atoms mention. The function `simple` keeps
only the atoms at these places.

- `simple_same`: a table and its simplification describe the same traces.
- `simple_link_ok`, `simple_link_incl`: the linking of the simplification is sound, and it is at
  least as precise.
- `cut_ok`: the same facts for a list of facts, with a test.

In `small_gain`, a simplified table has 7 of 40 facts. Its linking is more precise, because the
facts from a local call of the library are not in the table.

## A bound on the rank of shadows

The rank of a shadow is the number of the unknown operations around the unknown inputs. The analysis
`bounded k N` keeps each shadow with a rank of at most `k`. Each other shadow becomes the top value.
The bound 0 gives a worst-case method, and no bound gives the symbolic relational method. So these 2
methods are the ends of 1 parameter. Section 7 of [main.pdf](../doc/main.pdf) has the proof.

- **The domain** is the domain of `state/`. The top value is the shadow `top` of this domain, so the
  analysis adds no form. Linking keeps `top`, and `acmp` never says that 2 top values are
  equal.
- **The abstract linking** is the linking of `state/` with the fuel `N`. Without fuel it gives the
  top value. So 1 fuel is sound for the denotation at each fuel (`linkb_t_co`).
- **Demands.** An operation on the top value can hide a demand. So the abstract trace then has an
  unknown demand, that is a guard on the top value. A trace without an unknown demand has each
  demand of the denotation.
- **The relation** `co_vl` permits different anchors on the 2 sides, because the 2 linkings select
  different fresh names.

These are the main theorems:

- `link_k_ok`, `bounded_ok`: the 2 conditions of the framework, for each bound and each fuel.
- `bounded_result`: a leaf of the abstract denotation is sound for the result of the open term.
- `apart_result`: a leaf of the analysis with separate parts is sound for the linked program.

In `tag_ok`, the bound 1 gives 1 value and the bound 0 gives 2 values. The programs of `call_ok` and
`swap_ok` need the bound 2, and the program of `writer_ok` needs the bound 3.

## Cases and type-states

The analysis `cases k N` splits a result into cases. A case has conditions on the unknown values and
1 leaf. A condition says that 2 addresses are equal or different, or that a shadow has a
constructor. When the constructors are type-states, this is a bottom-up type-state analysis. Section
8 of [main.pdf](../doc/main.pdf) has the proof.

- **The operations.** A branch on an unknown cell adds the type-state of the cell to the case. A
  read after a write to an unknown address gives 1 case for each alias.
- **The abstract linking** gives values to the conditions. It removes each case with a false
  condition, and it keeps a condition that the inputs do not decide.
- **The relation** uses valuations. A valuation answers the questions about the shadows. It also
  speaks about a shadow that stands for no value.

These are the main theorems:

- `link_c_ok`, `cases_ops`: the 2 conditions of the framework, for each bound and each fuel.
- `cases_result`: for each run, some case has true conditions and tells the result.
- `under_ok`: a summary can assume that 2 addresses are not aliases. Linking checks the assumption.
- `open_close_ok`: a precondition for `open x; close y`, with a proof from the summary only.

In `open_close_linked`, a module decides the alias and the type-states, so 1 case stays. In
`swap_checked`, a module with 2 cells satisfies the assumption, and a module with 1 cell does not.

## Preconditions

The conditions of the cases with a good result give the preconditions of a term (`pre`). The
conditions are a normal form of the assumptions on the inputs. A condition is about 2 addresses that
the semantics cannot compare, or about a shadow. For a call, the abstract linking removes the
conditions that the caller satisfies. The other conditions are the preconditions of the caller
(`pre_link`). A cell that is apart from each write keeps its value.

These are the main theorems:

- `pre_ok`, `pre_link_ok`: each precondition is sufficient.
- `pre_all`, `pre_link_all`: no precondition is missing, when a test on the cases is true
  (`decided`).
- `pre_exact`: the result has a constructor exactly when 1 of the preconditions is true.
- `frame_ok`: a cell that is apart from each write keeps its value.

In `pre_oc`, the 5 cases of `open x; close y` with the result `closed` become 2 preconditions.

## Inputs to link with

A summary can start from inputs that are not unknown. For example, the start state can say that a
file is open. A caller runs the term in its own inputs. The search `abduce` finds the inputs to link
with. Their linking into the start inputs of the summary covers the inputs of the caller. This is
the abduction of the first paper.

- The names in the start inputs are the unknowns of a match with the inputs of the caller. A name
  can stand for a value, for the field of a cell, or for the environment of a library.
- The state to link with is the full state of the caller. A write in the start state tells that the
  cell has this value, and a second write of the same value has no effect.
- A solution can have missing conditions. The caller must ask them from its own callers
  (`abduce_pre`).

These are the main theorems:

- `abduce_covers`: the linking of a solution covers the inputs of the caller.
- `abduce_ok`: the linked summary is sound for the caller.
- `abduce_pre_ok`: the conditions for the callers of the caller are sufficient.

No theorem tells that the search finds each solution. The search has no solution when the start
inputs have a closure or the result of an unknown call.

## Threads

The analysis of threads is modular in the threads and in the libraries. It has 1 result for all
schedules, before the linking of the libraries. Each function has a contract. The contract is a
finite automaton, and 1 step is the part of a run between 2 yields. A step has the kinds of the
shared cells at its start, the writes, and the end. The end is a result or the next state.

There are 3 checks:

1. **A body** (`keeps`). The instance `stops k N` gives a summary to the body. The summary has the
   cases of the result and the cases of the demands. The check finds a simulation between the
   summary and the contract. A call of an unknown function takes a step of the contract of this
   function.
2. **A group** (`group_chk`). The check reads the contracts of the threads, and it reads no code. An
   action is the start and the writes of a step. So an action that takes a lock applies only when
   the lock is free.
3. **A library** (`lib_chk`). The first turn of the library gives its cells and its functions. Then
   each function has a check against its contracts. A library can use the library before it.

The analyst writes the contracts of a library. A search finds the contracts of the threads, and it
has no proof. The checks examine its result.

These are the main theorems:

- `link_s_ok`, `stops_ops`: the 2 conditions of the framework, for the cases with demands.
- `stops_result`: each run that stops has a demand that tells the state of the stop.
- `group_ok`: when each thread keeps its contract and the check of the group is true, the check
  describes each schedule.
- `sim_ok`: when there is a simulation, the function keeps the contract.
- `lib_ok`: when the check of a library is true, the library gives its interface.
- `analyze_ok`: the analysis tells the states and the results of the threads in the interpreter.
  This is true for each schedule and for each list of libraries with their interfaces.

In `client_states`, the analysis finds that a cell has the value of the thread with the lock. It
uses only the interface `lock_g`, and `client_own` then holds for each library with this interface.
The check accepts 3 libraries and rejects 2 wrong libraries (`lock_checks`). In `user_own`, a second
library uses the lock and hides it from the client.

`SpinLock.v` has a function that waits for the lock. The check of a body does not hold for it,
because the function calls itself. The contract has a proof by hand (`spin_lib`). The analysis of
the client does not change, and the program has no thread with the result `busy` (`spin_own`).

## The run of a group before linking

The analysis of `Interfere.v` needs contracts for the unknown functions. `Explore.v` needs no
contract, and it is about 1 schedule. The group of threads calls unknown functions, and it runs in
the order of a finite schedule. Each path of this run is a case. Its conditions ask what the unknown
functions do:

- if a call is done or stops at a yield (`Ans (Turn c)`),
- what a cell holds after the stop (`Deref (st_ans (Turn c)) a`),
- the value and the cells of a call that is done.

The preconditions of a property of the last configuration tell what the group needs from its library
(`needs`). These are the main theorems:

- `run_case`: each outcome of the interpreter has a case with true conditions.
- `linked_case`: the same after linking a library into the run.
- `run_needs`: each precondition is sufficient, for each library that satisfies it.
- `linked_needs`: each precondition that stays after the linking is sufficient.

The summary of the group is the exact run at a fixed fuel. A path without a leaf is a case that the
analysis does not know. The analysis does not use the top value. An unknown demand can hide a yield,
and the end of a turn must show each stop.

In `group_needs`, the first thread writes 1 to `x`, calls `g`, and reads `x`. The second thread
writes 2 to `x`. The analysis finds that `g` must not yield and must keep `x`, when the second
thread runs last. `kept_ok` gives this fact in terms of the interpreter. In `needs_moves`, `g`
calls an unknown function `h`, and linking changes the precondition to a condition on `h`.

## The closure analysis

This analysis finds the functions and the constructor values that a term can give. Its result is a
table. The table gives a set of atoms to each place of the program. An unknown value is an abstract
shadow in the table, for example "the result of a call of a function at the place `p`".

- **The abstract denotation** is the smallest table that obeys the rules for the open term.
- **The abstract linking** gives a value to each abstract shadow. It applies the rules only to the
  bodies that a resolved call enters. So it does not analyze the open term again.

**Labels.** Each subterm has a label. A label has a number (`pt`) and a call string (`cs`). The
number is the program point, and the call string is the context. A program has the empty call string
at each label. A place of the table has a label.

A closure of `state/` holds the denotation of its body, and 2 different terms can have the same
denotation (`same_trace`). So a closure does not hold the label of its function. For this reason
the function with the number `n` has the parameter name `par n`. A closure then shows its number,
and `state/` needs no change. The function `num` gives the labels and these parameter names to a
term. The theorem `number_runs` says that this change keeps the runs of a source program.

**Depth.** The analysis has a parameter `dep`, the largest length of a call string. A call enters
the body of a function in a context (`inn γ b`). The context is the call string `call ℓ` for the
label `ℓ` of the call. With the depth 0, each body has 1 context. The theorems about `cfa_link` hold
for each depth.

**Hidden names.** A parameter hides an unknown variable with the same name. So an abstract shadow in
an environment also has the names that the bindings above it hide. The open term `(λx. x) C1` then
gives only `C1` (`hides_ok`).

**Threads.** Each started thread is a call of its function with the unit value. So the analysis
enters the bodies of the thread functions. The cells of the store have 1 place, and each thread can
change them.

These are the main theorems about the result of a term:

- `cfa_link_ok`, `cfa_eval_ok`: the 2 conditions of the framework.
- `cfa_result`: the linked table covers the result of the interpreter.
- `cfa_no_loss`: the linked table has no fact that the analysis of the whole program does not have.
- `join_ok`, `join_no_loss`: the 2 parts of `Link e1 e2` can have separate tables. The result is
  sound, and it is at least as precise as the table of the link.
- `gain`: a term for which the linked table is more precise. The term calls the identity with `C1`,
  and the module that it links with calls the identity with `C2`. The linked table gives only `C1`
  to the first call. The analysis of the whole term gives `C1` and `C2`. The depth is 0, so the 2
  calls share the places of the body.

### The import of a stored result

2 modules with a separate analysis can have the same labels. The analyst adds a fixed amount to the
numbers of 1 stored table, and then links the 2 tables. The numbers in the call strings also get
this amount.

- `den_relabel`: the table with changed labels is the table of the module with changed labels. So
  the import needs no second analysis. The change of the labels must be injective, and it must
  commute with the call strings (`proper`).
- `ev_relabel`: the module with changed labels has the same runs, with different parameter names.
- `import_ok`: the linking with the changed table is sound.
- `shift_distinct`: a sufficient shift makes the numbers of the 2 modules distinct.

`linked_ok` and `mixed_ok` in `Examples.v` show the effect. Without the shift, the linked table is
sound, but it mixes the values of the 2 modules.

### The subterms that a run enters

`reach` is the relation between a term and the subterms that its run enters. A call enters the body
of the function in the context of the call. The run can fail after this point, or it can have no
end. These theorems need distinct numbers for the functions of the program.

- `cfa_points`: the linked table covers the environment and the result of each of these subterms.
- `cfa_calls`: the linked table has the function of each call.
- `import_points`: the same fact for the subterms of 2 modules. The second table is a stored table
  with changed labels.
- `call_reach`: each call of the interpreter is a step of `reach`.

### The threads of a program

A run of a program follows a schedule. A schedule gives the thread of each turn. These theorems hold
for each schedule. `is_prog` is the condition for a table of a program. The table can come from the
analysis of the whole program, or from the separate tables of its modules.

- `thread_points`: the table covers each subterm that a turn of a thread enters.
- `thread_cells`: the table covers each cell after the schedule.

A schedule is a finite list. The run of an infinite schedule is a chain, as `Chain.v` in
[../state/](../state/) defines it. The proofs about threads use the run `mexec`, which runs a thread
again from its start at each turn.

- `mexec_chain`, `mexec_fun`: 1 turn gives the next element of the chain of `mexec`. The chain has
  at most 1 element for each number of turns.
- `chain_rexec`: this chain has the states of the interpreter.
- `chain_points`, `chain_cells`: the 2 facts above hold for each turn of an infinite schedule. The
  turn can have no end.

### Source programs

A source program has no labels. Its variables and its bindings do not have the form of `par n`,
which is the character `_` with a number of ticks (`src`). `cfa_modules e1 e2` is the table of 2
source modules. It uses only the 2 stored tables with a shift of their labels.

- `source_cells`, `source_result`: the analysis of a source program is sound for its cells and for
  its result.
- `modules_cells`: the table of 2 source modules is sound for the cells of the linked program, for
  each schedule.
- `modules_no_loss`: this table is at least as precise as the table of the linked program.

### Call strings

A larger depth keeps the calls of a function separate. The change `trunc k` keeps the last `k` calls
of each call string. With this change, each fact of a table with a larger depth is a fact of the
table with the depth `k`:

- `deeper_den`, `deeper_link`: this is true for the abstract denotation and for the abstract
  linking.
- `deeper_prog`: this is true for a source program with threads.

The linking `cfa_link` applies the rules to the body of a function again for each context. The
linking `sum_link` does not enter a body. It uses the stored summary of the body (`cfa_sum`):

1. The analyst computes 1 summary for each body, in the unknown environment and with the empty call
   string.
2. A call in the context `γ` makes a copy of the summary. The copy has `γ` after each call string.
3. The table resolves this copy with the environment and the argument of the call.

The copy is a change of the labels, as the shift for an import. It changes only the call strings, so
it describes the same closures. These are the theorems:

- `sum_link_ok`, `sum_result`: the linking with summaries is sound.
- `sum_no_loss`: it is at least as precise as `cfa_link`. The depth must not be 0.
- `summed_ok`: each sound summary is sufficient, and not only the smallest table.

In `add_split`, 1 table with the depth 1 keeps the 2 arguments of `add` separate. In `sums_split`,
the 2 calls use 1 stored summary.

### The solver

The test `solved` is sufficient for a sound table. A list of facts that passes the test is also the
smallest table (`den_run_least`, `link_run_least`, `eval_run_least`, `prog_solved`, `link2_solved`).
So an example without an atom is a fact about the analysis. The linking with summaries has the test
of `slink_solved`.

## Limits

- **Types.** The file `Types.v` has no inference. It has no theorem that compares the precision of
  the types with the closure analysis.
- **Simplified tables.** They have no facts about the subterms of a module.
- **Summaries.** The theorems about `sum_link` are about the result of a term. The theorems about
  subterms and threads need a table that enters the bodies.
- **The bound on the rank.** There is no theorem that a larger bound is at least as precise. The
  analysis loses the address of an allocation after an unknown call with a rank above the bound. The
  trace of a function that calls itself can grow exponentially with the fuel.
- **Cases.** The analysis has no fixed point for a loop, so a function that calls itself uses the
  fuel. The number of cases can grow exponentially. The preconditions have no inductive predicate.
- **Threads.** The check of a body does not hold for a function that calls itself. Such a function
  needs a proof by hand for its contract. The analyst writes the contracts of a library. Only the
  first thread can start threads, and its first turn must have 1 case. A shared cell has only the
  kind of its value. So the analysis knows nothing about an address or a function in it.
- **Arguments of unknown functions.** The check fails when an unknown function yields and has a
  function as its argument. The names of 2 turns are comparable only when they have no closure.
- **The run of a group.** `Explore.v` is about 1 finite schedule. The number of cases can grow
  exponentially with the number of the unknown calls. It keeps cases that cannot occur, because the
  names of 2 turns of 1 thread do not show their relation. It does not separate a run that fails
  from a run that needs more fuel. For a group that starts from the empty store, it can miss each
  precondition before the linking.
- **Failure.** The semantics has 1 form for "no result". An analysis that reports a kind of failure
  needs a collecting semantics that separates the kinds.
- **Liveness.** A table says what a run can reach and what its cells can hold. It does not say what
  a run must reach. For example, it does not say that each started thread is done at some time.
- **Branches.** The rule for a `case` enters each branch. A rule that depends on the constructors of
  the scrutinee is more precise, but the proof about the largest table does not apply to it.
