# Plan: modular analysis as an abstraction of the shadow semantics

This plan is for a paper, and for the Rocq work that the paper needs. It starts from 2
developments. [../denot/](../denot/) has the module language. [../state/](../state/) adds a store, a
choice and threads. The terms are the terms of [../denot/glossary.md](../denot/glossary.md) and
[../state/glossary.md](../state/glossary.md). The section "Terms of the plan" adds some. The
references are at the end.

Steps 1, 2 and 4 to 11 are done. The author decided to skip step 3, because it adds nothing
fundamental to the semantics. Step 7 has a derivation for each of the 4 methods, and each
method has an instance in Rocq. The section "Decisions of the author" has the answers to 3
questions.

2 earlier texts of the author are the source of many parts:

- The **first paper** is "A Modular Static Analysis Framework via Shadow Semantics", in the
  repository `modular`. It has the framework, a closure analysis, and a sketch of the shadow
  semantics with memory (`cfa.tex`, "Analysis Sketch for Imperative Programs").
- The **type-state sketch** is in the repository `snt`, in `type-state-analysis/main.tex`. It has
  a bottom-up analysis for commands with a heap and no functions.

The plan has 4 parts:

- Part A adds a store and threads to the shadow semantics (steps 1 to 4).
- Part B shows that modular analyses are abstractions of the shadow semantics (steps 5 to 9).
- Part C compares the shadow semantics with LAGC semantics and with other work (steps 10 and 11).
- Part D analyzes a group of threads before the linking of its library (step 12).

## The claim

The paper makes 1 claim. The key definition of a modular analysis is a sound abstraction of
linking. Linking is a definition on open terms, and shadows make this definition possible. The claim
has 3 parts.

1. The shadow semantics is the standard semantics of an open term. It gives the term a meaning
   before an environment and a store exist, and it loses no result.
2. Each known method of modular analysis is an abstraction of the shadow semantics. The
   abstraction has 2 functions, an abstract denotation and an abstract linking.
3. The claim helps to design an analysis. The paper shows 1 analysis that the known methods do
   not give.

The language of the paper has functions, modules, recursive bindings, a store and threads.
`state/` has all of them.

Higher-order functions are the difficult case. [CC02] says that separate analysis is very
difficult when the dependence graph is not known in a modular way (its section 8.5). Its examples
are higher-order functions and virtual methods. The shadow semantics gives an exact meaning to
the unknown part in this case.

The framework claims soundness only. It does not claim that each modular analysis is as precise as
the analysis of the whole term. For the closure analysis, Rocq has a proof of this statement
(`cfa_no_loss` in `analysis/Table.v`). It also has an example with a strict gain (`gain` in
`analysis/Examples.v`).

## The rule for the design

The shadow semantics must be adequate and minimal. So each shadow, each node of a trace and each
guard must have a reason in the proof of adequacy. A case that only an analysis needs is a step
of this analysis. It is not a part of the semantics.

## The base

`denot/` and `state/` prove these facts with no axiom.

| Fact | Rocq | Use in the paper |
|---|---|---|
| `denote n e` is a structural recursion on `e`. It takes no environment and no state. | `denote` in `Semantics.v` | The analysis of a term does not read the terms that bind its free variables. |
| Linking a closed environment and a state into the denotation gives the result of the interpreter, and no other result. | `adequacy` in `state/` | The shadow semantics loses no result. |
| The denotation of a term has a result in a world exactly when the interpreter has a result there. | `denote_adequate` in `state/` | An analysis can be sound for each environment and each state, before linking. |
| A program with threads has the final states of the interpreter, for each finite schedule. | `schedule_adequate` in `state/` | An analysis of 1 thread is sound for each run of the other threads. |
| Linking into the run of a group of threads gives the same result as the run after the linking. | `group_link`, `group_commutes` in `state/` | A part of a program with threads is open code, and the claims about linking apply to it. |
| The run of a group with unknown functions does all moves of its threads. It has the outcome of the interpreter in each world. | `run_open` in `state/` | An analysis can combine the threads before the linking of their library. |
| For an infinite schedule, the program has the states of the interpreter after each number of turns. | `chain_adequate` in `state/` | An analysis is sound for a program that runs forever. |
| A switch before each memory operation is a translation of terms. The translation keeps each result of a program. | `preempt_adequate` in `state/` | The analysis of a translated program is sound for this model of threads. |
| 2 linkings have the same result as 1 linking. | `link_link` in `state/`, `call_a` and `call_b` in `denot/` | The order of the linkings does not change what an analysis is sound for. |
| A binding is recursive, also through a free variable and through the store. | `separate_knot` in `denot/`, `escape_result` in `state/` | The claim includes recursive modules. |
| The cases of a read lose nothing, and 2 allocations of a term do not alias. | `split_exact`, `own_apart` in `state/` | An analysis of the store can split the cases. |

`link_link` has 1 limit. An outer world gives a value to each unknown that remains after the 2
linkings. The fact of `denot/` has no such condition.

`own_apart` also has 1 limit. It needs the condition that no unknown computation makes the store
smaller. A history without a yield has this property.

These facts are about the outcome of a trace. They say nothing about the calls during a run.

## Terms of the plan

**shadow semantics**: the denotation and the linking of `state/`. Without a store it is `denot/`.

**standard semantics**: the semantics that an analysis abstracts.

**result function**: the function of a term that takes each closed environment `σ` to the value
of the term in `σ`. It is the usual `λσ. ⟦e⟧σ`. With a store it also takes the state.

**modular analysis**: an analysis of an open term that does not read the terms that bind its
free variables.

**transition trace**: the list of the pairs of stores of a thread [B96]. Each pair has the store
after a yield and the store at the next yield.

**call record**: the body and the environment of 1 call.

**collecting semantics**: the shadow semantics with a call record for each call.

**semantic operation**: an operation on values that `denote` and linking use. The read of a
variable and the application are examples.

**signature**: the semantic operations with their types. An **instance** of the signature is a
domain with 1 function for each semantic operation.

**free instance**: the instance of the shadow semantics. An operation computes on a known value,
and it makes a shadow on a shadow. Each unknown is a **generator**.

**abstract value**, **abstract state**, **abstract trace**: an element of the domain of an
analysis. It stands for a set of values, of states or of traces. The **top value** `⊤` stands for
each value.

**sound**: an abstract value is sound for a value when the set that it stands for contains the
value. The same word applies to states and to traces.

**abstract denotation**: the function `denote♯` of an analysis. It gives an abstract trace for a
term.

**abstract linking**: the function `link♯` of an analysis. It links an abstract environment and
an abstract state into an abstract trace.

**derive**: get `denote♯` and `link♯` from the soundness conditions by calculation.

**rank**: the largest number of the unknown operations on a path from a shadow to an unknown input.
These operations are a call, a yield, and the read of a variable, a field or a cell.

**method**: each of the 4 basic methods of modular analysis in [CC02].

# Part A. The semantics

## Step 1. The unknown state (done)

A denotation has 2 unknowns, that is an environment and a state. Section 2 of
[main.pdf](main.pdf) has the types, the equations of linking, and the statements. It also has an
abstract state for the worst-case method and for the type-state analysis.

### The form

| Form | Kind | Meaning |
|---|---|---|
| `Init` | computation | the unknown environment and the unknown state |
| `Call s v m` | computation | the call of `s` at `v` in `m` |
| `Ans c` | shadow | the value of the computation `c`, that is `c.v` |
| `Deref m a` | shadow | the value of the cell `a` in `m` |
| `New c k` | shadow | the address of allocation number `k` after `c` |
| `Pick c k` | shadow | the answer of choice number `k` after `c` |
| `st_ans c` | state | the state after `c`, that is `c.m` |
| `st_mt ω` | state | the empty store with the oracle `ω` |
| `st_ref m v`, `st_put m a v`, `st_flip m` | state | the state `m` after an allocation, a write or a choice |

`Init`, `Call`, `Deref` and the selectors `c.v` and `c.m` come from the first paper. `New`, `Pick`
and the form of a state as a history are additions.

### The decisions

- **Addresses.** An address is `New c k`. Linking computes it from the state, so linking renames no
  address.
- **Aliases.** `Deref m a` holds the state `m`, and linking compares the addresses later. A trace
  has no node for an alias.
- **Choices.** `Pick c k` is a function of the state. So 2 copies of a call shadow get the same
  answer. A choice node in the trace does not have this property, and it breaks adequacy.
- **Guards.** Only a demand that can have no answer has a guard. Step 4 adds the yield to these 4
  demands:
  - the read of a variable,
  - an unknown call,
  - the read of a cell or the write to a cell,
  - the use of an unknown value as a module.
- **Anchors in the state.** In `x = e1; e2`, the recursive value of `x` replaces the anchor in the
  state after `e1`.
- **The start state.** `denote` takes no state. For a later subterm, the denotation links the
  state after the earlier subterm into the denotation of the later subterm.

### Corrections to the sketches

The sketches of the first paper and of the type-state analysis were not in Rocq. The proofs show
these gaps:

| Sketch | Gap | Form in `state/` |
|---|---|---|
| `Deref(S.m, a)` holds only the unknown state. | A write that is not decided can change the cell. | `Deref m a` holds the state with its writes. |
| An address comes from an infinite set. | Linking must rename the addresses of 2 parts that run apart. | `New c k` |
| A memory is a set of cells for each partition into aliases. | The partition is not necessary for adequacy, and the number of partitions grows fast. | 1 history. `split` gives the partitions. |
| The memory of a recursive binding is not given. | The store can hold the anchor after its scope ends. | The recursive value replaces it. |
| A demand leaves no mark. | A term with no value gets a result when it does not use the answer. | A guard for each demand that can fail. |
| The read of a heap `([y],t) :: m` at `[x]` continues with a read at `[y]`. | It must continue with a read at `[x]`. | `split` |

### 2 points about traces

- **Size.** A leaf holds `c.v` and `c.m`, and each of them holds the computation `c`. So the size of
  a leaf doubles with each nested unknown call. The first paper writes `c` 1 time and gives it a
  name. A trace can bind a name for `c`, and linking then runs each call 1 time. This is near to
  the interaction trees of [XZH+20]. Adequacy does not need it, so the semantics keeps the copies.
- **Traces with no result.** `Bot` holds no state. The section "Decisions of the author" gives the
  reason.

## Step 2. A store (done)

`state/` has the terms `ref e`, `!e` and `e := e` of the first paper, and a choice. It proves
adequacy and the fact about 2 linkings with no axiom.

- The proof is 1 induction for each direction. The relation "stands for" connects a value with
  unknowns to a value of the interpreter in a world. The fact about 2 linkings is an instance of
  the same 2 theorems.
- `Examples.v` has the 3 examples of the first paper. They are the unknown call, the swap, and
  linking into memory.
- A program outside the repository compared linking with the interpreter on random programs. After
  the last change of the definitions it ran 600,000 programs, and it found no difference.
- A test on a prototype removed the guards 1 at a time. Each time, some program got a wrong
  result. This is evidence that the guards are minimal, not a proof.

Open points:

- After an unknown call, each read of a cell from before the call is a shadow. This is exact, but
  an analysis loses precision there.
- A delayed read holds each write before it. An analysis must select the writes to keep.

## Step 3. The collecting semantics (skipped)

The plan does not need this step for the other steps of Part A. An analysis of control flow needs
it in step 7. The text below is for this use.

An analysis of control flow abstracts the calls of a term, not only its result. The state holds
each unknown call, but it does not hold the calls of known functions. In `denot/` a call leaves a
guard with the environment of the body. In `state/` a call of a known function leaves nothing.

A state is a history. So a call record can be 1 more operation of the history, for example
`st_call m b σ`. The reads of the state ignore it. This form is an extension of the semantics
for the analysis of control flow. By the rule for the design it stays outside `state/`.

Work (Rocq):

- Add the call record to the state.
- Make the interpreter give the same call records.
- Prove adequacy for call records. That is, after the lift, the 2 semantics give the same call
  records.
- Prove that 2 linkings and 1 linking give the same call records.

The kinds of failure have the same status. The semantics has 1 form for "no result". It does not
separate a wrong operation, a use of a dead anchor and a lack of fuel. The author decided that an
analysis that reports a kind of failure builds a collecting semantics that separates the kinds.
So the semantics of `state/` gets no error value.

Open points:

- A term with no value also makes calls. So the collecting semantics must take the call records
  of each fuel, not only the call records of a finished trace.
- In a history, the recursive value replaces an anchor that leaves its scope. So a call record holds
  no dead anchor. Check this with the interpreter.
- A different form is a separate node of the trace for each call record.
- The collecting semantics of the first paper is a table. It gives the pairs of an environment and
  a value for each subterm. Check that call records are sufficient for the closure analysis of the
  first paper.

Done when: the 2 facts about call records are proved with no axiom.

## Step 4. Threads (done)

`state/` has the terms `fork e` and `yield`. Section 3 of [main.pdf](main.pdf) has the equations,
the statements and the proofs.

### The review of multirelations

Commit `aaef419` has a semantics with multirelations. There a trace relates an input to sets of
results, as a greatest fixed point. It was the second option for threads. The review tested it with
small proofs in Rocq outside the repository. The result is that a multirelation is not the
semantics of a thread. There are 4 reasons:

- **It is not adequate for a term without a result.** The call of a closure makes no step in the
  trace. So the greatest fixed point relates `(λx. x x) (λx. x x)` to each trace.
- **It is not minimal.** Linking keeps a union of sets of results. So the multirelation is an
  ordinary relation between an input and 1 result.
- **Copies of a shadow do not agree.** When a call has 2 results, linking selects a result for each
  copy of its shadow. The interpreter runs the call 1 time.
- **It does not give the parallel composition.** `x := 1; yield; x := 2` and `x := 2` have the same
  relation. In parallel with `y := !x`, only the first can write 1 to `y`. The same holds for each
  multirelation that is a function of this relation. [FS15] has the same limit in an algebra. There
  the parallel composition of 2 up-closed multirelations is only their meet.

A multirelation is useful 1 level higher. The semantics has 1 result for each oracle and each
schedule. These 2 statements are then predicates on the set of schedules:

- Some schedule gives a result with the property `P`.
- Each schedule gives a result with the property `P`.

So a multirelation can be the domain of an analysis.

### The form

| Form | Kind | Meaning |
|---|---|---|
| `Others m` | computation | the run of the other threads from the state `m` |
| `Turn c` | computation | the run of `c` up to its end or its next yield (step 12) |
| `st_fork m v` | state | the state `m` after the start of a thread with the function `v` |
| `st_next m m1` | state | the state `m`, with the state `m1` for the next yield |

### The decisions

- **The terms.** `fork` and `yield` are sufficient. A part of a thread without a yield is atomic,
  so an atomic block is not a term. A parallel composition that waits for its 2 results is a program
  with a cell and a loop. `Examples.v` has it.
- **The guard.** A yield is a demand, because it can have no answer. Without an answer the thread
  stops at this guard. The guard holds the state that the thread gives to the other threads.
- **No order of the threads in a denotation.** The denotation of a thread does not include the other
  threads. `Exec.v` runs a program for a schedule, and it links the answers of the other threads.
- **How a thread continues.** A turn runs the thread again from its start, with 1 more state in its
  script. A script is the list of stores of a transition trace. So the semantics needs no function
  that continues a thread.
- **A group of threads.** The run of a schedule also applies to a group with unknowns (`run`). An
  unknown function can yield, and `Turn c` names the outcome of its call. So the run does all moves
  of the threads that the group has. Unknown code can start other threads. A move of such a thread
  waits as a residual, and linking continues the run (`Group.v`).
- **Recursive bindings.** The author decided to accept `x = f (λ_. x)` for an unknown `f`. The
  semantics needs no change for this. Linking completes the binding when `f` does not yield. When
  `f` shows `x` to other threads at a yield, the use of this copy fails.
- **Preemption.** The author decided that a switch before each memory operation is the model of
  threads. It is a translation of terms (`preempt`), and not a change of the semantics. So the
  points of a switch are a choice for each language. `preempt_adequate` proves that the translation
  keeps each result of a program.
- **The anchor or a cell.** The right side of a binding can yield before its value is complete. Then
  the translation keeps the value in a cell. Each other binding keeps the anchor, because an unknown
  call cannot change a binding (`binding_known`).
- **The reference.** `Resume.v` is an interpreter that stops a thread and continues it. It does not
  run a part of a thread 2 times. `schedule_adequate` compares the semantics with this
  interpreter.

### What the proofs showed

- The 3 theorems for 1 thread keep their form. A result becomes an outcome, that is "done" or
  "stop".
- The rule for a yield needs a world that is not empty. Without this condition, "stands for" in the
  empty world is not the equality with the lift. Then the proof does not give the theorem for a
  program without unknowns.
- 2 allocations of a term are different cells only when no unknown computation makes the store
  smaller. A world can give each store to a yield, so this is a condition of `own_apart`.
- The start of a thread needs no guard, also when the function of the thread is unknown.

A program outside the repository compared the semantics with the 2 interpreters on random programs
and random schedules. It ran 1,109,246 programs with 3,457,639 turns. The semantics and the
interpreter of `Resume.v` always agreed.

### Limits

- **A yield before a recursive binding is complete.** The variable has no value at this time. So
  its copy in the store or in a started thread becomes the dead anchor. It stays dead, and its use
  fails. In the random tests, this is the only difference from an interpreter that writes the
  value to a shared place later.
- **A turn that has no end.** It has no result. So the chain of an infinite schedule ends before
  this turn. Fairness is not a limit, because it is a property of a sequence of states
  (`whole_adequate`).

# Part B. The analyses

## Step 5. The shadow semantics and the result function (done)

The ordinary denotational semantics gives an open term its result function. A reader will ask
why the result function is not the standard semantics. Section 4.1 of the document has the answer:

- **Linking computes a composition.** A shadow is a function in the form of data, as in the first
  paper. The denotation of a term has the result function as its function. The function of a linked
  trace is the composition of the 2 functions. These facts are adequacy with other words.
- **Each abstraction of the result function is an abstraction of the shadow semantics.** Examples
  are types, the relations of [MJ20] and the summaries of [SP81]. Such an analysis can use only the
  interpreter in its proof, and its linking abstracts the composition.
- **The data has a use.** A composition of functions is not a computation, so an analysis needs a
  representation. The call of an unknown function needs a name for the function, the argument and
  the state. A call shadow is this name.
- **The converse is false.** The bound of step 8 is an abstraction of the shadow semantics. But it
  is not a function of the result function. The terms `!x` and `x := !x` have the same result
  function. With the bound 1, the content of the cell stays only for the first term.

2 statements need care:

- "Linking applies to open terms" is not alone the reason for shadows. The composition of result
  functions also applies to open terms.
- An analysis that uses only the interpreter can have a definition of `link♯`. It is an abstraction
  of the composition.

The example of the bound is in Rocq (`same_result` and `rank_only` in `BoundExamples.v`). The other
facts need no proof, because adequacy holds for each closed environment and each state.

## Step 6. The framework (done)

The framework says 1 time what an analysis is and when it is sound. Each analysis of the later
steps uses it. The files are in [../analysis/](../analysis/).

### The form

The form is the theorem "Correct modular analysis" of the first paper. An analysis has a relation
"sound" with the traces of the shadow semantics, and it satisfies 2 conditions:

1. The abstract evaluation `eval♯` is sound (`eval_sound`).
2. The abstract linking `link♯` is sound (`link_sound`).

The second condition is the key. By the theorem `link_key`, `eval♯` can be `link♯` after `denote♯`.
Then condition 1 follows from condition 2 and from the soundness of `denote♯`.

2 parts are different from the first paper:

- The evaluation of `e` in `σ` and `m` is the linking of `σ` and `m` into the denotation of `e`.
- The proof uses `link_link` in the place of the Advance Lemma. The Advance Lemma is an inclusion
  between sets of results, but `link_link` is exact. So a loss of precision comes only from the
  abstraction.

The denotation uses values and states through a signature of semantic operations. An instance of
the signature gives a semantics:

- The shadow semantics is the free instance. The theorem `free_denote` says that the denotation in
  this instance is `denote`.
- An analysis is an instance with abstract values and abstract states. `denote♯` is the denotation
  in this instance. It is sound when each operation is sound (`ops_sound`).

The free algebra domain of [LL24] is the model for this form. The parts correspond in this way:

| [LL24] | Shadow semantics |
|---|---|
| the signature `entry`, `apply`, `join`, `widen` | the semantic operations |
| the generic analysis `analyse(D)` | the denotation in an instance |
| the term `Entry` | the unknown environment and the unknown state |
| the term `Apply(R, s)` | the shadows, for example `Read s x` and `Call s v m` |
| the functor `Q`, which computes when a query gives the value | an operation computes on a known value |
| the concretization, which maps each term to an operation on sets of states | linking, which maps each shadow to an operation on values |
| the generated program | the trace |
| the forward simulation and the backward simulation | adequacy, in its 2 directions |

[LL24] has no counterpart of linking, because no part of it replaces `Entry` in a result.

### The decisions

- **The operations.** There is about 1 operation for each form of a term. It applies after the
  subterms have values.
- **Fixed points.** `denote♯` is a structural recursion on the term. So a fixed point of an analysis
  is inside `link♯`. The analysis of a term reads no other term.
- **Closures.** The operation for a function gets the body as a term, and it gets the abstract
  denotation of the body. So an abstract closure can hold a summary, as in the first paper.
- **Anchors.** An abstract value holds no anchor. 1 operation gives the entry of a recursive
  binding, and it hides the anchor.
- **Entries.** An instance has a separate type for the entries of an environment.
- **Traces.** An analysis selects the parts of a trace that its relation describes, for example
  the leaves or the stops.
- **The word "free".** It is a name. There is no theorem that gives 1 map to each instance.

### The theorems

| Theorem | Statement |
|---|---|
| `link_key` | A sound `link♯` and a sound `denote♯` give a sound `eval♯`. |
| `modular` | `link♯ σ₀♯ m₀♯ (eval♯ e σ♯ m♯)` describes the outcome of `e`. |
| `orders` | The 2 orders of 2 linkings describe the same outcome. |
| `linked` | The 2 parts of a linked program can have separate analyses. |
| `denote_shows` | `denote♯ e` describes the outcome of `e` in each environment and state. |

`Worst.v` is the worst-case analysis as an instance. It shows that the conditions are possible to
satisfy. Its theorem `worst_result` is about each environment and each state of an open term.

## Step 7. The 4 methods (done)

[CC02] names 4 basic methods of modular analysis. Part 2 of the claim says that each method is
an abstraction of the shadow semantics. The names of the methods agree with [CC02]. Section 6 of
[main.pdf](main.pdf) has the 4 derivations.

| Method | Abstraction of an open term | What `link♯` does | Analysis to compare |
|---|---|---|---|
| worst case | the top value for each shadow | nothing | none |
| interfaces | a type in each interface | compares the environment with the interface | [BJ03], [TaJo94], [THV12] |
| symbolic relational | the shadows | runs each shadow on abstract values | [SP81] |
| simplification | the reachable part of a table | solves the constraints of this part | [FF99] |

2 parts of [CC02] are important for this step:

- The symbolic relational method gives a name to each external object and delays each external
  effect (section 7). A user of the part binds the names and runs the delayed effects. This is
  near to a shadow and its linking. So the shadow semantics gives this method an exact standard
  semantics with higher-order functions.
- When the dependence graph is not known, the delayed form can become the simplification method
  (section 8.5). Then only an abstraction makes the analysis fast. So the paper claims an exact
  base for an analysis, not a fast analysis.

The first paper has 2 analyses for this step:

- A closure analysis with a sound abstract linking. It keeps abstract shadows for each program
  point, and its linking is a least fixed point of inequalities. Its form is near to the
  simplification method.
- A function summary with call strings, as in [SP81].

These are the parts of the work:

- For each method, derive `denote♯` and `link♯` from the soundness conditions of step 6.
- For each method, show that the result is the known analysis, or state the difference.
- Derive an abstract linking that does not run the shadows again, as in [BJ03]. This is the
  hardest case. It shows that the work of linking is a property of the abstraction.

The closure analysis is in the files of `analysis/` from `Label.v` to `Examples.v`. Section 5 of
[main.pdf](main.pdf) has the statements and the differences from the first paper. The proof
satisfies the 2 conditions of step 6 directly, and it does not use the signature. These are the
results:

- The abstract linking is sound, and it applies the rules only to the bodies that it enters. In the
  first paper, a resolved call analyzes the whole table again.
- The linking of separate results is at least as precise as the analysis of the whole program.
- Each subterm has a label with a number and a call string. To import a stored table, the analyst
  adds a fixed amount to its numbers. This needs no second analysis (`den_relabel`).
- With distinct numbers for the functions, the linked table covers each subterm that a run enters
  (`cfa_points`, `import_points`). The parameter name of a function gives its number, so the
  semantics needs no change.
- The labels keep the runs of a source program (`number_runs`).
- The table covers each subterm that a thread enters, for each finite schedule (`thread_points`). It
  also covers each turn of an infinite schedule (`chain_points`).
- 2 source modules can have separate stored tables. The linked table is sound for the linked source
  program, for each finite schedule (`modules_cells`).
- A solver computes the tables. A test proves that a table is sound and that it is the smallest
  table.

#### Function summaries

The first paper gives the idea. The body of a function is an open term, and its parameter is a free
variable. A call is the linking of the argument and the environment into the summary of the body.
`Summary.v` has the general facts:

- In the shadow semantics a call is a linking, by the definition of the application (`call_link`).
- A summary loses nothing there (`call_exact`). A reviewer said that a summary from the unknown
  environment is not precise. This is true only for the abstraction, and not for the summary.
- For each analysis with a sound linking, the linking into a summary is sound for the call
  (`call_sound`, `call_shows`).
- 1 summary with 2 calls keeps the 2 arguments separate (`add_calls`).

2 points are different from the sketch of the first paper:

- The sketch has an inclusion between the result of a call and the linking of the summary. It is an
  equality here.
- The sketch puts the call site before each call string of the summary. But its rule for the call
  stack has the last call first. Let the body have a call at `q`, and let the site `p` call the
  body. The call string is then `q·p`. So the call site must go after each call string of the
  summary. The example of the sketch has only empty call strings, so it does not show this.

`Calls.v` has an analysis with 1 table for a whole program and with call strings:

- A label is a number with a call string of at most `k` numbers. With `k = 0` the analysis has 1
  context for each body. All theorems of the closure analysis hold for each `k`.
- The parameter name of a function depends only on the number. So a copy of a summary describes the
  same closures, and the semantics needs no change.
- A larger `k` never loses precision (`deeper_den`, `deeper_link`, `deeper_prog`).
- The linking with summaries does not enter a body. For each call it resolves a copy of the stored
  summary. The copy is a change of the labels, as for the import of a module.
- This linking is sound (`sum_link_ok`). It is at least as precise as the linking that enters the
  bodies, when `k` is not 0 (`sum_no_loss`).

This analysis has the form of the function summaries of the first paper. The theorems are an
addition. 1 point is open here. The theorems about subterms and threads have no proof for the
linking with summaries.

1 point is open for the closure analysis. The rule for a `case` enters each branch, because the
proof about the largest table needs this.

#### Interfaces, and a linking without shadows

`Types.v` has the method of interfaces. It is also the derivation for [BJ03], so 1 instance gives
the 2 parts of the work:

- The abstract value of an open term is a set of pairs of an interface and a type. The soundness
  condition gives the linking. It is the composition of 2 sets of pairs (`link_ty`).
- So the linking runs no shadow and enters no body. This work is a property of the abstraction.
- The types are intersections, and a function type has a set of parameter names. [BJ03] also has
  intersections and labels of functions.
- The definition of the types is 1 recursion on the domain. It needs no step index, also with
  functions in the cells. The reason is that the body of a function is a part of the function.
- The typing rules are lemmas about the instance.
- The rule for a `case` ignores a branch that the type of the scrutinee excludes. The proof about
  the largest table is not necessary here, so the open point of the closure analysis does not occur.

These are the differences from the known analyses. [BJ03] computes 1 principal typing for each part.
Here the set has all typings, and there is no inference. [THV12] also finds the part that does not
satisfy a contract. The semantics here has 1 form for "no result".

#### Simplification

`Simplify.v` keeps only the places of a table that a linking can read:

- A table and its simplification describe the same traces (`simple_same`). This is the property of
  [FF99] that a simplification keeps the observable behavior.
- The linking of the simplification is at least as precise (`simple_link_incl`), and it can be more
  precise (`small_gain`).
- [FF99] has more algorithms, which also make the reachable constraints smaller.

The proof depends on 2 properties of the closure analysis. An abstract read of a cell has the place
of its address, as the other shadows have the places of their parts. The description of an
environment needs no place for a hidden binding.

#### Open points

- An algorithm that finds an interface.
- A theorem that compares the precision of the types with the closure analysis.
- The theorems about subterms and threads for the types.

The document has the 4 derivations, and each method has an instance in Rocq.

## Step 8. An analysis with a bound on the rank of shadows (done)

The analysis has a parameter `k`. A shadow with a rank above `k` becomes the top value. With `k = 0`
the analysis is a worst-case method. With no bound it is the symbolic relational method. So 2 of the
known methods are the 2 ends of 1 parameter. The first paper and the type-state sketch do not have
this analysis.

The files are `Top.v`, `Bound.v` and `BoundExamples.v` in [../analysis/](../analysis/). Section 7 of
[main.pdf](main.pdf) has the definitions and the proof.

#### Results

- The analysis is an instance for each bound and each fuel (`link_k_ok`, `bounded_ok`). The main
  theorems come from the framework (`bounded_result`, `apart_result`).
- The domain and the linking are those of `state/`. The top value is a shadow of this domain, that
  is the value after a yield in the empty store.
- The linking of the analysis has a finite fuel, and it gives the top value when the fuel ends. So
  1 computation is sound for the denotation at each fuel.
- The examples compute with `vm_compute`. In `tag_ok`, the bound 1 gives a smaller result than the
  bound 0. A call of an unknown function needs the bound 2. The unknown call of `state/Examples.v`
  needs the bound 3.
- With no bound, the abstract denotation of 2 terms of `state/Examples.v` is their denotation.

3 points are different from the first version of this step:

- The rank also counts the read of an unknown cell and the run of the other threads. These 2
  operations are part of the unknown state.
- The bound alone does not make the analysis finite. The analysis also needs the fuel for a function
  that calls itself.
- The bound also applies to a variable that the term binds. The reason is that the framework
  analyzes the body of a binding separately.

#### Open points

- A theorem that a larger bound is at least as precise.
- An address with a number for each unknown call. Then the analysis keeps a cell that the term
  allocates after a call with a rank above the bound.
- A trace of a smaller size. The linking runs a call for its value and again for its state.

## Step 9. An analysis of the store, and an analysis of threads (done)

Each addition of Part A needs an analysis that uses it. Section 8 of [main.pdf](main.pdf) has 5
analyses. The files are in [../analysis/](../analysis/), from `Valuation.v` to `ThreadExamples.v`.

- **The store, with a split by conditions.** The type-state sketch is an instance. A summary is a
  list of cases. A case has a history and a set of conditions on aliases and type-states.
- **The store, with an assumption about aliases.** The first paper analyzes the swap with the
  assumption that `x` and `y` do not alias. The assumption removes cases, and linking checks it.
- **The preconditions.** The conditions of the cases with a good result give a precondition of the
  term. For a call, the abstract linking gives the preconditions of the caller.
- **The abduction of the first paper.** A summary can start from the inputs `Σ`, and the term must
  run in the inputs `Σ₁`. The search `abduce` infers the inputs `Σ₀` to link with, such that the
  linking of `Σ₀` into `Σ` covers `Σ₁`.
- **The threads.** The analysis of 1 thread uses a set of actions of the other threads. The idea is
  from [M14]. For the author, this is the most valuable analysis of the paper. So it has a proof in
  Rocq.

#### Results

- The type-state analysis is an instance for each bound and each fuel (`link_c_ok`, `cases_ops`,
  `cases_result`, `apart_case`).
- The check of an assumption is a question to the abstract linking. The inputs satisfy `a ≠ b` when
  the condition `a = b` has no case after linking (`under_ok`).
- The conditions are a normal form of the assumptions on the inputs. So the preconditions need no
  search. The preconditions are sufficient, and a test shows that none is missing (`pre_ok`,
  `pre_all`, `pre_exact`). The same theorems apply after a linking, so a caller needs no second
  method (`pre_link_ok`, `pre_link_all`).
- Abduction is a match of `Σ` with `Σ₁`, and it needs no search for a frame (`abduce_ok`). `Σ₀` can
  have a library and the fields of a cell.
- The analysis of threads has a theorem about each finite schedule of the interpreter
  (`analyze_ok`). Step 12 gives the form of this analysis for an unknown library.
- The summary of a thread needs 1 analysis. The search for the actions only decides the conditions
  of the summaries. The analysis of [M14] analyzes a thread again in each iteration.
- A thread is an open term. In `ThreadExamples.v`, 2 threads use a lock from a library. The summary
  of a thread does not have the library. The analysis finds that a thread with the lock owns the
  cell.

7 points are different from the sketches and from the first version of this step:

- The relation of `state.tex` with 1 set for each world is not sufficient for linking. A part of an
  input can stand for nothing in a world. So the proof uses valuations.
- The type-state sketch has a wrong address in the rule for a read. After a different write, the
  read must continue with its own address.
- The type-state sketch says that an unknown address is never an address of the term. This is false
  when an address of the inputs has no cell. The analysis keeps this case.
- The summary of a thread also needs the state at each yield. A thread that stops there has no leaf,
  but the other threads see its writes. So the summary has the demands of each path (`Stops.v`).
- An analysis can lose a demand when a value becomes the top value. The abstract trace shows this
  with an unknown demand. The analysis of step 8 needed this change.
- A set of the possible writes of each thread is not sufficient for a lock. An action also holds the
  kinds of the shared cells at the start of the turn.
- The first version had a check with a bound on the number of turns. A contract with a loop removes
  the bound (step 12).

#### Open points

- A fixed point for loops. The type-state sketch has an iteration and no abstraction for it.
- A check for functions that call themselves. A contract can describe such a function (step 12),
  but the proof is by hand.
- Shared cells that hold addresses or functions. The analysis keeps only the kind of a constructor.
- Threads that start threads.
- Preconditions with inductive predicates, as in [CDOY09].
- A theorem that abduction finds each solution, and abduction for start inputs with closures.

# Part C. The comparison

## Step 10. LAGC semantics

Status: done. [../lagc/](../lagc/) has the proofs, and section 9 of the document has the shared
principle, the translation and the written proofs.

LAGC semantics [DHH+24] is the nearest framework. It also separates an abstract local level from
a concrete global level. The facts in this step come from the TOPLAS text.

| Topic | LAGC semantics | Shadow semantics after Part A |
|---|---|---|
| an open program | The local level evaluates 1 statement to the next continuation marker. The marker holds the code of the rest, and the global level evaluates this code in a concrete state. | The denotation is for the whole open term. |
| an unknown | A symbolic variable. The global level maps it to a concrete value. | A shadow. Linking also takes an environment that is open. |
| functions | A global table of methods. A method can be recursive, but it is not a value. | Functions and modules are values. |
| the store | Program variables, and fields that are private to an object. | Addresses are values. |
| other threads | The marker keeps the code, and the global level runs it after the other threads. | A shadow for the state after each yield. |
| a run with no end | A trace is finite by definition (definition 2.12). An infinite trace is the limit of finite traces (definitions 3.3 and 5.8). | The chain of the states after each turn (`chain_adequate`). |
| a part without a switch that has no end | Not defined. So an atomic block has no loop (section 5.2). | No result. |
| the states during a run | The trace has each state. A step without an effect adds no state (example 3.6). | A run of a schedule has the state after each turn. |
| messages and futures | Events, with a condition on the trace. | No special form. A program can use a cell. |

LAGC semantics, [LL24] and the shadow semantics have 1 principle. An operation with an unknown
operand stays as a term, and a later step interprets the terms. The 3 works keep different
operations, and they permit different interpretations. The paper makes these claims:

1. **The local level is an instance.** A statement is a group of threads with 1 denotation. The
   local level of LAGC is a run of this group in symbolic states, and each turn is a linking. The
   concretisation is a linking of the result (`local_link`).
2. **Linking applies to more unknowns.** A concretisation gives concrete values to symbolic
   variables. Linking also gives functions, modules, addresses and states, and the result can stay
   open. 2 linkings agree with 1. [DHH+24] has no counterpart of this fact. Its nearest fact is
   lemma 4.5, that is about contexts of the sequential language.
3. **A denotation has no source code.** [DHH+24] considered the transition traces of [B96] and
   decided against them, because they are infinitely large objects (section 9). It keeps the code in
   their place. A shadow for the state after a yield stands for each possible store. So 1 trace is
   sufficient for all stores.
4. **The shared-memory language has the same runs** (`lagc_den`, `den_lagc`).

The paper does not claim that the shadow semantics is more general than LAGC semantics:

- The translation compares 2 languages and not 2 frameworks. A language with functions, cells and a
  choice can encode most features.
- LAGC gives the order of messages with a condition on the trace. Here a program must implement it.
- The unknown store after a yield is an idea of [K19].

What the work gives:

- The local level in a symbolic state, and the proof that the concretisation agrees with it
  (`slocal_conc`, `conc_slocal`).
- The theorem that the local level is a linking (`local_link`), also for a statement with parallel
  branches. Each symbolic run has a schedule that does not depend on the values of the symbolic
  variables (`local_codes`).
- The run of a group of threads in a state with unknowns, in [../state/](../state/) (`run`,
  `link_run`). A turn that calls an unknown function has 1 branch for each outcome of the call.
  Linking commutes with this run for each group, each schedule and each world (`group_link`,
  `group_commutes`). `local_link` and `schedule_adequate` are instances.
- The translation of a program (`trp`). 1 step of LAGC is 1 turn. The rest of a program is a
  function, a parallel composition has a join cell, and a call is a `fork`.
- The theorem in 2 directions (`lagc_den`, `den_lagc`). For each sequence of choices there is 1
  schedule, and the converse. The schedule does not depend on the number of steps. So the theorem
  is also about infinite runs.
- The rules of LAGC as relations, and a proof that they agree with the functions of the theorem
  (`rules_run`).

The first form of the theorem in this plan was "the states of the LAGC trace are the states after
the turns". That is not correct for an atomic block, because the trace also has the states inside
the block. The theorem is about the state at each continuation marker.

Limits:

- `local_link` compares the 2 sides after the second linking.
- `local_link` is about the steps of 1 statement. The start of a method is a step of the global
  level, and only `lagc_den` and `den_lagc` have it.
- `local_link` gives a schedule for each symbolic run. It has no converse.
- `local_link` does not say that each turn runs before the second linking. The examples compute
  this.
- The theorems exclude a parallel composition and a guard in an atomic block, local memory, input
  and messages. `Features.v` has a test for them, and it is not a proof.
- Futures and objects have no translation and no test.
- `lagc_den` and `den_lagc` do not compare events.
- An infinite run is a sequence of choices. The selection of these choices from a run of the rules
  needs an axiom of choice.

An Isabelle mechanization of sections 2, 3 and 5 of [DHH+24] exists [H22]. It has no infinite trace.

## Step 11. Related work (done)

Section 10 of the document gives a position for each work. `doc/citations.bib` has the
bibliography. This step found 5 facts that change the claims of the paper.

- **Composition of analyses is not a new idea.** [CDG93] analyzes the modules of a logic program.
  There the abstract meaning of a module is its analysis, and the composition of the abstract
  meanings is the composition of the analyses. The paper adds an exact linking for 1 language with
  functions as values, recursive modules, a store and threads.
- **1 analysis of each thread is not a new idea.** [SW10] gives each read of a shared cell a fresh
  variable, and it analyzes each thread 1 time. Its programs are complete, and it has a bound on
  loops and recursion. The analysis of step 9 has open threads and no bound on the schedule.
- **Relations of open terms compose.** [MJ20] has a sound and complete relation for a functional
  language, and a modular analysis from it. The call of an unknown function gives no information
  there. Step 5 has the correct argument.
- **Game semantics has open programs with functions and a store.** [LT20] verifies a library for
  each possible client. Its denotation is a set of traces of calls and returns, with a bound. The
  models of [JM21] are fully abstract, and the shadow semantics is not.
- **Linking for compilation is near.** [KTO26] makes linking the application of a compiled module.
  Its language has no store and no threads, and it has no static analysis.

The section also gives a position for the works that this plan named before:

- **LAGC without continuations [K19].** The idea of an unknown store after a yield is from there.
- **Transition traces [B96], [BHN16], [DKL22], [DKL25].** A denotational semantics for functions, a
  store and threads exists. [BHN16] has recursion, but a cell cannot hold a function. [DKL22] and
  [DKL25] have no recursion. A trace there has concrete stores.
- **Cooperative threads [AP10].** `yield` as the only point of a switch is from there.
- **Compilation by abstract interpretation [LL24].** The free algebra as the result of an analysis
  is from there. Its language has no function calls and no memory.
- **Interaction trees [XZH+20], [HIT25].** The rest of a program after an event is a function of the
  host language.
- **Partial evaluation [D96].** A shadow is a neutral term, and a denotation is a residual program.
- **Function summaries [SP81], contracts [THV12], heap analyses [CDOY09], [MRV12].**

3 limits are important for a reader. The analyses have no implementation outside Rocq, they have
no domain for numbers, and there is no experiment with real programs.

## Step 12. A group of threads before linking (done)

The first analysis of threads in step 9 combined the threads only after the linking of the library.
This step combines the threads first. It has 2 analyses. The first analysis tells what the group
needs from the library, for 1 schedule. The second analysis has 1 result for all schedules, and it
uses contracts of the library.

### The form (done)

The outcome of a computation is done or stopped. `Ans c` and `st_ans c` name the parts of an outcome
that is done. The state of a stop had no name, so a run stopped at the first unknown call. `Turn c`
gives this name.

The author gave the criterion for a constructor. A constructor marks 1 semantic operation. An
operation needs its own constructor when a case analysis on the other shadows cannot express it.

- The operation of `Turn` is `cut`, that is the run up to the next yield.
- 2 functions can have the same outcome when they are done, and different states when they stop. So
  the other shadows cannot express `cut`.
- `Others m` names what a thread gets from the other threads. `Turn c` names what unknown code gives
  to them. In the terms of rely and guarantee, the first is the rely part and the second is the
  guarantee part.

`denote` does not change, and `group_link` keeps its statement. `run_open` says that the run of a
group with unknown functions does all moves, and that it has the outcome of the interpreter.

### The cases of a run (done)

`Explore.v` analyzes a group for 1 finite schedule. The cases of its run have the conditions of step
9, and the preconditions of the good cases are the needs of the group.

2 parts of the design for this step were not correct:

- **The observer.** The design had no change in the definition of a sound observer. But a branch on
  `Ans (Turn (Call s v m))` is a demand without a guard before it. So `sound` has 1 more field
  (`so_turn`).
- **The top value.** The design used the abstract linking of step 8 for `Turn c`. An unknown demand
  can hide a yield, and `cut` must show each stop with its state. So the abstract linking has no
  rule for `Turn c`. The summary of a group is the exact run at a fixed fuel. A path without a leaf
  is a case that the analysis does not know.

### The check for all schedules (done)

A contract describes the turns of 1 function. It is a finite automaton, and a segment is a turn with
its start store, its writes and its end. The end is `done` with a kind, or `stop` with the next
state. So a contract is an abstraction of `Turn c`, and it can have a loop.

There are 3 checks, and each check reads 1 part of the program:

1. The summary of a function has a simulation in its contract (`Simulate.v`). The function can call
   unknown functions with contracts.
2. The contracts of the threads agree with each other (`Contract.v`). This check reads no code.
3. A library has the contracts of its interface (`Interface.v`).

`analyze_ok` is about each list of libraries with their interfaces, and about each finite schedule.
The analysis of the client occurs 1 time. In `ThreadExamples.v`, 1 client is correct with 3
different libraries for a lock, and the check of 2 wrong libraries fails. A second library uses the
first library and hides the lock.

The design had 2 other forms, and both were not general:

- **A history for each turn.** The check of step 9 followed the stores at each turn. With an unknown
  function that yields in a loop, the number of histories is not finite.
- **A set of waits.** This check keeps only the numbers of the demands. It loses the relation
  between the answer of a call and the later conditions.

A point has the demand, the outcomes before it, and the state of the contract. The number of points
is finite, and the names of an earlier turn keep their values (`R_snoc`). So the check needs no
bound on the number of turns.

`SpinLock.v` has a function that waits for the lock. Each summary of its body has an unknown demand,
so the check does not hold. For larger bounds, the check did not end in 25 seconds. But its contract
has a proof by hand, and the analysis of the client does not change. The result is then that no
thread gives `busy`.

A check that is modular in the threads and in the procedures is not an idea of this work. [FFQ02]
checks 1 thread at a time, with an assumption of the programmer about the other threads. [FFQS05]
also uses specifications of the procedures.

Limits of the check for all schedules:

- The analyst writes the contracts of a library. The search finds the contracts of the threads.
- A function that calls itself needs a proof by hand.
- A thread cannot start a thread, and the first turn has 1 case.
- When an unknown function yields, its argument cannot be a function.
- A thread that fails has no final state, so the theorem does not speak about it. The theorem also
  does not say that a thread that waits becomes done.

Limits of the cases of a run:

- Each schedule has its own run, and the number of cases can be exponential.
- A turn runs a thread again from its start. The names of the calls in 2 turns do not show their
  relation, so the analysis keeps cases that cannot occur.
- After an unknown call, each cell has an unknown content, also a cell that the function cannot
  reach.
- For a group that starts from the empty store, the analysis can miss each precondition before the
  linking. The test for a contradiction does not compare 2 oracles.

## Order of the work

The steps are in the order of the work, with 1 exception. Step 7 needs step 3 only for the
analyses of control flow.

## Decisions of the author

- **The size of a leaf.** The semantics keeps the copies of an unknown computation, and a trace
  binds no name for it.
  - Adequacy does not need a name. A computation has 1 result for each input, so its copies agree.
  - The copies are only in the semantics. The operations of an analysis compute an abstract trace
    without the exact trace, so an analysis can select a domain with no copies.
  - An example is the term `f (f (... A))` with 6 calls. Its value has 63 copies of a call. The
    table of the closure analysis has 47 facts, and each more call adds 7 facts.
  - The bound `k` on the rank limits the nesting of the calls, so a call above `k` adds no copy.
    With no bound, an analysis on this domain keeps all copies.
- **The state of a trace with no result.** `Bot` holds no state. A thread that stops has its state
  in a guard. The chain of the finite schedules gives the states of an infinite run.
- **The form of a call record.** No analysis needs a call record. The theorem about subterms
  covers each call of a run, also for an infinite schedule (`chain_points`).

## References

`doc/citations.bib` has the works that the document cites. This plan uses the text of [DHH+24] and
[K19]. It uses parts of the text of the other works, with these exceptions:

- It uses only the abstracts of [CDG93], [FF99], [FFQS05], [MRV12] and [TaJo94].
- It uses the slides of a talk on [MJ20].
- [B96] comes from the descriptions in [BHN16], [DHH+24] and [DKL22].

- [AP10] M. Abadi, G. Plotkin. A model of cooperative threads. arXiv 1009.2405, 2010.
- [B96] S. Brookes. Full abstraction for a shared-variable parallel language. Information and
  Computation 127(2), 1996.
- [BHN16] N. Benton, M. Hofmann, V. Nigam. Effect-dependent transformations for concurrent
  programs. PPDP 2016.
- [BJ03] A. Banerjee, T. Jensen. Modular control-flow analysis with rank 2 intersection types.
  Mathematical Structures in Computer Science 13(1), 2003.
- [CC02] P. Cousot, R. Cousot. Modular static program analysis. CC 2002, LNCS 2304.
- [CDG93] M. Codish, S. K. Debray, R. Giacobazzi. Compositional analysis of modular logic programs.
  POPL 1993.
- [CDOY09] C. Calcagno, D. Distefano, P. O'Hearn, H. Yang. Compositional shape analysis by means
  of bi-abduction. POPL 2009.
- [D96] O. Danvy. Type-directed partial evaluation. POPL 1996.
- [DHH+24] C. C. Din, R. Hähnle, L. Henrio, E. B. Johnsen, V. K. I Pun, S. L. Tapia Tarifa.
  Locally abstract, globally concrete semantics of concurrent programming languages. TOPLAS
  46(1), 2024. The text of the plan is HAL hal-04732946. The preprint is arXiv 2202.12195, 2022.
- [DKL22] Y. Dvir, O. Kammar, O. Lahav. An algebraic theory for shared-state concurrency. APLAS
  2022, LNCS 13658.
- [DKL25] Y. Dvir, O. Kammar, O. Lahav. A Brookes-style denotational semantics for
  release/acquire concurrency. TOPLAS, 2025.
- [FF99] C. Flanagan, M. Felleisen. Componential set-based analysis. TOPLAS 21(2), 1999.
- [FFQ02] C. Flanagan, S. N. Freund, S. Qadeer. Thread-modular verification for shared-memory
  programs. ESOP 2002, LNCS 2305.
- [FFQS05] C. Flanagan, S. N. Freund, S. Qadeer, S. A. Seshia. Modular verification of
  multithreaded programs. Theoretical Computer Science 338(1-3), 2005.
- [FS15] H. Furusawa, G. Struth. Taming multirelations. arXiv 1501.05147, 2015.
- [H22] N. Heidler. Mechanization of LAGC semantics in Isabelle. arXiv 2202.08017, 2022.
- [HIT25] A. M. Fadaei Ayyam, M. Sammler. HITrees: higher-order interaction trees. arXiv 2510.14558,
  2025.
- [JM21] G. Jaber, A. S. Murawski. Complete trace models of state and control. ESOP 2021.
- [K19] E. Kamburjan. Behavioral program logic and LAGC semantics without continuations
  (technical report). arXiv 1904.13338, 2019.
- [KTO26] J. K. A. Khan, J. Tan, B. C. d. S. Oliveira. Linking as evaluation: correct separate
  compilation via first-class environments. arXiv 2611.04993, 2026.
- [LL24] D. Lesbre, M. Lemerre. Compiling with abstract interpretation. PLDI 2024, PACMPL 8,
  article 162.
- [LT20] Y. Lin, N. Tzevelekos. Symbolic execution game semantics. FSCD 2020.
- [M14] A. Miné. Relational thread-modular static value analysis by abstract interpretation.
  VMCAI 2014.
- [MJ20] B. Montagu, T. Jensen. Stable relations and abstract interpretation of higher-order
  programs. ICFP 2020.
- [MRV12] R. Madhavan, G. Ramalingam, K. Vaswani. Modular heap analysis for higher-order
  programs. SAS 2012.
- [SP81] M. Sharir, A. Pnueli. Two approaches to interprocedural data flow analysis. In Program
  Flow Analysis: Theory and Applications, 1981.
- [SW10] N. Sinha, C. Wang. Staged concurrent program analysis. FSE 2010.
- [TaJo94] Y. M. Tang, P. Jouvelot. Separate abstract interpretation for control-flow analysis.
  TACS 1994, LNCS 789.
- [THV12] S. Tobin-Hochstadt, D. Van Horn. Higher-order symbolic execution via contracts. OOPSLA
  2012.
- [XZH+20] L. Xia and others. Interaction trees: representing recursive and impure programs in
  Coq. POPL 2020.
