# A comparison with LAGC semantics

LAGC semantics is a framework for languages with threads. Its local level runs 1 statement up to the
next marker. Its global level puts the traces of the local level together. This directory translates
its shared-memory language into the language of [../state/](../state/). The proofs use no axiom.
They give 2 results:

- The local level of LAGC in a symbolic state is a linking of a denotation, and the concretisation
  is a second linking. The statement has no parallel composition.
- The 2 semantics have the same runs, also when a run is infinite.

## Build

Run `make` in this directory with Rocq 9. It also builds `../state`.

## Files

| File | Content |
|---|---|
| `Source.v` | the source language, its 2 levels as functions, and the conditions on a program |
| `Rules.v` | the 2 levels as rules, and the proof that the functions agree with the rules |
| `Translate.v` | the translation into the language of `state/` |
| `Run.v` | runs of the interpreter without fuel |
| `Expr.v` | the terms for arithmetic and for conditions |
| `Methods.v` | the module of the methods |
| `Relate.v` | the code of an active part, and the effect of a step |
| `Step.v` | the step of a statement is 1 turn |
| `Pool.v` | the step of a pool is 1 turn, and the start of a method is 1 turn |
| `Turns.v` | the step of a configuration is 1 turn |
| `Start.v` | the first turn |
| `Compare.v` | the theorems |
| `Examples.v` | the results of 5 programs on the 2 sides, and an infinite run |
| `Symbolic.v` | the local level in a symbolic state, and its concretisation |
| `Link.v` | the theorem that the local level is a linking |
| `LinkExamples.v` | the paths of 1 program in a symbolic state on the 2 sides |
| `Features.v` | a test for features that the theorems exclude |

[glossary.md](glossary.md) gives the terms.

## The source language

The language is the language of section 5 of the LAGC paper, without its local memory and its input.
A program has global variables, methods with 1 parameter, and a main statement. The statements are:

- the empty statement, the assignment, the conditional, the sequence and the loop
- `Co r s`, the parallel composition of 2 statements
- `Atomic s`, a statement without a marker inside
- `Call m a`, a call that does not wait for the end of the method
- `Await b s`, a guard that waits until `b` is true

The theorems have these conditions on a program (`okP`):

- The global variables have different names.
- Each statement has only the global variables and the parameter of its method.
- Each call has a method.
- The body of an atomic statement has no loop, no parallel composition and no guard.

## The translation

- A variable is a cell. The parameter of a method is also a cell.
- Each statement waits at a yield, or it is the start of a thread. Then it runs to the next marker.
  So 1 step of the source program is 1 turn.
- The rest of the program is a function. A loop is a recursive function.
- A parallel composition starts a thread for its right branch. The 2 branches share a join cell. The
  branch that ends last runs the rest.
- An atomic statement is a term without a yield.
- The methods are the functions of 1 recursive module. A call is a fork.

## The theorems

### The local level

A symbolic state gives an arithmetic term to each variable. The local level then gives traces with a
path condition. The concretisation gives numbers to the symbolic variables.

- `slocal_conc`, `conc_slocal`: the traces in a concrete state are the concretisations of the
  symbolic traces with a true path condition.
- `srun_total`: for each concretisation, a run in a list of symbolic states has a true path
  condition.
- `local_link`: link the denotation of a statement with a list of symbolic states. Then link the
  result with the values of the symbolic variables. The outcome shows the last state and the calls
  of the symbolic run with a true path condition.

The denotation does not depend on the states. So 1 denotation gives the steps of the statement and
of all its rests, and the code in a marker is not necessary. The statement has no parallel
composition, because the 2 branches are 2 threads.

### The runs

A label is the choice of 1 step. A run of the source program is a sequence of labels, and a run of
the translation is a schedule.

- `lagc_den`: for each sequence of labels there is 1 schedule with this property. When the source
  program has a configuration after `n` steps, the denotation has a state after the first turn and
  `n` more turns. The 2 agree.
- `den_lagc`: for each schedule there is 1 sequence of labels with the same property.
- `rules_run`: the configurations of the functions are the configurations of the rules.

The schedule and the sequence of labels do not depend on `n`. So the theorems are also about
infinite runs. A configuration agrees with a state when 2 facts are true:

- The cells have the values of the variables.
- The source program has no step left exactly when each thread is done.

## Limits

- The theorems are about 2 languages. They do not show that the shadow semantics is more general
  than the framework of LAGC.
- `local_link` is for a statement without a parallel composition.
- `local_link` compares the 2 sides after the second linking. Before it, LAGC has a condition on
  arithmetic terms, and the denotation has a match on a constructor.
- The theorems compare the states at the markers. The trace also has the states inside an atomic
  statement, and an outcome does not show them.
- `lagc_den` and `den_lagc` do not compare the events. A call is visible as a thread.
- The theorems exclude a parallel composition and a guard in the body of an atomic statement, local
  memory, input and messages. `Features.v` has only a test for them.
- Futures and objects have no translation and no test.
- The values are natural numbers.
