# A comparison with LAGC semantics

LAGC semantics is a framework for languages with threads. Its local level runs 1 statement up to the
next marker. Its global level puts the traces of the local level together. This directory translates
its shared-memory language into the language of [../state/](../state/). It proves that the 2
semantics have the same runs, also when a run is infinite. The proofs use no axiom.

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

- The theorems compare the states at the markers. The trace also has the states inside an atomic
  statement, and a schedule does not show them.
- The theorems do not compare the events. A call is visible as a thread.
- LAGC permits a parallel composition and a guard in the body of an atomic statement. The conditions
  exclude them.
- Local memory, input, messages, futures and objects have no translation.
- The values are natural numbers.
- The local level of LAGC can also run in a symbolic state. `Rules.v` has only concrete states,
  because the global level uses only concrete states.
