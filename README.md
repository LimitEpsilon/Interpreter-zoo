# Coq Interpreter Playground

Multiple examples of interpreters (with fuel), written in Coq.

## CPS transformer([CPS.v](CPS.v))

A CPS transformer and evaluator of a functional language featuring `raise` and `handle` operations.

## λ-calculus with modules

- Without recursion, using options ([ShadowInterpOption.v](ShadowInterpOption.v))
- Without recursion, using lists ([ShadowInterpList.v](ShadowInterpList.v))
- With recursion, using lists ([ShadowInterpRec.v](ShadowInterpRec.v))
- With recursion, add Peano naturals, using lists ([ShadowInterpMatchList.v](ShadowInterpMatchList.v))
- With recursion, add Peano naturals, remember constraints ([ShadowInterpMatchLazy.v](ShadowInterpMatchLazy.v))
- With recursion, add Peano naturals, remember constraints, use destructor ([ShadowInterpMatchEager.v](ShadowInterpMatchEager.v))
- With recursion, add general constructors, remember constraints ([ShadowInterpMatchGuard.v](ShadowInterpMatchGuard.v))

## Denotational semantics with adequacy ([denot/](denot/))

A computable denotational semantics for the module language with recursive
bindings, constructors and matches. It uses no coinductive type. The directory
proves that the semantics agrees with an interpreter. See
[denot/README.md](denot/README.md). The document [doc/main.pdf](doc/main.pdf)
gives the definitions and the proofs.

## Denotational semantics with a store and threads ([state/](state/))

The same module language with a store, a choice and threads. The denotation of a
term has 2 unknowns, that is an environment and a state. The directory proves
that the semantics agrees with an interpreter, for finite and infinite schedules
of the threads. See [state/README.md](state/README.md), and sections 2 and 3 of
[doc/main.pdf](doc/main.pdf).

## The framework for modular analyses ([analysis/](analysis/))

The conditions for a sound modular analysis, as an abstraction of the semantics
of `state/`. The directory proves that an analysis can analyze the parts of a
program separately and link the results. It also has a closure analysis, a
type-state analysis and an analysis of threads with these properties. The
analysis of threads has 1 result for all schedules, before the library of the
threads is known. See
[analysis/README.md](analysis/README.md), and sections 4 to 8 of
[doc/main.pdf](doc/main.pdf).

## A comparison with LAGC semantics ([lagc/](lagc/))

LAGC semantics is a framework for languages with threads. The directory
translates its shared-memory language into the language of `state/`. It proves
that the local level of LAGC is a linking of a denotation, also for a statement
with parallel branches. It also proves that the 2 semantics have the same runs,
also when a run is infinite. See [lagc/README.md](lagc/README.md), and section 9
of [doc/main.pdf](doc/main.pdf). Section 10 of the document compares the
semantics with other work.
