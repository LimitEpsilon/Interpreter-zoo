# Glossary

The terms of [../state/glossary.md](../state/glossary.md) apply. This file adds the terms of the
framework.

**signature**: the semantic operations with their types (`sig`).

**semantic operation**: an operation that the denotation uses on values, environments, states and
traces. The application and the selection of a branch are examples.

**instance**: 5 types and 1 function for each semantic operation.

**free instance**: the instance of the shadow semantics (`free n`). An operation computes on a known
value, and it makes a shadow on an unknown value.

**abstract value**, **abstract environment**, **abstract state**, **abstract trace**: an element of
the types of an analysis.

**sound**: the relation between an object of the shadow semantics and an abstract object. Each
analysis defines it.

**abstract denotation**: the denotation of a term in the instance of an analysis (`den_in A e`).

**abstract linking**: the function of an analysis that links an abstract environment and an abstract
state into an abstract trace.

**abstract evaluation**: the function of an analysis that runs a term in an abstract environment and
an abstract state.

**describe**: an abstract trace describes an outcome when it is sound for a trace that has this
outcome (`shows`).
