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

**label**: the number of a subterm (`lab`). It is the name of a program point.

**labelled term**: a term with a label at each subterm (`ltm`). The function `er` removes the
labels.

**parameter name of a label**: the name `par ℓ` for the parameter of the function with the label
`ℓ`.

**shift**: a change of the labels that adds a fixed amount to each label.

**place**: a part of a program that can have values. Examples are the values of a term and the
environments of a term. A place has the label of the term.

**atom**: 1 fact about the values at a place. It is a function, a constructor value, a binding, the
empty module, an address or an abstract shadow.

**abstract shadow**: an atom for an unknown value. It holds the places of its parts.

**hidden name**: a name that a binding above an abstract shadow hides. The shadow has no value for
this name.

**value of a shadow**: an atom of the values that an abstract shadow stands for in a table (`vals`).

**table**: the result of the closure analysis. It gives a set of atoms to each place.

**enter**: the analysis enters a term when it applies the rule for this term.

**obey**: a table obeys the rules when the rule holds for each term that it enters.

**resolve**: a table resolves a second table when it has a value for each abstract shadow of the
second table.

**cover**: a place covers a value of the interpreter when it has an atom for the function, the
constructor or the kind of this value.

**source program**: a term without labels. Its variables and its bindings do not have the parameter
name of a label (`src`).

**function of thread 0**: the function that the interpreter starts first. Its body is the program,
and it has the label 0.

**infinite schedule**: a function from numbers to threads. It gives the thread of each turn. A
schedule of `state/` is a finite list.

**chain of a schedule**: the states and the threads after each finite prefix of an infinite schedule
(`chain`).

**stored table**: the table of a module with labels from 1 (`stored`).

**program**: a partial function from labels to the bodies of functions (`code`).

**reach**: a run reaches a subterm when it enters the subterm after a number of steps.

**describe**: an abstract trace describes an outcome when it is sound for a trace that has this
outcome (`shows`).
