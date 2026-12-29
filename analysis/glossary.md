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

**label**: a number and a call string for a subterm (`lbl`, `lab`).

**number**: the first part of a label (`pt`). It is the name of a program point.

**call string**: the second part of a label (`cs`). It is a list of the numbers of calls, with the
last call first.

**context**: the call string that all labels of a term have. A call enters a body in a context
(`inn`).

**depth**: the largest length of a call string (`dep`). It is a parameter of the analysis.

**labelled term**: a term with a label at each subterm (`ltm`). The function `er` removes the
labels.

**parameter name of a number**: the name `par n` for the parameter of the function with the number
`n`.

**change of the labels**: a function on the numbers and a function on the call strings (`change`).

**shift**: a change of the labels that adds a fixed amount to each number (`shift`). It also changes
the numbers in the call strings.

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
name of a number (`src`).

**function of thread 0**: the function that the interpreter starts first. Its body is the program,
and it has the number 0.

**stored table**: the table of a module with numbers from 1 (`stored`).

**program**: a partial function from numbers to the bodies of functions (`code`).

**reach**: a run reaches a subterm when it enters the subterm after a number of steps.

**describe**: an abstract trace describes an outcome when it is sound for a trace that has this
outcome (`shows`).

**summary**: the abstract denotation of the body of a function (`summary`). Its parameter is a free
variable.

**stored summary**: the summary of a body with the empty call string (`cfa_sum`).

**copy of a summary**: the stored summary after a change of its call strings to the context of a
call (`copied`).

**interface**: a type for each free variable of a part (`ty`).

**type atom**: 1 property of a value (`atm`). It is a function type with a set of parameter names, a
data type, a field of a module or an address.

**type**: a list of type atoms. A value with the type has each atom of the list.

**dead branch**: a branch that no constructor of the type of the scrutinee selects (`dead`).

**mention**: an atom mentions the places in it (`part`).

**reachable place**: a place of the smallest closed set of places (`kept`). A linking reads a stored
table only at these places.

**simplification**: a table with only the atoms at its reachable places (`simple`).

**top value**: the abstract value that is sound for each value. In `Top.v` it is the shadow `top`,
that is the value after a yield in the empty store.

**rank**: the largest number of the unknown operations on a path from a shadow to an unknown input
(`rk_shdw`). These operations are a call, a yield, and the read of a variable, a field or a cell. A
shadow with the top value in it has no rank.

**bound**: the largest rank of a shadow that the analysis keeps (`bounded`). It is a parameter of
the analysis.

**above**: the relation "sound" of the analysis with a bound (`co_vl`). A value is above a second
value when it has the top value at some places, and the 2 values agree at the other places.

**valuation**: answers to the questions about shadows (`valuation`). A question asks for the
constructor of a shadow, or it asks if 2 addresses are equal. A world gives a valuation (`seen`).

**condition**: a question with an answer (`cnd`). It is true in a valuation that gives this answer
(`tr`).

**case**: a list of conditions and a leaf (`cs`). A summary of the type-state analysis is a list of
cases.

**type-state**: a constructor without fields that a cell holds. A method of an object is a write of
the next type-state.

**assumption**: a condition on 2 addresses that a summary uses (`under`). Linking checks it
(`checked`).

**contradict**: conditions contradict each other when the test `never` finds 2 of them that no run
satisfies together.

**suffice**: conditions suffice for a property when each case that stays possible has the property
(`suffices`).

**precondition**: a list of conditions that suffices for a property of the result (`pre`).

**abduction**: the search for the inputs to link with (`abduce`). A summary has its own start
inputs, and the caller has other inputs.

**missing condition**: a condition of a solution that the inputs of the caller do not decide.

**solution**: the missing conditions and the environment that abduction finds.

**apart**: the conditions of a case show that a cell has a different address than each write
(`apart_of`). The term does not change such a cell.

**demand of a path**: the value of a guard or of a branch node on the path (`dmd`).

**unknown demand**: a guard on the top value (`unknown`). It says that the path can have more
demands at this place.

**kind**: the constructor name of a value with its number of fields, or an unknown kind (`kind`).

**shared cell**: 1 of the first cells of the store. The analysis of threads keeps its kind.

**abstract store**: the kinds of the shared cells (`store`).

**action**: a change that a turn of a thread makes (`act`). It has the abstract store at the start
of the turn and the writes of the turn.

**history of a thread**: the abstract stores at the start of each turn.

**possible condition**: a condition that the history of a thread permits (`may`).

**safe thread**: a thread with an action for each of its next turns, for a number of turns (`safe`).

**check**: the test that each thread is safe with the actions of the other threads (`check`).
