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

**view of the conditions**: it says when a value of the semantics agrees with a value in a condition
(`view`). The view `weak` permits the top value, and the view `exact` does not permit it.

**case of a run**: a path of the run of a group, with its conditions and its leaf (`paths`). The
leaf is not known when the path ends without a leaf.

**need**: a precondition of a group (`needs`). It is a list of conditions on the unknown functions
that suffices for a property of the last configuration.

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

**segment**: 1 step of a contract (`seg`). It has a state of the automaton, the abstract store at
the start of the turn, the writes, and the end. The end is a result, the next state, or no outcome.

**contract**: a finite list of segments for the calls of 1 function (`list seg`). It is an automaton
that starts in the state 0.

**speak**: a contract speaks about a state of the store when a segment has a start that describes
this state (`speaks`).

**keep a contract**: a run keeps a contract when a segment describes each of its turns (`good`). A
function keeps its contracts when each call keeps them (`offers`).

**interface**: the kinds of the shared cells and the contracts of the functions of a library
(`iface`). A library gives an interface when its module and its state have these properties
(`gives_lib`).

**client**: the part of a program that starts the threads. It uses the interface of the last
library.

**outcome of a computation**: the kind of its value and the abstract store after it (`outs`).

**point**: a place where a function waits (`node`). It has the number of a demand, the outcomes
before this demand, and the state of the contract of the function that yields.

**simulation**: a finite relation between the states of a contract and the points of a function
(`sim`). Each turn from a point has a segment in the contract.

**possible condition**: a condition that agrees with the outcomes of a path (`may`).

**comparable name**: a shadow or a computation without a closure (`same_comp`). It stands for at
most 1 value.

**static name**: a name that is a part of the module of a library or of the first function
(`stat_vl`). Its value does not depend on the state.

**table of a thread**: the abstract stores for each state of its contract (`tab_of`).

**check of a group**: the test that the contracts of the threads agree with each other
(`group_chk`).
