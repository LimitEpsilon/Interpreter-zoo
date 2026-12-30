# Glossary

This file has the terms that the store, the choice and the threads add. The other terms are in
[../denot/glossary.md](../denot/glossary.md). When a term is in the 2 files, this file gives its
meaning in this directory. A name in backticks is a code name, not a term.

## The language

**address**: a value that names a cell (`vl_ad`). 2 terms **alias** when they give the same
address.

**cell**: a part of the store with 1 address and 1 value.

**allocation**: the term `ref e`. It makes a cell with the value of `e` and gives its address.

**read of a cell**: the term `!e`. It gives the value of the cell at the address `e`.

**write**: the term `e1 := e2`. It changes the value of the cell at the address `e1`, and gives
the value of `e2`.

**choice**: the term `?`. It gives `true` or `false`.

**oracle**: a function that gives the answer of each choice.

**thread**: a run that shares the state with other runs. The term `fork e` starts a thread with
the function `e`.

**yield**: the term `yield`. The other threads can run at this point, and at no other point.

## States

**state**: the store with the oracle and the threads (`st`). In the semantics a state is a history.

**history**: a list of allocations, writes, choices and starts of threads, on top of a start state.
The start state is the empty store or the state after an unknown computation.

**state for a yield**: the state at the end of the next yield of a thread (`st_next`, `nx`).

**unknown computation**: a computation that waits for the unknowns (`comp`). It gives a value and a
state. It has 1 of these 4 forms:

- `Init`,
- the call of a shadow in a state,
- the run of the other threads from a state,
- 1 turn of an unknown computation.

**turn of a computation**: the run of an unknown computation up to its end or its next yield without
an answer (`Turn`). Its value tells the outcome, and its state is the state of the stop.

**unknown state**: the state that a denotation does not have (`M0`).

**shadow**: an unknown value (`shdw`). Each shadow asks 1 question about an unknown computation or
about a state.

**case of a read**: a value that a read of a cell can give, with **conditions** on the addresses
(`split`). A condition says that 2 addresses are the same or are different.

**view**: the parts of a state of the interpreter, with a denotation in the place of each term
(`view`).

**replay**: get the view of a state without unknowns from its history (`replay`).

## Traces

**demand**: a use of a value that can have no answer (`demand`). It is the read of a variable, a
call, the read of a cell, the use of a value as a module, or a yield. A write to a cell also demands
the cell.

**guard**: the node `Guard v t` of a trace. The demand on `v` must have an answer before the trace
`t` counts.

**leaf**: the node `Ret (v, m)` of a trace, with the value `v` and the state `m`.

## The run of threads

**stop**: a thread stops at a yield that has no answer. Then its trace starts with the guard of
`Others m`, and it gives the state `m` to the other threads.

**outcome**: the value and the state of a run that is done, or the state of a run that stops
(`out`, `outcome`).

**turn**: the run of 1 thread up to its next yield (`step`).

**schedule**: a finite list of thread numbers. It gives the thread of each turn.

**infinite schedule**: a function from numbers to threads. It gives the thread of each turn, and it
has no last turn. Its **prefix** with `n` turns is a schedule (`turns`).

**chain of a schedule**: the states and the threads after each prefix of an infinite schedule
(`chain_of`).

**group**: a state with a list of threads (`config`). It is a part of a program, and it can have
unknown parts.

**move**: 1 step of a group (`move`). It is a turn of a thread of the group, or a write by a thread
outside the group.

**at a stop**: a yield is at a stop when its state starts with the empty store and has no state for
this yield (`at_stop`). Then the thread stops, for each linking.

**end of a turn**: the value and the state of a thread that is done, or the state in which the
thread stops (`stop`). `cut` ends a trace at the end of its turn, and `pause` gives the end.

**known thread**: a thread is known when the group has its function (`pick`). A thread that has no
turn yet is not known when the start of the history is an unknown state (`known`).

**residual**: the moves that remain after a run, with the group before these moves (`residual`).
When no move remains, the run did all moves. A move remains when its thread is not known.

**script**: the states at the start of the turns of 1 thread, as 1 state (`script`).

**longer script**: a script with 1 more state at its end (`snoc`). A run that is done has the same
value with a longer script.

**preemption**: a switch to a different thread immediately before a read or a write (`preempt`).

**quiet**: a term is quiet when its run has no read, write, call or yield (`quiet`). The run of a
quiet term cannot stop.

**repeat**: a schedule repeats the turns of a schedule when it has each turn 1 or more times, in the
same order (`stretch`).

**pause**: the state that a thread gives to the other threads, with a function that continues the
thread (`Pause`). Only the interpreter of `Resume.v` has pauses.

## The proofs

**world**: an environment and a state of the interpreter, for the unknowns of a value. In the
**empty world** no unknown has a value.

**stand for**: a relation between a value with unknowns and a value of the interpreter (`Rv`). It
holds when the world gives the second value for the first. The same term applies to states (`Rm`).

**inner world**, **outer world**: linking an environment and a state into a value takes the value
from the inner world to the outer world. The inner world is what the environment and the state
stand for.

**observer**: it says which guards pass, which guards stop the thread, and which branch a scrutinee
selects (`obs`).

**sound observer**: an observer is sound when each demand that passes has an answer (`sound`). The
demand must have parts that stand for values.

**has a result**: a property of a trace for an observer (`wp`). Each guard on the selected path
passes, and the path ends in a leaf or at a guard that stops the thread.

**lift**: put the denotation of a term in the place of the term of each closure of a value of the
interpreter (`lift`).

**original run**, **translated run**: the run of a term and the run of its translation by `preempt`.

**empty cell**, **full cell**: a cell that the translation adds, before and after the write of its
value (`content`).

**layout**: the address of each cell in the translated run, and the content of the cells that the
translation adds (`layout`). A **later layout** has more cells, and it keeps each value (`wle`).

**place**: what the translated run has for a weak value of the original run. It is a weak value or a
cell (`place`).

**simulate**: the translated run simulates the original run when it has the same results, up to more
pauses (`sim`).

**alike**: 2 values are alike when they have the same constructors, and a function on addresses
gives the addresses of the second value (`alike`).
