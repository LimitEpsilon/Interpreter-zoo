# Glossary

The terms of [../state/glossary.md](../state/glossary.md) apply, except the term "trace". In this
directory a trace is a trace of the source program.

**source language**, **source program**: the language of `Source.v` and its programs. The language
has loops, shared variables, a parallel composition, atomic statements, guards and calls of methods.

**source state**: a function that gives a number to some variables (`state` in `Source.v`).

**event**: a call of a method (`InvE`) or the start of a method (`InvR`). It has the name of the
method and the value of the parameter.

**trace**: a list of source states and events (`trace`).

**marker**: the point where a statement can stop and a different statement can run. The rest of the
statement is at the marker.

**rest**: the statement that remains after a step. A statement that is done has no rest.

**local level**: the function that runs 1 statement up to its next marker (`lval`, `local_`).

**global level**: the function that puts the traces of the local level together (`gstep`, `global`).

**pool**: the list of the statements that can run.

**configuration**: a trace with a pool (`config`).

**active part**: a statement inside a statement that can make the next step. A parallel composition
has the active parts of its 2 branches. A sequence has the active parts of its first statement.

**label**: the choice of 1 step of a configuration (`label`). It is the number of an active part, or
the start of a method.

**translation**: the function from source programs to terms of `state/` (`trp`).

**first turn**: the turn that makes the cells of the global variables and the module of the methods.

**join cell**: the cell that the 2 branches of a parallel composition share. It is true until 1
branch ends.

**agree**: a configuration agrees with a state when 2 facts are true (`agrees`). The cells have the
values of the source state. The program is over exactly when each thread is done.
