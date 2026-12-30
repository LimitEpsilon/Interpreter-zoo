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

**symbolic variable**: an unknown number (`Symbolic.v`).

**symbolic state**: a function that gives an arithmetic term on the symbolic variables to some
variables (`sstate`).

**path condition**: the list of the conditions on the symbolic variables that a symbolic trace needs
(`pc` in `slocal`).

**concretisation**: the source state or the trace that a symbolic state or trace gives for 1 choice
of the symbolic variables (`conc`, `same_tr`).

**symbolic run**: the steps of a statement and of its rests, with 1 symbolic state for each step
(`srun`).

**group of a statement**: the group of the threads of 1 statement (`group`). The other threads of
the program can change only the global variables of the group. So the moves are turns, and writes to
the cells of these variables (`moves`).

**represent**: a value represents an arithmetic term when it stands for the value of the term, for
each choice of the symbolic variables (`rep`).

**test**: a computation of all results of a program on the 2 sides (`Features.v`). It is not a
proof.
