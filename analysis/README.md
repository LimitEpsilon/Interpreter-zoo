# The framework for modular analyses

This directory says what a sound modular analysis is. The key definition is a sound abstraction of
the linking of [../state/](../state/). Linking applies to open terms, because a shadow holds each
unknown part. So the abstract linking also applies to open terms, and an analysis can link the
parts of a program before the program is complete. The proofs use no axiom.

## Build

Run `make` in this directory with Rocq 9. It also builds `../state`.

## Files

| File | Content |
|---|---|
| `Signature.v` | the semantic operations, the denotation in an instance, the free instance |
| `Framework.v` | the conditions of a sound analysis, and the theorems |
| `Leaves.v` | a property of all leaves of a trace |
| `Worst.v` | the worst-case analysis, as an instance |
| `Label.v` | the terms with a label at each program point |
| `Table.v` | the closure analysis: the tables, the rules, and the theorem about precision |
| `Closure.v` | the soundness of the closure analysis for the result of a term |
| `Shift.v` | a change of the labels in a table |
| `Rename.v` | a change of the labels keeps the runs of the interpreter |
| `Points.v` | the soundness for each subterm that a run enters |
| `Program.v` | the functions of a program with distinct labels |
| `Import.v` | the theorems about modules with a separate analysis |
| `Solve.v` | a solver for the closure analysis, and examples |

[glossary.md](glossary.md) gives the terms.

## The conditions

An analysis has abstract environments, abstract states and abstract traces. It has a relation
"sound" for each of these types. It has 2 functions:

1. The abstract denotation `denote♯ e` is sound for the denotation of `e` at each fuel.
2. The abstract linking is sound (`link_sound`). That is, `link♯ σ♯ m♯ t♯` is sound for the trace of
   linking `σ` and `m` into `t`, when the 3 inputs are sound. The inputs can have unknowns.

The abstract evaluation is then `eval♯ e σ♯ m♯ = link♯ σ♯ m♯ (denote♯ e)`. It is sound by the
theorem `link_key`. An analysis can also give a different sound evaluation (`eval_sound`).

## The theorems

- `modular`: assume that `eval♯` and `link♯` are sound. Then `link♯ σ₀♯ m₀♯ (eval♯ e σ♯ m♯)`
  describes the outcome of `e` in the interpreter. The proof uses `link_link` of `state/`, which
  loses nothing. So a loss of precision comes only from the abstraction.
- `orders`: an analysis can first link the inputs, or it can first run the term. The 2 results
  describe the same outcome.
- `linked`: an analysis can analyze the 2 parts of a linked program separately.
- `denote_shows`: the abstract denotation of an open term describes its outcome in each
  environment and in each state.

## An analysis as an instance

`den_in` is the denotation over a signature of semantic operations. The theorem `free_denote` says
that the denotation in the free instance is `denote`. An analysis gives an instance with abstract
values. Then 1 condition for each operation is sufficient (`ops_sound`, `denote_sound`).

- **No fixed point in the denotation.** `den_in` is a structural recursion on the term. A fixed
  point of an analysis is inside its linking.
- **Closures.** The operation for a function gets the term of the body and its abstract
  denotation. So an abstract closure can hold a summary, a term or a program point.
- **No anchors.** The operation `knot` gives the entry of a recursive binding. An abstract value
  holds no anchor.

`Worst.v` shows that the conditions are possible to satisfy. The theorem `worst_result` is an
example of a fact about all contexts. When the abstract denotation of an open term is a constructor
name, the interpreter gives this constructor in each environment and in each state.

## The closure analysis

This analysis finds the functions and the constructor values that a term can give. Its result is a
table. The table gives a set of atoms to each place of the program. An unknown value is an abstract
shadow in the table, for example "the result of a call of a function at the place `p`".

- **The abstract denotation** is the smallest table that obeys the rules for the open term.
- **The abstract linking** gives a value to each abstract shadow. It applies the rules only to the
  bodies that a resolved call enters. So it does not analyze the open term again.

**Labels.** Each subterm has a number, its label. A place of the table has a label. A closure of
`state/` holds the denotation of its body, and 2 different terms can have the same denotation
(`same_trace`). So a closure does not hold the label of its function. For this reason the function
with the label `ℓ` has the parameter name `par ℓ`. A closure then shows its label, and `state/` needs
no change. The function `num` gives the labels and these parameter names to a term.

These are the main theorems about the result of a term:

- `cfa_link_ok`, `cfa_eval_ok`: the 2 conditions of the framework.
- `cfa_result`: the linked table covers the result of the interpreter.
- `cfa_no_loss`: the linked table has no fact that the analysis of the whole program does not have.
- `join_ok`, `join_no_loss`: the 2 parts of `Link e1 e2` can have separate tables. The result is
  sound, and it is at least as precise as the table of the link.

### The import of a stored result

2 modules with a separate analysis can have the same labels. The analyst adds a fixed amount to the
labels of 1 stored table, and then links the 2 tables.

- `den_relabel`: the table with changed labels is the table of the module with changed labels. So
  the import needs no second analysis. The change of the labels must be injective.
- `ev_relabel`: the module with changed labels has the same runs, with different parameter names.
- `import_ok`: the linking with the changed table is sound.
- `shift_distinct`: a sufficient shift makes the labels of the 2 modules distinct.

`linked_ok` and `mixed_ok` in `Solve.v` show the effect. Without the shift, the linked table is
sound, but it mixes the values of the 2 modules.

### The subterms that a run enters

`reach` is the relation between a term and the subterms that its run enters. A call enters the body
of the function. The run can fail after this point, or it can have no end. These theorems need
distinct labels for the functions of the program.

- `cfa_points`: the linked table covers the environment and the result of each of these subterms.
- `cfa_calls`: the linked table has the function of each call.
- `import_points`: the same fact for the subterms of 2 modules. The second table is a stored table
  with changed labels.
- `call_reach`: each call of the interpreter is a step of `reach`.

## Limits

- **Failure.** The semantics has 1 form for "no result". An analysis that reports a kind of failure
  needs a collecting semantics that separates the kinds.
- **Source programs.** The theorems of the closure analysis are about terms with labels. There is no
  proof that `num` keeps the meaning of a source program.
- **Threads.** The theorems are about the run of 1 thread. The table has the functions of the
  started threads, but the analysis does not enter their bodies.
- **Hidden variables.** A table of the closure analysis does not say that a parameter hides an
  unknown variable with the same name (`hides_ok`).
