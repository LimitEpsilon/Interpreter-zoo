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
| `Table.v` | the closure analysis: the tables, the rules, and the theorem about precision |
| `Closure.v` | the soundness of the closure analysis |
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

These are the main theorems:

- `cfa_link_ok`, `cfa_eval_ok`: the 2 conditions of the framework.
- `cfa_result`: the linked table covers the result of the interpreter.
- `cfa_no_loss`: the linked table has no fact that the analysis of the whole program does not have.
- `join_ok`, `join_no_loss`: the 2 parts of `Link e1 e2` can have separate tables. The result is
  sound, and it is at least as precise as the table of the link.

`two_linked_ok` and `two_whole_ok` in `Solve.v` show a program for which the separate analysis is
more precise.

## Limits

- **Failure.** The semantics has 1 form for "no result". An analysis that reports a kind of failure
  needs a collecting semantics that separates the kinds.
- **Subterms.** The conditions are about outcomes. So the closure analysis is sound for the result
  of a term. The theorems do not say that the table has each environment in which a run enters a
  subterm. This statement needs a collecting semantics with program points. A closure of `state/`
  holds a denotation, and 2 different terms can have the same denotation (`same_trace`).
- **Hidden variables.** A table of the closure analysis does not say that a parameter hides an
  unknown variable with the same name (`hides_ok`).
