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
| `Worst.v` | the worst-case analysis, as an instance |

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

- `modular`: assume that `eval♯` and `link♯` are sound. Then `link♯ σ₀♯ m₀♯ (eval♯ e σ♯ m♯)` describes the outcome of `e`
  in the interpreter. The proof uses `link_link` of `state/`, which loses nothing. So a loss of
  precision comes only from the abstraction.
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

`Worst.v` shows that the conditions are possible to satisfy. The theorem `worst_result` is an example
of a fact about all contexts. When the abstract denotation of an open term is a constructor name, the
interpreter gives this constructor in each environment and in each state.

## Limits

- **Failure.** The semantics has 1 form for "no result". An analysis that reports a kind of failure
  needs a collecting semantics that separates the kinds.
- **Calls.** The conditions are about outcomes. An analysis of control flow also needs a record of
  the calls during a run.
