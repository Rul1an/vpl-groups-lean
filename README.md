# Visibly pushdown word problems, in Lean 4

[![Lean](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml)

A machine-checked proof, in Lean 4 with Mathlib, that **the word problem of a group with a finite
generating set is a visibly pushdown language exactly when the group is finite.**

This is Theorem 1 of Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*
([arXiv:2604.22375v1](https://arxiv.org/abs/2604.22375v1)), together with its converse (Remark 1
there).

## The theorems

`Challenge.lean` states the results and is the file to read. `Solution.lean` proves the same
statements from the development in `VPLGroups/`. [Comparator](https://github.com/leanprover/comparator)
checks that the two agree, with the configuration in `comparator.json`.

`G` is a group and `X` a finite set that generates it. As in the paper, the alphabet
Σ = X ∪ X⁻¹ has two formal letters for each `x ∈ X`: `(x, true)` stands for `x` and `(x, false)`
for `x⁻¹`. `VPLGroups.preimage X S` is the full preimage π⁻¹(S) of `S ⊆ G` under the projection
π : Σ* → G, so `preimage X {1}` is the word problem.

- `VPLGroups.finite_of_isVPL_preimage_one`: if the word problem is a visibly pushdown language, then
  `G` is finite. This is Theorem 1 of the paper, without its hypothesis that `G` is non-trivial,
  which is not needed. The paper also concludes that the word problem is regular; that follows from
  finiteness by Anisimov's theorem and is not stated here.
- `VPLGroups.isVPLOver_preimage_one_iff`: for every split of the letters into call, internal and
  return letters, the word problem is visibly pushdown over that split exactly when `G` is finite.
- `VPLGroups.isVPL_preimage_one_iff`: the word problem is visibly pushdown exactly when `G` is
  finite.

The two equivalences take `G` in `Type`, because the state type of an automaton in
`Language.IsVPL` lives in `Type`.

Mathlib has no pushdown automata, so `VPLGroups/VisiblyPushdown.lean` defines them, after Alur and
Madhusudan (STOC 2004) and Definition 1 of the paper:

- `VPA`: a nondeterministic visibly pushdown automaton. Its field `kind` splits the letters into
  call, internal and return letters. A call letter pushes one stack symbol, an internal letter does
  not touch the stack, and a return letter pops one. A return letter on the empty stack reads the
  bottom symbol and leaves the stack empty. There are no ε-transitions.
- `VPA.accepts`: the words with a run from an initial state and the empty stack to a final state.
  The stack may be non-empty at the end.
- `Language.IsVPLOver kind L`: some such automaton with split `kind` and finitely many states and
  stack symbols accepts `L`. `Language.IsVPL L` allows any split, as the paper's class VPL does.

The same definitions and the statement of Theorem 1 were proposed to
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/9245),
together with the paper's open Conjecture 1. There the namespace is `Arxiv.«2604.22375»`; the
definitions are otherwise identical.

## How the proof goes

The proof does not follow the paper's argument, which uses a lemma on virtually free groups.

- **Finite ⇒ visibly pushdown.** The Cayley automaton: its states are the group elements, and it
  multiplies by each letter it reads and ignores the stack.
- **Visibly pushdown ⇒ finite.** Every word splits as a part with no pending call followed by a part
  with no pending return (cut after the last return read on the empty stack).
  - After a word of the first kind the stack is empty, so only the set of reached states matters.
  - A word of the second kind never reads below the stack it starts on, so only the set of states
    from which it can reach a final state matters.
  - In the style of Myhill and Nerode, each kind of word therefore represents at most 2^|Q| group
    elements. Every element is a product of one of each, so the group is finite.

The proof works directly with nondeterministic automata. It does not need determinisation of
visibly pushdown automata.

## Checking it

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
```

The toolchain is `leanprover/lean4:v4.35.0` and Mathlib is pinned to `v4.35.0`. The only `sorry`s
are the deliberate holes in `Challenge.lean`. The theorems in `Solution.lean` depend only on Lean's
three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions builds the
project on every push, and the Palomar preflight workflow runs Palomar's mechanical checks,
including Comparator.

## Authorship and review

The definitions, statements and proofs were written by an AI agent, Claude Code with Claude Opus
5.5, at the direction of the repository owner, Rul1an, who is responsible for this work. No human
has reviewed the proof line by line; its correctness rests on the Lean kernel and on Comparator.
`formalization.yaml` records the sources, the automation and the review status in full.

It came out of work on problem `arxiv-2604.22375` on
[Left to Solve](https://lefttosolve.com/p/arxiv-2604.22375). The Lean statement there is a different
result from the same paper: Proposition 6(1), Anisimov's 1971 theorem that a group has a regular word
problem exactly when it is finite. That problem was reported as solved elsewhere.

## License

Apache License 2.0, see [LICENSE](LICENSE).
