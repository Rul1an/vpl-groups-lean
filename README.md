# Visibly pushdown word problems, in Lean 4

[![Lean](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml)

A machine-checked proof, in Lean 4 with Mathlib, that **the word problem of a group with a finite
generating set is a visibly pushdown language exactly when the group is finite.**

This is Theorem 1 of Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*
([arXiv:2604.22375v1](https://arxiv.org/abs/2604.22375)), together with its converse (Remark 1
there).

## The theorems

`G` is a group and `X` a finite set that generates it. As in the paper, the alphabet
Σ = X ∪ X⁻¹ has two formal letters for each `x ∈ X`: `(x, true)` stands for `x` and `(x, false)`
for `x⁻¹`. `preimage X S` is the full preimage π⁻¹(S) of `S ⊆ G` under the projection π : Σ* → G,
so `preimage X {1}` is the word problem.

```lean
-- Theorem 1 of the paper
theorem Arxiv.«2604.22375».finite_of_isVPL_preimage_one (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G

-- the stronger form: for every split of the letters, in both directions
theorem VPLGroups.isVPLOver_preimage_one_iff {G : Type} [Group G] (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) :
    (preimage X {1}).IsVPLOver kind ↔ Finite G
```

`Language.IsVPLOver kind L` says that a visibly pushdown automaton whose letters are split by
`kind` into call, internal and return letters, with finitely many states and stack symbols, accepts
`L`. `Language.IsVPL L` allows any split.

## Files

- `VPLGroups/VisiblyPushdown.lean`: visibly pushdown automata and languages, after Alur and
  Madhusudan (STOC 2004) and Definition 1 of the paper. The automata are nondeterministic. A return
  letter on the empty stack reads the bottom symbol and leaves the stack empty. Acceptance is by
  final state, whatever the stack holds.
- `VPLGroups/WordProblem.lean`: the proofs.

Both files use the same definitions and statement as a contribution prepared for
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures):
`FormalConjecturesForMathlib/Computability/VisiblyPushdown.lean` and
`FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean`. That contribution also states the
paper's open Conjecture 1: in every group, every set whose full preimage is visibly pushdown is
recognisable. The proof here was also checked against that file itself, as
`type_of% @Arxiv.«2604.22375».finite_of_isVPL_preimage_one`.

## How the proof goes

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

The toolchain is `leanprover/lean4:v4.33.1` and Mathlib is pinned to `v4.33.1` (commit `0df444a360`).
The build ends with

```
'Arxiv.«2604.22375».finite_of_isVPL_preimage_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'VPLGroups.isVPLOver_preimage_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

so the proofs use only Lean's three standard axioms: no `sorry`, no extra axioms. GitHub Actions
runs the same build on every push (badge above).

## Background

The proof was written with Claude Code (Claude Opus 5.5) as an AI assistant. Correctness rests on the
Lean kernel, not on the assistant. It came out of work on problem `arxiv-2604.22375` on
[Left to Solve](https://lefttosolve.com/p/arxiv-2604.22375). The Lean statement there is a different
result from the same paper: Proposition 6(1), Anisimov's 1971 theorem that a group has a regular word
problem exactly when it is finite. That problem was reported as solved elsewhere.

## License

Apache License 2.0, see [LICENSE](LICENSE).
