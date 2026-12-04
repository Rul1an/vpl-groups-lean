# Visibly pushdown word problems, in Lean 4

[![Lean](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Rul1an/vpl-groups-lean/actions/workflows/lean.yml)

A machine-checked proof, in Lean 4 with Mathlib, that **the word problem of a finitely generated group
is a visibly pushdown language exactly when the group is finite.**

This is Theorem 2.1 of Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*
([arXiv:2604.22375](https://arxiv.org/abs/2604.22375)), together with its converse (Remark 1 there).
The paper assumes that the letters are split into call, return and internal letters in some way; the
Lean theorem holds for every such split, in both directions.

## The theorem

```lean
theorem VPLGroups.main : ∀ (G : Type) [Group G] (S : Set G), S.Finite →
    (∀ {g : G}, g ∈ S → g⁻¹ ∈ S) →
    Function.Surjective (FreeMonoid.lift ((↑) : S → G)) →
    ∀ kind : S → LetterKind,
      (IsVPL kind {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} ↔
        Finite G)
```

`S` is a finite generating set closed under inverses, and the word problem is the set of words over
`S` that evaluate to `1`. `kind` assigns each letter its role: call, return or internal.

Mathlib has no pushdown automata, so the file defines them. The definitions follow Alur and
Madhusudan (STOC 2004) and the paper's Definition 1:

- `VPA`: a nondeterministic visibly pushdown automaton. A call pushes a stack symbol, a return pops
  one, and an internal letter leaves the stack alone. A return on the empty stack reads the bottom
  symbol and leaves the stack empty.
- `VPA.accepts`: runs from an initial state and the empty stack that end in a final state. The stack
  may be non-empty at the end.
- `IsVPL kind L`: some such automaton with finitely many states and stack symbols accepts `L`.

## How the proof goes

- **Finite ⇒ visibly pushdown.** The Cayley automaton: its states are the group elements, and it
  multiplies by each letter it reads and ignores the stack.
- **Visibly pushdown ⇒ finite.** Every word splits as a part with no pending call followed by a part
  with no pending return (cut after the last return read on the empty stack).
  - After a word of the first kind the stack is empty, so only the set of reachable states matters.
  - A word of the second kind never looks below the stack it starts on, so only the set of states
    from which it can reach a final state matters.
  - Each kind of word therefore has at most 2^|Q| behaviours, and an argument in the style of
    Myhill and Nerode shows that each kind represents at most 2^|Q| group elements. Every element is
    a product of one of each, so the group is finite.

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
'VPLGroups.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

so the proof uses only Lean's three standard axioms: no `sorry`, no extra axioms. GitHub Actions
runs the same build on every push (badge above).

## Background

The proof was written with Claude Code (Claude Opus 5.5) as an AI assistant. Correctness rests on the
Lean kernel, not on the assistant. It came out of work on problem `arxiv-2604.22375` on
[Left to Solve](https://lefttosolve.com/p/arxiv-2604.22375). The Lean statement there is a different
result from the same paper: Proposition 6(1), Anisimov's 1971 theorem that a group has a regular word
problem exactly when it is finite. That problem was reported as solved elsewhere.

## License

Apache License 2.0, see [LICENSE](LICENSE).
