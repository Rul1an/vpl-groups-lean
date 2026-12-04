module

public import Mathlib

@[expose] public section

/-!
# Visibly pushdown word problems: the statements

Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*,
[arXiv:2604.22375v1](https://arxiv.org/abs/2604.22375), Theorem 1 and its converse (Remark 1).

Let $G$ be a group and $X \subseteq G$ a finite generating set. The alphabet $\Sigma = X \cup X^{-1}$
has two formal letters $x$ and $x^{-1}$ for each $x \in X$ (here `X × Bool`), and
$\pi : \Sigma^* \to G$ is the canonical projection (`VPLGroups.proj`). The word problem of $G$ over
$X$ is $\pi^{-1}(1)$ (`VPLGroups.preimage X {1}`).

A **visibly pushdown automaton** (`VPA`) splits its letters into call, internal and return letters
(`VPA.kind`). A call letter pushes one stack symbol, an internal letter does not touch the stack, and
a return letter pops one; on the empty stack a return letter reads the bottom of the stack (`none`)
and leaves the stack empty. There are no ε-transitions. The automata are nondeterministic, and a word
is accepted when some run from an initial state and the empty stack ends in a final state, whatever
the stack then holds. This follows Alur and Madhusudan (STOC 2004) and Definition 1 of the paper.
`Language.IsVPLOver kind L` fixes the split; `Language.IsVPL L` allows any split, as the paper's
class VPL does.

The results:

* `VPLGroups.finite_of_isVPL_preimage_one`: if the word problem is a visibly pushdown language,
  then $G$ is finite. This is Theorem 1 of the paper, without its hypothesis $G \neq 1$ (not
  needed). The paper also concludes that the word problem is regular, which follows from
  finiteness by Anisimov's theorem and is not stated here.
* `VPLGroups.isVPLOver_preimage_one_iff`: for every split of the letters, the word problem is
  visibly pushdown over that split exactly when $G$ is finite. The converse direction is Remark 1 of
  the paper (finite automata are visibly pushdown automata).
* `VPLGroups.isVPL_preimage_one_iff`: the word problem is visibly pushdown exactly when $G$ is finite.

The two equivalences take $G$ in `Type`, because the state type of an automaton in `Language.IsVPL`
lives in `Type`; the first result holds for $G$ in any universe.
-/

/-- The role of a letter in a visibly pushdown alphabet. -/
inductive VPLetter
  /-- A call letter pushes a stack symbol. -/
  | call
  /-- An internal letter does not touch the stack. -/
  | int
  /-- A return letter pops a stack symbol. -/
  | ret
  deriving DecidableEq

/-- A nondeterministic visibly pushdown automaton over the alphabet `α`, with states `σ` and stack
symbols `Γ`. The map `kind` splits the alphabet into call, internal and return letters. -/
structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  /-- The role of each letter. -/
  kind : α → VPLetter
  /-- The initial states. -/
  start : Set σ
  /-- The final states. -/
  accept : Set σ
  /-- The transitions on a call letter: the next state and the pushed stack symbol. -/
  call : σ → α → Set (σ × Γ)
  /-- The transitions on an internal letter. -/
  int : σ → α → Set σ
  /-- The transitions on a return letter, given the popped stack symbol, or `none` on the empty
  stack. -/
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

/-- One step of `M` between configurations (state, stack). The head of the list is the top of
the stack. -/
def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

/-- `M.Run c w d` holds when reading the word `w` can take `M` from the configuration `c` to the
configuration `d`. -/
def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

/-- The language of `M`: the words with a run from an initial state and the empty stack to a
final state. -/
def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

end VPA

namespace Language

variable {α : Type*}

/-- `L` is a visibly pushdown language over the split `kind` of its alphabet: some visibly
pushdown automaton with this split and finitely many states and stack symbols accepts `L`. -/
def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

/-- `L` is a visibly pushdown language: it is a visibly pushdown language over some split of its
alphabet into call, internal and return letters. -/
def IsVPL (L : Language α) : Prop :=
  ∃ kind : α → VPLetter, L.IsVPLOver kind

end Language

namespace VPLGroups

variable {G : Type*} [Group G]

/-- The group element of a letter of $\Sigma$: `(x, true)` stands for $x$ and `(x, false)` for
$x^{-1}$. -/
def letterVal {X : Set G} (a : X × Bool) : G :=
  if a.2 then a.1 else (a.1 : G)⁻¹

/-- The formal inverse of a letter of $\Sigma$. -/
def letterInv {X : Set G} (a : X × Bool) : X × Bool :=
  (a.1, !a.2)

/-- The canonical projection $\pi : \Sigma^* \to G$. -/
def proj (X : Set G) (w : List (X × Bool)) : G :=
  (w.map letterVal).prod

/-- The full preimage $\pi^{-1}(S) \subseteq \Sigma^*$ of a set $S \subseteq G$. -/
def preimage (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | proj X w ∈ S}

/--
**Theorem 1 (Ciobanu-Turaev, 2026).** If the word problem $\pi^{-1}(1)$ of a group $G$ with a
finite generating set $X$ is a visibly pushdown language, then $G$ is finite.
-/
theorem finite_of_isVPL_preimage_one (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G := by
  sorry

/-- For every split of the letters into call, internal and return letters, the word problem of a
group with a finite generating set is a visibly pushdown language over that split exactly when the
group is finite. -/
theorem isVPLOver_preimage_one_iff {G : Type} [Group G] (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) :
    (preimage X {1}).IsVPLOver kind ↔ Finite G := by
  sorry

/-- The word problem of a group with a finite generating set is a visibly pushdown language
exactly when the group is finite. -/
theorem isVPL_preimage_one_iff {G : Type} [Group G] (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) :
    (preimage X {1}).IsVPL ↔ Finite G := by
  sorry

end VPLGroups
