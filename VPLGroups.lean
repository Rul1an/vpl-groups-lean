import Mathlib

/-!
# Visibly pushdown word problems (arXiv 2604.22375)

Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*, Theorem 2.1 with its
converse (Remark 1). The paper assumes some splitting of the letters; this file proves it for every
splitting, in both directions.

The word problem of a finitely generated group is a visibly pushdown language exactly when the
group is finite, for every way of splitting the generators into call, return and internal letters.

Visibly pushdown automata follow Alur and Madhusudan (STOC 2004): a call pushes a stack symbol, a
return pops one (on the empty stack, the bottom symbol, it reads `none` and leaves the stack empty),
an internal letter leaves the stack alone; acceptance is by final state.
-/

namespace VPLGroups

/-- The kind of a letter of a visibly pushdown alphabet. -/
inductive LetterKind
  | call
  | ret
  | int

/-- A nondeterministic visibly pushdown automaton over the letters `α`, with states `Q` and stack
symbols `Γ`. -/
structure VPA (α Q Γ : Type) where
  init : Set Q
  final : Set Q
  call : Q → α → Set (Q × Γ)
  ret : Q → α → Option Γ → Set Q
  int : Q → α → Set Q

variable {α Q Γ : Type}

/-- One step between configurations (state, stack); the top of the stack is the head of the list. -/
def VPA.Step (M : VPA α Q Γ) (kind : α → LetterKind) :
    Q × List Γ → α → Q × List Γ → Prop
  | (p, σ), a, (q, τ) =>
    match kind a, σ with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ τ = γ :: σ
    | .ret, [] => q ∈ M.ret p a none ∧ τ = []
    | .ret, γ :: ρ => q ∈ M.ret p a (some γ) ∧ τ = ρ
    | .int, _ => q ∈ M.int p a ∧ τ = σ

/-- `M.Run kind c w d`: reading the word `w` can take configuration `c` to configuration `d`. -/
def VPA.Run (M : VPA α Q Γ) (kind : α → LetterKind) :
    Q × List Γ → List α → Q × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step kind c a e ∧ M.Run kind e w d

/-- The language of a visibly pushdown automaton: runs from an initial state and the empty stack
that end in a final state. -/
def VPA.accepts (M : VPA α Q Γ) (kind : α → LetterKind) : Language α :=
  {w | ∃ q ∈ M.init, ∃ d, M.Run kind (q, []) w d ∧ d.1 ∈ M.final}

/-- A language is visibly pushdown (for the letter kinds `kind`) when a visibly pushdown automaton
with finitely many states and stack symbols accepts it. -/
def IsVPL (kind : α → LetterKind) (L : Language α) : Prop :=
  ∃ (Q Γ : Type), Finite Q ∧ Finite Γ ∧ ∃ M : VPA α Q Γ, M.accepts kind = L

/-! ## Stack heights -/

/-- The stack height after one letter, from height `n`. -/
def next (kind : α → LetterKind) (n : ℕ) (a : α) : ℕ :=
  match kind a with
  | .call => n + 1
  | .ret => n - 1
  | .int => n

/-- The stack height after a word, from height `n`. -/
def height (kind : α → LetterKind) : ℕ → List α → ℕ
  | n, [] => n
  | n, a :: w => height kind (next kind n a) w

/-- `Lifts kind n w`: reading `w` from height `n` never reads a return on the empty stack. -/
def Lifts (kind : α → LetterKind) : ℕ → List α → Prop
  | _, [] => True
  | n, a :: w => (kind a = .ret → 0 < n) ∧ Lifts kind (next kind n a) w

section Automaton

variable (M : VPA α Q Γ) (kind : α → LetterKind)

lemma height_append (n : ℕ) (u v : List α) :
    height kind n (u ++ v) = height kind (height kind n u) v := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih => exact ih _

lemma lifts_append (n : ℕ) (u v : List α) :
    Lifts kind n (u ++ v) ↔ Lifts kind n u ∧ Lifts kind (height kind n u) v := by
  induction u generalizing n with
  | nil => simp [Lifts, height]
  | cons a u ih => simp [Lifts, height, ih, and_assoc]

lemma run_append (c d : Q × List Γ) (u v : List α) :
    M.Run kind c (u ++ v) d ↔ ∃ e, M.Run kind c u e ∧ M.Run kind e v d := by
  induction u generalizing c with
  | nil => simp [VPA.Run]
  | cons a u ih =>
    simp only [List.cons_append, VPA.Run, ih]
    constructor
    · rintro ⟨e, he, f, hf, hd⟩
      exact ⟨f, ⟨e, he, hf⟩, hd⟩
    · rintro ⟨f, ⟨e, he, hf⟩, hd⟩
      exact ⟨e, he, f, hf, hd⟩

lemma step_length {p q : Q} {σ τ : List Γ} {a : α} (h : M.Step kind (p, σ) a (q, τ)) :
    τ.length = next kind σ.length a := by
  simp only [VPA.Step] at h
  simp only [next]
  revert h
  cases kind a with
  | call =>
    rintro ⟨γ, -, rfl⟩
    simp
  | ret =>
    cases σ with
    | nil =>
      rintro ⟨-, rfl⟩
      simp
    | cons γ σ =>
      rintro ⟨-, rfl⟩
      simp
  | int =>
    rintro ⟨-, rfl⟩
    rfl

lemma run_length {c d : Q × List Γ} {w : List α} (h : M.Run kind c w d) :
    d.2.length = height kind c.2.length w := by
  induction w generalizing c with
  | nil =>
    simp only [VPA.Run] at h
    subst h
    rfl
  | cons a w ih =>
    simp only [VPA.Run] at h
    obtain ⟨e, he, hr⟩ := h
    obtain ⟨p, σ⟩ := c
    obtain ⟨q, τ⟩ := e
    have hl := step_length M kind he
    simp only [height]
    rw [← hl]
    exact ih hr

/-- A step that does not pop below the part `τ` of the stack leaves the rest `σ` alone. -/
lemma step_frame {p q : Q} {τ ρ σ : List Γ} {a : α} (hl : kind a = .ret → 0 < τ.length) :
    M.Step kind (p, τ ++ σ) a (q, ρ) ↔ ∃ τ', ρ = τ' ++ σ ∧ M.Step kind (p, τ) a (q, τ') := by
  simp only [VPA.Step]
  revert hl
  cases kind a with
  | call =>
    intro _
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ :: τ, rfl, γ, hγ, rfl⟩
    · rintro ⟨τ', rfl, γ, hγ, rfl⟩
      exact ⟨γ, hγ, rfl⟩
  | ret =>
    intro hl
    cases τ with
    | nil => exact absurd (hl rfl) (lt_irrefl 0)
    | cons γ τ =>
      simp only [List.cons_append]
      constructor
      · rintro ⟨hq, rfl⟩
        exact ⟨τ, rfl, hq, rfl⟩
      · rintro ⟨τ', rfl, hq, rfl⟩
        exact ⟨hq, rfl⟩
  | int =>
    intro _
    constructor
    · rintro ⟨hq, rfl⟩
      exact ⟨τ, rfl, hq, rfl⟩
    · rintro ⟨τ', rfl, hq, rfl⟩
      exact ⟨hq, rfl⟩

/-- A word that never pops below the part `τ` of the stack leaves the rest `σ` alone. -/
lemma run_frame {p q : Q} {τ ρ σ : List Γ} {w : List α} (hl : Lifts kind τ.length w) :
    M.Run kind (p, τ ++ σ) w (q, ρ) ↔ ∃ τ', ρ = τ' ++ σ ∧ M.Run kind (p, τ) w (q, τ') := by
  induction w generalizing p τ with
  | nil =>
    simp only [VPA.Run, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨τ, rfl, rfl, rfl⟩
    · rintro ⟨τ', rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a w ih =>
    simp only [Lifts] at hl
    obtain ⟨hret, hl⟩ := hl
    simp only [VPA.Run]
    constructor
    · rintro ⟨⟨p', ρ'⟩, hs, hr⟩
      obtain ⟨τ1, rfl, hs'⟩ := (step_frame M kind hret).1 hs
      have hlen := step_length M kind hs'
      rw [← hlen] at hl
      obtain ⟨τ', rfl, hr'⟩ := (ih hl).1 hr
      exact ⟨τ', rfl, (p', τ1), hs', hr'⟩
    · rintro ⟨τ', rfl, ⟨p', τ1⟩, hs', hr'⟩
      have hlen := step_length M kind hs'
      rw [← hlen] at hl
      exact ⟨(p', τ1 ++ σ), (step_frame M kind hret).2 ⟨τ1, rfl, hs'⟩, (ih hl).2 ⟨τ', rfl, hr'⟩⟩

/-- After a word with no pending call the stack is empty: only the reached states matter. -/
lemma accepts_append_left {u x : List α} (hu : height kind 0 u = 0) :
    u ++ x ∈ M.accepts kind ↔
      ∃ q, (∃ q₀ ∈ M.init, M.Run kind (q₀, []) u (q, [])) ∧
        ∃ d, M.Run kind (q, []) x d ∧ d.1 ∈ M.final := by
  show (∃ q ∈ M.init, ∃ d, M.Run kind (q, []) (u ++ x) d ∧ d.1 ∈ M.final) ↔ _
  simp only [run_append]
  constructor
  · rintro ⟨q₀, hq₀, d, ⟨⟨q, σ⟩, hu', hx⟩, hd⟩
    have hσ : σ = [] := List.eq_nil_of_length_eq_zero (by
      have := run_length M kind hu'
      simp only [List.length_nil] at this
      rw [this, hu])
    subst hσ
    exact ⟨q, ⟨q₀, hq₀, hu'⟩, d, hx, hd⟩
  · rintro ⟨q, ⟨q₀, hq₀, hu'⟩, d, hx, hd⟩
    exact ⟨q₀, hq₀, d, ⟨(q, []), hu', hx⟩, hd⟩

/-- A word with no pending return only sees the state it starts in. -/
lemma accepts_append_right {u x : List α} (hu : Lifts kind 0 u) :
    x ++ u ∈ M.accepts kind ↔
      ∃ q₀ ∈ M.init, ∃ p σ, M.Run kind (q₀, []) x (p, σ) ∧
        ∃ d, M.Run kind (p, []) u d ∧ d.1 ∈ M.final := by
  show (∃ q ∈ M.init, ∃ d, M.Run kind (q, []) (x ++ u) d ∧ d.1 ∈ M.final) ↔ _
  simp only [run_append]
  constructor
  · rintro ⟨q₀, hq₀, ⟨q, ρ⟩, ⟨⟨p, σ⟩, hx, hu'⟩, hd⟩
    obtain ⟨τ', -, hu''⟩ :=
      (run_frame M kind (p := p) (q := q) (τ := []) (ρ := ρ) (σ := σ) hu).1 hu'
    exact ⟨q₀, hq₀, p, σ, hx, (q, τ'), hu'', hd⟩
  · rintro ⟨q₀, hq₀, p, σ, hx, ⟨q, τ'⟩, hu', hd⟩
    have hfr :=
      (run_frame M kind (p := p) (q := q) (τ := []) (ρ := τ' ++ σ) (σ := σ) hu).2 ⟨τ', rfl, hu'⟩
    exact ⟨q₀, hq₀, (q, τ' ++ σ), ⟨(p, σ), hx, hfr⟩, hd⟩

end Automaton

/-- Every word is a word with no pending call followed by a word with no pending return. -/
lemma split (kind : α → LetterKind) (w : List α) :
    ∃ w1 w2, w = w1 ++ w2 ∧ height kind 0 w1 = 0 ∧ Lifts kind 0 w2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, rfl, trivial⟩
  | append_singleton w a ih =>
    obtain ⟨w1, w2, rfl, h1, h2⟩ := ih
    by_cases hb : kind a = .ret ∧ height kind 0 w2 = 0
    · refine ⟨w1 ++ w2 ++ [a], [], by simp, ?_, trivial⟩
      rw [height_append, height_append, h1, hb.2]
      simp [height, next, hb.1]
    · refine ⟨w1, w2 ++ [a], by simp, h1, ?_⟩
      rw [lifts_append]
      refine ⟨h2, ?_⟩
      simp only [Lifts, and_true]
      intro hk
      exact Nat.pos_of_ne_zero fun h0 => hb ⟨hk, h0⟩

/-! ## A visibly pushdown word problem forces a finite group -/

theorem finite_of_isVPL {G : Type} [Group G] (kind : α → LetterKind) (f : List α → G)
    (hf : ∀ x y, f (x ++ y) = f x * f y) (hsurj : ∀ g, ∃ w, f w = g)
    (hL : IsVPL kind {w | f w = 1}) : Finite G := by
  obtain ⟨Q, Γ, hQ, hΓ, M, hM⟩ := hL
  have hmem : ∀ w, w ∈ M.accepts kind ↔ f w = 1 := fun w => by rw [hM]; rfl
  choose word hword using hsurj
  -- elements with a word that leaves no pending call
  let C : Set G := {g | ∃ u, height kind 0 u = 0 ∧ f u = g}
  -- elements with a word that has no pending return
  let D : Set G := {g | ∃ u, Lifts kind 0 u ∧ f u = g}
  have hCfin : C.Finite := by
    have key : ∀ g : C, ∃ u, height kind 0 u = 0 ∧ f u = g := fun g => g.2
    choose u hu0 hu using key
    let st : C → Set Q := fun g => {q | ∃ q₀ ∈ M.init, M.Run kind (q₀, []) (u g) (q, [])}
    have hinj : Function.Injective st := by
      intro g h hgh
      have hst : ∀ q, (∃ q₀ ∈ M.init, M.Run kind (q₀, []) (u g) (q, [])) ↔
          (∃ q₀ ∈ M.init, M.Run kind (q₀, []) (u h) (q, [])) := fun q => Set.ext_iff.mp hgh q
      have hctx : ∀ x, u g ++ x ∈ M.accepts kind ↔ u h ++ x ∈ M.accepts kind := by
        intro x
        rw [accepts_append_left M kind (hu0 g), accepts_append_left M kind (hu0 h)]
        exact exists_congr fun q => and_congr_left' (hst q)
      have h1 : u h ++ word ((h : G)⁻¹) ∈ M.accepts kind := by
        rw [hmem, hf, hu, hword, mul_inv_cancel]
      have h2 := (hctx _).2 h1
      rw [hmem, hf, hu, hword, mul_inv_eq_one] at h2
      exact Subtype.ext h2
    exact Set.finite_coe_iff.mp (Finite.of_injective st hinj)
  have hDfin : D.Finite := by
    have key : ∀ g : D, ∃ u, Lifts kind 0 u ∧ f u = g := fun g => g.2
    choose v hv0 hv using key
    let T : D → Set Q := fun g => {p | ∃ d, M.Run kind (p, []) (v g) d ∧ d.1 ∈ M.final}
    have hinj : Function.Injective T := by
      intro g h hgh
      have hT : ∀ p, (∃ d, M.Run kind (p, []) (v g) d ∧ d.1 ∈ M.final) ↔
          (∃ d, M.Run kind (p, []) (v h) d ∧ d.1 ∈ M.final) := fun p => Set.ext_iff.mp hgh p
      have hctx : ∀ x, x ++ v g ∈ M.accepts kind ↔ x ++ v h ∈ M.accepts kind := by
        intro x
        rw [accepts_append_right M kind (hv0 g), accepts_append_right M kind (hv0 h)]
        simp only [hT]
      have h1 : word ((h : G)⁻¹) ++ v h ∈ M.accepts kind := by
        rw [hmem, hf, hv, hword, inv_mul_cancel]
      have h2 := (hctx _).2 h1
      rw [hmem, hf, hv, hword, inv_mul_eq_one] at h2
      exact Subtype.ext h2.symm
    exact Set.finite_coe_iff.mp (Finite.of_injective T hinj)
  have hcover : (Set.univ : Set G) ⊆ (fun p : G × G => p.1 * p.2) '' (C ×ˢ D) := by
    intro g _
    obtain ⟨w1, w2, hw, h1, h2⟩ := split kind (word g)
    refine ⟨(f w1, f w2), Set.mk_mem_prod ⟨w1, h1, rfl⟩ ⟨w2, h2, rfl⟩, ?_⟩
    show f w1 * f w2 = g
    rw [← hf, ← hw, hword]
  exact Set.finite_univ_iff.mp (((hCfin.prod hDfin).image _).subset hcover)

/-! ## A finite group has a visibly pushdown word problem -/

section Cayley

variable {G : Type} [Group G] {S : Set G}

lemma word_append (x y : List S) :
    FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (x ++ y)) =
      FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) *
        FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList y) := by
  rw [FreeMonoid.ofList_append, map_mul]

lemma word_cons (a : S) (x : List S) :
    FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList (a :: x)) =
      (a : G) * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList x) := by
  rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of]

/-- The Cayley automaton: the state is the group element read so far; the stack is ignored. -/
def cayleyVPA (G : Type) [Group G] (S : Set G) : VPA S G Unit where
  init := {1}
  final := {1}
  call p a := {(p * a, ())}
  ret p a _ := {p * a}
  int p a := {p * a}

variable (kind : S → LetterKind)

lemma cayley_step {p q : G} {σ τ : List Unit} {a : S}
    (h : (cayleyVPA G S).Step kind (p, σ) a (q, τ)) : q = p * a := by
  simp only [VPA.Step] at h
  revert h
  cases kind a with
  | call =>
    rintro ⟨γ, hγ, -⟩
    simpa [cayleyVPA] using hγ
  | ret =>
    cases σ with
    | nil =>
      rintro ⟨hq, -⟩
      simpa [cayleyVPA] using hq
    | cons γ σ =>
      rintro ⟨hq, -⟩
      simpa [cayleyVPA] using hq
  | int =>
    rintro ⟨hq, -⟩
    simpa [cayleyVPA] using hq

lemma cayley_step_exists (p : G) (σ : List Unit) (a : S) :
    ∃ e, (cayleyVPA G S).Step kind (p, σ) a e := by
  cases hk : kind a with
  | call => exact ⟨(p * a, () :: σ), by simp [VPA.Step, hk, cayleyVPA]⟩
  | ret =>
    cases σ with
    | nil => exact ⟨(p * a, []), by simp [VPA.Step, hk, cayleyVPA]⟩
    | cons γ σ => exact ⟨(p * a, σ), by simp [VPA.Step, hk, cayleyVPA]⟩
  | int => exact ⟨(p * a, σ), by simp [VPA.Step, hk, cayleyVPA]⟩

lemma cayley_run (w : List S) : ∀ (p : G) (σ : List Unit),
    (∃ d, (cayleyVPA G S).Run kind (p, σ) w d) ∧
      ∀ d, (cayleyVPA G S).Run kind (p, σ) w d →
        d.1 = p * FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) := by
  induction w with
  | nil =>
    intro p σ
    refine ⟨⟨(p, σ), by simp [VPA.Run]⟩, ?_⟩
    intro d hd
    simp only [VPA.Run] at hd
    subst hd
    simp
  | cons a w ih =>
    intro p σ
    obtain ⟨⟨q, τ⟩, hs⟩ := cayley_step_exists kind p σ a
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd⟩ := (ih q τ).1
      exact ⟨d, (q, τ), hs, hd⟩
    · intro d hd
      simp only [VPA.Run] at hd
      obtain ⟨⟨q', τ'⟩, hs', hd'⟩ := hd
      rw [(ih q' τ').2 d hd', cayley_step kind hs', word_cons, mul_assoc]

theorem isVPL_of_finite [Finite G] :
    IsVPL kind {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} := by
  refine ⟨G, Unit, inferInstance, inferInstance, cayleyVPA G S, ?_⟩
  ext w
  show (∃ q ∈ (cayleyVPA G S).init, ∃ d, (cayleyVPA G S).Run kind (q, []) w d ∧
      d.1 ∈ (cayleyVPA G S).final) ↔ _
  constructor
  · rintro ⟨q₀, hq₀, d, hd, hfin⟩
    have h1 : q₀ = 1 := hq₀
    have h2 : d.1 = 1 := hfin
    rw [(cayley_run kind w q₀ []).2 d hd, h1, one_mul] at h2
    exact h2
  · intro hw
    obtain ⟨d, hd⟩ := (cayley_run kind w 1 []).1
    refine ⟨1, Set.mem_singleton 1, d, hd, ?_⟩
    show d.1 = 1
    rw [(cayley_run kind w 1 []).2 d hd, one_mul, hw]

end Cayley

/-! ## The theorem -/

/-- arXiv 2604.22375: for a finite, inverse-closed generating set `S` of a group `G` and any
splitting of `S` into call, return and internal letters, the word problem of `G` over `S` is a
visibly pushdown language exactly when `G` is finite. -/
theorem main : ∀ (G : Type) [Group G] (S : Set G), S.Finite →
    (∀ {g : G}, g ∈ S → g⁻¹ ∈ S) →
    Function.Surjective (FreeMonoid.lift ((↑) : S → G)) →
    ∀ kind : S → LetterKind,
      (IsVPL kind {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} ↔
        Finite G) := by
  intro G _ S _ _ hsurj kind
  constructor
  · intro h
    refine finite_of_isVPL kind (fun w => FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w))
      word_append (fun g => ?_) h
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨FreeMonoid.toList x, by rwa [FreeMonoid.ofList_toList]⟩
  · intro hfin
    have := hfin
    exact isVPL_of_finite kind

end VPLGroups

#print axioms VPLGroups.main
