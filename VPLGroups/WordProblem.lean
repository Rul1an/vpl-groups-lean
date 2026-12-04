import Mathlib
import VPLGroups.VisiblyPushdown

/-!
# Visibly pushdown word problems

Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*, arXiv:2604.22375,
Theorem 1 (numbering of version 1) and its converse (Remark 1): the word problem of a group with a
finite generating set is a visibly pushdown language exactly when the group is finite.

The statement `Arxiv.«2604.22375».finite_of_isVPL_preimage_one` and the definitions it uses are
the same as in the file `FormalConjectures/Arxiv/2604.22375/VisiblyPushdownGroups.lean` prepared
for google-deepmind/formal-conjectures. The stronger forms `VPLGroups.isVPLOver_preimage_one_iff`
and `VPLGroups.isVPL_preimage_one_iff` hold for every split of the letters, in both directions.

## Proof

* Finite implies visibly pushdown: the Cayley automaton, whose states are the group elements,
  multiplies by each letter and ignores the stack.
* Visibly pushdown implies finite: every word is a word with no pending call followed by a word
  with no pending return. After a word of the first kind the stack is empty, so only the set of
  reached states matters. A word of the second kind never reads below the stack it starts on, so
  only the set of states from which it reaches a final state matters. In the style of Myhill and
  Nerode, each kind of word represents at most $2^{|Q|}$ group elements, and every element is a
  product of one of each.
-/

namespace VPLGroups

/-! ## Stack heights -/

variable {α : Type*}

/-- The stack height after one letter, from height `n`. -/
def next (kind : α → VPLetter) (n : ℕ) (a : α) : ℕ :=
  match kind a with
  | .call => n + 1
  | .int => n
  | .ret => n - 1

/-- The stack height after a word, from height `n`. -/
def height (kind : α → VPLetter) : ℕ → List α → ℕ
  | n, [] => n
  | n, a :: w => height kind (next kind n a) w

/-- `Lifts kind n w`: reading `w` from height `n` never reads a return letter on the empty
stack. -/
def Lifts (kind : α → VPLetter) : ℕ → List α → Prop
  | _, [] => True
  | n, a :: w => (kind a = .ret → 0 < n) ∧ Lifts kind (next kind n a) w

theorem height_append (kind : α → VPLetter) (n : ℕ) (u v : List α) :
    height kind n (u ++ v) = height kind (height kind n u) v := by
  induction u generalizing n with
  | nil => rfl
  | cons a u ih => exact ih _

theorem lifts_append (kind : α → VPLetter) (n : ℕ) (u v : List α) :
    Lifts kind n (u ++ v) ↔ Lifts kind n u ∧ Lifts kind (height kind n u) v := by
  induction u generalizing n with
  | nil => simp [Lifts, height]
  | cons a u ih => simp [Lifts, height, ih, and_assoc]

/-- Every word is a word with no pending call followed by a word with no pending return. -/
theorem exists_split (kind : α → VPLetter) (w : List α) :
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

/-! ## Runs of a visibly pushdown automaton -/

section Automaton

variable {σ Γ : Type*} (M : VPA α σ Γ)

theorem step_length {p q : σ} {s t : List Γ} {a : α} (h : M.Step (p, s) a (q, t)) :
    t.length = next M.kind s.length a := by
  simp only [VPA.Step] at h
  simp only [next]
  revert h
  cases M.kind a with
  | call =>
    rintro ⟨γ, -, rfl⟩
    simp
  | int =>
    rintro ⟨-, rfl⟩
    rfl
  | ret =>
    cases s with
    | nil =>
      rintro ⟨-, rfl⟩
      simp
    | cons γ s =>
      rintro ⟨-, rfl⟩
      simp

theorem run_length {c d : σ × List Γ} {w : List α} (h : M.Run c w d) :
    d.2.length = height M.kind c.2.length w := by
  induction w generalizing c with
  | nil =>
    rw [VPA.run_nil] at h
    subst h
    rfl
  | cons a w ih =>
    rw [VPA.run_cons] at h
    obtain ⟨e, he, hr⟩ := h
    obtain ⟨p, s⟩ := c
    obtain ⟨q, t⟩ := e
    have hl := step_length M he
    simp only [height]
    rw [← hl]
    exact ih hr

/-- A step that does not pop below the part `τ` of the stack leaves the rest `s` alone. -/
theorem step_frame {p q : σ} {τ ρ s : List Γ} {a : α} (hl : M.kind a = .ret → 0 < τ.length) :
    M.Step (p, τ ++ s) a (q, ρ) ↔ ∃ τ', ρ = τ' ++ s ∧ M.Step (p, τ) a (q, τ') := by
  simp only [VPA.Step]
  revert hl
  cases M.kind a with
  | call =>
    intro _
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨γ :: τ, rfl, γ, hγ, rfl⟩
    · rintro ⟨τ', rfl, γ, hγ, rfl⟩
      exact ⟨γ, hγ, rfl⟩
  | int =>
    intro _
    constructor
    · rintro ⟨hq, rfl⟩
      exact ⟨τ, rfl, hq, rfl⟩
    · rintro ⟨τ', rfl, hq, rfl⟩
      exact ⟨hq, rfl⟩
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

/-- A word that never pops below the part `τ` of the stack leaves the rest `s` alone. -/
theorem run_frame {p q : σ} {τ ρ s : List Γ} {w : List α} (hl : Lifts M.kind τ.length w) :
    M.Run (p, τ ++ s) w (q, ρ) ↔ ∃ τ', ρ = τ' ++ s ∧ M.Run (p, τ) w (q, τ') := by
  induction w generalizing p τ with
  | nil =>
    simp only [VPA.run_nil, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨τ, rfl, rfl, rfl⟩
    · rintro ⟨τ', rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | cons a w ih =>
    simp only [Lifts] at hl
    obtain ⟨hret, hl⟩ := hl
    simp only [VPA.run_cons]
    constructor
    · rintro ⟨⟨p', ρ'⟩, hs, hr⟩
      obtain ⟨τ1, rfl, hs'⟩ := (step_frame M hret).1 hs
      have hlen := step_length M hs'
      rw [← hlen] at hl
      obtain ⟨τ', rfl, hr'⟩ := (ih hl).1 hr
      exact ⟨τ', rfl, (p', τ1), hs', hr'⟩
    · rintro ⟨τ', rfl, ⟨p', τ1⟩, hs', hr'⟩
      have hlen := step_length M hs'
      rw [← hlen] at hl
      exact ⟨(p', τ1 ++ s), (step_frame M hret).2 ⟨τ1, rfl, hs'⟩, (ih hl).2 ⟨τ', rfl, hr'⟩⟩

/-- After a word with no pending call the stack is empty: only the reached states matter. -/
theorem append_mem_accepts_of_height {u x : List α} (hu : height M.kind 0 u = 0) :
    u ++ x ∈ M.accepts ↔
      ∃ q, (∃ q₀ ∈ M.start, M.Run (q₀, []) u (q, [])) ∧
        ∃ d, M.Run (q, []) x d ∧ d.1 ∈ M.accept := by
  rw [VPA.mem_accepts]
  simp only [VPA.run_append]
  constructor
  · rintro ⟨q₀, hq₀, d, ⟨⟨q, s⟩, hu', hx⟩, hd⟩
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by
      have := run_length M hu'
      simp only [List.length_nil] at this
      rw [this, hu])
    subst hs
    exact ⟨q, ⟨q₀, hq₀, hu'⟩, d, hx, hd⟩
  · rintro ⟨q, ⟨q₀, hq₀, hu'⟩, d, hx, hd⟩
    exact ⟨q₀, hq₀, d, ⟨(q, []), hu', hx⟩, hd⟩

/-- A word with no pending return only sees the state it starts in. -/
theorem append_mem_accepts_of_lifts {u x : List α} (hu : Lifts M.kind 0 u) :
    x ++ u ∈ M.accepts ↔
      ∃ q₀ ∈ M.start, ∃ p s, M.Run (q₀, []) x (p, s) ∧
        ∃ d, M.Run (p, []) u d ∧ d.1 ∈ M.accept := by
  rw [VPA.mem_accepts]
  simp only [VPA.run_append]
  constructor
  · rintro ⟨q₀, hq₀, ⟨q, ρ⟩, ⟨⟨p, s⟩, hx, hu'⟩, hd⟩
    obtain ⟨τ', -, hu''⟩ :=
      (run_frame M (p := p) (q := q) (τ := []) (ρ := ρ) (s := s) hu).1 hu'
    exact ⟨q₀, hq₀, p, s, hx, (q, τ'), hu'', hd⟩
  · rintro ⟨q₀, hq₀, p, s, hx, ⟨q, τ'⟩, hu', hd⟩
    have hfr :=
      (run_frame M (p := p) (q := q) (τ := []) (ρ := τ' ++ s) (s := s) hu).2 ⟨τ', rfl, hu'⟩
    exact ⟨q₀, hq₀, (q, τ' ++ s), ⟨(p, s), hx, hfr⟩, hd⟩

end Automaton

/-! ## A visibly pushdown word problem forces a finite group -/

/-- If `f` is multiplicative and onto `G`, and the words that `f` sends to `1` form a visibly
pushdown language, then `G` is finite. -/
theorem finite_of_isVPLOver {G : Type*} [Group G] (kind : α → VPLetter) (f : List α → G)
    (hf : ∀ x y, f (x ++ y) = f x * f y) (hsurj : ∀ g, ∃ w, f w = g)
    (hL : Language.IsVPLOver kind {w | f w = 1}) : Finite G := by
  obtain ⟨σ, Γ, _, _, M, -, hM⟩ := hL
  have hmem : ∀ w, w ∈ M.accepts ↔ f w = 1 := fun w => by rw [hM]; rfl
  choose word hword using hsurj
  -- the elements with a word that leaves no pending call
  let C : Set G := {g | ∃ u, height M.kind 0 u = 0 ∧ f u = g}
  -- the elements with a word that has no pending return
  let D : Set G := {g | ∃ u, Lifts M.kind 0 u ∧ f u = g}
  have hCfin : C.Finite := by
    have key : ∀ g : C, ∃ u, height M.kind 0 u = 0 ∧ f u = g := fun g => g.2
    choose u hu0 hu using key
    let st : C → Set σ := fun g => {q | ∃ q₀ ∈ M.start, M.Run (q₀, []) (u g) (q, [])}
    have hinj : Function.Injective st := by
      intro g h hgh
      have hst : ∀ q, (∃ q₀ ∈ M.start, M.Run (q₀, []) (u g) (q, [])) ↔
          (∃ q₀ ∈ M.start, M.Run (q₀, []) (u h) (q, [])) := fun q => Set.ext_iff.mp hgh q
      have hctx : ∀ x, u g ++ x ∈ M.accepts ↔ u h ++ x ∈ M.accepts := by
        intro x
        rw [append_mem_accepts_of_height M (hu0 g), append_mem_accepts_of_height M (hu0 h)]
        exact exists_congr fun q => and_congr_left' (hst q)
      have h1 : u h ++ word ((h : G)⁻¹) ∈ M.accepts := by
        rw [hmem, hf, hu, hword, mul_inv_cancel]
      have h2 := (hctx _).2 h1
      rw [hmem, hf, hu, hword, mul_inv_eq_one] at h2
      exact Subtype.ext h2
    exact Set.finite_coe_iff.mp (Finite.of_injective st hinj)
  have hDfin : D.Finite := by
    have key : ∀ g : D, ∃ u, Lifts M.kind 0 u ∧ f u = g := fun g => g.2
    choose v hv0 hv using key
    let T : D → Set σ := fun g => {p | ∃ d, M.Run (p, []) (v g) d ∧ d.1 ∈ M.accept}
    have hinj : Function.Injective T := by
      intro g h hgh
      have hT : ∀ p, (∃ d, M.Run (p, []) (v g) d ∧ d.1 ∈ M.accept) ↔
          (∃ d, M.Run (p, []) (v h) d ∧ d.1 ∈ M.accept) := fun p => Set.ext_iff.mp hgh p
      have hctx : ∀ x, x ++ v g ∈ M.accepts ↔ x ++ v h ∈ M.accepts := by
        intro x
        rw [append_mem_accepts_of_lifts M (hv0 g), append_mem_accepts_of_lifts M (hv0 h)]
        simp only [hT]
      have h1 : word ((h : G)⁻¹) ++ v h ∈ M.accepts := by
        rw [hmem, hf, hv, hword, inv_mul_cancel]
      have h2 := (hctx _).2 h1
      rw [hmem, hf, hv, hword, inv_mul_eq_one] at h2
      exact Subtype.ext h2.symm
    exact Set.finite_coe_iff.mp (Finite.of_injective T hinj)
  have hcover : (Set.univ : Set G) ⊆ (fun p : G × G => p.1 * p.2) '' (C ×ˢ D) := by
    intro g _
    obtain ⟨w1, w2, hw, h1, h2⟩ := exists_split M.kind (word g)
    refine ⟨(f w1, f w2), Set.mk_mem_prod ⟨w1, h1, rfl⟩ ⟨w2, h2, rfl⟩, ?_⟩
    show f w1 * f w2 = g
    rw [← hf, ← hw, hword]
  exact Set.finite_univ_iff.mp (((hCfin.prod hDfin).image _).subset hcover)

/-! ## A finite group has a visibly pushdown word problem -/

section Cayley

variable {G : Type*} [Group G]

/-- The Cayley automaton for the letter values `val` and the split `kind`: the state is the group
element read so far, and the stack is ignored. -/
def cayleyVPA (kind : α → VPLetter) (val : α → G) : VPA α G Unit where
  kind := kind
  start := {1}
  accept := {1}
  call p a := {(p * val a, ())}
  int p a := {p * val a}
  ret p a _ := {p * val a}

variable (kind : α → VPLetter) (val : α → G)

theorem cayleyVPA_step {p q : G} {s t : List Unit} {a : α}
    (h : (cayleyVPA kind val).Step (p, s) a (q, t)) : q = p * val a := by
  simp only [VPA.Step] at h
  revert h
  cases (cayleyVPA kind val).kind a with
  | call =>
    rintro ⟨γ, hγ, -⟩
    simpa [cayleyVPA] using hγ
  | int =>
    rintro ⟨hq, -⟩
    simpa [cayleyVPA] using hq
  | ret =>
    cases s with
    | nil =>
      rintro ⟨hq, -⟩
      simpa [cayleyVPA] using hq
    | cons γ s =>
      rintro ⟨hq, -⟩
      simpa [cayleyVPA] using hq

theorem cayleyVPA_step_exists (p : G) (s : List Unit) (a : α) :
    ∃ e, (cayleyVPA kind val).Step (p, s) a e := by
  cases hk : kind a with
  | call => exact ⟨(p * val a, () :: s), by simp [VPA.Step, cayleyVPA, hk]⟩
  | int => exact ⟨(p * val a, s), by simp [VPA.Step, cayleyVPA, hk]⟩
  | ret =>
    cases s with
    | nil => exact ⟨(p * val a, []), by simp [VPA.Step, cayleyVPA, hk]⟩
    | cons γ s => exact ⟨(p * val a, s), by simp [VPA.Step, cayleyVPA, hk]⟩

theorem cayleyVPA_run (w : List α) : ∀ (p : G) (s : List Unit),
    (∃ d, (cayleyVPA kind val).Run (p, s) w d) ∧
      ∀ d, (cayleyVPA kind val).Run (p, s) w d → d.1 = p * (w.map val).prod := by
  induction w with
  | nil =>
    intro p s
    refine ⟨⟨(p, s), (VPA.run_nil _).2 rfl⟩, ?_⟩
    intro d hd
    rw [VPA.run_nil] at hd
    subst hd
    simp
  | cons a w ih =>
    intro p s
    obtain ⟨⟨q, t⟩, hs⟩ := cayleyVPA_step_exists kind val p s a
    refine ⟨?_, ?_⟩
    · obtain ⟨d, hd⟩ := (ih q t).1
      exact ⟨d, (q, t), hs, hd⟩
    · intro d hd
      rw [VPA.run_cons] at hd
      obtain ⟨⟨q', t'⟩, hs', hd'⟩ := hd
      rw [(ih q' t').2 d hd', cayleyVPA_step kind val hs', List.map_cons, List.prod_cons,
        mul_assoc]

theorem cayleyVPA_accepts : (cayleyVPA kind val).accepts = {w | (w.map val).prod = 1} := by
  ext w
  rw [VPA.mem_accepts]
  constructor
  · rintro ⟨q₀, hq₀, d, hd, hacc⟩
    have h1 : q₀ = 1 := hq₀
    have h2 : d.1 = 1 := hacc
    rw [(cayleyVPA_run kind val w q₀ []).2 d hd, h1, one_mul] at h2
    exact h2
  · intro hw
    obtain ⟨d, hd⟩ := (cayleyVPA_run kind val w 1 []).1
    refine ⟨1, Set.mem_singleton 1, d, hd, ?_⟩
    show d.1 = 1
    rw [(cayleyVPA_run kind val w 1 []).2 d hd, one_mul]
    exact hw

/-- For a finite group, the words whose value is `1` form a visibly pushdown language over every
split of the letters. -/
theorem isVPLOver_of_finite {G : Type} [Group G] [Finite G] (kind : α → VPLetter) (val : α → G) :
    Language.IsVPLOver kind {w | (w.map val).prod = 1} := by
  have := Fintype.ofFinite G
  exact ⟨G, Unit, inferInstance, inferInstance, cayleyVPA kind val, rfl, cayleyVPA_accepts kind val⟩

end Cayley

end VPLGroups

/-! ## The statements, as prepared for formal-conjectures -/

namespace Arxiv.«2604.22375»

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

theorem letterVal_letterInv {X : Set G} (a : X × Bool) : letterVal (letterInv a) = (letterVal a)⁻¹ := by
  obtain ⟨x, b⟩ := a
  cases b <;> simp [letterVal, letterInv]

theorem proj_append (X : Set G) (u v : List (X × Bool)) : proj X (u ++ v) = proj X u * proj X v := by
  simp [proj]

/-- When `X` generates `G`, every element of `G` is the value of a word. -/
theorem proj_surjective (X : Set G) (hgen : Subgroup.closure X = ⊤) (g : G) :
    ∃ w, proj X w = g := by
  have hg : g ∈ Subgroup.closure X := by
    rw [hgen]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[(⟨x, hx⟩, true)], by simp [proj, letterVal]⟩
  | one => exact ⟨[], by simp [proj]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u, rfl⟩ := ihx
    obtain ⟨v, rfl⟩ := ihy
    exact ⟨u ++ v, proj_append X u v⟩
  | inv x _ ih =>
    obtain ⟨u, rfl⟩ := ih
    refine ⟨(u.map letterInv).reverse, ?_⟩
    simp [proj, List.prod_inv_reverse, Function.comp_def, letterVal_letterInv]

/--
**Theorem 1 (Ciobanu-Turaev, 2026).** If the word problem $\pi^{-1}(1)$ of a group $G$ with a
finite generating set $X$ is a visibly pushdown language, then $G$ is finite.

This is the statement prepared for formal-conjectures, word for word.
-/
theorem finite_of_isVPL_preimage_one (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G := by
  obtain ⟨kind, hk⟩ := h
  exact VPLGroups.finite_of_isVPLOver kind (proj X) (proj_append X) (proj_surjective X hgen) hk

end Arxiv.«2604.22375»

namespace VPLGroups

open Arxiv.«2604.22375»

/-- The word problem of a group with a finite generating set is a visibly pushdown language over a
given split of the letters exactly when the group is finite, whatever the split. -/
theorem isVPLOver_preimage_one_iff {G : Type} [Group G] (X : Set G) (_hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) :
    (preimage X {1}).IsVPLOver kind ↔ Finite G := by
  constructor
  · exact finite_of_isVPLOver kind (proj X) (proj_append X) (proj_surjective X hgen)
  · intro hfin
    exact isVPLOver_of_finite kind letterVal

/-- The word problem of a group with a finite generating set is a visibly pushdown language
exactly when the group is finite. -/
theorem isVPL_preimage_one_iff {G : Type} [Group G] (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) :
    (preimage X {1}).IsVPL ↔ Finite G :=
  ⟨finite_of_isVPL_preimage_one X hX hgen, fun hfin =>
    ⟨fun _ => .int, (isVPLOver_preimage_one_iff X hX hgen _).2 hfin⟩⟩

end VPLGroups

#print axioms Arxiv.«2604.22375».finite_of_isVPL_preimage_one
#print axioms VPLGroups.isVPLOver_preimage_one_iff
