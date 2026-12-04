module

public import VPLGroups

@[expose] public section

/-!
# Visibly pushdown word problems: the proofs

The statements of `Challenge.lean`, proved from the development in `VPLGroups`.
-/

namespace VPLGroups

variable {G : Type*} [Group G]

set_option linter.unusedVariables false in
theorem finite_of_isVPL_preimage_one (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (h : (preimage X {1}).IsVPL) : Finite G :=
  finite_of_isVPL_wordProblem X hgen h

set_option linter.unusedVariables false in
theorem isVPLOver_preimage_one_iff {G : Type} [Group G] (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) (kind : X × Bool → VPLetter) :
    (preimage X {1}).IsVPLOver kind ↔ Finite G :=
  isVPLOver_wordProblem_iff X hgen kind

set_option linter.unusedVariables false in
theorem isVPL_preimage_one_iff {G : Type} [Group G] (X : Set G) (hX : X.Finite)
    (hgen : Subgroup.closure X = ⊤) :
    (preimage X {1}).IsVPL ↔ Finite G :=
  isVPL_wordProblem_iff X hgen

end VPLGroups
