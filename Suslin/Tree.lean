import YesMetaZFC.SetTheory.Pmax.Prep.MASyntax
import YesMetaZFC.SetTheory.Continuum
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity

/-! The tree version of Suslin's hypothesis in the Project language.
R(x,y) means x extends y. The height graph H and the order R are read on
their indicated carriers. Neither normality nor pruning is assumed. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u

section
variable (M : Structure.{u})

set_predicate Tree_d[M] / tree_m (κ P R H) in M :=
  ⟪cond_order_sat_l(P, R, P) ∧
    (∀ x y, x ∈ P → y ∈ P → cmp_sat_l(P, R, P, x, y) →
      entry_sat_l(x, y, R) ∨ entry_sat_l(y, x, R)) ∧
    (∀ i ∈ κ, ∃ x ∈ P, entry_sat_l(x, i, H)) ∧
    (∀ x ∈ P, ∃ i ∈ κ, entry_sat_l(x, i, H)) ∧
    (∀ j ∈ κ, ∀ i ∈ j, ∀ x ∈ P, entry_sat_l(x, j, H) →
      ∃ y ∈ P, entry_sat_l(x, y, R) ∧ entry_sat_l(y, i, H)) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ κ, ∀ j ∈ κ, entry_sat_l(x, y, R) →
      entry_sat_l(x, i, H) → entry_sat_l(y, j, H) →
      j ∈ i ∨ (Formula.satisfies_extensionalEq_iff_eq(x, y) ∧
        Formula.satisfies_extensionalEq_iff_eq(i, j)))⟫

set_predicate Branch_d[M] / branch_m (κ P R H B) in M :=
  ⟪(∀ x ∈ B, x ∈ P) ∧
    (∀ x ∈ B, ∀ y ∈ B, entry_sat_l(x, y, R) ∨ entry_sat_l(y, x, R)) ∧
    (∀ i ∈ κ, ∃ x ∈ B, entry_sat_l(x, i, H))⟫

end

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate SH_d / sh_m[𝒞] () bound in M using I :=
  ⟪∃ ω κ, Formula.satisfies_isOmega_iff(ω) ∧ Hartogs_d(κ, ω) ∧
    ∀ P R H, Tree_d(κ, P, R, H) → ccc_sat_l(ω, P, R, P) →
      ∃ B, Branch_d(κ, P, R, H, B)⟫

end

noncomputable def sh : Sentence :=
  ⟨sh_m kpair_convention_l, sh_m_freeClosed kpair_convention_l⟩

noncomputable def negSH : Sentence :=
  ⟨.neg (sh_m kpair_convention_l), by
    simp only [YesMetaZFC.SetTheory.Definitional.Formula.FreeClosed]
    exact sh_m_freeClosed kpair_convention_l⟩

noncomputable def ZFC_SH : YesMetaZFC.SetTheory.Theory := fun s => ZFC s ∨ s = sh

section
variable (M : Structure.{u})

set_predicate Miss_d[M] / miss_m (P R H x i) in M :=
  ⟪∀ y ∈ P, entry_sat_l(y, i, H) → ¬ cmp_sat_l(P, R, P, x, y)⟫

set_predicate Bounded_d[M] / bounded_m (κ P R H x) in M :=
  ⟪∃ i ∈ κ, Miss_d(P, R, H, x, i)⟫

end

end InfinitaryCombinatorics.Suslin
