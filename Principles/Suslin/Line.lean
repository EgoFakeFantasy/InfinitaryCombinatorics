import Cone
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! Suslin's hypothesis for complete dense orders without endpoints.
The ccc quantifies over internal families of disjoint sets with nonempty
interior. Each row contains an open interval, so choosing one interval
per row gives the usual interval formulation in ZFC. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate DenseOrder[M] / denseOrder_m (X L) in M :=
  ⟪(∀ x ∈ X, ¬ entry_sat_l(x, x, L)) ∧
    (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, entry_sat_l(x, y, L) →
      entry_sat_l(y, z, L) → entry_sat_l(x, z, L)) ∧
    (∀ x ∈ X, ∀ y ∈ X, entry_sat_l(x, y, L) ∨
      Formula.satisfies_extensionalEq_iff_eq(x, y) ∨ entry_sat_l(y, x, L)) ∧
    (∀ x ∈ X, ∀ y ∈ X, entry_sat_l(x, y, L) →
      ∃ z ∈ X, entry_sat_l(x, z, L) ∧ entry_sat_l(z, y, L))⟫

set_predicate UpperCut[M] / upperCut_m (L S x) in M :=
  ⟪∀ y ∈ S, ¬ entry_sat_l(x, y, L)⟫

set_predicate ContinuumOrder[M] / continuumOrder_m (X L) in M :=
  ⟪DenseOrder(X, L) ∧ (∃ x, x ∈ X) ∧
    (∀ x ∈ X, (∃ y ∈ X, entry_sat_l(y, x, L)) ∧ (∃ z ∈ X, entry_sat_l(x, z, L))) ∧
    (∀ S, (∀ y ∈ S, y ∈ X) → (∃ y, y ∈ S) → (∃ y ∈ X, UpperCut(L, S, y)) →
      ∃ x ∈ X, UpperCut(L, S, x) ∧ ∀ z ∈ X, UpperCut(L, S, z) → ¬ entry_sat_l(z, x, L))⟫

set_predicate InteriorRow[M] / interiorRow_m (X L G a) in M :=
  ⟪∃ l ∈ X, ∃ r ∈ X, entry_sat_l(l, r, L) ∧
    ∀ z ∈ X, entry_sat_l(l, z, L) → entry_sat_l(z, r, L) → entry_sat_l(a, z, G)⟫

set_predicate OrderDense[M] / orderDense_m (X L S) in M :=
  ⟪∀ x ∈ X, ∀ y ∈ X, entry_sat_l(x, y, L) →
    ∃ z ∈ S, entry_sat_l(x, z, L) ∧ entry_sat_l(z, y, L)⟫

end

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate LineCCC / lineCCC_m[𝒞] (ω X L) in M using I :=
  ⟪∀ A G, (∀ a ∈ A, InteriorRow(X, L, G, a)) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ z ∈ X, entry_sat_l(a, z, G) → entry_sat_l(b, z, G) →
      Formula.satisfies_extensionalEq_iff_eq(a, b)) → Formula.satisfies_cardinalLessOrEqual_iff(A, ω)⟫

set_predicate SeparableOrder / separableOrder_m[𝒞] (ω X L) in M using I :=
  ⟪∃ S, (∀ y ∈ S, y ∈ X) ∧ Formula.satisfies_cardinalLessOrEqual_iff(S, ω) ∧ OrderDense(X, L, S)⟫

set_predicate LineSH / lineSH_m[𝒞] () bound in M using I :=
  ⟪∃ ω, Formula.satisfies_isOmega_iff(ω) ∧ ∀ X L,
    ContinuumOrder(X, L) → LineCCC(ω, X, L) → SeparableOrder(ω, X, L)⟫

end

noncomputable def lineSH : Sentence :=
  ⟨lineSH_m kpair_convention_l, lineSH_m_freeClosed kpair_convention_l⟩

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ X L F i j x y z A B U V : M.Domain}
include C

theorem rowsOn {n} (φ : BinarySchema n) (ρ : Env M n) (A X : M.Domain) :
    ∃ G, ∀ a, M.mem a A → ∀ x, M.mem x X → (Entry_d M a x G ↔ φ.denote ρ a x) := by
  obtain ⟨U, h⟩ := KP.exists_unionOfTwo K A X
  obtain_dep ⟨G, _, g⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ U
  exact ⟨G, fun a ha x hx => (g a x).trans
    ⟨fun p => p.2.2, fun p => ⟨(h a).mpr (Or.inl ha), (h x).mpr (Or.inr hx), p⟩⟩⟩

end InfinitaryCombinatorics.Suslin
