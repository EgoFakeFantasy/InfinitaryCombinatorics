import InfinitaryCombinatorics.InnerModel.Products.Pseudopower
import YesMetaZFC.Model.SetTheory.Multiverse.UltrafilterExtension

/-! # A progressive product in an arbitrary model of ZFC

The carrier X may have repeated labels and may be empty. κ is just an
ordinal bounding the labels. A strict accumulation point μ has an
inhabited predecessor set and labels strictly between every ξ < μ and μ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Accumulates / accumulates_m (a μ) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(μ) ∧ (∃ ξ, ξ ∈ μ) ∧ ∀ ξ ∈ μ,
    ∃ i r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ ξ ∈ r ∧ r ∈ μ⟫

set_predicate Factor / factor_m (a τ) in M using I :=
  ⟪∃ i, Formula.satisfies_orderedPairMem_iff(i,τ,a)⟫

set_predicate Expected / expected_m (a τ) in M using I :=
  ⟪Factor(a,τ) ∨ ∃ μ, Accumulates(a,μ) ∧ hartogs_sat_l(τ,μ)⟫

set_predicate On / on_m (w X F B τ) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(w,τ) ∧ Formula.satisfies_isCofinality_iff(τ,τ) ∧
    ∃ U, maximal_sat_d(X,U) ∧ B ∈ U ∧ ViaScale(U,F,τ)⟫

set_predicate AtMost / atMost_m (X a τ D) in M using I :=
  ⟪∀ i, i ∈ D ↔ i ∈ X ∧ ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ r ⊆ τ⟫

set_predicate Below / below_m (X a μ D) in M using I :=
  ⟪∀ i, i ∈ D ↔ i ∈ X ∧ ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ r ∈ μ⟫

set_predicate Fibre / fibre_m (X a r D) in M using I :=
  ⟪∀ i, i ∈ D ↔ i ∈ X ∧ Formula.satisfies_orderedPairMem_iff(i,r,a)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a μ D : M.Domain}

theoremₛ initialExists (X a τ : M.Domain) : ∃ D, AtMost I X a τ D := by
  obtainₛ D, cut := ⟪i ∈ X | ∃ r,
    Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ r ⊆ τ⟫ via Z using I
  exact ⟨D, cut⟩

theoremₛ belowExists (X a μ : M.Domain) : ∃ D, Below I X a μ D := by
  obtainₛ D, cut := ⟪i ∈ X | ∃ r,
    Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ r ∈ μ⟫ via Z using I
  exact ⟨D, cut⟩

theoremₛ fibreExists (X a r : M.Domain) : ∃ D, Fibre I X a r D := by
  obtainₛ D, cut := ⟪i ∈ X | Formula.satisfies_orderedPairMem_iff(i,r,a)⟫ via Z using I
  exact ⟨D, cut⟩

theoremₛ membersBelow (lab : Labels I w κ X a) (cut : Below I X a μ D)
    {i r} (id : M.mem i D) (ir : M.PairMember I i r a) : M.mem r μ := by
  obtain_dep ⟨_, s, is', sm⟩ := (cut i).mp id
  exact lab.1.1.2 i s r is' ir ▸ sm

theoremₛ membersAtMost (lab : Labels I w κ X a) (cut : AtMost I X a μ D)
    {i r} (id : M.mem i D) (ir : M.PairMember I i r a) : M.MemberSubset r μ := by
  obtain_dep ⟨_, s, is', sm⟩ := (cut i).mp id
  exact lab.1.1.2 i s r is' ir ▸ sm

end InfinitaryCombinatorics.DoddJensen.Spectrum
