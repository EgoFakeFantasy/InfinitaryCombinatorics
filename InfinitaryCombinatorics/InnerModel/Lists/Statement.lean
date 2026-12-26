import InfinitaryCombinatorics.InnerModel.CoverSentence
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Ord.SubsetRank

/-! # Coherent lists of short clubs in the object language

The cofinality parameter is independent of the width. The same graph
must supply every list and every trace. No hereditary coherence of
arbitrary list members is assumed.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ShortClub / shortClub_m (χ β B) in M using I :=
  ⟪Oc_club_d(β,B) ∧ ∃ τ r, Or_subset_rank_d(B,τ,r) ∧ τ ⊆ χ⟫

set_predicate ListRow / listRow_m (χ β P) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(P,χ) ∧ ∀ B ∈ P, ShortClub(χ,β,B)⟫

set_predicate ListTraces / listTraces_m (F γ C) in M using I :=
  ⟪∀ β ∈ γ, Oc_acc_d(C,β) → ∀ P, Formula.satisfies_orderedPairMem_iff(β,P,F) →
    ∃ B ∈ P, ∀ x, x ∈ B ↔ x ∈ C ∧ x ∈ β⟫

set_predicate ListLaw / listLaw_m (χ μ ν) in M using I :=
  ⟪∃ F, (∀ β ∈ μ, Formula.satisfies_isLimitOrdinal_iff(β) →
      ∃ P, Formula.satisfies_orderedPairMem_iff(β,P,F) ∧ ListRow(χ,β,P)) ∧
    ∀ γ ∈ μ, Formula.satisfies_isCofinality_iff(ν,γ) →
      ∃ C, Oc_club_d(γ,C) ∧ (∃ τ r, Or_subset_rank_d(C,τ,r) ∧ τ ⊆ χ) ∧ ListTraces(F,γ,C)⟫

set_predicate RegularListLaw / regularListLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isRegularCardinal_iff(χ) → hartogs_sat_l(μ,χ) →
    w ⊆ ν → ν ∈ χ → ListLaw(χ,μ,ν)⟫

end

def regularLists : Sentence := ⟨regularListLaw_m,regularListLaw_m_freeClosed⟩

theoremₛ regularLists_iff (Z : M.Models ZF) :
    M.SatisfiesSentence regularLists ↔ RegularListLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed regularLists f).symm.trans
    (regularListLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

end InfinitaryCombinatorics.DoddJensen.Guessing
