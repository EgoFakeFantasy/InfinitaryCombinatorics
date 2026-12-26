import InfinitaryCombinatorics.InnerModel.Lists.Statement

/-! # Short clubs with traces available before the deadline

A trace at β can occur at any limit stage δ in [β,γ). Only γ lies
on the designated club. We impose no bound on how many stages pass
between β and δ. A table may also contain sets which are not clubs.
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

set_predicate LateTraces / lateTraces_m (F γ C) in M using I :=
  ⟪∀ β ∈ γ, Oc_acc_d(C,β) → ∃ δ ∈ γ, β ⊆ δ ∧ Formula.satisfies_isLimitOrdinal_iff(δ) ∧
    ∀ P, Formula.satisfies_orderedPairMem_iff(δ,P,F) →
      ∃ B ∈ P, ∀ x, x ∈ B ↔ x ∈ C ∧ x ∈ β⟫

set_predicate LateLaw / lateLaw_m (χ μ ν) in M using I :=
  ⟪∃ Γ F, Oc_club_d(μ,Γ) ∧
    (∀ δ ∈ μ, Formula.satisfies_isLimitOrdinal_iff(δ) →
      ∃ P, Formula.satisfies_orderedPairMem_iff(δ,P,F) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(P,χ)) ∧
    ∀ γ ∈ Γ, Formula.satisfies_isCofinality_iff(ν,γ) →
      ∃ C, ShortClub(χ,γ,C) ∧ LateTraces(F,γ,C)⟫

end

variable {I : kpair_convention_l.Interpretation M} {χ μ ν A γ B : M.Domain}

theoremₛ ListTraces.late (tr : ListTraces I A γ B) (go : M.IsOrdinal γ) :
    LateTraces I A γ B := by
  intro β bg acc
  exact ⟨β,bg,fun _ h => h,acc.limit_l (go.mem bg),tr β bg acc⟩

theoremₛ ListLaw.late (ls : ListLaw I χ μ ν) (lim : M.IsLimitOrdinal μ) :
    LateLaw I χ μ ν := by
  obtain_dep ⟨F,rows,full⟩ := ls
  refine ⟨μ,F,oc_self_club_l lim,?_,?_⟩
  · intro β bm bl
    obtain_dep ⟨P,p,bc,_⟩ := rows β bm bl
    exact ⟨P,p,bc⟩
  · intro γ gm cf
    obtain_dep ⟨C,hc,r,h⟩ := full γ gm cf
    exact ⟨C,⟨hc,r⟩,h.late (lim.1.mem gm)⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
