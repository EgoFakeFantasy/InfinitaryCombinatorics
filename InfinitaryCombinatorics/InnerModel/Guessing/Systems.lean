import InfinitaryCombinatorics.InnerModel.Guessing.LocalSentence

/-! # The object versions of G, W and the stationary ladder principle

The function in G and W has one entry for every index below μ. Both
use strictly earlier indices. In W, the whole covering entry must be
below the target. The ladder formula requires finite intersections.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Counted / counted_m (w X T) in M using I :=
  ⟪T ⊆ X ∧ Formula.satisfies_equinumerous_iff(T,w)⟫

set_predicate Sequence / sequence_m (w μ D) in M using I :=
  ⟪(∃ R, Formula.satisfies_isFunctionFromTo_iff(D,μ,R)) ∧
    ∀ i T, Formula.satisfies_orderedPairMem_iff(i,T,D) → Counted(w,μ,T)⟫

set_predicate Test / test_m (ν γ X) in M using I :=
  ⟪X ⊆ γ ∧ Oc_acc_d(X,γ) ∧ OfType(X,ν)⟫

set_predicate PriorHit / priorHit_m (w D γ X) in M using I :=
  ⟪∃ i ∈ γ, ∃ T, Formula.satisfies_orderedPairMem_iff(i,T,D) ∧ Hit(w,T,X)⟫

set_predicate ObjectG / objectG_m (w ν μ) in M using I :=
  ⟪∃ D E, Sequence(w,μ,D) ∧ Oc_club_d(μ,E) ∧
    ∀ γ ∈ E, Formula.satisfies_isCofinality_iff(ν,γ) →
      ∀ X, Test(ν,γ,X) → PriorHit(w,D,γ,X)⟫

set_predicate PriorCover / priorCover_m (w D γ A) in M using I :=
  ⟪A ⊆ γ ∧ Oc_acc_d(A,γ) ∧ ∀ B, Counted(w,A,B) →
    ∃ i ∈ γ, ∃ T, Formula.satisfies_orderedPairMem_iff(i,T,D) ∧ T ⊆ γ ∧ B ⊆ T⟫

set_predicate ObjectW / objectW_m (w ν μ) in M using I :=
  ⟪∃ D E, Sequence(w,μ,D) ∧ Oc_club_d(μ,E) ∧
    ∀ γ ∈ E, Formula.satisfies_isCofinality_iff(ν,γ) → ∃ A, PriorCover(w,D,γ,A)⟫

set_predicate Thin / thin_m (w X Y) in M using I :=
  ⟪∃ U, (∀ x, x ∈ U ↔ x ∈ X ∧ x ∈ Y) ∧ Below(U,w)⟫

set_predicate LadderSystem / ladderSystem_m (w ν μ S A) in M using I :=
  ⟪Oc_stationary_d(μ,S) ∧ (∃ R, Formula.satisfies_isFunctionFromTo_iff(A,S,R)) ∧
    (∀ γ X, Formula.satisfies_orderedPairMem_iff(γ,X,A) →
      Formula.satisfies_isCofinality_iff(ν,γ) ∧ Test(ν,γ,X)) ∧
    ∀ γ X δ Y, Formula.satisfies_orderedPairMem_iff(γ,X,A) →
      Formula.satisfies_orderedPairMem_iff(δ,Y,A) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(γ,δ) → Thin(w,X,Y)⟫

set_predicate ObjectLadders / objectLadders_m (w ν μ) in M using I :=
  ⟪∃ S A, LadderSystem(w,ν,μ,S,A)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν X : M.Domain}

theoremₛ below_iff_not_le (cm : M.IsCardinal I μ) :
    Below I X μ ↔ ¬ M.CardinalLessOrEqual I μ X := by
  constructor
  · rintro ⟨a,am,xa⟩ mx
    exact ZF.cardinal_not_le_member_l I Z cm am (transLE C mx xa)
  intro no
  obtain_dep ⟨ρ,cr,e⟩ := ZFC.cardinal_rep_l I C X
  refine ⟨ρ,?_,equi_le C (e.symm Z I)⟩
  rcases KP.ordinal_trichotomy_l k cr.1 cm.1 with eq | h | h
  · exact (no (eq ▸ equi_le C e)).elim
  · exact h
  exact (no (transLE C (subset_le C (cr.1.transitive μ h)) (equi_le C e))).elim

theoremₛ thin_excludes {Y U : M.Domain} (hw : M.IsOmega w) (thin : Thin I w X Y)
    (ux : M.MemberSubset U X) (uy : M.MemberSubset U Y) :
    ¬ M.CardinalLessOrEqual I w U := by
  obtain_dep ⟨B,cap,small⟩ := thin
  have ub : M.MemberSubset U B := fun x h => (cap x).mpr ⟨ux x h,uy x h⟩
  exact fun h => (below_iff_not_le C (ZF.omega_cardinal_l I Z hw)).mp small
    (transLE C h (subset_le C ub))

end InfinitaryCombinatorics.DoddJensen.Guessing
