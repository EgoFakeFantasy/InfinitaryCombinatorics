import InfinitaryCombinatorics.Forcing.Boolean.GroupwiseValues
import SacksReaping

/-! The Sacks model has a P-point of character ℵ₁ and 𝔯 = 𝔲 = ℵ₁ < 𝔠 = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SmallPoint_d / smallPoint_m () bound in M using I :=
  ⟪∃ w k X, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ pBase_sat_l(w,X) ∧
    reapingAt_sat_l(w,k) ∧ ultraAt_sat_l(w,k)⟫

def smallPoint : Sentence := ⟨smallPoint_m,smallPoint_m_freeClosed⟩

def sacksReapingTheory := YesMetaZFC.SetTheory.Theory.insert smallPoint perfectGroupwiseTheory

namespace Iteration

theoremₛ small_point {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η CountableSupport.Sacks.pointOne.formula) :
    Formula.satisfies η smallPoint.formula := by
  obtain_dep ⟨w,k,X,hw,one,size,base,r⟩ :=
    (CountableSupport.Sacks.pointOne_sat_l (pairing z) z.1 η).mp sat
  have reap := reaping_at z hw r
  exact (smallPoint_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,X,hw,one,size,base,reap,ultra_at z hw reap ⟨X,size,filter_of_pbase z hw base⟩⟩

end Iteration

open CountableSupport.Sacks in
def buildSacksReaping := properResult formula
  (joint (joint perfectPackage hgSmall) (joint pointOne smallPoint))

open CountableSupport.Sacks in
theoremₛ derives_buildSacksReaping : Derives ZFC buildSacksReaping := by
  apply derives_proper_result _ _ presentation.projections
  have old := Iteration.perfect_groupwise_result _ full presents derives_bounding_iteration
    derives_sacks_iteration
  exact old.jointly (Iteration.augment small_point Iteration.small_point)

open CountableSupport.Sacks in
theoremₛ sacks_reaping_model : ∃ M : Structure.{1}, M.Models sacksReapingTheory := by
  have old := Iteration.perfect_ground_result _ full presents derives_bounding_iteration
    derives_sacks_iteration
  exact Iteration.extend_result old (small_point.map Iteration.small_point)
    Iteration.perfect_groupwise_prior CountableSupport.Sacks.ordered

theorem sacks_reaping_concrete : Consistent sacksReapingTheory := by
  obtain ⟨_,h⟩ := sacks_reaping_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
