import InfinitaryCombinatorics.Forcing.Boolean.GroupwiseValues
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteStems
import SilverReaping

/-! The Silver model realizes 𝔡 = ℵ₁ < 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SilverGap_d / silverGap_m () bound in M using I :=
  ⟪∃ w k c P, firstUncountable_sat_l(w,k) ∧ nextCard_sat_l(k,c) ∧
    k ∈ c ∧ domAt_sat_l(w,k) ∧ jointIndep_sat_l(w,c,P)⟫

def silverGap : Sentence := ⟨silverGap_m,silverGap_m_freeClosed⟩

def silverReapingTheory := YesMetaZFC.SetTheory.Theory.insert silverGap perfectGroupwiseTheory

namespace Iteration

/-- Read the small dominating family and the lower bound on reaping
at the very same pair of Hartogs numbers. -/
theoremₛ silver_gap {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint BinaryTree.terminal CountableSupport.Silver.reapTwo).formula) :
    Formula.satisfies η silverGap.formula := by
  obtain ⟨lo,hi⟩ := (joint_iff η _ _).mp sat
  obtain_dep ⟨w,k,c,P,base,_,d,_⟩ := (BinaryTree.terminal_sat_l (pairing z) z.1 η).mp lo
  obtain_dep ⟨v,j,t,Q,base',r⟩ := (CountableSupport.Silver.reapTwo_sat_l (pairing z) z.1 η).mp hi
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base z base base'
  obtain ⟨one,next⟩ := read_cardinals z base
  have ⟨hw,_,_,py,pow⟩ := base
  have reap := reaping_at z hw r
  exact (silverGap_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,c,P,one,next,next.2.1,dom_at z hw d,hw,py,pow,reap,
      ultra_at z hw reap (power_ultra z hw py pow),
      indep_at z hw py pow (continuum_large z hw py pow) reap⟩

end Iteration

open CountableSupport.Silver in
def buildSilverReaping := properResult formula (joint (joint perfectPackage hgSmall) silverGap)

open CountableSupport.Silver in
theoremₛ Iteration.silver_reaping_result : Result.{0} formula
    (joint (joint perfectPackage hgSmall) silverGap) true := by
  have old := Iteration.perfect_groupwise_result _ full presents derives_bounding_iteration
    derives_sacks_iteration
  have basic := Iteration.perfect_result _ full presents derives_bounding_iteration
  apply old.jointly
  apply (basic.jointly reaping).map
  exact Iteration.read_small (c := joint BinaryTree.terminal reapTwo)
    fun z η h => ⟨Iteration.silver_gap z η h,h⟩

open CountableSupport.Silver in
theoremₛ derives_buildSilverReaping : Derives ZFC buildSilverReaping :=
  derives_proper_result _ _ presentation.projections Iteration.silver_reaping_result

open CountableSupport.Silver in
theoremₛ Iteration.silver_reaping_ground : Result.{1} formula
    (joint (joint BinaryTree.terminal perfectFour) silverGap) true := by
  have basic := Iteration.perfect_result _ full presents derives_bounding_iteration
  have prior := Iteration.perfect_ground_result _ full presents derives_bounding_iteration
    derives_sacks_iteration
  exact prior.jointly ((basic.jointly reaping).map Iteration.silver_gap)

open CountableSupport.Silver in
theoremₛ silver_reaping_model : ∃ M : Structure.{1}, M.Models silverReapingTheory := by
  obtain ⟨M,h⟩ := Iteration.silver_reaping_ground.model (long_model _ true CountableSupport.Silver.ordered)
  exact ⟨M,Iteration.read_joint h Iteration.perfect_groupwise_prior⟩

theorem silver_reaping_concrete : Consistent silverReapingTheory := by
  obtain ⟨_,h⟩ := silver_reaping_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
