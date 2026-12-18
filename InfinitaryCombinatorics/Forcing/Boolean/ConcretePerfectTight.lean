import InfinitaryCombinatorics.Forcing.Boolean.ConcreteSacks
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteSilver
import InfinitaryCombinatorics.Forcing.Boolean.IterationMAD
import BinaryPreservation

/-! Small tight MAD families coexist with both reaping values in the respective perfect-tree models. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SmallTight_d / smallTight_m () bound in M using I :=
  ⟪∃ w k A, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ tightMad_sat_l(w,A) ∧ adAt_sat_l(w,k)⟫

def smallTight : Sentence := ⟨smallTight_m,smallTight_m_freeClosed⟩

theoremₛ Iteration.small_tight {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Mad.tightOne.formula) : Formula.satisfies η smallTight.formula := by
  obtain_dep ⟨w,k,A,hw,one,size,fam,least⟩ :=
    (Mad.tightOne_sat_l (pairing z) z.1 η).mp sat
  exact (smallTight_sat_l (pairing z) z.1 η).mpr ⟨w,k,A,hw,one,size,fam,mad_at z hw least⟩

def sacksTightTheory := YesMetaZFC.SetTheory.Theory.insert smallTight sacksReapingTheory

open CountableSupport.Sacks in
def sacksTightPackage := (joint (joint (joint perfectPackage hgSmall) (joint pointOne smallPoint)) smallTight)

def buildSacksTight := properResult CountableSupport.Sacks.formula sacksTightPackage

open CountableSupport.Sacks in
theoremₛ Iteration.sacks_tight_result : Result.{0} formula sacksTightPackage true :=
  Iteration.sacks_reaping_result.jointly (tight_one.map
    (Iteration.read_small (c := Mad.tightOne) fun z η h => ⟨Iteration.small_tight z η h,h⟩))

open CountableSupport.Sacks in
theoremₛ derives_buildSacksTight : Derives ZFC buildSacksTight :=
  derives_proper_result _ _ presentation.projections Iteration.sacks_tight_result

open CountableSupport.Sacks in
theoremₛ sacks_tight_model : ∃ M : Structure.{1}, M.Models sacksTightTheory :=
  Iteration.extend_result Iteration.sacks_reaping_ground (tight_one.map Iteration.small_tight)
    (fun h => Iteration.read_joint h Iteration.perfect_groupwise_prior) CountableSupport.Sacks.ordered

theorem sacks_tight_concrete : Consistent sacksTightTheory := by
  obtain ⟨_,h⟩ := sacks_tight_model
  exact FirstOrderSemantics.consistent_l h

def silverTightTheory := YesMetaZFC.SetTheory.Theory.insert smallTight silverReapingTheory

open CountableSupport.Silver in
def silverTightPackage := (joint (joint (joint perfectPackage hgSmall) silverGap) smallTight)

def buildSilverTight := properResult CountableSupport.Silver.formula silverTightPackage

open CountableSupport.Silver in
theoremₛ Iteration.silver_tight_result : Result.{0} formula silverTightPackage true :=
  Iteration.silver_reaping_result.jointly (tight_one.map
    (Iteration.read_small (c := Mad.tightOne) fun z η h => ⟨Iteration.small_tight z η h,h⟩))

open CountableSupport.Silver in
theoremₛ derives_buildSilverTight : Derives ZFC buildSilverTight :=
  derives_proper_result _ _ presentation.projections Iteration.silver_tight_result

open CountableSupport.Silver in
theoremₛ silver_tight_model : ∃ M : Structure.{1}, M.Models silverTightTheory :=
  Iteration.extend_result Iteration.silver_reaping_ground (tight_one.map Iteration.small_tight)
    (fun h => Iteration.read_joint h Iteration.perfect_groupwise_prior) CountableSupport.Silver.ordered

theorem silver_tight_concrete : Consistent silverTightTheory := by
  obtain ⟨_,h⟩ := silver_tight_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
