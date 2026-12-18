import InfinitaryCombinatorics.Forcing.Boolean.ConcreteMathiasDense
import InfinitaryCombinatorics.Forcing.Boolean.ConcretePerfectFour
import GroupwiseLaws

/-! Use the bounds on 𝔤 in the Mathias, Sacks and Silver extensions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable Characteristics Characteristics.Groupwise

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate HGLarge_d / hGLarge_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ k ∈ c ∧
    pAt_sat_l(w,k) ∧ hAt_sat_l(w,c) ∧ gAt_sat_l(w,c)⟫

set_predicate HGSmall_d / hGSmall_m () bound in M using I :=
  ⟪∃ w k c P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ hAt_sat_l(w,k) ∧ gAt_sat_l(w,k) ∧ domAt_sat_l(w,k)⟫
end

def hgLarge : Sentence := ⟨hGLarge_m,hGLarge_m_freeClosed⟩
def hgSmall : Sentence := ⟨hGSmall_m,hGSmall_m_freeClosed⟩

def mathiasGroupwiseTheory := YesMetaZFC.SetTheory.Theory.insert hgLarge mathiasDenseTheory
def perfectGroupwiseTheory := YesMetaZFC.SetTheory.Theory.insert hgSmall perfectFourTheory

namespace Iteration
variable {M : Structure.{1}}

theoremₛ high_groupwise (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η phGap.formula) : Formula.satisfies η hgLarge.formula := by
  obtain_dep ⟨w,k,c,P,base,lt,p,h⟩ := (phGap_sat_l (pairing z) z.1 η).mp sat
  have ⟨hw,_,_,power,cont⟩ := base
  obtainₛ N,space := ⟪w ⟶ w⟫ using (pairing z)
  obtain_dep ⟨g,ga⟩ := Characteristics.Groupwise.existence z hw power space
  have eq := equal_between z cont.1.1 (h_le_g z hw h ga) (g_le_continuum z hw power cont ga)
  exact (hGLarge_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base,lt,p,h,eq ▸ ga⟩

theoremₛ low_groupwise (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η perfectDense.formula) : Formula.satisfies η hgSmall.formula := by
  obtain_dep ⟨w,k,c,P,hw,one,two,power,cont,_,d,_,_,h⟩ :=
    (perfectDense_sat_l (pairing z) z.1 η).mp sat
  obtainₛ N,space := ⟪w ⟶ w⟫ using (pairing z)
  obtain_dep ⟨g,ga⟩ := Characteristics.Groupwise.existence z hw power space
  have eq := equal_between z h.1.1 (h_le_g z hw h ga) (g_le_d z hw power ga (read_dom z hw d))
  exact (hGSmall_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hw,one,two,power,cont,h,eq ▸ ga,d⟩

theoremₛ perfect_groupwise_result (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    Result.{0} (TreeFactor.formula L) (joint perfectPackage hgSmall) true := by
  apply augment (perfect_four_result L top spec bound keep)
  intro N z η h
  have vals := ((joint_iff η _ (joint perfectDense perfectFour)).mp h).2
  exact low_groupwise z η ((joint_iff η perfectDense perfectFour).mp vals).1

theoremₛ perfect_g (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    Derives ZFC (properResult (TreeFactor.formula L) (joint perfectPackage hgSmall)) :=
  derives_proper_result _ _ (BinaryTree.presentation L top spec).projections
    (perfect_groupwise_result L top spec bound keep)

theoremₛ perfect_g_prior (h : M.Models perfectFourTheory) : M.Models perfectGroupwiseTheory :=
  add_sentence (σ := perfectDense) h (fun _ hs =>
    .inr (.inr (.inr (.inr (.inr (.inl hs)))))) (.inr (.inr (.inl rfl))) low_groupwise

/-- Read the common part of a Sacks or Silver extension at once,
leaving the same structure available for further calculations. -/
theoremₛ perfect_groupwise_prior {M : Structure.{1}}
    (h : M.Models (withSentence (joint BinaryTree.terminal perfectFour))) :
    M.Models perfectGroupwiseTheory :=
  perfect_g_prior (read_joint h perfect_prior)

theoremₛ perfect_ground_result (L : BinarySchema 1) (top : TreeFactor.Full.{1} L)
    (spec : BinaryTree.Presents.{1} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    Result.{1} (TreeFactor.formula L) (joint BinaryTree.terminal perfectFour) true := by
  have basic := perfect_result L top spec bound
  have sl := Narrow.old_slaloms _ (BinaryTree.presentation L top spec).projections keep
  exact basic.jointly ((basic.jointly sl).map perfect_four)

end Iteration

def buildMathiasGroupwise := properResult Mathias.formula
  (joint (joint Iteration.mathiasPH phGap) hgLarge)

theoremₛ derives_buildMathiasGroupwise : Derives ZFC buildMathiasGroupwise :=
  derives_proper_result _ _ Mathias.presentation.projections
    (Iteration.augment Iteration.mathias_dense_result fun z η h =>
      Iteration.high_groupwise z η ((joint_iff η _ phGap).mp h).2)

theoremₛ mathias_groupwise_model : ∃ M : Structure.{1}, M.Models mathiasGroupwiseTheory := by
  obtain ⟨M,h⟩ := mathias_dense_model
  exact ⟨M,Iteration.add_sentence (σ := phGap) h (fun _ hs =>
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hs)))))))) (.inl rfl)
      Iteration.high_groupwise⟩

theorem mathias_groupwise_concrete : Consistent mathiasGroupwiseTheory := by
  obtain ⟨_,h⟩ := mathias_groupwise_model
  exact FirstOrderSemantics.consistent_l h

def buildSacksGroupwise := properResult CountableSupport.Sacks.formula (joint perfectPackage hgSmall)

theorem derives_buildSacksGroupwise : Derives ZFC buildSacksGroupwise :=
  Iteration.perfect_g _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration CountableSupport.Sacks.derives_sacks_iteration

theorem sacks_groupwise_model : ∃ M : Structure.{1}, M.Models perfectGroupwiseTheory := by
  obtain ⟨M,h⟩ := sacks_four_model
  exact ⟨M,Iteration.perfect_g_prior h⟩

theorem sacks_groupwise_concrete : Consistent perfectGroupwiseTheory := by
  obtain ⟨_,h⟩ := sacks_groupwise_model
  exact FirstOrderSemantics.consistent_l h

def buildSilverGroupwise := properResult CountableSupport.Silver.formula (joint perfectPackage hgSmall)

theorem derives_buildSilverGroupwise : Derives ZFC buildSilverGroupwise :=
  Iteration.perfect_g _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration CountableSupport.Silver.derives_sacks_iteration

theorem silver_groupwise_model : ∃ M : Structure.{1}, M.Models perfectGroupwiseTheory := by
  obtain ⟨M,h⟩ := silver_four_model
  exact ⟨M,Iteration.perfect_g_prior h⟩

theorem silver_groupwise_concrete : Consistent perfectGroupwiseTheory := by
  obtain ⟨_,h⟩ := silver_groupwise_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
