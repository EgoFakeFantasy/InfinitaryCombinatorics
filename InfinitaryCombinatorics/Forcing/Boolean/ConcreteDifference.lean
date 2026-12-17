import InfinitaryCombinatorics.Forcing.Boolean.IterationDifference
import EventuallyDifferentSentence

/-! Both minima for eventual difference are ℵ₂, jointly with
𝔡 = 𝔯 = 𝔲 = 𝔦 = 𝔠 = ℵ₂, in each of the two internal iterations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate DifferenceTwo_d / differenceTwo_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,c)⟫

def differenceTwo : Sentence := ⟨differenceTwo_m,differenceTwo_m_freeClosed⟩

def differenceTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert differenceTwo
    (YesMetaZFC.SetTheory.Theory.insert smallAvoided stemTheory)

namespace Iteration
variable {M : Structure.{1}}

theoremₛ difference_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.difference.formula) :
    Formula.satisfies η differenceTwo.formula ∧ Formula.satisfies η smallAvoided.formula := by
  obtain_dep ⟨w,k,c,P,base,d,r,both⟩ := (Stem.difference_sat_l (pairing z) z.1 η).mp sat
  obtain ⟨common,next,u,i⟩ := stem_at z base d r
  have diff := difference_at z base.1 base.2.2.2.1 base.2.2.2.2 both
  exact ⟨(differenceTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,common,next,u,i,diff⟩,
    (smallAvoided_sat_l (pairing z) z.1 η).mpr
      ⟨w,k,base.1,base.2.1,fun X size family => (both k next.2.1 X size family).1⟩⟩

/-- Keep the smaller row on exactly the same membership structure. -/
theoremₛ consequence {σ τ : Sentence} (h : M.Models (withSentence σ))
    (transfer : ∀ _z : M.Models ZFC, ∀ η : Env M 0, Formula.satisfies η σ.formula →
      Formula.satisfies η τ.formula) : M.Models (withSentence τ) := by
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inl hs)⟩
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with core | rfl
  · exact z.2 s core
  have sat := h.2 σ (.inr rfl)
  rw [Structure.satisfiesSentence_iff] at sat ⊢
  exact fun f => transfer z ⟨Fin.elim0,f⟩ (sat f)

theoremₛ difference_model (h : M.Models (withSentence Stem.difference)) :
    M.Models differenceTheory := by
  have joint := extend h difference_read
  have core : M.Models (withSentence stemTwo) := by
    apply consequence h
    intro z η sat
    obtain_dep ⟨w,k,c,P,base,d,r,_⟩ := (Stem.difference_sat_l (pairing z) z.1 η).mp sat
    exact (stemTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,stem_at z base d r⟩
  have prev := extend core stem_families
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | eq | other
  · exact joint.2 s (.inl eq)
  · exact joint.2 s (.inr (.inl eq))
  exact prev.2 s other

theoremₛ realize_difference {θ : UnarySchema 2}
    (proof : Definable.Result.{1} θ Stem.difference false) (ordered : Definable.Ordered.{1} θ) :
    ∃ N : Structure.{1}, N.Models differenceTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (Definable.long_model _ false ordered)
  exact ⟨N,difference_model h⟩

end Iteration

def buildEDDifference := Definable.chainResult EventuallyDifferent.formula differenceTwo
def buildAntiDifference := Definable.chainResult AntiLocalization.formula differenceTwo

theoremₛ derives_buildEDDifference : Derives ZFC buildEDDifference :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.ed_difference.map (Iteration.read_small (c := smallAvoided) Iteration.difference_read))

theoremₛ derives_buildAntiDifference : Derives ZFC buildAntiDifference :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_difference.map (Iteration.read_small (c := smallAvoided) Iteration.difference_read))

theorem ed_difference_concrete : Consistent differenceTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_difference Stem.ed_difference EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_difference_concrete : Consistent differenceTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_difference Stem.anti_difference AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
