import InfinitaryCombinatorics.Forcing.Boolean.CategoryValues

/-! Simultaneous consequences of the five countable support constructions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory

namespace Iteration

/-- Keep the old forced sentence as the left conjunct at the same final stage. -/
theoremₛ augment {θ : UnarySchema 2} {cs} {σ τ : Sentence} (proof : Result.{0} θ σ cs)
    (read : ∀ {M : Structure.{1}}, M.Models ZFC → ∀ η : Env M 0,
      Formula.satisfies η σ.formula → Formula.satisfies η τ.formula) :
    Result.{0} θ (joint σ τ) cs :=
  proof.map (read_small (c := σ) fun z η h => ⟨(joint_iff η σ τ).mpr ⟨h,read z η h⟩,h⟩)

/-- Extend a theory on a fixed structure by a consequence of one sentence. -/
theoremₛ add_sentence {M : Structure.{1}} {T : SetTheory.Theory} {σ τ : Sentence}
    (h : M.Models T) (inc : ∀ s, ZFC s → T s) (mem : T σ)
    (read : ∀ {N : Structure.{1}}, N.Models ZFC → ∀ η : Env N 0,
      Formula.satisfies η σ.formula → Formula.satisfies η τ.formula) :
    M.Models (YesMetaZFC.SetTheory.Theory.insert τ T) := by
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (inc s hs)⟩
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with rfl | prev
  · have sat := h.2 σ mem
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => read z ⟨Fin.elim0,f⟩ (sat f)
  exact h.2 _ prev

theoremₛ miller_lower_result : Result.{0} Miller.formula millerDense true := by
  apply miller_result.map
  exact read_small (c := millerTwo) fun z η sat =>
    let old := (miller_read z η sat).1
    ⟨miller_dense z η old,old⟩

theoremₛ perfect_lower_result (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L))) :
    Derives ZFC (properResult (TreeFactor.formula L) (joint perfectDense perfectLower)) := by
  apply derives_proper_result _ _ (BinaryTree.presentation L top spec).projections
  apply augment (σ := perfectDense) _ perfect_lower
  apply (perfect_result L top spec keep).map
  exact read_small (c := perfectTwo) fun z η sat =>
    let old := (perfect_read z η sat).1
    ⟨perfect_dense z η old,old⟩

universe u

theoremₛ mathias_result : Result.{u} Mathias.formula mathiasMad true := by
  intro G z _ _ ω κ γ P δ b F K D V ch it hd hv U gen
  exact (mathias_mad_generic z ch it hd hv gen).1

end Iteration

def buildMillerCategory := properResult Miller.formula (joint millerDense millerCategory)
def buildSacksLower := properResult CountableSupport.Sacks.formula (joint perfectDense perfectLower)
def buildSilverLower := properResult CountableSupport.Silver.formula (joint perfectDense perfectLower)
def buildLaverUpper := properResult Laver.formula (joint largeTwo dominatingUpper)
def buildMathiasUpper := properResult Mathias.formula (joint mathiasTwo dominatingUpper)

theoremₛ derives_buildMillerCategory : Derives ZFC buildMillerCategory :=
  derives_proper_result _ _ Miller.presentation.projections
    (Iteration.augment Iteration.miller_lower_result Iteration.miller_category)

theoremₛ derives_buildSacksLower : Derives ZFC buildSacksLower :=
  Iteration.perfect_lower_result _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration

theoremₛ derives_buildSilverLower : Derives ZFC buildSilverLower :=
  Iteration.perfect_lower_result _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration

theoremₛ derives_buildLaverUpper : Derives ZFC buildLaverUpper :=
  derives_proper_result _ _ Laver.presentation.projections
    (Iteration.augment (Iteration.high_small Iteration.laver_result) Iteration.large_upper)

theoremₛ derives_buildMathiasUpper : Derives ZFC buildMathiasUpper :=
  derives_proper_result _ _ Mathias.presentation.projections
    (Iteration.augment (Iteration.mathias_result.map (Iteration.read_small
      (c := InfinitaryCombinatorics.Forcing.Boolean.mathiasValues) Iteration.mathias_read))
      Iteration.mathias_upper)

def millerCategoryTheory := YesMetaZFC.SetTheory.Theory.insert millerCategory millerDenseTheory
def perfectLowerTheory := YesMetaZFC.SetTheory.Theory.insert perfectLower perfectDenseTheory
def laverUpperTheory := YesMetaZFC.SetTheory.Theory.insert dominatingUpper familyTheory
def mathiasUpperTheory := YesMetaZFC.SetTheory.Theory.insert dominatingUpper
  (YesMetaZFC.SetTheory.Theory.insert mathiasTwo
    (YesMetaZFC.SetTheory.Theory.insert InfinitaryCombinatorics.Forcing.Boolean.mathiasValues
      (withSentence mathiasMad)))

theorem miller_category_model : ∃ M : Structure.{1}, M.Models millerCategoryTheory := by
  obtain ⟨M,h⟩ := miller_dense_model
  exact ⟨M,Iteration.add_sentence (σ := millerDense) h (fun _ hs => .inr (.inr (.inr (.inl hs))))
    (.inl rfl) Iteration.miller_category⟩

theorem sacks_lower_model : ∃ M : Structure.{1}, M.Models perfectLowerTheory := by
  obtain ⟨M,h⟩ := sacks_dense_model
  exact ⟨M,Iteration.add_sentence (σ := perfectDense) h (fun _ hs => .inr (.inr (.inr (.inl hs))))
    (.inl rfl) Iteration.perfect_lower⟩

theorem silver_lower_model : ∃ M : Structure.{1}, M.Models perfectLowerTheory := by
  obtain ⟨M,h⟩ := silver_dense_model
  exact ⟨M,Iteration.add_sentence (σ := perfectDense) h (fun _ hs => .inr (.inr (.inr (.inl hs))))
    (.inl rfl) Iteration.perfect_lower⟩

theorem laver_upper_model : ∃ M : Structure.{1}, M.Models laverUpperTheory := by
  obtain ⟨M,h⟩ := laver_families_model
  exact ⟨M,Iteration.add_sentence (σ := largeTwo) h (fun _ hs => .inr (.inr (.inl hs)))
    (.inr (.inr (.inr rfl))) Iteration.large_upper⟩

theorem mathias_upper_model : ∃ M : Structure.{1}, M.Models mathiasUpperTheory := by
  obtain ⟨M,h⟩ := mathias_model
  exact ⟨M,Iteration.add_sentence (σ := mathiasTwo) h (fun _ hs => .inr (.inr (.inl hs)))
    (.inl rfl) Iteration.mathias_upper⟩

theorem miller_category_concrete : Consistent millerCategoryTheory := by
  obtain ⟨_,h⟩ := miller_category_model
  exact FirstOrderSemantics.consistent_l h

theorem sacks_lower_concrete : Consistent perfectLowerTheory := by
  obtain ⟨_,h⟩ := sacks_lower_model
  exact FirstOrderSemantics.consistent_l h

theorem silver_lower_concrete : Consistent perfectLowerTheory := by
  obtain ⟨_,h⟩ := silver_lower_model
  exact FirstOrderSemantics.consistent_l h

theorem laver_upper_concrete : Consistent laverUpperTheory := by
  obtain ⟨_,h⟩ := laver_upper_model
  exact FirstOrderSemantics.consistent_l h

theorem mathias_upper_concrete : Consistent mathiasUpperTheory := by
  obtain ⟨_,h⟩ := mathias_upper_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
