import InfinitaryCombinatorics.Forcing.Boolean.ConstantDiagram

/-! All ten Cichoń invariants in the Sacks, Silver and localization iterations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable

namespace Iteration

/-- Recover the clopen and category calculations without discarding
the reaping or tightness conclusions of either tree iteration. -/
theoremₛ perfect_diagram {M : Structure.{1}} {τ : Sentence} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint (joint (joint perfectPackage hgSmall) τ) smallTight).formula) :
    Formula.satisfies η smallDiagram.formula := by
  have a := ((joint_iff η _ smallTight).mp sat).1
  have b := ((joint_iff η _ τ).mp a).1
  have c := ((joint_iff η perfectPackage hgSmall).mp b).1
  have d := ((joint_iff η _ (joint perfectDense perfectFour)).mp c).2
  exact small_diagram z η ((joint_iff η perfectDense perfectFour).mp d).2

theoremₛ localization_diagram_result :
    Result.{0} Localization.formula (joint (joint allLocal localCategory) largeDiagram) false := by
  apply localization_category_result.jointly
  apply localization_result.map
  apply read_small (c := localWidths)
  intro M z η h
  have old := (widths_read z η h).1
  exact ⟨large_diagram z η old,old⟩

end Iteration

def sacksDiagramTheory := YesMetaZFC.SetTheory.Theory.insert smallDiagram sacksTightTheory
def buildSacksDiagram := properResult CountableSupport.Sacks.formula (joint sacksTightPackage smallDiagram)

open CountableSupport.Sacks in
theoremₛ derives_buildSacksDiagram : Derives ZFC buildSacksDiagram :=
  derives_proper_result _ _ presentation.projections
    (Iteration.augment Iteration.sacks_tight_result (Iteration.perfect_diagram
      (τ := joint pointOne smallPoint)))

theoremₛ sacks_diagram_model : ∃ M : Structure.{1}, M.Models sacksDiagramTheory := by
  obtain_dep ⟨M,h⟩ := sacks_tight_model
  exact ⟨M,Iteration.add_sentence (σ := perfectFour) h
    (fun _ hs => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hs))))))))))
    (.inr (.inr (.inr (.inl rfl)))) Iteration.small_diagram⟩

theorem sacks_diagram_concrete : Consistent sacksDiagramTheory := by
  obtain ⟨_,h⟩ := sacks_diagram_model
  exact FirstOrderSemantics.consistent_l h

def silverDiagramTheory := YesMetaZFC.SetTheory.Theory.insert smallDiagram silverTightTheory
def buildSilverDiagram := properResult CountableSupport.Silver.formula (joint silverTightPackage smallDiagram)

open CountableSupport.Silver in
theoremₛ derives_buildSilverDiagram : Derives ZFC buildSilverDiagram :=
  derives_proper_result _ _ presentation.projections
    (Iteration.augment Iteration.silver_tight_result (Iteration.perfect_diagram
      (τ := silverGap)))

theoremₛ silver_diagram_model : ∃ M : Structure.{1}, M.Models silverDiagramTheory := by
  obtain_dep ⟨M,h⟩ := silver_tight_model
  exact ⟨M,Iteration.add_sentence (σ := perfectFour) h
    (fun _ hs => (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hs))))))))))
    (.inr (.inr (.inr (.inl rfl)))) Iteration.small_diagram⟩

theorem silver_diagram_concrete : Consistent silverDiagramTheory := by
  obtain ⟨_,h⟩ := silver_diagram_model
  exact FirstOrderSemantics.consistent_l h

def localizationDiagramTheory := YesMetaZFC.SetTheory.Theory.insert largeDiagram localCategoryTheory
def buildLocalizationDiagram := chainResult Localization.formula
  (joint (joint allLocal localCategory) largeDiagram)

theoremₛ derives_buildLocalizationDiagram : Derives ZFC buildLocalizationDiagram :=
  derives_chain_result _ _ Localization.chain Iteration.localization_diagram_result

theoremₛ localization_diagram_model : ∃ M : Structure.{1}, M.Models localizationDiagramTheory := by
  obtain_dep ⟨M,h⟩ := localization_category_model
  exact ⟨M,Iteration.add_sentence (σ := localWidths) h
    (fun _ hs => (.inr (.inr (.inr (.inr (.inr (.inr (.inl hs))))))))
    (.inr (.inr (.inl rfl))) Iteration.large_diagram⟩

theorem localization_diagram_concrete : Consistent localizationDiagramTheory := by
  obtain ⟨_,h⟩ := localization_diagram_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
