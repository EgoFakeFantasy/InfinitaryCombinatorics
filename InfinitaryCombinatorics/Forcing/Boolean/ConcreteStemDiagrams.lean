import InfinitaryCombinatorics.Forcing.Boolean.StemDiagram
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLaverSplit

/-! Three ZFC construction sentences and the resulting joint object theories. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable BaireCategory

def mixedDiagramTheory := YesMetaZFC.SetTheory.Theory.insert mixedDiagram mixedTheory
def hechlerDiagramTheory := YesMetaZFC.SetTheory.Theory.insert hechlerDiagram hechlerWidthsTheory

def mixedPackage := joint (joint combined mixedLocal) mixedDiagram
def hechlerPackage := joint (joint (joint largeTwo allLarge) hechlerWidths) hechlerDiagram

namespace Iteration
variable {M : Structure.{1}}

/-- The cover is used in exactly the extension where the category
numbers and the old families were computed. -/
theoremₛ read_mixed_package (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint combined Centered.coverOne).formula) :
    Formula.satisfies η mixedPackage.formula ∧ Formula.satisfies η Centered.coverOne.formula := by
  obtain ⟨h,cv⟩ := (joint_iff η combined Centered.coverOne).mp sat
  exact ⟨(joint_iff η _ mixedDiagram).mpr
    ⟨(joint_iff η combined mixedLocal).mpr ⟨h,mixed_read z η h⟩,mixed_diagram z η h cv⟩,cv⟩

theoremₛ read_hechler_package (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint (joint largeTwo allLarge) Centered.coverOne).formula) :
    Formula.satisfies η hechlerPackage.formula ∧ Formula.satisfies η Centered.coverOne.formula := by
  obtain ⟨h,cv⟩ := (joint_iff η (joint largeTwo allLarge) Centered.coverOne).mp sat
  exact ⟨(joint_iff η _ hechlerDiagram).mpr
    ⟨(joint_iff η _ hechlerWidths).mpr ⟨h,hechler_widths z η h⟩,hechler_diagram z η h cv⟩,cv⟩

theoremₛ mixed_diagram_result {θ : UnarySchema 2} (old : Result.{0} θ combined false)
    (cv : Result.{0} θ Centered.coverOne false) : Result.{0} θ mixedPackage false :=
  (old.jointly cv).map (read_small (c := Centered.coverOne) read_mixed_package)

theoremₛ hechler_diagram_result : Result.{0} Hechler.formula hechlerPackage false :=
  (((high_small hechler_result).jointly hechler_category).jointly Centered.hechler_cover).map
    (read_small (c := Centered.coverOne) read_hechler_package)

theoremₛ mixed_terminal {θ : UnarySchema 2} (old : Result.{1} θ combined false)
    (cv : Result.{1} θ Centered.coverOne false) : Result.{1} θ mixedPackage false :=
  (old.jointly cv).map (fun z η h => (read_mixed_package z η h).1)

theoremₛ hechler_terminal : Result.{1} Hechler.formula hechlerPackage false := by
  have first := hechler_result.map (σ := largeTwo) (fun z η h => (high_read z η h).1)
  exact ((first.jointly hechler_category).jointly Centered.hechler_cover).map
    (fun z η h => (read_hechler_package z η h).1)

theoremₛ mixed_prior (h : M.Models (withSentence mixedPackage)) : M.Models mixedDiagramTheory :=
  read_joint h (fun p => read_joint p category_four_model)

theoremₛ hechler_prior (h : M.Models (withSentence hechlerPackage)) : M.Models hechlerDiagramTheory :=
  read_joint h (fun p => read_joint p hechler_category_read)

end Iteration

def buildEDDiagram := chainResult EventuallyDifferent.formula mixedPackage
def buildAntiDiagram := chainResult AntiLocalization.formula mixedPackage
def buildHechlerDiagram := chainResult Hechler.formula hechlerPackage

theoremₛ derives_buildEDDiagram : Derives ZFC buildEDDiagram :=
  derives_chain_result _ _ EventuallyDifferent.chain
    (Iteration.mixed_diagram_result ed_four Centered.ed_cover)

theoremₛ derives_buildAntiDiagram : Derives ZFC buildAntiDiagram :=
  derives_chain_result _ _ AntiLocalization.chain
    (Iteration.mixed_diagram_result anti_four Centered.anti_cover)

theoremₛ derives_buildHechlerDiagram : Derives ZFC buildHechlerDiagram :=
  derives_chain_result _ _ Hechler.chain Iteration.hechler_diagram_result

theoremₛ ed_diagram_model : ∃ M : Structure.{1}, M.Models mixedDiagramTheory := by
  obtain_dep ⟨M,h⟩ := (Iteration.mixed_terminal ed_four Centered.ed_cover).model
    (long_model _ false EventuallyDifferent.ordered)
  exact ⟨M,Iteration.mixed_prior h⟩

theoremₛ anti_diagram_model : ∃ M : Structure.{1}, M.Models mixedDiagramTheory := by
  obtain_dep ⟨M,h⟩ := (Iteration.mixed_terminal anti_four Centered.anti_cover).model
    (long_model _ false AntiLocalization.ordered)
  exact ⟨M,Iteration.mixed_prior h⟩

theoremₛ hechler_diagram_model : ∃ M : Structure.{1}, M.Models hechlerDiagramTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.hechler_terminal.model (long_model _ false Hechler.ordered)
  exact ⟨M,Iteration.hechler_prior h⟩

theorem ed_diagram_concrete : Consistent mixedDiagramTheory := by
  obtain ⟨_,h⟩ := ed_diagram_model
  exact FirstOrderSemantics.consistent_l h

theorem anti_diagram_concrete : Consistent mixedDiagramTheory := by
  obtain ⟨_,h⟩ := anti_diagram_model
  exact FirstOrderSemantics.consistent_l h

theorem hechler_diagram_concrete : Consistent hechlerDiagramTheory := by
  obtain ⟨_,h⟩ := hechler_diagram_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
