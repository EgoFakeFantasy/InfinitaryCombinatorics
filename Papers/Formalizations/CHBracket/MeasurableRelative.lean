import Formalizations.CHBracket.MeasurableImplication
import Formalizations.CHBracket.StrongSplits
import Formalizations.CHBracket.StrongDiagram

/-!
# The original consistency implication from the measurable theory

This uses only syntactic consistency of ZFC with the sentence asserting
a measurable cardinal. In particular it does not require an ambient
measure in the Lean universe or a transitive model as an input.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative Cubical.Ramsey.Relative.Alternating
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Axiomatization Axiomatization.Inside

abbrev measurableTheory := add Native.hasMeasure ZFC

theorem strongly_ramsey_model (h : M.Models measurableTheory) : M.Models strongTheory := by
  have z : M.Models ZFC := ⟨h.1,fun _ t => h.2 _ (.inr t)⟩
  exact insert_model z (Measurables.witnesses z (h.2 _ (.inl rfl))).1

theorem measurable_derives {p : Sentence} (h : Derives strongTheory p) :
    Derives measurableTheory p := by
  apply LargeModels.complete (.inr (.zf .extensionality))
  exact fun _ m => FirstOrderSemantics.sound_l (strongly_ramsey_model m) h

theorem measurable_alternatives : Derives measurableTheory alternatives :=
  measurable_derives strong_alternatives

theorem measurable_counter : Derives measurableTheory (forceable counterGoal) :=
  measurable_derives strong_counter

theorem measurable_in_zfc : Derives ZFC (implies Native.hasMeasure (forceable counterGoal)) := by
  apply LargeModels.complete (.zf .extensionality)
  exact fun _ z => (implication_at _ _).mpr fun h =>
    FirstOrderSemantics.sound_l (insert_model z h) measurable_counter

theorem measurable_to_strong (h : Consistent measurableTheory) : Consistent strongTheory := by
  obtain ⟨G,k,_⟩ := ground (.inr (.zf .extensionality)) h
  exact FirstOrderSemantics.consistent_l (strongly_ramsey_model k)

/-- Both signs of the unordered pair statement at the prescribed continuum. -/
theorem measurable_con (h : Consistent (add Native.hasMeasure ZFC)) :
    Consistent (add Unordered.strong (add continuumTwo ZFC)) ∧
    Consistent (add (negate Unordered.strong) (add continuumTwo ZFC)) := by
  have s := (relative_pairs (measurable_to_strong h)).1
  exact ⟨s.1,s.2.1⟩

theorem measurable_independence (h : Consistent measurableTheory) :
    Splits (add continuumTwo ZFC) Unordered.strong ∧
    Splits (ZFC_not_CH kpair_convention_l) Unordered.strong ∧
    Splits ZFC Unordered.question :=
  relative_pairs (measurable_to_strong h)

theorem measurable_relative (h : Consistent measurableTheory) :
    Consistent strongTheory ∧ Fork measurableTheory ∧ Separation ∧
      ∃ G : Structure.{1}, Enumerated G ∧ G.Models measurableTheory ∧ Diagram G := by
  obtain ⟨G,k,u⟩ := ground (.inr (.zf .extensionality)) h
  have a := FirstOrderSemantics.consistent_l
    (insert_model k (FirstOrderSemantics.sound_l k measurable_alternatives))
  obtain ⟨f,t⟩ := fork (fun _ p => .inr p) (T := measurableTheory) a
  exact ⟨measurable_to_strong h,f,t,G,u,k,diagram (strongly_ramsey_model k) u⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
