import Formalizations.UniversalNull.SetForcing
import Formalizations.UniversalNull.CardinalConclusion

/-! Value one for both first-order sentences over the same small
forcing algebra. The full hierarchy of names is in the next universe.
The consistency theorem uses Lean as its metatheory. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


theorem set_cardinal_top : Boolean.sentence SetAlgebra cardinalGap = ⊤ :=
  set_indexed.cardinal_values

theorem set_union_top : Boolean.sentence SetAlgebra strictAdditivity = ⊤ :=
  set_indexed.sentence_top

theorem set_forces_both : ∃ (P : Type) (r : Preorder P),
    (⊤ : @Completion P r) ≠ ⊥ ∧
    Boolean.sentence (@Completion P r) cardinalGap = ⊤ ∧
    Boolean.sentence (@Completion P r) strictAdditivity = ⊤ :=
  ⟨SetForcing,inferInstance,set_proper,set_cardinal_top,set_union_top⟩

theorem set_common_model : ∃ G : Structure.{1}, G.Models gapTheory ∧ G.Models strictTheory := by
  obtain ⟨U,h⟩ := Boolean.Point.exists_point set_proper
  refine ⟨U.model,U.models h ?_,U.models h ?_⟩
  · intro s a
    rcases a with rfl | a
    · exact set_cardinal_top.ge
    exact (Boolean.zfc_top _ s a).ge
  intro s a
  rcases a with rfl | a
  · exact set_union_top.ge
  exact (Boolean.zfc_top _ s a).ge

theorem set_consistency : Consistent gapTheory :=
  Boolean.zfc_consistent_insert (B := SetAlgebra) (s := cardinalGap) (by
    rw [set_cardinal_top]
    exact set_proper)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
