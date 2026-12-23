import Formalizations.UniversalNull.FinalFamilies

/-! A closed sentence in the original language of set theory and
syntactic consistency in the host metatheory. The forcing completion
is constructed above. No scheme extending the background theory is
assumed as a hypothesis. This is not an internal Derives proof of
the forcing theorem. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

def strictTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert strictAdditivity ZFC

theorem IndexedSeparation.sentence_top (h : IndexedSeparation B J) :
    Boolean.sentence B strictAdditivity = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (strictAdditivity_sat_l U.model U.extensional ⟨Fin.elim0,f⟩).mpr (h.realize U)

theorem IndexedSeparation.consistent (h : IndexedSeparation B J) : Consistent strictTheory :=
  Boolean.zfc_consistent_insert (B := B) (s := strictAdditivity) (by
    rw [h.sentence_top]
    exact h.proper)

theorem strict_top : Boolean.sentence FinalAlgebra.{0} strictAdditivity = ⊤ :=
  final_indexed.sentence_top

theorem strict_model : ∃ G : Structure.{3}, G.Models strictTheory := by
  obtain ⟨U,h⟩ := Boolean.Point.exists_point final_proper.{0}
  refine ⟨U.model,U.models h ?_⟩
  intro s a
  rcases a with rfl|a
  · exact strict_top.ge
  exact (Boolean.zfc_top _ s a).ge

theorem strict_consistency : Consistent strictTheory :=
  final_indexed.{0}.consistent

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
