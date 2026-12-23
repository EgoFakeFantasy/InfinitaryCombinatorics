import Formalizations.UniversalNull.InternalAdditivity
import Formalizations.UniversalNull.StrictConsistency

/-! A single set-forcing completion gives Boolean truth one to the
closed comparison of the two least cardinals. The last two results
are in Lean's metatheory and use the unmodified Project theory. -/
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

theorem Viewer.has_cells (U : Viewer B) :
    HasCells U.model (U.proj omegaPacket) (U.proj (powerName B)) (U.proj (clopenName B)) := by
  unfold HasCells ThinCell_d SamePrefix_d
  revert U
  index_view k
  intro U x hx
  obtain ⟨t,rfl⟩ := U.all_bitSets hx
  let W := prefixCell k (pointName t U.stone)
  exact ⟨_,packet_in U (windowName B) W,
    (U.window_mem _ W).mpr (mem_prefixCell.mpr fun _ _ => rfl),
    (U.thin_iff k W).mpr (prefixCell_narrow _ _)⟩

theorem IndexedSeparation.with_cells (h : IndexedSeparation B J) (U : Viewer B) :
    WithCells_d U.model := by
  obtain ⟨F,g⟩ := h.witness U
  exact ⟨U.proj omegaPacket,U.proj (powerName B),U.proj (clopenName B),
    U.proj (windowName B ⊥),U.proj (rationalName B),U.proj (ltName B),
    U.proj (sumName B),U.proj (ratName B 0),U.proj (ratName B 1),U.proj (halfName B),
    U.proj (haarName B),U.proj (labelsName B J),F,g,U.has_cells⟩

theorem IndexedSeparation.cardinal_values (h : IndexedSeparation B J) :
    Boolean.sentence B cardinalGap = ⊤ := by
  apply top_unique
  apply Boolean.le_of_points
  intro U _
  apply (U.sentence_iff _).mp
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env U.model 0 := ⟨Fin.elim0,f⟩
  have r := FirstOrderSemantics.sound_l U.models_zfc derives_cardinalReduction
  rw [Structure.satisfiesSentence_iff] at r
  exact (Formula.satisfies_imp_iff ρ withCells_m cardinalGap_m).mp (r f)
    ((withCells_sat_l U.model U.extensional ρ).mpr (h.with_cells U))

def gapTheory : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert cardinalGap ZFC

theorem cardinalGap_top : Boolean.sentence FinalAlgebra.{0} cardinalGap = ⊤ :=
  final_indexed.cardinal_values

theorem cardinalGap_every_point (U : Viewer FinalAlgebra.{0}) : U.model.Models gapTheory := by
  refine U.models U.top ?_
  intro s a
  rcases a with rfl | a
  · exact cardinalGap_top.ge
  exact (Boolean.zfc_top _ s a).ge

theorem cardinalGap_model : ∃ G : Structure.{3}, G.Models gapTheory := by
  obtain ⟨U,_⟩ := Boolean.Point.exists_point final_proper.{0}
  exact ⟨U.model,cardinalGap_every_point U⟩

theorem common_model : ∃ G : Structure.{3}, G.Models gapTheory ∧ G.Models strictTheory := by
  obtain ⟨U,h⟩ := Boolean.Point.exists_point final_proper.{0}
  refine ⟨U.model,cardinalGap_every_point U,U.models h ?_⟩
  intro s a
  rcases a with rfl | a
  · exact strict_top.ge
  exact (Boolean.zfc_top _ s a).ge

theorem cardinalGap_consistency : Consistent gapTheory :=
  Boolean.zfc_consistent_insert (B := FinalAlgebra.{0}) (s := cardinalGap) (by
    rw [cardinalGap_top]
    exact final_proper)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
