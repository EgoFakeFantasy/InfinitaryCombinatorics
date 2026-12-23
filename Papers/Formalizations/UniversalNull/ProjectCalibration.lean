import Formalizations.UniversalNull.ProjectSentence
import Formalizations.UniversalNull.GroundCalibration

/-! The sentence built from the original project definitions has exactly
the usual meaning on the two-element Boolean algebra. In particular the
law and the Borel null cover are quantified in the correct order. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

open YesMetaZFC.Model.SmallGraph

def Viewer.worldRuler (U : Viewer Prop) : Ruler U.toWorld :=
  ⟨_,_,_,_,_,_,U.scale⟩

theorem Viewer.all_coded (U : Viewer Prop) (μ : Measure Bits) :
    U.toWorld.hasMeasure μ :=
  (U.worldRuler.coded_iff μ).mp (U.worldRuler.write_law (lawCuts μ))

theorem Viewer.project_gap (U : Viewer Prop) :
    U.model.SatisfiesSentence projectGap ↔ U.model.SatisfiesSentence cardinalGap :=
  U.worldRuler.project_iff (U.all_coded _)

theorem plain_project_eq :
    Boolean.sentence Prop projectGap = Boolean.sentence Prop cardinalGap := by
  apply le_antisymm
  · exact Boolean.le_of_points fun U h => (U.sentence_iff _).mp
      ((Viewer.project_gap U).mp ((U.sentence_iff _).mpr h))
  exact Boolean.le_of_points fun U h => (U.sentence_iff _).mp
    ((Viewer.project_gap U).mpr ((U.sentence_iff _).mpr h))

theorem classical_projectGap_iff :
    Boolean.sentence Prop projectGap = ⊤ ↔ additivity haarIdeal < additivity universalIdeal := by
  rw [plain_project_eq,classical_cardinalGap_iff]

theorem ground_projectGap_iff :
    sg_structure.{0}.SatisfiesSentence projectGap ↔ additivity haarIdeal < additivity universalIdeal :=
  (ground_plain_sentence _).trans classical_projectGap_iff

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
