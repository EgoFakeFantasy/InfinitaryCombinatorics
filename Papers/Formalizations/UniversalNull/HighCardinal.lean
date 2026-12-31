import Formalizations.UniversalNull.HartogsComparison
import Formalizations.UniversalNull.LabelSize
import Formalizations.UniversalNull.CoverData

/-! The continuum is the Hartogs number of the middle index set. The
covering number equals it, and it is at least the third uncountable cardinal. -/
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

variable {V : StandardWorld.{u}} (r : Ruler V)
include r

theorem Ruler.cover_size (h : V.model.SatisfiesSentence coverWindow) {κ δ η}
    (one : V.model.IsHartogsNumber V.pairing κ V.w)
    (two : V.model.IsHartogsNumber V.pairing δ κ)
    (three : V.model.IsHartogsNumber V.pairing η δ) :
    ∃ c, V.model.IsCardinalOf V.pairing c V.P ∧ MeasureCov_d V.pairing V.w V.P c ∧
      V.model.MemberSubset η c := by
  obtain ⟨I,K,T,R,big,larger,d,rows,exclude⟩ := V.cover_data h
  have ki := V.above_hartogs one big
  have dk := V.above_hartogs two (C := K)
    (fun m => larger (CantorMass.trans V.zfc m ki))
  obtain ⟨D,u⟩ := ZF.exists_hartogsNumber (ZFC.models_zf_l V.zfc) V.pairing K
  have kd := V.into_hartogs u
  have wd := CantorMass.trans V.zfc (V.into_hartogs one)
    (CantorMass.trans V.zfc (V.into_hartogs two) (CantorMass.trans V.zfc dk kd))
  have pd := CantorMass.trans V.zfc d (rows.bound_infinite V.zfc V.windows.1
    (u.isCardinal (ZFC.models_zf_l V.zfc) V.pairing) (u.not_cardinalLessOrEqual V.kp) kd wd)
  obtain ⟨c,hc⟩ := ZFC.cardinal_rep_l V.pairing V.zfc V.P
  obtain ⟨cp,pc⟩ := V.cardinal_maps hc
  have sub := V.cardinal_sub hc.1 u.1 (CantorMass.trans V.zfc cp pd)
  obtain ⟨F,f,g⟩ := r.single_cover
  have high : ¬ V.atMost V.P δ :=
    fun l => exclude F (CantorMass.trans V.zfc f (CantorMass.trans V.zfc l dk)) g
  refine ⟨c,hc,⟨hc.1,⟨F,CantorMass.trans V.zfc f pc,g⟩,?_⟩,V.cardinal_sub
    (three.isCardinal (ZFC.models_zf_l V.zfc) V.pairing) hc.1.1
    (CantorMass.trans V.zfc (V.above_hartogs three high) pc)⟩
  intro j m H a
  exact exclude H (CantorMass.trans V.zfc a ((u.2 j (hc.1.1.mem m)).mp (sub j m)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
