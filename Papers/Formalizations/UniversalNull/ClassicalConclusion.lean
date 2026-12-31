import Formalizations.UniversalNull.FamilyLift
import Formalizations.UniversalNull.RigidWindows

/-! Exact interpretation of the closed set-theory sentence, in both
directions, on the two-element Boolean algebra. The reverse direction
uses arbitrary witnesses for the scale, the windows and both ideals. -/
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
variable {U : Viewer Prop} {F N H K : U.model.Domain} {L : SetIdeal Bits}

theorem Viewer.minimum_gap {a b : U.model.Domain}
    (i : U.codesIdeal N haarIdeal) (j : U.codesIdeal K universalIdeal)
    (m : LeastBad_d U.pairing N a) (n : LeastBad_d U.pairing K b)
    (l : U.model.mem a b) : additivity haarIdeal < additivity universalIdeal := by
  obtain ⟨F,s,h⟩ := m.2.1
  have f := i.bad h
  have g := j.closed (i.family h.1)
    (fun H t => n.2.2 a l H (CantorMass.trans U.models_zfc t s))
  exact f.upper.trans_lt (g.lower universal_admissible)

theorem Viewer.classical_gap (h : CardinalGap_d U.pairing) :
    additivity haarIdeal < additivity universalIdeal := by
  obtain ⟨w,P,C,E,D,A,B,z,o,d,t,N,K,a,b,wins,s,m,f,g,h,k,l⟩ := h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := U.windows_rigid wins
  let r : Ruler U.toWorld := ⟨D,A,B,z,o,d,s⟩
  obtain ⟨i,j⟩ := r.decoded_ideals m f g
  exact Viewer.minimum_gap i j h k l

theorem classical_of_cardinalGap (h : Boolean.sentence Prop cardinalGap = ⊤) :
    additivity haarIdeal < additivity universalIdeal := by
  obtain ⟨V,k⟩ := Boolean.Point.exists_point (show (⊤ : Prop) ≠ ⊥ from top_ne_bot)
  have sat := (V.sentence_iff cardinalGap).mpr (h.symm ▸ k)
  rw [Structure.satisfiesSentence_iff] at sat
  let ρ : Env V.model 0 := ⟨Fin.elim0,fun _ => V.proj omegaPacket⟩
  exact Viewer.classical_gap (U := V)
    ((cardinalGap_sat_l (Viewer.pairing V) V.extensional ρ).mp (sat ρ.free))

theorem classical_cardinalGap_iff :
    Boolean.sentence Prop cardinalGap = ⊤ ↔
      additivity haarIdeal < additivity universalIdeal :=
  ⟨classical_of_cardinalGap,cardinalGap_of_classical⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
