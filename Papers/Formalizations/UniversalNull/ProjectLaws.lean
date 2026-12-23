import Formalizations.UniversalNull.LawDiffuse
import Formalizations.UniversalNull.MeasureSeparation

/-! Identification with both definitions in the original paper directory,
for arbitrary subsets, and with its minimum over all internal families. -/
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

theorem Ruler.chart_iff (X) :
    Universal_d V.pairing V.w V.P X ↔
      V.model.MemberSubset X V.P ∧ V.nullForAll (V.traceBits X) := by
  obtain ⟨_,_,_,_,eq⟩ := Laws.all_probabilities V.zfc V.w V.P V.windows.1 V.windows.2.1
  exact (eq X).trans (r.outerZero_iff X)

theorem Ruler.measure_break_iff (F) :
    MeasureBreak_d V.pairing V.w V.P F ↔ V.breaks V.nullForAll F := by
  constructor
  · rintro ⟨all,X,g,k⟩
    refine ⟨fun Y m => (r.outerZero_iff _).mp (all Y m),
      fun e => k ((r.outerZero_iff X).mpr ⟨?_,?_⟩)⟩
    · intro i l
      obtain ⟨Y,m,t⟩ := (g i).mp l
      exact (all _ m).1 i t
    rwa [V.trace_union g]
  rintro ⟨all,bad⟩
  obtain ⟨X,s⟩ := KP.exists_union V.kp F
  refine ⟨fun Y m => (r.outerZero_iff _).mpr (all Y m),X,s,fun t => bad ?_⟩
  rw [← V.trace_union (X := X) s]
  exact ((r.outerZero_iff _).mp t).2

theorem Ruler.measure_add_iff (a) :
    MeasureAdd_d V.pairing V.w V.P a ↔ V.addsAt V.nullForAll a := by
  unfold MeasureAdd_d StandardWorld.addsAt StandardWorld.atMost
  simp only [r.measure_break_iff]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
