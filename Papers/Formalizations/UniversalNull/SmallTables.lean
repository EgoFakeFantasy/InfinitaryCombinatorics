import Formalizations.UniversalNull.PinPanels
import Formalizations.UniversalNull.TemplateSpace

/-! The tables of all incidences, including the two independent
probability assignments, have a presentation in the bottom universe. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

variable {s : CutLaw} {L I : Type} {G : Routes I} {a b : Layout.{0}}

def MarkTable.pack (t : MarkTable s L) :=
  (t.x,t.y,packSingle t.a,packSingle t.z,t.lower,t.act,packSingle t.actA,
    packSingle t.ground,packArrows t.position,packSingle t.pin,packSingle t.sample,
    packPair t.read,packSingle t.groundProb,packArrows t.posProb,
    t.shift,t.forward,t.reverse,t.list,t.allow,t.digit)

set_option maxHeartbeats 600000 in
theorem MarkTable.pack_inj : Function.Injective (MarkTable.pack (s := s) (L := L)) := by
  intro v w
  cases v
  cases w
  simp only [pack,Prod.mk.injEq,packSingle_inj.eq_iff,packPair_inj.eq_iff,
    packArrows_inj.eq_iff,MarkTable.mk.injEq]
  exact id

set_option synthInstance.maxSize 4096 in
instance (s : CutLaw) (L : Type) : Small.{0} (MarkTable s L) :=
  small_of_injective MarkTable.pack_inj

def DiagramTable.pack (t : DiagramTable s G) := (t.outer,t.mark,t.top,t.path)

theorem DiagramTable.pack_inj : Function.Injective (DiagramTable.pack (s := s) (G := G)) := by
  intro v w
  cases v
  cases w
  simp only [pack,Prod.mk.injEq,DiagramTable.mk.injEq]
  exact id

instance (s : CutLaw) (G : Routes I) : Small.{0} (DiagramTable s G) :=
  small_of_injective DiagramTable.pack_inj

def WitnessTable.pack (t : WitnessTable s a b) := (t.diagram,t.point,t.part,t.common)

theorem WitnessTable.pack_inj : Function.Injective (WitnessTable.pack (s := s) (a := a) (b := b)) := by
  intro v w
  cases v
  cases w
  simp only [pack,Prod.mk.injEq,WitnessTable.mk.injEq]
  exact id

instance (s : CutLaw) (a b : Layout.{0}) : Small.{0} (WitnessTable s a b) :=
  small_of_injective WitnessTable.pack_inj

theorem small_all_tables (s : CutLaw) : Small.{0} (AllTables.{0} s) := by
  unfold AllTables
  infer_instance

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
