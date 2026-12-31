import Formalizations.UniversalNull.LawRestriction
import Formalizations.UniversalNull.WriteBorelLaw

/-! Directed continuity bounds the value of an internal open set by
its clopen approximations. Outer approximation and complements then
identify the original probability on every internal Borel set. -/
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

variable {V : StandardWorld.{u}} {L : V.model.Domain}
  {μ : Measure Bits} [IsProbabilityMeasure μ]
namespace LawReading
variable (l : LawReading V L) (r : Ruler V)
    (p : ∀ W : Window, μ.real (W : Set Bits) = l.value (V.win W))

include r p

theorem open_bound {Y} (o : CantorMass.Open_d V.model V.w V.P Y) :
    l.value Y ≤ V.price μ Y := by
  obtain ⟨I,sub,cnt,un,ne,dir⟩ := V.open_basis o
  obtain ⟨t,e⟩ := l.coded r p
  obtain ⟨R,f,k⟩ := r.price_function_exists e Y
  obtain ⟨a,h⟩ := r.price_function_read e f k
  obtain ⟨A,g⟩ := l.law.1 _ (Laws.borel_open V.zfc o)
  obtain ⟨b,j⟩ := l.read _ _ g
  rw [← j,← h]
  apply (b.order a).mp
  apply l.law.2.2.2.2 I Y A R cnt ⟨ne,dir⟩ un g a
  intro X m
  obtain ⟨W,rfl⟩ := V.ordinary_window (sub _ m)
  obtain ⟨B,z⟩ := l.law.1 _ (V.borel_window W)
  obtain ⟨c,y⟩ := l.read _ _ z
  refine ⟨B,z,(c.order a).mpr ?_⟩
  rw [h,y,← p,← V.price_window]
  exact V.price_mono μ (fun i u => (un i).mpr ⟨_,m,u⟩)

theorem borel_bound {X} (b : Borel_d V.pairing V.w V.P X) :
    l.value X ≤ V.price μ X := by
  by_contra! h
  obtain ⟨_,⟨S,_,rfl⟩,s,k⟩ := V.cost_approx μ (X := V.traceBits X) h
  obtain ⟨Y,o,m⟩ := V.read_open S
  obtain ⟨A,g⟩ := l.law.1 _ b
  obtain ⟨B,t⟩ := l.law.1 _ (Laws.borel_open V.zfc o)
  obtain ⟨a,u⟩ := l.read _ _ g
  obtain ⟨d,v⟩ := l.read _ _ t
  have e : l.value X ≤ l.value Y := by
    rw [← u,← v]
    exact (a.order d).mp (Laws.mono V.zfc V.windows.1 l.law g t
      fun i c => (m _ (b.1 i c)).mp (s ⟨i,b.1 i c,c,rfl⟩))
  have z := e.trans (l.open_bound r p o)
  rw [StandardWorld.price,StandardWorld.cost,V.measure_row μ m] at z
  exact k.not_ge z

theorem agreement : V.agrees μ L := by
  intro X A g
  obtain ⟨h,d⟩ := l.read _ _ g
  have b := (l.law.2.2.1 _ _ g).1
  obtain ⟨Y,t⟩ := price_relative_compl V.zfc V.P X
  have y := Laws.borel_comp V.zfc b t
  have a := V.borel_window ⊤
  rw [V.full_window] at a
  have e := l.subtract a b y b.1 t
  rw [l.space] at e
  have m := (r.coded_iff μ).mp (l.coded r p)
  have k := r.price_difference (X := V.P) (W := Y) m b b.1 t
  rw [V.price_space] at k
  exact ⟨h,d.trans ((l.borel_bound r p b).antisymm (by linarith [l.borel_bound r p y]))⟩

end LawReading

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
