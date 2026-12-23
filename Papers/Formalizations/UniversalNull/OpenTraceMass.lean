import Formalizations.UniversalNull.CantorOpenCompact

/-! The outer mass of an internally open set is the mass of its
unique ambient open presentation in the row codes. In particular the
full internal cube has mass one even for a countable model. -/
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

variable (U : StandardWorld.{u})

theorem StandardWorld.measure_row (μ : Measure Bits) {S X} (h : U.openTrace (U.openRow S) X) :
    U.outer μ (U.traceBits X) = μ (U.openRow S) := by
  apply le_antisymm
  · apply U.outer_le μ (U.code_row S)
    rintro _ ⟨i,p,k,rfl⟩
    exact (h _ p).mpr k
  apply le_iInf
  rintro ⟨O,⟨R,_,rfl⟩,s⟩
  exact measure_mono (U.rows_mono (R := S) (S := R) fun i p g =>
    s ⟨i,p,(h _ p).mp g,rfl⟩)

theorem StandardWorld.window_mass (μ : Measure Bits) (W : Window) :
    U.outer μ (U.traceBits (U.win W)) = μ (W : Set Bits) := by
  obtain ⟨S,b⟩ := U.finite_set (fun _ : Unit => U.win W)
  have e : U.openRow S = (W : Set Bits) := by
    refine Set.ext fun x => (U.open_mem S x).trans ?_
    refine ⟨?_,fun a => ⟨W,(b _).mpr ⟨(),rfl⟩,a⟩⟩
    rintro ⟨V,m,k⟩
    obtain ⟨_,p⟩ := (b _).mp m
    exact U.win_inj p ▸ k
  rw [← e]
  apply U.measure_row
  intro x h
  rw [e]
  exact U.win_trace h W

theorem StandardWorld.full_mass (μ : Measure Bits) [IsProbabilityMeasure μ] :
    U.outer μ (U.traceBits U.P) = 1 := by
  have h := U.window_mass μ ⊤
  rw [U.full_window] at h
  simpa using h

theorem StandardWorld.read_outer (μ : Measure Bits) {X} (s : U.model.MemberSubset X U.P)
    (c : ℝ≥0∞) :
    (∃ O, U.codedOpen O ∧ U.traceBits X ⊆ O ∧ μ O ≤ c) ↔
    ∃ Y, CantorMass.Open_d U.model U.w U.P Y ∧ U.model.MemberSubset X Y ∧
      ∀ W : Window, U.model.MemberSubset (U.win W) Y → μ (W : Set Bits) ≤ c := by
  constructor
  · rintro ⟨_,⟨S,_,rfl⟩,k,b⟩
    obtain ⟨Y,g,p⟩ := U.read_open S
    refine ⟨Y,g,fun i h => (p i (s i h)).mp (k ⟨i,s i h,h,rfl⟩),fun W f => ?_⟩
    exact (measure_mono (U.compact_cover (S := S) (W := W) fun i h =>
      (p i (g.1 i (f i h))).mpr (f i h))).trans b
  rintro ⟨Y,g,k,h⟩
  obtain ⟨S,m,p,a⟩ := U.write_open g
  refine ⟨_,⟨S,m,rfl⟩,?_,?_⟩
  · rintro _ ⟨i,t,b,rfl⟩
    exact (p i t).mpr (k _ b)
  rw [U.open_mass m]
  exact iSup_le fun W => h _ ((a _).mp W.property)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
