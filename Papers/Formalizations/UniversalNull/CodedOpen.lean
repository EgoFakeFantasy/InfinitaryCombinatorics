import Formalizations.UniversalNull.RigidCovers

/-! Outer measure in a standard world, expressed using actual Borel
open sets and actual mathlib measures. The open basis must be coded
in this world. No regularity is required of the set under test. -/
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

variable (U : StandardWorld.{u})

def StandardWorld.openRow (S : U.model.Domain) : Set Bits :=
  ⋃ W : U.traceRow S, (W.val : Set Bits)

def StandardWorld.basisRow (S : U.model.Domain) : Prop :=
  ⊥ ∈ U.traceRow S ∧ ∀ W ∈ U.traceRow S, ∀ V ∈ U.traceRow S, W ⊔ V ∈ U.traceRow S

def StandardWorld.codedOpen (O : Set Bits) : Prop :=
  ∃ S, U.basisRow S ∧ U.openRow S = O

def StandardWorld.outer (μ : Measure Bits) (X : Set Bits) : ℝ≥0∞ :=
  ⨅ O : {O : Set Bits // U.codedOpen O ∧ X ⊆ O}, μ O.val

theorem StandardWorld.open_mem (S : U.model.Domain) (x : Bits) :
    x ∈ U.openRow S ↔ ∃ W ∈ U.traceRow S, x ∈ W := by
  rw [StandardWorld.openRow,mem_iUnion]
  exact ⟨fun ⟨W,h⟩ => ⟨_,W.property,h⟩,fun ⟨W,a,b⟩ => ⟨⟨W,a⟩,b⟩⟩

theorem StandardWorld.open_actual {O} (h : U.codedOpen O) : IsOpen O := by
  obtain ⟨S,_,rfl⟩ := h
  exact isOpen_iUnion fun W => W.val.isClopen.isOpen

theorem StandardWorld.open_mass {S} (h : U.basisRow S) (μ : Measure Bits) :
    μ (U.openRow S) = ⨆ W : U.traceRow S, μ (W.val : Set Bits) := by
  letI : Countable Window := countable_windows
  have d : Directed (· ⊆ ·) (fun W : U.traceRow S => (W.val : Set Bits)) := by
    intro W V
    exact ⟨⟨W.val ⊔ V.val,h.2 _ W.property _ V.property⟩,
      fun _ t => Or.inl t,fun _ t => Or.inr t⟩
  exact d.measure_iUnion

theorem StandardWorld.outer_le (μ : Measure Bits) {X O} (k : U.codedOpen O) (h : X ⊆ O) :
    U.outer μ X ≤ μ O :=
  iInf_le (fun T : {O : Set Bits // U.codedOpen O ∧ X ⊆ O} => μ T.val) ⟨O,k,h⟩

theorem StandardWorld.measure_le_outer (μ : Measure Bits) (X : Set Bits) :
    μ X ≤ U.outer μ X :=
  le_iInf fun O => measure_mono O.property.2

theorem StandardWorld.outer_zero (μ : Measure Bits) (X : Set Bits) :
    U.outer μ X = 0 ↔
      ∀ j, ∃ O, U.codedOpen O ∧ X ⊆ O ∧ μ O ≤ budget j := by
  constructor
  · intro h j
    have l : U.outer μ X < budget j := h.symm ▸ budget_pos j
    obtain ⟨O,p⟩ := iInf_lt_iff.mp l
    exact ⟨O.val,O.property.1,O.property.2,p.le⟩
  intro h
  by_contra d
  obtain ⟨j,l⟩ := small_budget (pos_iff_ne_zero.mpr d)
  obtain ⟨O,c,s,k⟩ := h j
  exact l.not_ge ((U.outer_le μ c s).trans k)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
