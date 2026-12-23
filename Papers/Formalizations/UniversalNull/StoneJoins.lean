import Formalizations.UniversalNull.WindowTruth

/-! A join agrees residually with the union of the corresponding
clopens. This concerns one join at a time, with a possibly different
exceptional set for each family. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {μ : Measure Bits}

variable {ι : Sort*}

theorem stone_exists (v : ι → M) :
    ∀ᶠ w in residual (Point M), w (⨆ i, v i) ↔ ∃ i, w (v i) := by
  obtain ⟨a,e⟩ := trace_rep (⋃ i, traceSet (v i))
    (isOpen_iUnion fun i => trace_open _).measurableSet
  have b : (⨆ i, v i) ≤ a := by
    refine iSup_le fun i => (trace_residual_le _ _).mp ?_
    filter_upwards [e] with w h k
    exact h.mpr (mem_iUnion.mpr ⟨i,k⟩)
  filter_upwards [e] with w h
  exact ⟨fun k => mem_iUnion.mp (h.mp ((trace_le _ _).mpr b k)),
    fun ⟨i,k⟩ => (trace_le _ _).mpr (le_iSup v i) k⟩

theorem stone_all (v : ι → M) :
    ∀ᶠ w in residual (Point M), w (⨅ i, v i) ↔ ∀ i, w (v i) := by
  filter_upwards [stone_exists (fun i => (v i)ᶜ)] with w h
  rw [← compl_iInf,map_compl'] at h
  simp only [map_compl'] at h
  change (¬ w (⨅ i, v i)) ↔ ∃ i, ¬ w (v i) at h
  exact not_iff_not.mp (h.trans not_forall.symm)

theorem stone_limsup (v : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (⨅ l, ⨆ j ≥ l, v j) ↔
      ∀ l, ∃ j ≥ l, w (v j) := by
  have a (l : ℕ) : ∀ᶠ w in residual (Point M), w (⨆ j ≥ l, v j) ↔ ∃ j ≥ l, w (v j) := by
    filter_upwards [stone_exists (fun j => ⨆ _ : l ≤ j, v j),
      eventually_countable_forall.mpr (fun j => stone_exists (fun _ : l ≤ j => v j))] with w h k
    rw [h]
    exact exists_congr fun j => (k j).trans exists_prop
  filter_upwards [stone_all (fun l => ⨆ j ≥ l, v j),eventually_countable_forall.mpr a] with w h k
  exact h.trans (forall_congr' k)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
