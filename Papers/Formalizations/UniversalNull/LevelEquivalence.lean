import Formalizations.UniversalNull.LevelReading
import Formalizations.UniversalNull.EncodedUnions

/-! Exact conversion of the Boolean open-cover criterion into
the hull used by the forcing argument. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

variable {A : RealFamily M} {b : WindowBound M} {v : M} {j : ℕ}
    {R : Window → M}

theorem RealFamily.null_of_levels (d : b.Diffuse)
    (h : ∀ j, ∃ R, OpenLevel A b v j R) : A.NullAt b v := by
  choose S g using h
  let V (w : Point M) (j : ℕ) := rowApprox v (S j) w
  have m (j n W) : MeasurableSet {w | V w j n = W} := rowApprox_meas _ _ _ _
  have k : ∀ᶠ w in residual (Point M), ValidHull 0 (V w) :=
    Eventually.of_forall fun _ =>
      ⟨fun _ _ => by simp,fun _ => rowApprox_mono _ _ _⟩
  obtain ⟨H,r⟩ := hull_of_reading V m k
  have f (j n W) : H.val j n W ≤ b.allow j W := by
    apply (trace_residual_le _ _).mp
    filter_upwards [r,H.decides,(g j).approx_small d n] with w eq e t a
    rw [← (e _ _ _).mp a,eq]
    exact t
  refine ⟨⟨H,b,f⟩,rfl,fun x => (trace_residual_le _ _).mp ?_⟩
  filter_upwards [r,H.belongs_read x,
    eventually_countable_forall.mpr fun j => (g j).approx_cover x] with w eq e t a
  apply e.mpr
  rw [eq]
  exact mem_iInter.mpr fun j => mem_iUnion.mpr (t j a)

theorem RealFamily.null_iff_levels (d : b.Diffuse) :
    A.NullAt b v ↔ ∀ j, ∃ R, OpenLevel A b v j R :=
  ⟨RealFamily.NullAt.levels d,RealFamily.null_of_levels d⟩

theorem RealFamily.CutNull.local_levels (h : A.CutNull v) (t : CutTable M) {p : M}
    (l : p ≤ v) (a : t.Valid p) : ∀ j, ∃ R, OpenLevel A t.bounds p j R := by
  obtain ⟨s,k,e⟩ := t.patch a
  intro j
  obtain ⟨R,r⟩ := RealFamily.NullAt.levels k.diffuse ((h s k).mono l) j
  exact ⟨R,r.replace fun W => e W (precision j)⟩

theorem RealFamily.cutNull_iff :
    A.CutNull v ↔ ∀ t : CutTable M, ∀ p ≤ v, t.Valid p →
      ∀ j, ∃ R, OpenLevel A t.bounds p j R :=
  ⟨fun h t _ l a => h.local_levels t l a,
   fun h t a => RealFamily.null_of_levels a.diffuse
     (h t v le_rfl (a.mono fun _ e _ => e (by simp)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
