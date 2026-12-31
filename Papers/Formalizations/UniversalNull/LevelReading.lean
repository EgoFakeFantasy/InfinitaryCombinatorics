import Formalizations.UniversalNull.OpenLevels
import Formalizations.UniversalNull.TailWindows

/-! Enumerate the accepted windows and take increasing finite
unions. A Boolean condition can restrict every hypothesis in the
conversion. Off the condition all approximations are empty. -/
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

open Classical in
def rowEntry (v : M) (R : Window → M) (w : Point M) (n : ℕ) :=
  if w (v ⊓ R (windowAt n)) then windowAt n else (⊥ : Window)

def rowApprox (v : M) (R : Window → M) (w : Point M) (n : ℕ) :=
  (Finset.range n).sup (rowEntry v R w)

theorem rowApprox_mono (v : M) (R : Window → M) (w : Point M) :
    Monotone (rowApprox v R w) := fun _ _ k => Finset.sup_mono (Finset.range_mono k)

theorem rowApprox_meas (v : M) (R : Window → M) (n : ℕ) (W : Window) :
    MeasurableSet {w | rowApprox v R w n = W} := by
  classical
  let U (w : Point M) (k : ℕ) := rowEntry v R w (k-1)
  have e (w : Point M) : rowApprox v R w n = tailWindows (U w) 0 n := by
    simp [rowApprox,tailWindows,U]
  simp_rw [e]
  apply tailWindows_meas
  intro k V
  let S := traceSet (v ⊓ R (windowAt (k-1)))
  have a : MeasurableSet S := (trace_open _).measurableSet
  have h : {w | U w k = V} =
      S ∩ { _w : Point M | windowAt (k-1) = V} ∪ Sᶜ ∩ { _w : Point M | (⊥ : Window) = V} := by
    ext w
    by_cases l : w (v ⊓ R (windowAt (k-1))) <;>
      simp only [U,rowEntry,S,traceSet,mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,l] <;> simp
  rw [h]
  exact (a.inter (by by_cases u : windowAt (k-1) = V <;> simp [u])).union
    (a.compl.inter (by by_cases u : (⊥ : Window) = V <;> simp [u]))

theorem OpenLevel.approx_small (h : OpenLevel A b v j R) (d : b.Diffuse) (n : ℕ) :
    ∀ᶠ w in residual (Point M), w (b.allow j (rowApprox v R w n)) := by
  classical
  filter_upwards [d] with w g
  by_cases e : w v
  · have k : w (R (rowApprox v R w n)) := by
      unfold rowApprox
      induction Finset.range n using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        exact (trace_le _ _).mpr h.empty e
      | @insert a t ha ih =>
        rw [Finset.sup_insert]
        have l : w (R (rowEntry v R w a)) := by
          unfold rowEntry
          split
          · rename_i u
            exact (trace_le _ _).mpr inf_le_right u
          exact (trace_le _ _).mpr h.empty e
        apply (trace_le _ _).mpr (h.join _ _)
        change w (v ⊓ R (rowEntry v R w a) ⊓ R (t.sup (rowEntry v R w)))
        rw [InfHomClass.map_inf,InfHomClass.map_inf]
        exact ⟨⟨e,l⟩,ih⟩
    apply (trace_le _ _).mpr (h.small _)
    change w (v ⊓ R (rowApprox v R w n))
    rw [InfHomClass.map_inf]
    exact ⟨e,k⟩
  have z : rowApprox v R w n = ⊥ := by
    apply bot_unique
    refine Finset.sup_le fun i _ => ?_
    exact (if_neg (show ¬ w (v ⊓ R (windowAt i)) from
      fun a => e ((trace_le _ _).mpr inf_le_left a))).le
  obtain ⟨ν,_,_,t⟩ := g
  rw [z]
  apply (t _ _).mpr
  simp

theorem OpenLevel.approx_cover (h : OpenLevel A b v j R) (x : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (v ⊓ A.val x) →
      ∃ n, pointName x w ∈ rowApprox v R w n := by
  filter_upwards [stone_exists (fun W => R W ⊓ inWindow x W)] with w g e
  obtain ⟨W,k⟩ := g.mp ((trace_le _ _).mpr (h.cover x) e)
  obtain ⟨n,rfl⟩ := windowAt_surj W
  have m : w (v ⊓ R (windowAt n)) := by
    rw [InfHomClass.map_inf]
    exact ⟨(trace_le _ _).mpr inf_le_left e,(trace_le _ _).mpr inf_le_left k⟩
  have z := (Set.ext_iff.mp (trace_window x (windowAt n)) w).mp ((trace_le _ _).mpr inf_le_right k)
  refine ⟨n+1,?_⟩
  have i : rowEntry v R w n ≤ rowApprox v R w (n+1) :=
    Finset.le_sup (f := rowEntry v R w) (Finset.mem_range.mpr n.lt_succ_self)
  rw [rowEntry,if_pos m] at i
  exact i z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
