import Formalizations.UniversalNull.HullComplement

/-! One small clopen with arbitrarily low charge of failure for a
specified mass threshold. The chosen clopen is in the ground space. -/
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


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

open ProbabilityTheory
variable (ρ : Measure Bool) [IsProbabilityMeasure ρ]

variable (H₀ : NullHull 0 M)

variable {p : M → ℝ≥0∞} (c : Charge p) (pos : ∀ v, v ≠ ⊥ → 0 < p v)

def NullHull.misses (μ : Measure Bits) (H₀ : NullHull 0 M)
    (W V : Window) (k : ℕ) (w : Point M) :=
  budget k ≤ H₀.mass μ W w ∧ H₀.mass μ (W ⊓ V) w = 0

theorem NullHull.misses_meas (μ : Measure Bits) [IsFiniteMeasure μ] (W V : Window) (k : ℕ) :
    MeasurableSet {w | H₀.misses μ W V k w} :=
  (measurableSet_le measurable_const (H₀.mass_meas μ W)).inter
    ((H₀.mass_meas μ (W ⊓ V)) (measurableSet_singleton 0))

include c in
theorem NullHull.thin [NullSingletonClass (bits ρ)] (W : Window) (n k m : ℕ) :
    ∃ V : Window, bits ρ (V : Set Bits) ≤ budget n ∧
      ∃ d : M, p d < budget m ∧
        ∀ᶠ w in residual (Point M), w d ↔ H₀.misses (bits ρ) W V k w := by
  obtain ⟨U,a,b⟩ := positive_window (bits ρ) n
  obtain ⟨l,z⟩ := skip_bound ρ a (budget_pos k)
  choose r f using fun i => trace_rep _ (H₀.misses_meas (bits ρ) W (rowWindow U i) k)
  have e : ∀ᶠ w in residual (Point M),
      ∀ s : Finset ℕ, (∀ i ∈ s, w (r i)) → s.card ≤ l := by
    filter_upwards [eventually_countable_forall.mpr f] with w g s h
    rcases s.eq_empty_or_nonempty with d|⟨j,u⟩
    · simp [d]
    have v (i) (t : i ∈ s) : H₀.misses (bits ρ) W (rowWindow U i) k w :=
      (g i).mp (h i t)
    apply z _ (v j u).1 s
    intro i t
    rw [inter_assoc]
    exact (v i t).2
  obtain ⟨i,u⟩ := charge_rare c e (budget_pos m)
  exact ⟨rowWindow U i,(row_mass ρ U i).le.trans b,r i,u,f i⟩

include c pos in
theorem decreasing_charge {g : ℕ → M} (k : ∀ i, p (g i) < budget i) (l : ℕ) :
    ∀ᶠ w in residual (Point M), ∃ i ≥ l, ¬ w (g i) := by
  let x := ⨅ i : Ici l, g i
  have z : x = ⊥ := by
    by_contra d
    obtain ⟨i,u,e⟩ := ((eventually_ge_atTop l).and
      (budget_tendsto.eventually (gt_mem_nhds (pos x d)))).exists
    exact e.not_ge ((c.mono (iInf_le (fun i : Ici l => g i) ⟨i,u⟩)).trans (k i).le)
  filter_upwards [stone_all (fun i : Ici l => g i)] with w h
  by_contra! n
  have hv : w x := h.mpr fun i => n _ i.property
  simp [z] at hv

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
