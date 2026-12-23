import Formalizations.UniversalNull.IndependentWindows

/-! A bound on simultaneous incidence, valid residually for clopen
truth values, extends to all finite patterns. A finitely additive
charge suffices for the sum estimate. -/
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

theorem skip_bound {V : Window} (p : 0 < bits ρ (V : Set Bits)) {t : ℝ≥0∞} (u : 0 < t) :
    ∃ k : ℕ, ∀ A : Set Bits, t ≤ bits ρ A → ∀ s : Finset ℕ,
      (∀ i ∈ s, bits ρ (A ∩ (rowWindow V i : Set Bits)) = 0) → s.card ≤ k := by
  have r : bits ρ (V : Set Bits)ᶜ < 1 := by
    rw [prob_compl_eq_one_sub V.isClopen.isOpen.measurableSet]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero p.ne'
  obtain ⟨k,h⟩ := eventually_atTop.1
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one r).eventually (gt_mem_nhds u))
  refine ⟨k,fun A m s e => ?_⟩
  by_contra! l
  let T := ⋃ i : s, A ∩ (rowWindow V i : Set Bits)
  have z : bits ρ T = 0 := measure_iUnion_null fun i => e i i.property
  have a : A \ T ⊆ skipRows V s := by
    intro x hx j b w
    exact hx.2 (mem_iUnion.mpr ⟨⟨j,b⟩,hx.1,w⟩)
  have g := measure_mono (μ := bits ρ) a
  rw [measure_sdiff_null z,skipRows_mass] at g
  exact (h s.card l.le).not_ge (m.trans g)

theorem incidence_total {b : ℕ → M} {k : ℕ}
    (e : ∀ᶠ x in residual (Point M),
      ∀ s : Finset ℕ, (∀ i ∈ s, x (b i)) → s.card ≤ k)
    (x : Point M) (s : Finset ℕ) (t : ∀ i ∈ s, x (b i)) : s.card ≤ k := by
  let U := ⋂ i ∈ s, traceSet (b i)
  have o : IsOpen U := isOpen_biInter_finset fun _ _ => trace_open _
  have d : x ∈ U := mem_iInter₂.mpr t
  obtain ⟨y,u,h⟩ := (dense_of_mem_residual e).inter_open_nonempty U o ⟨x,d⟩
  exact h s (mem_iInter₂.mp u)

theorem charge_incidence {b : ℕ → M} {k : ℕ} {p : M → ℝ≥0∞} (c : Charge p)
    (e : ∀ᶠ x in residual (Point M),
      ∀ s : Finset ℕ, (∀ i ∈ s, x (b i)) → s.card ≤ k) :
    (∑' i, p (b i)) ≤ k := by
  classical
  obtain ⟨J,unit,_,read⟩ := c.integral
  let f (i : ℕ) := (traceSet (b i)).indicator (fun _ => (1 : ℝ≥0∞))
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have l : (∑ i ∈ s, f i) ≤ fun _ => (k : ℝ≥0∞) := by
    intro x
    simp only [Finset.sum_apply,f,indicator_apply,Finset.sum_boole]
    exact Nat.cast_le.mpr (incidence_total e x _ fun i h => (Finset.mem_filter.mp h).2)
  have a := RandomState.mono J l
  rw [map_sum,unit] at a
  simpa only [f,read] using a

theorem charge_rare {b : ℕ → M} {k : ℕ} {p : M → ℝ≥0∞} (c : Charge p)
    (e : ∀ᶠ x in residual (Point M),
      ∀ s : Finset ℕ, (∀ i ∈ s, x (b i)) → s.card ≤ k)
    {r : ℝ≥0∞} (a : 0 < r) : ∃ i, p (b i) < r := by
  by_contra! h
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) ((ENNReal.tsum_le_tsum h).trans
    (charge_incidence c e)) (ENNReal.tsum_const_eq_top_of_ne_zero a.ne')

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
