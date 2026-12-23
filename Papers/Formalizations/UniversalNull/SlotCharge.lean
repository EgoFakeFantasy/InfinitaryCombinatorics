import Formalizations.UniversalNull.SectionCharge
import Formalizations.UniversalNull.RandomState
import Formalizations.UniversalNull.QuotientTruth

/-! All slots of a table are evaluated by one and the same ultrafilter
for each target point. In particular positive total mass cannot be lost. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState ProbabilityTheory
open scoped ENNReal Topology

variable {X Ω W ι : Type*} [MeasurableSpace Ω] [BooleanAlgebra W]

def ultraAverage (F : Ultrafilter X) : (X → ℝ≥0∞) →+ ℝ≥0∞ where
  toFun f := (F.map f).lim
  map_zero' := tendsto_nhds_unique
    (show Tendsto (fun _ => (0 : ℝ≥0∞)) (F : Filter X) (𝓝 _) from
      Ultrafilter.le_nhds_lim ((F.map fun _ => (0 : ℝ≥0∞))))
    tendsto_const_nhds
  map_add' f g := by
    have cv (h : X → ℝ≥0∞) : Tendsto h (F : Filter X) (𝓝 (F.map h).lim) :=
      Ultrafilter.le_nhds_lim _
    exact tendsto_nhds_unique (cv _) ((cv f).add (cv g))

theorem ultra_cv (F : Ultrafilter X) (f : X → ℝ≥0∞) :
    Tendsto f (F : Filter X) (𝓝 (ultraAverage F f)) := Ultrafilter.le_nhds_lim _

variable [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : ι → Set Ω)
    (md : ∀ i, MeasurableSet (D i)) (pd : ∀ i, μ (D i) ≠ 0)
    (ρ : BoundedLatticeHom (events (residual X)) W)

include md pd in
theorem slot_charge :
    ∃ v : ι → Point W → events ((residual X).curry (ae μ)) → ℝ≥0∞,
      (∀ i x, Charge (v i x)) ∧
      (∀ i E (me : MeasurableSet E) s (ms : MeasurableSet s),
        (∀ y ∈ s, D i ⊆ fibre E y) → ∀ x : Point W,
        x (ρ (event _ s ms)) → v i x (event _ E me) = 1) ∧
      ∀ E (me : MeasurableSet E) s (ms : MeasurableSet s) (ε : ℝ≥0∞),
        0 < ε → (∀ y ∈ s, ε ≤ μ ((⋃ i, D i) ∩ fibre E y)) →
        ρ (event _ s ms) ≠ ⊥ →
        ∃ (i : ι) (b : W) (d : ℝ≥0∞), b ≠ ⊥ ∧ 0 < d ∧
          ∀ x : Point W, x b → d ≤ v i x (event _ E me) := by
  obtain ⟨F,fine,test⟩ := state_filters ρ
  let ν := fun i => cond μ (D i)
  have prob (i) : IsProbabilityMeasure (ν i) := cond_isProbabilityMeasure (pd i)
  have ac (i) : ν i ≪ μ := cond_absolutelyContinuous
  choose v hv cv using fun i (x : Point W) =>
    section_at (F x) (fine x) (ν i) (ac i)
  refine ⟨v,hv,?_,?_⟩
  · intro i E me s ms full x hx
    apply tendsto_nhds_unique (cv i x E me)
    apply tendsto_const_nhds.congr'
    filter_upwards [(test x s ms).mpr hx] with y hy
    dsimp only [ν]
    rw [cond_apply (md i),inter_eq_left.mpr (full y hy),
      ENNReal.inv_mul_cancel (pd i) (measure_ne_top _ _)]
  intro E me s ms ε pos high ne
  obtain ⟨x,hx⟩ := point_of_pos ne
  have hit : 0 < ultraAverage (F x) (s.indicator (fun _ => ε)) := by
    have eq := tendsto_nhds_unique (ultra_cv (F x) (s.indicator (fun _ => ε)))
      (tendsto_const_nhds.congr' (show (fun _ => ε) =ᶠ[(F x : Filter X)]
        s.indicator (fun _ => ε) from by
          filter_upwards [(test x s ms).mpr hx] with y hy
          rw [indicator_of_mem hy]))
    exact eq.symm ▸ pos
  obtain ⟨i,hi⟩ := RandomState.forward_positive (ultraAverage (F x)) μ (fibre E)
    (⋃ i, D i) D pd s hit (by simpa using high)
  have eq : v i x (event _ E me) =
      ultraAverage (F x) (fun y => μ (D i ∩ fibre E y) / μ (D i)) := by
    apply tendsto_nhds_unique (cv i x E me)
    apply (ultra_cv _ _).congr
    intro y
    simp [ν,cond_apply (md i),div_eq_mul_inv,mul_comm]
  obtain ⟨d,hd,h⟩ := exists_between (hi.trans_eq eq.symm)
  let t := {y | d < ν i (fibre E y)}
  have mt : MeasurableSet t := measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (ν := ν i) me)
  have yes : x (ρ (event _ t mt)) :=
    (test x t mt).mp ((cv i x E me).eventually (lt_mem_nhds h))
  refine ⟨i,ρ (event _ t mt),d,fun e => ?_,hd,fun z hz => ?_⟩
  · simp [e] at yes
  apply ge_of_tendsto (cv i z E me)
  filter_upwards [(test z t mt).mpr hz] with y hy
  exact le_of_lt hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
