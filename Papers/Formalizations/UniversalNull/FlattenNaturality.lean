import Formalizations.UniversalNull.IteratedRandom
import Formalizations.UniversalNull.CoupledMaps

/-! Reordering full random steps commutes with a complete
embedding on the prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace

variable {Γ Ω : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [CountablyGenerated Γ] [CountablyGenerated Ω] (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    (i : CompleteLatticeHom M A)

theorem pull_trace {P R : Type u} [CompleteBooleanAlgebra P] [CompleteBooleanAlgebra R]
    (j : CompleteLatticeHom P R) {E : Set (Point P)} (m : MeasurableSet E) :
    truthInv R (event _ _ ((continuous_pull j.toBoundedLatticeHom).measurable m)) =
      j (truthInv P (event _ E m)) := by
  apply (stoneTruth R).injective
  let t := truthInv P (event _ E m)
  have e : event (residual (Point P)) _ (trace_open t).measurableSet = event _ E m :=
    (stoneTruth P).apply_symm_apply _
  have l := residual_pull j.toBoundedLatticeHom _ (Relative.proj_gc j)
  exact ((stoneTruth R).apply_symm_apply _).trans
    (le_antisymm (l.eventually ((event_le _).mp e.ge)) (l.eventually ((event_le _).mp e.le)))

theorem pull_matches {S T} (h : Matches (pairBase γ M) S T) :
    Matches (pairBase γ A) (stonePull (rebase γ i).toBoundedLatticeHom ⁻¹' S)
      (changeBase i ⁻¹' T) := by
  refine ⟨(continuous_pull _).measurable h.ml,change_meas i h.mr,?_⟩
  change present γ A (truthInv _ (event _ _ ((continuous_pull (rebase γ i).toBoundedLatticeHom).measurable h.ml))) = _
  rw [pull_trace (rebase γ i) h.ml,rebase_eq]
  have eq : present γ M (truthInv _ (event _ _ h.ml)) = event _ _ h.mr := h.eq
  rw [eq,lift_eq]

omit [CountablyGenerated Γ] [CountablyGenerated Ω] [IsProbabilityMeasure γ] [IsProbabilityMeasure μ] in
theorem pair_change : Tendsto (Prod.map (changeBase (Ω := Γ) i) (id : Ω → Ω))
    ((order γ A).curry (ae μ)) ((order γ M).curry (ae μ)) := by
  apply tendsto_def.mpr
  intro E h
  exact eventually_curry_iff.mpr ((change_tendsto γ i).eventually (eventually_curry_iff.mp h))

def pairPull := pull _ ((change_meas i).prodMap (measurable_id (α := Ω))) (pair_change γ μ i)

omit [CountablyGenerated Γ] [CountablyGenerated Ω] [IsProbabilityMeasure γ] in
theorem assoc_natural (b : Rand (γ.prod μ) M) :
    associate _ γ μ (lift (γ.prod μ) i b) = pairPull γ μ i (associate _ γ μ b) := by
  obtain ⟨S,m,rfl⟩ := event_rep _ b
  rfl

theorem flatten_natural (v : Extension μ (Extension γ M)) :
    flatten γ μ A (rebase μ (rebase γ i) v) =
      rebase (γ.prod μ) i (flatten γ μ M v) := by
  apply (present (γ.prod μ) A).injective
  apply (associate _ γ μ).injective
  rw [flatten_eq,rebase_eq,rebase_eq,assoc_natural,flatten_eq]
  exact Coupled.step_natural (pairBase γ M) (pairBase γ A)
    (stonePull (rebase γ i).toBoundedLatticeHom) (changeBase i)
    (fun _ _ h => pull_matches γ i h) μ μ id (continuous_pull _).measurable (change_meas i)
    measurable_id (change_tendsto μ (rebase γ i)) (pair_change γ μ i) _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
