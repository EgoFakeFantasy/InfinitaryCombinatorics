import Formalizations.UniversalNull.RandomExt
import Formalizations.UniversalNull.StepIdentities
import Formalizations.UniversalNull.SplitTuple

/-! Swap two successive full random extensions, keeping track of both
old subcolumns and the action on every joint event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace
variable {Ω Γ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Γ] [CountablyGenerated Δ]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure Γ} [IsProbabilityMeasure γ]
    {δ : Measure Δ} [IsProbabilityMeasure δ]

theorem exchange_first (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Extension γ A) :
    exchange γ μ A (extend μ _ v) = rebase γ (extend μ A) v := by
  apply (flatten μ γ A).injective
  unfold exchange
  rw [OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply]
  obtain ⟨S,m,e⟩ := event_rep _ (present γ A v)
  apply (present _ A).injective
  rw [flatten_extra _ _ _ v e.symm]
  change present _ A (transpose γ μ A _) = _
  rw [transpose,changeInput_eq,flatten_first _ _ _ v e.symm,rekey_eq]
  rfl

theorem exchange_second (γ : Measure Γ) [IsProbabilityMeasure γ] (v : Extension μ A) :
    exchange γ μ A (rebase μ (extend γ A) v) = extend γ _ v := by
  apply (flatten μ γ A).injective
  unfold exchange
  rw [OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply]
  obtain ⟨S,m,e⟩ := event_rep _ (present μ A v)
  apply (present _ A).injective
  rw [flatten_first _ _ _ v e.symm]
  change present _ A (transpose γ μ A _) = _
  rw [transpose,changeInput_eq,flatten_extra _ _ _ v e.symm,rekey_eq]
  rfl

theorem exchange_action (α : Dynamics A) (s : Motion Move Γ γ) (t : Motion Move Ω μ)
    (g : Move) (x : Extension μ (Extension γ A)) :
    exchange γ μ A (((α.append s).append t).map g x) =
      ((α.append t).append s).map g (exchange γ μ A x) := by
  let i := CompleteLatticeHom.OrderIso.toCompleteLatticeHom (α.map g)
  have e : CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((α.append s).map g) =
      (changeInput (s.meas g) (s.ns g) A).comp (rebase γ i) := rfl
  have d : CompleteLatticeHom.OrderIso.toCompleteLatticeHom ((α.append t).map g) =
      (changeInput (t.meas g) (t.ns g) A).comp (rebase μ i) := rfl
  rw [append_formula,e,← rebase_comp,exchange_inputs,exchange_natural,rebase_comp,
    append_formula,d]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
