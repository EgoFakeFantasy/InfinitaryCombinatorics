import Formalizations.UniversalNull.StateRules
import Formalizations.UniversalNull.InputNaturality
import Formalizations.UniversalNull.FixedRandomColumn

/-! The common fixed input and diagonal input rows of the preservation
argument. These identities apply to arbitrary joint events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {S M A : Type u} [CompleteBooleanAlgebra S] [CompleteBooleanAlgebra M]
    [CompleteBooleanAlgebra A]
    {Γ Ω Δ Λ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [MeasurableSpace Δ] [MeasurableSpace Λ]
    [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ] [CountablyGenerated Λ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ} {ν : Measure Λ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure δ] [IsProbabilityMeasure ν]
    {p : Point M → A → ℝ≥0∞} {r : A → M} (I : NameIntegral p)

variable {H : Set Ω} {T : Set Λ}

theorem change_id_hom :
    changeInput measurable_id (QuasiMeasurePreserving.id γ) M = CompleteLatticeHom.id _ :=
  CompleteLatticeHom.ext (fun x => change_id x)

theorem new_fixed {q : Point (Extension γ M) → Extension γ A → ℝ≥0∞} (K : NameIntegral q)
    (step : LiftLaw I K (changeInput measurable_id (QuasiMeasurePreserving.id γ) A))
    (i : CompleteLatticeHom S (Extension μ A)) (j : CompleteLatticeHom S (Extension ν M))
    (mH : MeasurableSet H) (mT : MeasurableSet T)
    (old : ∀ v, I.massOp.run (massAt μ H (i v)) = massAt ν T (j v))
    (v : Extension γ S) :
    K.massOp.run (massAt μ H (exchange μ γ A (rebase γ i v))) =
      massAt ν T (exchange ν γ M (rebase γ j v)) := by
  apply LiftLaw.transfer I K step mH
  intro J mJ
  rw [change_id_hom,rebase_id]
  unfold massAt
  rw [exchange_trace μ γ A mH mJ,exchange_trace ν γ M mT mJ,
    integrate_rebase γ S i mJ,integrate_rebase γ S j mJ]
  exact tests_bounded I i j H T old (integrate_cont _ _ _ _) (mass_bound J v)

variable {k : Γ → Δ} (mk : Measurable k) (hk : QuasiMeasurePreserving k γ δ)

theorem new_diagonal {q : Point (Extension γ M) → Extension δ A → ℝ≥0∞} (K : NameIntegral q)
    (step : LiftLaw I K (changeInput mk hk A))
    (mH : MeasurableSet H) (mT : MeasurableSet T)
    (v : Extension μ (Extension δ A)) (w : Extension ν (Extension γ M))
    (old : ∀ J, MeasurableSet J →
      I.massOp.run (massAt (γ.prod μ) (J ×ˢ H)
        (changeInput (mk.prodMap measurable_id)
          (ns_pair mk hk measurable_id (QuasiMeasurePreserving.id μ)) A (flatten δ μ A v))) =
      massAt (γ.prod ν) (J ×ˢ T) (flatten γ ν M w)) :
    K.massOp.run (massAt μ H v) = massAt ν T w := by
  apply LiftLaw.transfer I K step mH
  intro J mJ
  unfold massAt
  rw [flatten_trace γ μ A mJ mH,flatten_trace γ ν M mJ mT]
  have e := flatten_inputs mk hk measurable_id (QuasiMeasurePreserving.id μ) v
  rw [change_id] at e
  rw [e]
  exact old J mJ

theorem common_rekey (i : CompleteLatticeHom S (Extension δ A))
    (v : Extension μ S) :
    exchange γ μ A (rebase μ ((changeInput mk hk A).comp i) v) =
      changeInput mk hk (Extension μ A) (exchange δ μ A (rebase μ i v)) := by
  have e := exchange_inputs mk hk measurable_id (QuasiMeasurePreserving.id μ) (rebase μ i v)
  rw [change_id,change_id_hom,rebase_id,rebase_comp] at e
  exact e

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
