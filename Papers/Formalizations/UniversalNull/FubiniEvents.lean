import Formalizations.UniversalNull.RandomEvents

/-! On joint measurable events, Fubini gives the exact order
isomorphism between iterated and product almost-everywhere filters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {X Γ Ω : Type*} [MeasurableSpace X] [MeasurableSpace Γ] [MeasurableSpace Ω]
    (L : Filter X) (γ : Measure Γ) (μ : Measure Ω) [IsProbabilityMeasure μ]

def assoc : (X × Γ) × Ω ≃ᵐ X × Γ × Ω := MeasurableEquiv.prodAssoc

theorem assoc_tendsto : Tendsto assoc ((L.curry (ae γ)).curry (ae μ))
    (L.curry (ae (γ.prod μ))) := by
  apply tendsto_def.mpr
  intro S h
  apply eventually_curry_iff.mpr
  apply eventually_curry_iff.mpr
  exact (eventually_curry_iff.mp h).mono fun _ k => Measure.ae_ae_of_ae_prod k

def assocMap := pull assoc assoc.measurable (assoc_tendsto L γ μ)

theorem assoc_le {a b : events (L.curry (ae (γ.prod μ)))} :
    assocMap L γ μ a ≤ assocMap L γ μ b ↔ a ≤ b := by
  refine ⟨fun h => ?_,fun h => OrderHomClass.mono (assocMap L γ μ) h⟩
  obtain ⟨S,ms,rfl⟩ := event_rep _ a
  obtain ⟨T,mt,rfl⟩ := event_rep _ b
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_curry_iff.mp (eventually_curry_iff.mp
    ((event_le _ (hs := assoc.measurable ms) (ht := assoc.measurable mt)).mp h))] with x hx
  have meas : MeasurableSet {p : Γ × Ω | (x,p) ∈ S → (x,p) ∈ T} := by
    have e : {p : Γ × Ω | (x,p) ∈ S → (x,p) ∈ T} = (Prod.mk x ⁻¹' (S \ T))ᶜ := by
      ext p
      change ((x,p) ∈ S → (x,p) ∈ T) ↔ ¬ ((x,p) ∈ S ∧ (x,p) ∉ T)
      tauto
    rw [e]
    exact ((ms.diff mt).preimage measurable_prodMk_left).compl
  exact (Measure.ae_prod_iff_ae_ae meas).mpr hx

theorem assoc_onto : Function.Surjective (assocMap L γ μ) := by
  intro b
  obtain ⟨S,m,rfl⟩ := event_rep _ b
  refine ⟨event _ _ (assoc.symm.measurable m),?_⟩
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun x => by
    change (assoc.symm (assoc x) ∈ S) = (x ∈ S)
    rw [MeasurableEquiv.symm_apply_apply]

def associate : events (L.curry (ae (γ.prod μ))) ≃o events ((L.curry (ae γ)).curry (ae μ)) :=
  OrderIso.ofSurjective
    ⟨⟨assocMap L γ μ,fun _ _ h => le_antisymm ((assoc_le L γ μ).mp h.le)
      ((assoc_le L γ μ).mp h.ge)⟩,assoc_le L γ μ⟩ (assoc_onto L γ μ)

theorem associate_event (S) (m : MeasurableSet S) :
    associate L γ μ (event _ S m) = event _ (assoc ⁻¹' S) (assoc.measurable m) := rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
