import Formalizations.UniversalNull.ExchangeRandom

/-! Naturality of interchange under simultaneous nonsingular maps.
One map may restrict to a table slot while the other avoids the table. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {Γ Ω Δ Λ : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [MeasurableSpace Δ] [MeasurableSpace Λ]
    {γ : Measure Γ} {μ : Measure Ω} {δ : Measure Δ} {ν : Measure Λ}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure δ] [IsProbabilityMeasure ν]
    {f : Δ → Γ} (mf : Measurable f) (hf : QuasiMeasurePreserving f δ γ)
    {g : Λ → Ω} (mg : Measurable g) (hg : QuasiMeasurePreserving g ν μ)
    {M : Type u} [CompleteBooleanAlgebra M]

omit [IsProbabilityMeasure γ] [IsProbabilityMeasure δ] in
include mf hf mg hg in
theorem ns_pair : QuasiMeasurePreserving (Prod.map f g) (δ.prod ν) (γ.prod μ) := by
  refine ⟨(mf.prodMap mg).aemeasurable,?_⟩
  rw [← Measure.map_prod_map _ _ mf mg]
  exact hf.absolutelyContinuous.prod hg.absolutelyContinuous

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem change_pair_tendsto {X Y : Type*} {K : Filter X} {L : Filter Y} {k : X → Y}
    (t : Tendsto k K L) (h : QuasiMeasurePreserving g ν μ) :
    Tendsto (Prod.map k g) (K.curry (ae ν)) (L.curry (ae μ)) := by
  apply tendsto_def.mpr
  intro E he
  apply eventually_curry_iff.mpr
  filter_upwards [t.eventually (eventually_curry_iff.mp he)] with x hx
  exact h.ae hx

variable [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ]
    [CountablyGenerated Λ]

theorem input_matches {S T} (h : Matches (pairBase γ M) S T) :
    Matches (pairBase δ M)
      (stonePull (changeInput mf hf M).toBoundedLatticeHom ⁻¹' S)
      (Prod.map id f ⁻¹' T) := by
  refine ⟨(continuous_pull _).measurable h.ml,(measurable_id.prodMap mf) h.mr,?_⟩
  change present δ M (truthInv _ (event _ _ ((continuous_pull
    (changeInput mf hf M).toBoundedLatticeHom).measurable h.ml))) = _
  rw [pull_trace _ h.ml,changeInput_eq]
  have eq : present γ M (truthInv _ (event _ _ h.ml)) = event _ _ h.mr := h.eq
  rw [eq,rekey_eq]
  rfl

theorem flatten_inputs (v : Extension μ (Extension γ M)) :
    flatten δ ν M (changeInput mg hg _ (rebase μ (changeInput mf hf M) v)) =
      changeInput (mf.prodMap mg) (ns_pair mf hf mg hg) M (flatten γ μ M v) := by
  let i := changeInput mf hf M
  let k := stonePull i.toBoundedLatticeHom
  let p : Point M × Δ → Point M × Γ := Prod.map id f
  have tk : Tendsto k (residual _) (residual _) :=
    residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)
  have tp : Tendsto p (order δ M) (order γ M) := change_pair_tendsto tendsto_id hf
  have natural := Coupled.step_natural (pairBase γ M) (pairBase δ M)
    k p (fun _ _ h => input_matches mf hf h) μ ν g (continuous_pull _).measurable
    (measurable_id.prodMap mf) mg (change_pair_tendsto tk hg) (change_pair_tendsto tp hg)
    (present μ _ v)
  apply (present _ _).injective
  apply (associate _ δ ν).injective
  rw [flatten_eq,changeInput_eq,rebase_eq,changeInput_eq]
  rw [← flatten_eq] at natural
  refine Eq.trans ?_ (natural.trans ?_)
  · obtain ⟨E,m,h⟩ := event_rep _ (present μ _ v)
    rw [← h,lift_eq,rekey_eq]
    rfl
  obtain ⟨E,m,h⟩ := event_rep _ (present _ _ (flatten γ μ M v))
  rw [← h,rekey_eq,associate_event,associate_event]
  rfl

theorem exchange_inputs (v : Extension μ (Extension γ M)) :
    exchange δ ν M (changeInput mg hg _ (rebase μ (changeInput mf hf M) v)) =
      changeInput mf hf _ (rebase γ (changeInput mg hg M) (exchange γ μ M v)) := by
  apply (flatten ν δ M).injective
  rw [flatten_inputs mg hg mf hf]
  unfold exchange
  simp only [OrderIso.trans_apply,OrderIso.apply_symm_apply,flatten_inputs]
  apply (present _ _).injective
  change present _ _ (transpose δ ν M _) = present _ _ (changeInput _ _ M (transpose γ μ M _))
  unfold transpose
  rw [changeInput_eq,changeInput_eq,changeInput_eq,changeInput_eq]
  obtain ⟨E,m,h⟩ := event_rep _ (present _ _ (flatten γ μ M v))
  rw [← h,rekey_eq,rekey_eq,rekey_eq,rekey_eq]
  rfl

theorem change_id (v : Extension γ M) :
    changeInput measurable_id (QuasiMeasurePreserving.id γ) M v = v := by
  apply (present _ _).injective
  rw [changeInput_eq]
  obtain ⟨E,m,h⟩ := event_rep _ (present _ _ v)
  rw [← h,rekey_eq]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
