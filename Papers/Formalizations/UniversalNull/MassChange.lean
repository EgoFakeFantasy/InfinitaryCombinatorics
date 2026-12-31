import Formalizations.UniversalNull.ExchangeColumns

/-! Reindex a section integral along a probability preserving map.
Only the preimage of the requested mask is needed. -/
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

open KeyFiltration DiagonalDensity

theorem mass_change {f : Γ → Ω} (h : MeasurePreserving f γ μ)
    {K : Set Γ} {H : Set Ω} (m : MeasurableSet H) (eq : K = f ⁻¹' H)
    (v : Extension μ A) :
    massAt γ K (changeInput h.measurable h.quasiMeasurePreserving A v) =
      massAt μ H v := by
  subst K
  obtain ⟨E,n,r⟩ := event_rep _ (present μ A v)
  apply equal_continuous (integrate_cont _ _ _ _) (integrate_cont _ _ _ _)
  simp only [integrate_trace,changeInput_eq,← r,rekey_eq,test_eq _ _ m,test_eq _ _ (h.measurable m)]
  have pre := ((measurable_fst (β := Γ) (α := Point A)).prodMk
    (h.measurable.comp measurable_snd)) n
  filter_upwards [(distribution γ A).mass _ ((measurable_snd (h.measurable m)).inter pre),
    (distribution μ A).mass _ ((measurable_snd m).inter n)] with y l t
  refine l.trans (Eq.trans ?_ t.symm)
  exact h.measure_preimage (m.inter (measurable_prodMk_left n)).nullMeasurableSet

omit [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ] in
theorem prod_preserving {Λ : Type} [MeasurableSpace Λ] {ν : Measure Λ}
    [IsProbabilityMeasure ν] {f : Γ → Ω} {g : Δ → Λ} (p : MeasurePreserving f γ μ)
    (q : MeasurePreserving g δ ν) :
    MeasurePreserving (Prod.map f g) (γ.prod δ) (μ.prod ν) :=
  ⟨p.measurable.prodMap q.measurable,by
    rw [← Measure.map_prod_map _ _ p.measurable q.measurable,p.map_eq,q.map_eq]⟩

omit [CountablyGenerated Γ] [CountablyGenerated Ω] [CountablyGenerated Δ] in
theorem swap_inside (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (δ : Measure Δ) [IsProbabilityMeasure δ] :
    MeasurePreserving (fun z : Γ × Ω × Δ => (z.2.1,z.1,z.2.2))
      (γ.prod (μ.prod δ)) (μ.prod (γ.prod δ)) :=
  (measurePreserving_prodAssoc μ γ δ).comp
    ((prod_preserving Measure.measurePreserving_swap (MeasurePreserving.id δ)).comp
      ((measurePreserving_prodAssoc γ μ δ).symm MeasurableEquiv.prodAssoc))

theorem flatten_outer {f : Δ → Ω} (m : Measurable f) (h : QuasiMeasurePreserving f δ μ)
    (v : Extension μ (Extension γ A)) :
    flatten γ δ A (changeInput m h _ v) =
      changeInput (measurable_id.prodMap m)
        (ns_pair measurable_id (QuasiMeasurePreserving.id γ) m h) A (flatten γ μ A v) := by
  have e := flatten_inputs measurable_id (QuasiMeasurePreserving.id γ) m h v
  rw [change_id_hom,rebase_id] at e
  exact e

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    {I J : Type} [Fintype I] [Fintype J]

def glueMask (K : Set (I → Input)) (H : Set (J → Input)) :=
  joinInputs I J '' (K ×ˢ H)

theorem glue_meas {K : Set (I → Input)} {H : Set (J → Input)}
    (k : MeasurableSet K) (m : MeasurableSet H) : MeasurableSet (glueMask K H) :=
  (joinInputs I J).measurableEmbedding.measurableSet_image.mpr (k.prod m)

theorem split_flat (v : Extension (inputs b a (I ⊕ J)) A) :
    flatten _ _ A (splitTuple A b a I J v) =
      changeInput (joinInputs I J).measurable
        (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving A v :=
  split_eq _ _ _ _ _ v

theorem split_integral {K : Set (I → Input)} {H : Set (J → Input)}
    (k : MeasurableSet K) (m : MeasurableSet H) (v : Extension (inputs b a (I ⊕ J)) A) :
    massAt ((inputs b a I).prod (inputs b a J)) (K ×ˢ H)
        (flatten _ _ A (splitTuple A b a I J v)) =
      massAt (inputs b a (I ⊕ J)) (glueMask K H) v := by
  rw [split_flat]
  exact mass_change (join_preserving b a) (glue_meas k m)
    (Set.preimage_image_eq _ (joinInputs I J).injective).symm v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
