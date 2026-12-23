import Formalizations.UniversalNull.PresentationMass
import Formalizations.UniversalNull.FixedRandomColumn
import Formalizations.UniversalNull.FlattenNaturality
import Formalizations.UniversalNull.CompleteRekey

/-! Simultaneous changes of presentation and random coordinates on
arbitrary joint events, including singular Boolean bases. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {L : Filter X} {K : Filter Y} [CountableInterFilter L] [CountableInterFilter K]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (e : A ≃o events L) (d : B ≃o events K) (i : CompleteLatticeHom A B)
    {g : Y → X} (mg : Measurable g) (hg : Tendsto g K L)
    (comm : ∀ x, d (i x) = pull g mg hg (e x))

include comm in
omit [CountableInterFilter L] [CountableInterFilter K] in
theorem map_matches {S T} (h : Matches (evIso e) S T) :
    Matches (evIso d) (stonePull i.toBoundedLatticeHom ⁻¹' S) (g ⁻¹' T) := by
  refine ⟨(continuous_pull _).measurable h.ml,mg h.mr,?_⟩
  change d (truthInv _ (event _ _ ((continuous_pull i.toBoundedLatticeHom).measurable h.ml))) = _
  rw [pull_trace i h.ml,comm]
  have eq : e (truthInv _ (event _ _ h.ml)) = event _ _ h.mr := h.eq
  rw [eq]
  rfl

variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Δ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Δ} [IsProbabilityMeasure ν]
    {k : Δ → Ω} (mk : Measurable k) (hk : QuasiMeasurePreserving k ν μ)

include hg hk in
omit [MeasurableSpace X] [MeasurableSpace Y] [CountablyGenerated Ω] [CountablyGenerated Δ] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [CountableInterFilter K] [CountableInterFilter L] in
theorem joint_tendsto :
    Tendsto (Prod.map g k) (K.curry (ae ν)) (L.curry (ae μ)) := by
  apply tendsto_def.mpr
  intro E h
  exact eventually_curry_iff.mpr ((hg.eventually (eventually_curry_iff.mp h)).mono
    fun _ l => hk.ae l)

include comm in
theorem onSpace_change (v : Extension μ A) :
    onSpace d ν (changeInput mk hk B (rebase μ i v)) =
      pull _ (mg.prodMap mk) (joint_tendsto hg hk) (onSpace e μ v) := by
  obtain ⟨S,m,h,r⟩ := Coupled.paired (evIso e) μ (b := present μ A v)
  change Coupled.step (evIso d) ν (rekeyInput mk hk B (lift μ i (present μ A v))) =
    pull _ _ _ (Coupled.step (evIso e) μ (present μ A v))
  rw [← r,← h]
  exact Coupled.step_read _ ν (((Coupled.pair_meas (evIso e) (evIso d)
    (stonePull i.toBoundedLatticeHom) g (fun _ _ => map_matches e d i mg hg comm)).prodMap mk) m)

theorem onSpace_input (v : Extension μ A) {E : Set (X × Ω)}
    (m : MeasurableSet E) (rep : onSpace e μ v = event _ E m) :
    onSpace e ν (changeInput mk hk A v) =
      event _ (Prod.map id k ⁻¹' E) ((measurable_id.prodMap mk) m) := by
  have c (x) : e (CompleteLatticeHom.id A x) = pull id measurable_id tendsto_id (e x) := by
    change e x = pull id measurable_id tendsto_id (e x)
    obtain ⟨s,ms,t⟩ := event_rep _ (e x)
    rw [← t]
    rfl
  have z := onSpace_change e e (CompleteLatticeHom.id A) measurable_id tendsto_id c mk hk v
  rw [rebase_id,rep] at z
  exact z

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
