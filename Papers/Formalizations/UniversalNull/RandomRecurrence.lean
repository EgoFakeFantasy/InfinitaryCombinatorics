import Formalizations.UniversalNull.ReturnEvent
import Formalizations.UniversalNull.IteratedRandom

/-! A joint recurrence cannot disappear after adding a full random
point if each of the witnesses has a uniform positive section there. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace

variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {A : Type u} [CompleteBooleanAlgebra A] {ι : Type} [Fintype ι]
    (γ : Measure Ω) [IsProbabilityMeasure γ]

omit [CountablyGenerated Ω] in
theorem positive_recurrence (E : Move → Set Ω) (m : ∀ g, MeasurableSet (E g))
    (R : ℕ → Move → Prop) {δ : ℝ≥0∞} (pos : 0 < δ)
    (h : ∃ᶠ d in atTop, ∃ g, R d g ∧ δ ≤ γ (E g)) :
    ¬ ∀ᵐ w ∂γ, ¬ ∃ᶠ d in atTop, ∃ g, R d g ∧ w ∈ E g := by
  let S := fun N : ℕ => ⋃ d ≥ N, ⋃ g : Move, ⋃ (_ : R d g), E g
  have ms (N) : MeasurableSet (S N) := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun g => MeasurableSet.iUnion fun _ => m g
  have anti : Antitone S := by
    intro N M le
    refine iUnion_subset fun d => iUnion_subset fun hd => ?_
    intro x hx
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨le.trans hd,hx⟩⟩
  have bound : δ ≤ γ (⋂ N, S N) := by
    apply ge_of_tendsto (tendsto_measure_iInter_atTop
      (μ := γ) (fun n => (ms n).nullMeasurableSet) anti ⟨0,measure_ne_top _ _⟩)
    apply Eventually.of_forall
    intro N
    obtain ⟨d,hd,g,r,p⟩ := frequently_atTop.mp h N
    apply p.trans (measure_mono _)
    intro w hw
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨hd,mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨r,hw⟩⟩⟩⟩
  intro no
  apply (pos.trans_le bound).ne'
  apply compl_mem_ae_iff.mp
  filter_upwards [no] with w hw
  intro k
  apply hw
  apply frequently_atTop.mpr
  intro N
  obtain ⟨d,u⟩ := mem_iUnion.mp (mem_iInter.mp k N)
  obtain ⟨hd,v⟩ := mem_iUnion.mp u
  obtain ⟨g,t⟩ := mem_iUnion.mp v
  obtain ⟨r,s⟩ := mem_iUnion.mp t
  exact ⟨d,hd,g,r,s⟩

theorem recurrence_null (μ : Measure Input) [IsProbabilityMeasure μ]
    (β : Dynamics (Extension γ A)) (v : Extension γ A)
    (E : Move → Set (Point A × Ω)) (m : ∀ g, MeasurableSet (E g))
    (val : ∀ g, present γ A (β.map g v) = event _ (E g) (m g))
    (L : Set Input) (c : ι → Cell)
    (h : returnEvent μ β v L c = ⊥) :
    ∀ᶠ x in residual (Point A), ∀ᵐ y ∂Measure.pi (fun _ : ι => μ),
      ∀ᵐ w ∂γ, ¬ ∃ᶠ d in atTop, ∃ g, Sends L c d y g ∧ (x,w) ∈ E g := by
  let ν := Measure.pi (fun _ : ι => μ)
  let e := pairBase γ A
  let U : Move → Set (Coupled e) := fun g => Coupled.glue (traceSet (β.map g v)) (E g)
  have mu (g) : MeasurableSet (U g) := first_matches γ A _ (val g)
  let S : Set (Coupled e × (ι → Input)) :=
    {p | ∃ᶠ d in atTop, ∃ g, Sends L c d p.2 g ∧ p.1 ∈ U g}
  have ms : MeasurableSet S := by
    have eq : S = ⋂ N : ℕ, ⋃ d ≥ N, ⋃ g : Move,
        U g ×ˢ {y | Sends L c d y g} := by
      ext p
      simp only [S,mem_ofPred_eq,frequently_atTop,mem_iInter,mem_iUnion,mem_prod]
      constructor <;> intro k N <;> obtain ⟨d,hd,g,s,t⟩ := k N <;> exact ⟨d,hd,g,t,s⟩
    rw [eq]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun d =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun g =>
        (mu _).prod (sends_meas _ _ _ _)
  have left : Coupled.lhs e ν ms = ⊥ := h
  have right : Coupled.rhs e ν ms = ⊥ := by
    rw [← Coupled.step_read,left,BotHomClass.map_bot]
  have bad : ∀ᶠ x in residual (Point A), ∀ᵐ w ∂γ, ∀ᵐ y ∂ν,
      (Coupled.right (e := e) (x,w),y) ∉ S :=
    (event_le _ (hs := Coupled.mr e ms) (ht := MeasurableSet.empty)).mp right.le
  filter_upwards [bad] with x hx
  have meas : Measurable (fun p : Ω × (ι → Input) => (Coupled.right (e := e) (x,p.1),p.2)) :=
    ((Coupled.right_meas e).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  exact (Measure.ae_ae_comm (p := fun w y => (Coupled.right (e := e) (x,w),y) ∉ S)
    (meas ms.compl)).mp hx

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
