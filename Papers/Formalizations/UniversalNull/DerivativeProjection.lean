import Formalizations.UniversalNull.RandomMixture

/-! Positivity of the joint derivative computes the projection to the
old random step, tested against every joint event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem zero_iff {B : Type*} [BooleanAlgebra B] {r : B → M} {z : Point M → B → ℝ≥0∞}
    (h : StrictName r z) (g : BoundedLatticeHom M B) (adj : GaloisConnection r g) (b : B) :
    (∀ᶠ x in residual (Point M), z x b = 0) ↔ b = ⊥ := by
  constructor
  · intro zero
    apply bot_unique
    rw [← BotHomClass.map_bot g,← adj,← trace_residual_le]
    filter_upwards [zero,h.support b] with x e hx
    exact fun k => ((hx.mpr k).ne' e).elim
  rintro rfl
  exact Eventually.of_forall fun x => (h.charge x).1

omit [IsProbabilityMeasure μ] in
theorem positive_inter {f : Point M × Ω → ℝ≥0∞} (mf : Measurable f)
    {E : Set (Point M × Ω)} (m : MeasurableSet E) :
    event (order μ M) {p | 0 < f p} (measurableSet_lt measurable_const mf) ⊓
      event _ E m = ⊥ ↔
      ∀ᶠ x in residual (Point M), ∫⁻ w in fibre E x, f (x,w) ∂μ = 0 := by
  rw [← le_bot_iff]
  let s := {p | 0 < f p}
  have ms : MeasurableSet s := measurableSet_lt measurable_const mf
  change event (order μ M) (s ∩ E) (ms.inter m) ≤ event _ _ MeasurableSet.empty ↔ _
  rw [event_le,eventually_curry_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  have mm : Measurable (fun w => f (x,w)) := mf.comp measurable_prodMk_left
  rw [lintegral_eq_zero_iff mm,Filter.EventuallyEq,
    ae_restrict_iff' (show MeasurableSet (fibre E x) from m.preimage measurable_prodMk_left)]
  apply eventually_congr
  apply Eventually.of_forall
  intro w
  change (0 < f (x,w) ∧ (x,w) ∈ E → False) ↔ ((x,w) ∈ E → f (x,w) = 0)
  exact ⟨fun h k => nonpos_iff_eq_zero.mp (not_lt.mp fun l => h ⟨l,k⟩),
    fun h k => k.1.ne' (h k.2)⟩

variable {i : CompleteLatticeHom M A} {p : Point M → A → ℝ≥0∞}
    (I : NameIntegral p) (Q : Law μ A)

variable [MeasurableSpace.CountablyGenerated Ω]

def projection (b : Rand μ A) : Rand μ M :=
  event _ {z | 0 < (mix_marginal I Q).density b z}
    (measurableSet_lt measurable_const ((mix_marginal I Q).measurable b))

theorem projection_zero (P : Law μ M) (h : StrictName (project i) p)
    (b : Rand μ A) (d : Rand μ M) :
    projection I Q b ⊓ d = ⊥ ↔ b ⊓ lift μ i d = ⊥ := by
  obtain ⟨E,m,rfl⟩ := event_rep _ d
  have adj : GaloisConnection (fun y => project i (Q.proj y))
      ((base μ A).comp i.toBoundedLatticeHom) :=
    fun y t => (project_le i).trans (Q.adj y (i t))
  unfold projection
  rw [positive_inter ((mix_marginal I Q).measurable b) m,
    ← zero_iff (mix_strict I Q h) _ adj]
  exact eventually_congr ((mix_moving I Q P h b E m).mono fun _ e => by rw [e])

theorem projection_adj (P : Law μ M) (h : StrictName (project i) p) :
    GaloisConnection (projection I Q) (lift μ i) := by
  intro b d
  rw [← disjoint_compl_right_iff,← disjoint_compl_right_iff,
    disjoint_iff,disjoint_iff,← map_compl',projection_zero I Q P h]


theorem projection_base (h : StrictName (project i) p) (a : A) :
    projection I Q (base μ A a) = base μ M (project i a) := by
  have e : ∀ᶠ x in residual (Point M), ∀ᵐ w ∂μ,
      0 < (mix_marginal I Q).density (base μ A a) (x,w) ↔ x (project i a) := by
    filter_upwards [mix_constant I Q h a,h.support a] with x eq hx
    filter_upwards [eq] with w hw
    rw [hw,hx]
  exact le_antisymm (eventually_curry_iff.mpr (e.mono fun _ k => k.mono fun _ l => l.mp))
    (eventually_curry_iff.mpr (e.mono fun _ k => k.mono fun _ l => l.mpr))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
