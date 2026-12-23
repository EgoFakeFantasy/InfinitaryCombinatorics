import Formalizations.UniversalNull.IteratedRandom
import Formalizations.UniversalNull.CoupledValues
import Formalizations.UniversalNull.BoundedDensity

/-! The same iterated-to-product isomorphism preserves the section
integrals for each event, then for every bounded continuous name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace MassOp

variable {Γ Ω : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [CountablyGenerated Γ] [CountablyGenerated Ω] (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Type u) [CompleteBooleanAlgebra M]

omit [CountablyGenerated Γ] [CountablyGenerated Ω] in
theorem product_fibre {X : Type*} [MeasurableSpace X] {S : Set ((X × Γ) × Ω)}
    (ms : MeasurableSet S) (J : Set Γ) (H : Set Ω) (x : X) :
    (γ.prod μ) ((J ×ˢ H) ∩ fibre (assoc.symm ⁻¹' S) x) =
      ∫⁻ w in J, μ (H ∩ fibre S (x,w)) ∂γ := by
  have mf : MeasurableSet (fibre (assoc.symm ⁻¹' S) x) :=
    measurable_prodMk_left (assoc.symm.measurable ms)
  rw [inter_comm,← Measure.restrict_apply mf,← Measure.prod_restrict,Measure.prod_apply mf]
  apply lintegral_congr
  intro w
  have mm : MeasurableSet (fibre S (x,w)) := measurable_prodMk_left ms
  change μ.restrict H (fibre S (x,w)) = _
  rw [Measure.restrict_apply mm,inter_comm]

omit [CountablyGenerated Γ] [CountablyGenerated Ω] [IsProbabilityMeasure γ] in
theorem associate_inv {X : Type*} [MeasurableSpace X] (L : Filter X)
    {S : Set ((X × Γ) × Ω)} (ms : MeasurableSet S) :
    (associate L γ μ).symm (event _ S ms) =
      event _ _ (assoc.symm.measurable ms) := by
  apply (associate L γ μ).injective
  rw [OrderIso.apply_symm_apply,associate_event]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun x => by
    change (x ∈ S) = (assoc.symm (assoc x) ∈ S)
    rw [MeasurableEquiv.symm_apply_apply]

def integrate (γ : Measure Γ) [IsProbabilityMeasure γ] (M : Type u)
    [CompleteBooleanAlgebra M] (J : Set Γ) :=
  restrictOp (present γ M) (distribution γ M) J

theorem integrate_trace (J : Set Γ) (v : Extension γ M) :
    (integrate γ M J).run (bit (traceSet v)) =
      fun x => (distribution γ M).p x (test γ M J ⊓ present γ M v) :=
  restrict_trace _ _ J v

theorem integrate_cont (J : Set Γ) (f : Point (Extension γ M) → ℝ≥0∞) :
    Continuous ((integrate γ M J).run f) := restrict_cont _ _ _ _

set_option maxHeartbeats 720000 in
theorem flatten_trace {J : Set Γ} (mJ : MeasurableSet J) {H : Set Ω} (mH : MeasurableSet H)
    (v : Extension μ (Extension γ M)) :
    (integrate γ M J).run ((integrate μ (Extension γ M) H).run (bit (traceSet v))) =
      (integrate (γ.prod μ) M (J ×ˢ H)).run (bit (traceSet (flatten γ μ M v))) := by
  let W := Extension γ M
  let P := distribution γ M
  let Q := distribution μ W
  let R := distribution (γ.prod μ) M
  let j := pairBase γ M
  obtain ⟨S,m,l,r⟩ := flatten_pair γ μ M v
  obtain ⟨U⟩ := reading_exists (down (present γ M))
  obtain ⟨V⟩ := reading_exists (truthInv W)
  obtain ⟨T⟩ := reading_exists (truthInv M)
  let F := fun y => μ (H ∩ fibre (Coupled.l j ⁻¹' S) y)
  let G := fun y => μ (H ∩ fibre (Coupled.r j ⁻¹' S) y)
  have mg : Measurable G := measurable_measure_prodMk_left (ν := μ)
    ((measurable_snd mH).inter (Coupled.mr j m))
  have transported : V.value F = U.value G :=
    U.transport (present γ M) (present γ M).symm_apply_apply V
      (fun _ mD => Coupled.mass j μ m mH mD)
  have left : V.value F = fun y => Q.p y (test μ W H ⊓ present μ _ v) := by
    apply V.represent (Q.cont _)
    rw [← l,test_eq _ _ mH]
    exact Q.mass _ ((measurable_snd mH).inter (Coupled.ml j m))
  have right : present (γ.prod μ) M (flatten γ μ M v) =
      event _ _ (assoc.symm.measurable (Coupled.mr j m)) := by
    rw [← associate_inv γ μ (residual (Point M)) (Coupled.mr j m)]
    exact ((associate _ _ _).symm_apply_eq.mpr r).symm
  rw [integrate_trace,integrate_trace,← left,transported]
  unfold integrate
  rw [restrict_reading _ _ U T mJ mg ENNReal.one_ne_top (fun _ => prob_le_one)]
  apply T.represent (R.cont _)
  rw [right,test_eq _ _ (mJ.prod mH)]
  filter_upwards [R.mass _ ((measurable_snd (mJ.prod mH)).inter
    (assoc.symm.measurable (Coupled.mr j m)))] with x hx
  exact hx.trans (product_fibre γ μ (Coupled.mr j m) J H x)

theorem flatten_integral {J : Set Γ} (mJ : MeasurableSet J) {H : Set Ω} (mH : MeasurableSet H)
    {f : Point (Extension μ (Extension γ M)) → ℝ≥0∞} (cf : Continuous f)
    {b : ℝ≥0∞} (nb : b ≠ ∞) (bd : ∀ x, f x ≤ b) :
    (integrate γ M J).run ((integrate μ (Extension γ M) H).run f) =
      (integrate (γ.prod μ) M (J ×ˢ H)).run
        ((along (show BoundedLatticeHom (Extension μ (Extension γ M)) (Extension (γ.prod μ) M) from flatten γ μ M)).run f) := by
  let i : BoundedLatticeHom (Extension μ (Extension γ M)) (Extension (γ.prod μ) M) := flatten γ μ M
  apply ((integrate γ M J).comp (integrate μ (Extension γ M) H)).stone
    ((integrate (γ.prod μ) M (J ×ˢ H)).comp (along i)) _ cf nb bd
  intro v
  change _ = (integrate (γ.prod μ) M (J ×ˢ H)).run ((along i).run (bit (traceSet v)))
  rw [along_bit]
  exact flatten_trace γ μ M mJ mH v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
