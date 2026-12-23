import Formalizations.UniversalNull.CoupledValues
import Formalizations.UniversalNull.RandomIntegrals
import Formalizations.UniversalNull.JointKernel

/-! A bounded real name in the random extension is determined by its
integrals on fixed input tests. No simultaneous exceptional set over
all old Borel sets is assumed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MassOp

variable {M W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : W ≃o Rand μ M) (Q : Law μ M)

variable [MeasurableSpace.CountablyGenerated Ω]

theorem section_unique {X : Type*} [MeasurableSpace X] {L : Filter X} [CountableInterFilter L]
    {F G : X × Ω → ℝ≥0∞} (m : Measurable F) (n : Measurable G)
    {b : ℝ≥0∞} (nb : b ≠ ∞) (bd : ∀ x, F x ≤ b)
    (tests : ∀ J, MeasurableSet J → ∀ᶠ x in L,
      ∫⁻ w in J, F (x,w) ∂μ = ∫⁻ w in J, G (x,w) ∂μ) :
    F =ᶠ[L.curry (ae μ)] G := by
  let ν := fun x => μ.withDensity (fun w => F (x,w))
  let η := fun x => μ.withDensity (fun w => G (x,w))
  have fin (x) : IsFiniteMeasure (ν x) := by
    apply isFiniteMeasure_withDensity
    have le : (∫⁻ w, F (x,w) ∂μ) ≤ ∫⁻ _ : Ω, b ∂μ := lintegral_mono fun _ => bd _
    rw [lintegral_const,measure_univ,mul_one] at le
    exact ne_top_of_le_ne_top nb le
  have eq := simultaneous_measures (L := L) ν η (by
    intro J mJ
    filter_upwards [tests J mJ] with x hx
    exact (withDensity_apply _ mJ).trans (hx.trans (withDensity_apply _ mJ).symm))
  apply eventually_curry_iff.mpr
  filter_upwards [eq] with x hx
  exact (withDensity_eq_iff_of_sigmaFinite (m.comp measurable_prodMk_left).aemeasurable
    (n.comp measurable_prodMk_left).aemeasurable).mp hx

theorem restrict_unique {f g : Point W → ℝ≥0∞} (cf : Continuous f) (cg : Continuous g)
    {b : ℝ≥0∞} (nb : b ≠ ∞) (bf : ∀ x, f x ≤ b) (bg : ∀ x, g x ≤ b)
    (tests : ∀ J, MeasurableSet J → (restrictOp e Q J).run f = (restrictOp e Q J).run g) :
    f = g := by
  obtain ⟨U⟩ := reading_exists (down e)
  obtain ⟨V⟩ := reading_exists (truthInv M)
  have inv : ∀ a, down e (e a) = a := e.symm_apply_apply
  obtain ⟨F,m,bF,rfl⟩ := U.lift_cont e inv cf bf
  obtain ⟨G,n,bG,rfl⟩ := U.lift_cont e inv cg bg
  apply U.congr
  apply section_unique m n nb bF
  intro J mJ
  have eq := tests J mJ
  rw [restrict_reading _ _ U V mJ m nb bF,restrict_reading _ _ U V mJ n nb bG] at eq
  exact V.reflect (stoneTruth M) (fun _ => (stoneTruth M).symm_apply_apply _)
    (m.lintegral_prod_right' (ν := μ.restrict J))
    (n.lintegral_prod_right' (ν := μ.restrict J)) eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
