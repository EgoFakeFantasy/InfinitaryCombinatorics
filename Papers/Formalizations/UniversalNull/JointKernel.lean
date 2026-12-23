import Formalizations.UniversalNull.ChargeDisintegration
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.SetAlgebra

/-! Radon--Nikodym derivatives with a Borel parameter. The old charge
is only finitely additive. Countable additivity is needed on the
input marginal, where domination gives it. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped ENNReal

variable {X B Ω : Type*} [MeasurableSpace X] [BooleanAlgebra B] [s : MeasurableSpace Ω]
    [CountablyGenerated Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : X → B → ℝ≥0∞} {e : Set Ω → B}

omit [MeasurableSpace X] in
theorem simultaneous_measures {L : Filter X} [CountableInterFilter L]
    (ν η : X → Measure Ω) [∀ x, IsFiniteMeasure (ν x)]
    (eq : ∀ J, MeasurableSet J → ∀ᶠ x in L, ν x J = η x J) :
    ∀ᶠ x in L, ν x = η x := by
  let C := generateSetAlgebra (countableGeneratingSet Ω)
  have alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have gen : s = generateFrom C :=
    (generateFrom_countableGeneratingSet (α := Ω)).symm.trans generateFrom_generateSetAlgebra_eq.symm
  have cnt : C.Countable := countable_generateSetAlgebra (countable_countableGeneratingSet (α := Ω))
  let : Countable C := cnt.to_subtype
  have test (c : C) : ∀ᶠ x in L, ν x c.val = η x c.val :=
    eq _ (gen.ge _ (measurableSet_generateFrom c.property))
  filter_upwards [eventually_countable_forall.mpr test] with x hx
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) gen
    (fun _ a _ b _ => alg.inter_mem a b) (by ext t; exact ⟨fun _ => trivial,fun h => mem_iUnion.mpr ⟨0,h⟩⟩) (fun _ => alg.univ_mem)
    (fun _ => measure_ne_top _ _) fun J h => hx ⟨J,h⟩

structure JointMarginal (q : X → B → ℝ≥0∞) (e : Set Ω → B) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : Prop where
  slices : ∀ x, Marginal (q x) e μ
  meas : ∀ b, Measurable (fun x => q x b)

namespace JointMarginal
variable (H : JointMarginal q e μ)

omit [CountablyGenerated Ω] in
def kernel (b : B) : Kernel X Ω where
  toFun x := (H.slices x).sectionMeasure b
  measurable' := Measure.measurable_of_measurable_coe _ fun J mJ => by
    simp_rw [fun x => (H.slices x).section_apply b mJ]
    exact H.meas _

instance finite (b : B) : IsFiniteKernel (H.kernel b) where
  exists_univ_le := ⟨1,ENNReal.one_lt_top,fun x =>
    (show (H.slices x).sectionMeasure b univ ≤ μ univ from (H.slices x).dominated b univ).trans_eq
      measure_univ⟩

def density (b : B) (p : X × Ω) : ℝ≥0∞ :=
  (H.kernel b).rnDeriv (Kernel.const X μ) p.1 p.2

theorem measurable (b : B) : Measurable (H.density b) :=
  Kernel.measurable_rnDeriv _ _

theorem density_eq (x : X) (b : B) :
    (fun w => H.density b (x,w)) =ᵐ[μ] (H.slices x).read b :=
  Kernel.rnDeriv_eq_rnDeriv_measure (κ := H.kernel b) (η := Kernel.const X μ) (a := x)

theorem integral (x : X) (b : B) {J : Set Ω} (mJ : MeasurableSet J) :
    ∫⁻ w in J, H.density b (x,w) ∂μ = q x (b ⊓ e J) :=
  (lintegral_congr_ae (ae_restrict_of_ae (H.density_eq x b))).trans
    ((H.slices x).read_integral b mJ)

theorem normalized (x : X) : ∀ᵐ w ∂μ, H.density ⊤ (x,w) = 1 :=
  (H.density_eq x _).trans (H.slices x).read_one

theorem add (b c : B) (d : b ⊓ c = ⊥) (x : X) :
    ∀ᵐ w ∂μ, H.density (b ⊔ c) (x,w) = H.density b (x,w) + H.density c (x,w) := by
  filter_upwards [H.density_eq x (b ⊔ c),H.density_eq x b,H.density_eq x c,
    (H.slices x).read_add b c d] with w eu eb ec ea
  exact eu.trans (ea.trans (congrArg₂ (· + ·) eb.symm ec.symm))

theorem zero (x : X) : ∀ᵐ w ∂μ, H.density ⊥ (x,w) = 0 := by
  filter_upwards [H.normalized x,H.add ⊤ ⊥ (inf_bot_eq _) x] with w hw e
  rw [sup_bot_eq,hw] at e
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero]; exact e.symm)

end JointMarginal


end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
