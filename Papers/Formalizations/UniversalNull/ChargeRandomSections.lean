import Formalizations.UniversalNull.ChargeIntegral
import Formalizations.UniversalNull.RandomState

/-! Use one integral of the original charge for the entire family of
random sections. Almost-everywhere statements are made per old instance. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open MeasureTheory Set Filter RandomState
open scoped ENNReal Classical

variable {A B Ω : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ]

theorem Charge.lift_sections {p : A → ℝ≥0∞} (hp : Charge p)
    (i : BoundedLatticeHom A B) (K : B → Point A → Set Ω)
    (me : ∀ b x, MeasurableSet (K b x))
    (old : ∀ a x, K (i a) x =ᵐ[γ] (if x ∈ traceSet a then univ else ∅))
    (join : ∀ b c, b ⊓ c = ⊥ → ∀ x, K (b ⊔ c) x =ᵐ[γ] K b x ∪ K c x)
    (dis : ∀ b c, b ⊓ c = ⊥ → ∀ x, AEDisjoint γ (K b x) (K c x)) :
    ∃ (σ : Integral A) (q : B → Ω → ℝ≥0∞),
      (∀ a, σ ((traceSet a).indicator (fun _ => 1)) = p a) ∧
      (∀ b, Measurable (q b) ∧ ∀ᵐ w ∂γ, q b w ≤ 1) ∧
      (∀ a, q (i a) =ᵐ[γ] fun _ => p a) ∧
      (∀ b c, b ⊓ c = ⊥ → q (b ⊔ c) =ᵐ[γ] q b + q c) ∧
      (∀ b J, MeasurableSet J → ∫⁻ w in J, q b w ∂γ = σ (fun x => γ (J ∩ K b x))) ∧
      ∀ b a ε, ε ≠ ∞ → 0 < ε → 0 < p a →
        (∀ x ∈ traceSet a, ε ≤ γ (K b x)) → 0 < γ {w | 0 < q b w} := by
  obtain ⟨σ,unit,hom,read⟩ := hp.integral
  let q := fun b => lift σ γ unit (K b) (me b)
  refine ⟨σ,q,read,fun b => ⟨Measure.measurable_rnDeriv _ _,lift_le_one _ _ _ _ _⟩,
    ?_,?_,fun b _ h => lift_integral _ _ _ _ _ h,?_⟩
  · intro a
    have k := lift_old σ γ unit (traceSet a) hom
    rw [read] at k
    unfold q
    rw [lift_congr σ γ unit (me (i a)) (fun x => by split <;> simp) (old a)]
    exact k
  · intro b c h
    have eq : averaged σ γ unit (K (b ⊔ c)) (me _) =
        averaged σ γ unit (K b) (me b) + averaged σ γ unit (K c) (me c) := by
      ext J hj
      rw [add_apply,averaged_apply _ _ _ _ _ hj,averaged_apply _ _ _ _ _ hj,
        averaged_apply _ _ _ _ _ hj]
      unfold value
      rw [← map_add]
      apply congrArg σ
      funext x
      have rel : J ∩ K (b ⊔ c) x =ᵐ[γ] J ∩ (K b x ∪ K c x) :=
        eventuallyEqSet_iff.mpr ((eventuallyEqSet_iff.mp (join b c h x)).mono fun _ e =>
          and_congr Iff.rfl e)
      rw [measure_congr rel,inter_union_distrib_left]
      exact measure_union₀ (hj.inter (me c x)).nullMeasurableSet
        ((dis b c h x).mono inter_subset_right inter_subset_right)
    unfold q lift
    rw [eq]
    exact Measure.rnDeriv_add _ _ _
  intro b a ε fin gt pos high
  apply lift_positive σ γ unit (me b) (traceSet a) _ high
  have eq : (traceSet a).indicator (fun _ => ε) =
      fun x => ε * (traceSet a).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    by_cases e : x ∈ traceSet a <;> simp [e]
  rw [eq,hom ε fin,read]
  exact ENNReal.mul_pos_iff.mpr ⟨gt,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
