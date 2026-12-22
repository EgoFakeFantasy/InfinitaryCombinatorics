import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The analytic step in random extension of states. Equalities are
almost everywhere for each algebraic identity separately. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomExtension
open MeasureTheory Set Filter ENNReal
open scoped Topology
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {C : Set (Set Ω)}
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem extend_content (ring : IsSetRing C) (gen : mΩ = MeasurableSpace.generateFrom C)
    (m : AddContent ℝ≥0∞ C) (dom : ∀ J ∈ C, m J ≤ μ J) :
    ∃ ν : Measure Ω, ∀ J ∈ C, ν J = m J := by
  have finite J (hJ : J ∈ C) : m J ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt (dom J hJ) (measure_lt_top μ J))
  have sub : m.IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum ring
    apply addContent_iUnion_eq_sum_of_tendsto_zero ring m finite
    intro s hs anti empty
    have measurable n : MeasurableSet (s n) := by
      rw [gen]
      exact MeasurableSpace.measurableSet_generateFrom (hs n)
    have lim := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun n => (measurable n).nullMeasurableSet) anti ⟨0, measure_ne_top μ _⟩
    rw [empty, measure_empty] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => bot_le) (fun n => dom (s n) (hs n))
  exact ⟨m.measure ring.isSetSemiring gen.le sub,
    fun _ h => m.measure_eq ring.isSetSemiring gen sub h⟩

/-- Input m v J is the old state's value on the section integral over J.
The generating ring contains the whole space, including all keys. -/
theorem extend_state [BooleanAlgebra E]
    (ring : IsSetRing C) (full : univ ∈ C) (gen : mΩ = MeasurableSpace.generateFrom C)
    (m : E → AddContent ℝ≥0∞ C)
    (unit : ∀ J ∈ C, m ⊤ J = μ J)
    (empty : ∀ J ∈ C, m ⊥ J = 0)
    (add : ∀ v w, Disjoint v w → ∀ J ∈ C, m (v ⊔ w) J = m v J + m w J) :
    ∃ f : E → Ω → ℝ≥0∞, (∀ v, Measurable (f v)) ∧
      (∀ v, f v ≤ᵐ[μ] 1) ∧ f ⊥ =ᵐ[μ] 0 ∧ f ⊤ =ᵐ[μ] 1 ∧
      (∀ v w, Disjoint v w → f (v ⊔ w) =ᵐ[μ] f v + f w) ∧
      (∀ v J, J ∈ C → (∫⁻ x in J, f v x ∂μ) = m v J) ∧
      ∀ v (r : ℝ≥0∞), r ≠ ∞ → (∀ J ∈ C, m v J = r * μ J) →
        f v =ᵐ[μ] fun _ => r := by
  have dom v J (hJ : J ∈ C) : m v J ≤ μ J := by
    have eq := add v vᶜ disjoint_compl_right J hJ
    rw [sup_compl_eq_top, unit J hJ] at eq
    exact le_trans le_self_add (le_of_eq eq.symm)
  choose ν law using fun v => extend_content μ ring gen (m v) (dom v)
  have ext (v : E) (ρ : Measure Ω) (eq : ∀ J ∈ C, ρ J = m v J) : ν v = ρ := by
    apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) gen ring.isSetSemiring.isPiSystem
    · exact Set.Subset.antisymm (Set.subset_univ _)
        (Set.subset_iUnion (fun _ : ℕ => (univ : Set Ω)) 0)
    · exact fun _ => full
    · intro _
      rw [law v univ full]
      exact ne_of_lt (lt_of_le_of_lt (dom v _ full) (measure_lt_top μ _))
    exact fun J hJ => (law v J hJ).trans (eq J hJ).symm
  have norm : ν ⊤ = μ := ext ⊤ μ (fun J hJ => (unit J hJ).symm)
  have zero : ν ⊥ = 0 := ext ⊥ 0 (fun J hJ => by rw [empty J hJ]; rfl)
  have sum v w (h : Disjoint v w) : ν (v ⊔ w) = ν v + ν w := by
    apply ext
    intro J hJ
    change ν v J + ν w J = _
    rw [law v J hJ, law w J hJ, add v w h J hJ]
  have le v : ν v ≤ μ := by
    have eq := sum v vᶜ disjoint_compl_right
    rw [sup_compl_eq_top,norm] at eq
    exact le_trans (Measure.le_add_right (le_refl _)) (le_of_eq eq.symm)
  let fin (v : E) : IsFiniteMeasure (ν v) := isFiniteMeasure_of_le μ (le v)
  refine ⟨fun v => (ν v).rnDeriv μ,fun v => Measure.measurable_rnDeriv _ _,
    fun v => Measure.rnDeriv_le_one_of_le (le v),?_,?_,?_,?_,?_⟩
  · dsimp only
    rw [zero]
    exact Measure.rnDeriv_zero μ
  · dsimp only
    rw [norm]
    exact Measure.rnDeriv_self μ
  · intro v w h
    dsimp only
    rw [sum v w h]
    exact Measure.rnDeriv_add (ν v) (ν w) μ
  · intro v J hJ
    exact (Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le (le v)) J).trans
      (law v J hJ)
  intro v r hr old
  have eq : ν v = r • μ := ext v _ (fun J hJ => (old J hJ).symm)
  dsimp only
  rw [eq]
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top μ μ hr, Measure.rnDeriv_self μ] with x hx h
  simp [hx,h]

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomExtension
