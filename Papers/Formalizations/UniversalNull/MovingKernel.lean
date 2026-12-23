import Formalizations.UniversalNull.JointKernel
import Formalizations.UniversalNull.CommonProductCharge

/-! The test set may itself be a random name depending on the base.
Only a countable determining family is synchronized. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory
open scoped ENNReal

variable {X B Ω : Type*} [MeasurableSpace X] [BooleanAlgebra B] [s : MeasurableSpace Ω]
    [CountablyGenerated Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : X → B → ℝ≥0∞} {e : Set Ω → B}

theorem Charge.cut_le {r : B → ℝ≥0∞} (h : Charge r) {a d : B}
    (eq : r (a ⊓ d) = r a) (b : B) : r (b ⊓ a) ≤ r (b ⊓ d) := by
  have split (v : B) : r v = r (v ⊓ d) + r (v ⊓ dᶜ) := by
    simpa only [sup_inf_inf_compl] using h.2.2 (v ⊓ d) (v ⊓ dᶜ)
      (disjoint_iff.mp (disjoint_compl_right.mono inf_le_right inf_le_right))
  have fin : r a ≠ ∞ := ((h.mono le_top).trans_lt (by rw [h.2.1]; exact ENNReal.one_lt_top)).ne
  have off : r (a ⊓ dᶜ) = 0 := by
    have e := split a
    rw [eq] at e
    exact (ENNReal.add_right_inj fin).mp (by rw [add_zero]; exact e.symm)
  have ez : r (b ⊓ a ⊓ dᶜ) = 0 :=
    bot_unique ((h.mono (inf_le_inf inf_le_right le_rfl)).trans_eq off)
  rw [split (b ⊓ a),ez,add_zero]
  exact h.mono (inf_le_inf inf_le_left le_rfl)

namespace JointMarginal
variable (H : JointMarginal q e μ) {L : Filter X} [CountableInterFilter L]

theorem moving (b d : B) (K : X → Set Ω) (mk : ∀ x, MeasurableSet (K x))
    (agree : ∀ J, MeasurableSet J → ∀ᶠ x in L, q x (d ⊓ e J) = μ (J ∩ K x)) :
    ∀ᶠ x in L, ∫⁻ w in K x, H.density b (x,w) ∂μ = q x (b ⊓ d) := by
  have eq := simultaneous_measures (L := L) (fun x => (H.slices x).sectionMeasure d)
    (fun x => μ.restrict (K x)) (by
      intro J mJ
      filter_upwards [agree J mJ] with x h
      rw [(H.slices x).section_apply _ mJ,Measure.restrict_apply mJ,h])
  filter_upwards [eq,agree univ MeasurableSet.univ] with x ex full
  let P := H.slices x
  have total : q x (e univ) = 1 := (P.law _ MeasurableSet.univ).trans measure_univ
  rw [P.charge.full_cut total,univ_inter] at full
  have hit : q x (d ⊓ e (K x)) = μ (K x) := by
    rw [← P.section_apply d (mk x)]
    change (H.slices x).sectionMeasure d (K x) = _
    rw [ex,Measure.restrict_apply (mk x),inter_self]
  rw [H.integral x b (mk x)]
  exact le_antisymm (P.charge.cut_le (by rw [inf_comm,hit,P.law _ (mk x)]) b)
    (P.charge.cut_le (hit.trans full.symm) b)

theorem constant (b : B) (r : X → ℝ≥0∞) (fin : ∀ x, r x ≠ ∞)
    (agree : ∀ J, MeasurableSet J → ∀ᶠ x in L, q x (b ⊓ e J) = r x * μ J) :
    ∀ᶠ x in L, ∀ᵐ w ∂μ, H.density b (x,w) = r x := by
  have eq := simultaneous_measures (L := L) (fun x => (H.slices x).sectionMeasure b)
    (fun x => (r x) • μ) (by
      intro J mJ
      filter_upwards [agree J mJ] with x h
      rw [(H.slices x).section_apply _ mJ,smul_apply,smul_eq_mul,h])
  filter_upwards [eq] with x ex
  apply (H.density_eq x b).trans
  unfold Marginal.read
  rw [ex]
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top μ μ (fin x),Measure.rnDeriv_self μ] with w h k
  simp [h,Pi.smul_apply,k,smul_eq_mul]

end JointMarginal

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
