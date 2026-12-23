import Formalizations.UniversalNull.DirectedChargeExtension
import Formalizations.UniversalNull.RandomState

/-! Disintegrate a joint charge without evaluating a Boolean name at
an arbitrary ultrafilter. Only the input marginal must be a measure. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open MeasureTheory Set Filter
open scoped ENNReal

variable {A B Ω : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [MeasurableSpace Ω]
    {γ : Measure Ω} [IsProbabilityMeasure γ] {p : B → ℝ≥0∞} {e : Set Ω → B}

structure Marginal (p : B → ℝ≥0∞) (e : Set Ω → B) (γ : Measure Ω) : Prop where
  charge : Charge p
  empty : e ∅ = ⊥
  mono : ∀ J K, MeasurableSet J → MeasurableSet K → J ⊆ K → e J ≤ e K
  union : ∀ J K, MeasurableSet J → MeasurableSet K → Disjoint J K → e (J ∪ K) = e J ⊔ e K
  disj : ∀ J K, MeasurableSet J → MeasurableSet K → Disjoint J K → Disjoint (e J) (e K)
  law : ∀ J, MeasurableSet J → p (e J) = γ J

namespace Marginal
variable (M : Marginal p e γ)
include M

omit [IsProbabilityMeasure γ] in
theorem partial_bound (b : B) (J : ℕ → Set Ω) (hj : ∀ i, MeasurableSet (J i))
    (dis : Pairwise (fun i j => Disjoint (J i) (J j))) :
    ∑' i, p (b ⊓ e (J i)) ≤ p (b ⊓ e (⋃ i, J i)) := by
  classical
  have eq (s : Finset ℕ) : ∑ i ∈ s, p (b ⊓ e (J i)) = p (b ⊓ e (⋃ i ∈ s, J i)) := by
    induction s using Finset.induction_on with
    | empty => simp [M.empty,M.charge.1]
    | @insert i s hi ih =>
      have hm : MeasurableSet (⋃ j ∈ s, J j) := MeasurableSet.biUnion s.countable_toSet (fun j _ => hj j)
      have hd : Disjoint (J i) (⋃ j ∈ s, J j) := by
        apply disjoint_left.mpr
        intro z a k
        obtain ⟨j,l⟩ := mem_iUnion.mp k
        obtain ⟨h,c⟩ := mem_iUnion.mp l
        exact disjoint_left.mp (dis (by rintro rfl; contradiction)) a c
      have h := M.disj _ _ (hj i) hm hd
      rw [Finset.sum_insert hi,ih,Finset.set_biUnion_insert,M.union _ _ (hj i) hm hd,inf_sup_left,
        M.charge.2.2 _ _ (disjoint_iff.mp (h.mono inf_le_right inf_le_right))]
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  rw [eq]
  apply M.charge.mono
  apply inf_le_inf le_rfl
  exact M.mono _ _ (MeasurableSet.biUnion s.countable_toSet (fun j _ => hj j))
    (MeasurableSet.iUnion hj) (iUnion₂_subset fun i _ => subset_iUnion J i)

omit [IsProbabilityMeasure γ] in
theorem split (b : B) {J : Set Ω} (hj : MeasurableSet J) :
    p (b ⊓ e J) + p (bᶜ ⊓ e J) = γ J := by
  have d : Disjoint (b ⊓ e J) (bᶜ ⊓ e J) := disjoint_compl_right.mono inf_le_left inf_le_left
  rw [← M.charge.2.2 _ _ (disjoint_iff.mp d),← inf_sup_right,sup_compl_eq_top,top_inf_eq,M.law J hj]

omit [IsProbabilityMeasure γ] in
theorem sigma_add (b : B) (J : ℕ → Set Ω) (hj : ∀ i, MeasurableSet (J i))
    (dis : Pairwise (fun i j => Disjoint (J i) (J j))) :
    p (b ⊓ e (⋃ i, J i)) = ∑' i, p (b ⊓ e (J i)) := by
  apply le_antisymm _ (M.partial_bound b J hj dis)
  by_contra! gt
  have hu := MeasurableSet.iUnion hj
  have fin : p (bᶜ ⊓ e (⋃ i, J i)) ≠ ∞ :=
    ((M.charge.mono le_top).trans_lt (by rw [M.charge.2.1]; exact ENNReal.one_lt_top)).ne
  have h := lt_of_le_of_lt (add_le_add le_rfl (M.partial_bound bᶜ J hj dis))
    (ENNReal.add_lt_add_right fin gt)
  rw [← tsum_add,M.split b hu] at h
  simp_rw [fun i => M.split b (hj i)] at h
  exact h.ne (measure_iUnion dis hj).symm

def sectionMeasure (b : B) : Measure Ω := Measure.ofMeasurable
  (fun J _ => p (b ⊓ e J)) (by simp [M.empty,M.charge.1]) (fun _ hj dis => M.sigma_add b _ hj dis)

theorem section_apply (b : B) {J : Set Ω} (hj : MeasurableSet J) :
    M.sectionMeasure b J = p (b ⊓ e J) := Measure.ofMeasurable_apply _ hj

theorem dominated (b : B) : M.sectionMeasure b ≤ γ := by
  apply Measure.le_iff.mpr
  intro J hj
  rw [M.section_apply _ hj,← M.law J hj]
  exact M.charge.mono inf_le_right

instance finite_section (b : B) : IsFiniteMeasure (M.sectionMeasure b) :=
  isFiniteMeasure_of_le _ (M.dominated b)

def read (b : B) := (M.sectionMeasure b).rnDeriv γ

theorem read_integral (b : B) {J : Set Ω} (hj : MeasurableSet J) :
    ∫⁻ w in J, M.read b w ∂γ = p (b ⊓ e J) :=
  (Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (M.dominated b)) hj).trans
    (M.section_apply b hj)

theorem read_le_one (b : B) : M.read b ≤ᵐ[γ] 1 :=
  Measure.rnDeriv_le_one_of_le (M.dominated b)

theorem read_one : M.read ⊤ =ᵐ[γ] 1 := by
  have h : M.sectionMeasure ⊤ = γ := by
    ext J hj
    rw [M.section_apply _ hj,top_inf_eq,M.law J hj]
  unfold read
  rw [h]
  exact Measure.rnDeriv_self γ

theorem read_congr {D : Type*} [BooleanAlgebra D] {r : D → ℝ≥0∞} {k : Set Ω → D}
    (N : Marginal r k γ) (b : B) (d : D)
    (h : ∀ J, MeasurableSet J → p (b ⊓ e J) = r (d ⊓ k J)) :
    M.read b =ᵐ[γ] N.read d := by
  have eq : M.sectionMeasure b = N.sectionMeasure d := by
    ext J hj
    rw [M.section_apply _ hj,N.section_apply _ hj,h J hj]
  unfold read
  rw [eq]

theorem read_add (b c : B) (d : b ⊓ c = ⊥) :
    M.read (b ⊔ c) =ᵐ[γ] M.read b + M.read c := by
  have h : M.sectionMeasure (b ⊔ c) = M.sectionMeasure b + M.sectionMeasure c := by
    ext J hj
    rw [add_apply,M.section_apply _ hj,M.section_apply _ hj,M.section_apply _ hj,inf_sup_right]
    exact M.charge.2.2 _ _ (disjoint_iff.mp ((disjoint_iff.mpr d).mono inf_le_left inf_le_left))
  unfold read
  rw [h]
  exact Measure.rnDeriv_add _ _ _

theorem read_old {q : A → ℝ≥0∞} (hq : Charge q) (i : BoundedLatticeHom A B)
    (ind : ∀ a J, MeasurableSet J → p (i a ⊓ e J) = q a * γ J) (a : A) :
    M.read (i a) =ᵐ[γ] fun _ => q a := by
  have h : M.sectionMeasure (i a) = (q a) • γ := by
    ext J hj
    rw [M.section_apply _ hj,smul_apply,smul_eq_mul,ind a J hj]
  have fin : q a ≠ ∞ := ((hq.mono (le_top (a := a))).trans_lt
    (by rw [hq.2.1]; exact ENNReal.one_lt_top)).ne
  unfold read
  rw [h]
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top γ γ fin,Measure.rnDeriv_self γ] with w h k
  simp [h,Pi.smul_apply,k,smul_eq_mul]

end Marginal

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
