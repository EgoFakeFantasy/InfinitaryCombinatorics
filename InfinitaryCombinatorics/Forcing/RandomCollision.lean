import InfinitaryCombinatorics.Forcing.RandomTrials

/-! For a name for a finite set, bound the probability that any of
its entries indexes a successful trial. Independence holds off the
countable support of the partition, despite the set itself being new. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

theorem value_inter {X : Type} [MeasurableSpace X] {μ : Measure X}
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    value μ (s ∩ t) = value μ s ⊓ value μ t := by
  have m (b : Bool) : MeasurableSet (cond b sᶜ tᶜ) := by
    cases b
    · exact ht.compl
    exact hs.compl
  apply compl_injective
  rw [← value_compl (hs.inter ht),compl_inter,union_eq_iUnion,value_union m,
    iSup_bool_eq]
  exact (congrArg₂ (· ⊔ ·) (value_compl (μ := μ) hs) (value_compl (μ := μ) ht)).trans
    compl_inf.symm

theorem fresh_event {i : I} {s t : Set (Sample I)}
    (hs : MeasurableSet[⨆ j ∈ ({i} : Set I)ᶜ, coord j] s)
    (ht : MeasurableSet[coord i] t) : prob I (s ∩ t) = prob I s * prob I t := by
  have ind : iIndep (coord (I := I)) (prob I) :=
    iIndepFun_infinitePi (P := fun _ : I => law) (X := fun _ => id) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint coord_le ind (disjoint_compl_left (a := ({i} : Set I)))
  have sub : coord i ≤ ⨆ j ∈ ({i} : Set I), coord j :=
    le_iSup_of_le i (le_iSup_of_le (mem_singleton _) le_rfl)
  exact (h.indepSet_of_measurableSet hs (sub t ht)).measure_inter_eq_mul

theorem trial_union (i : I) (r h : ℕ) (F : Finset ℕ) (l : F.card ≤ h) :
    prob I (⋃ k ∈ F, success i r k) ≤ (h : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (r+1) := by
  refine (measure_biUnion_finset_le F (success i r)).trans ?_
  simp only [success_prob,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr l) _

theorem collision {D : Type} [Countable D] (v : D → Algebra I)
    (dis : ∀ a b, a ≠ b → v a ⊓ v b = ⊥)
    {h : ℕ} (F : D → Finset ℕ) (width : ∀ d, (F d).card ≤ h) (r : ℕ) :
    ∃ S : Set I, S.Countable ∧ ∀ i ∉ S,
      ∃ U, MeasurableSet U ∧ prob I U ≤ (h : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (r+1) ∧
        ∀ d k, k ∈ F d → v d ⊓ value (prob I) (success i r k) ≤ value (prob I) U := by
  choose a m eq using fun d => representative (v d)
  choose T c ht using fun d => countable_support (m := coord) (m d)
  refine ⟨⋃ d, T d,countable_iUnion c,fun i hi => ?_⟩
  let E (d) := ⋃ k ∈ F d, success i r k
  have me (d) : MeasurableSet[coord i] (E d) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => success_meas i r k
  let u d := a d ∩ E d
  have mu (d) : MeasurableSet (u d) := (m d).inter (coord_le i _ (me d))
  have total : (∑' d, prob I (a d)) ≤ 1 := by
    have separate : Pairwise fun x y => AEDisjoint (prob I) (a x) (a y) := by
      intro x y ne
      apply (value_bot ((m x).inter (m y))).mp
      exact bot_unique ((le_inf ((value_mono inter_subset_left).trans_eq (eq x))
        ((value_mono inter_subset_right).trans_eq (eq y))).trans_eq (dis x y ne))
    rw [← measure_iUnion₀ separate (fun d => (m d).nullMeasurableSet)]
    exact prob_le_one
  let δ := (h : ℝ≥0∞) * (1/2 : ℝ≥0∞) ^ (r+1)
  have bound (d) : prob I (u d) ≤ prob I (a d) * δ := by
    unfold u
    rw [fresh_event (ht d i (fun e => hi (mem_iUnion.mpr ⟨d,e⟩))) (me d)]
    exact mul_le_mul_right (trial_union i r h (F d) (width d)) _
  refine ⟨_,MeasurableSet.iUnion mu,(measure_iUnion_le u).trans
    ((ENNReal.tsum_le_tsum bound).trans ?_),fun d k hk => ?_⟩
  · rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left total δ).trans_eq (one_mul _)
  rw [← eq d]
  rw [← value_inter (m d) (coord_le i _ (success_meas i r k))]
  exact value_mono fun _ hx => mem_iUnion.mpr ⟨d,hx.1,mem_iUnion₂.mpr ⟨k,hk,hx.2⟩⟩

end Random.Product

end InfinitaryCombinatorics.Forcing
