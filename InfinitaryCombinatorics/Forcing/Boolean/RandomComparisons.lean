import InfinitaryCombinatorics.Forcing.Boolean.Comparisons
import InfinitaryCombinatorics.Forcing.RandomReal

/-! One random completion supports all of the indicated comparisons.
No size bound is needed until the continuum upper bound is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants MeasureTheory

theorem insert_top {T : YesMetaZFC.SetTheory.Theory} {s : Sentence}
    (h : sentence B s = ⊤) (ht : ∀ t, T t → sentence B t = ⊤) :
    ∀ t, YesMetaZFC.SetTheory.Theory.insert s T t → sentence B t = ⊤ := by
  rintro t (rfl | h')
  · exact h
  · exact ht t h'

def groundBD : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert (compareB boundingNumber)
    (YesMetaZFC.SetTheory.Theory.insert (compareBD boundingNumber dominatingNumber) ZFC)

def groundBDC : YesMetaZFC.SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert (compareDC dominatingNumber 𝔠) groundBD

theorem groundBD_top (cc : ChainCondition ℵ₁ B)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) boundingNumber)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) dominatingNumber) :
    ∀ t, groundBD t → sentence B t = ⊤ :=
  insert_top (compareB_top (aleph_one_le_iff.mpr aleph0_lt_boundingNumber) cc b)
    (insert_top (compareBD_top bounding_le_dominating b d) (zfc_top B))

/-- Count all local readings for the upper bound, and use distinct
checked reals for the reverse inequality, even if ground 𝔡 < 𝔠. -/
theorem small_ccc_continuum {P : Type} [Preorder P] (cc : CCC P) (size : #P ≤ 𝔠) :
    LongContinuumValue (Completion P) 𝔠 := by
  obtain ⟨_,dis,cover⟩ := cc.properOnClub.continuum size
  have card : #(ℕ → ℕ) = 𝔠 := by rw [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType 𝔠).trans card.symm)
  exact ⟨fun _ lt _ hv => cc.completion.noCollapse isRegular_aleph_one
      (aleph_one_le_iff.mpr lt) (mk_nat.trans_lt lt) hv,
    fun _ _ le lt _ hv => cc.completion.noCollapse isRegular_aleph_one
      (aleph_one_le_continuum.trans le) lt hv,
    ⟨fun i => checkName _ (e i),fun _ => check_partition _,
      fun _ _ lt => dis _ _ (e.injective.ne lt.ne')⟩,cover⟩

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]

theorem random_bd_top :
    ∀ t, groundBD t → sentence (Completion (Random.Poset μ)) t = ⊤ := by
  letI : Nonempty (Random.Poset μ) := ⟨⟨_,MeasurableSet.univ,NeZero.ne (μ Set.univ)⟩⟩
  obtain ⟨_,b,d⟩ := Random.values μ
  exact groundBD_top (Random.ccc μ).completion b d

include μ in
theorem random_bd : Consistent groundBD := by
  obtain ⟨nt,_,_⟩ := Random.values μ
  exact consistent_below top_ne_bot fun t ht => (random_bd_top μ t ht).ge

theorem random_bdc_top (size : #(Random.Poset μ) ≤ 𝔠) :
    ∀ t, groundBDC t → sentence (Completion (Random.Poset μ)) t = ⊤ := by
  letI : Nonempty (Random.Poset μ) := ⟨⟨_,MeasurableSet.univ,NeZero.ne (μ Set.univ)⟩⟩
  obtain ⟨_,_,d⟩ := Random.values μ
  exact insert_top (compareDC_top dominating_le_continuum aleph0_lt_continuum d
    (small_ccc_continuum (Random.ccc μ) size)) (random_bd_top μ)

theorem random_bdc_consistent : Consistent groundBDC :=
  consistent_below (top_ne_bot (α := Random.Algebra))
    fun t ht => (random_bdc_top Cichon.law (Random.size Cichon.law) t ht).ge

end InfinitaryCombinatorics.Forcing.Boolean
