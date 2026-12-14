import InfinitaryCombinatorics.Forcing.EDKnaster
import InfinitaryCombinatorics.Forcing.StemJoint
import InfinitaryCombinatorics.Forcing.MdPreservation
import InfinitaryCombinatorics.Invariants.Cofinality

/-! The bounding number in the iterated ED model. Build a strongly
unbounded family of length the ground bounding number. Every final
bound is even compatible with domination of fewer than that many
members. This gives the small side of the separation. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

theorem strong_ground_baire :
    ∃ f : boundingNumber.ord.ToType → ℕ → ℕ, Strong EventuallyLE boundingNumber f := by
  classical
  obtain ⟨F,hu,card⟩ := csInf_mem unboundedCardinals_nonempty
  let I := boundingNumber.ord.ToType
  have size : #I = boundingNumber := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp (show #I = #F from size.trans card.symm)
  let g (i : I) := (e i).val
  have sm (i : I) : #(Iic i) < boundingNumber :=
    (mk_Iic_lt i (by rw [mk_ord_toType,Ordinal.type_toType])
      (aleph0_lt_boundingNumber.le.trans_eq size.symm)).trans_eq size
  have bound (i : I) : ∃ y, ∀ x ∈ g '' Iic i, EventuallyLE x y := by
    by_contra bad
    exact (sm i).not_ge ((show boundingNumber ≤ #(g '' Iic i) from
      csInf_le' ⟨_,bad,rfl⟩).trans mk_image_le)
  choose f hf using bound
  refine ⟨f,size.ge,fun y => ?_⟩
  obtain ⟨x,hx,miss⟩ : ∃ x ∈ F, ¬ EventuallyLE x y := by
    by_contra! bad
    exact hu ⟨y,bad⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  refine (mk_le_mk_of_subset ?_).trans_lt (sm i)
  intro j hj
  change j ≤ i
  exact le_of_not_gt fun lt => miss ((hf j x ⟨i,lt.le,congrArg Subtype.val hi⟩).trans hj)

namespace StemIteration
variable {I : Type} [LinearOrder I]

theorem Presentation.small_b (C : Presentation I (· ≠ ·)) (ground : boundingNumber = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ := by
  obtain ⟨f,h⟩ := strong_ground_baire
  let g (i) := checkName C.Algebra (f i)
  have size : #boundingNumber.ord.ToType = ℵ₁ := (mk_ord_toType _).trans ground
  refine ⟨⟨range g,mk_range_le.trans_eq size,forall_mem_range.mpr
    (fun i => check_partition (f i)),?_⟩,fun _ small => small_bounded small⟩
  intro v hv
  have link := C.frechetKnaster boundingNumber_regular aleph0_lt_boundingNumber
  have sm := FrechetKnaster.strong boundingNumber_regular aleph0_lt_boundingNumber link h hv
  have ex : ∃ i, leStar (g i) v = ⊥ := by
    by_contra! bad
    have eq : {i | leStar (g i) v ≠ ⊥} = Set.univ := eq_univ_of_forall bad
    change #{i | leStar (g i) v ≠ ⊥} < boundingNumber at sm
    rw [eq,mk_univ] at sm
    exact sm.not_ge h.1
  obtain ⟨i,miss⟩ := ex
  exact bot_unique ((iInf_le_of_le (g i) (iInf_le _ (mem_range_self i))).trans_eq miss)

/-- An additional ground strong Md family of size ℵ₁ supplies a small MAD
witness. The family is an explicit extra hypothesis of this corollary. -/
theorem Presentation.small_a (C : Presentation I (· ≠ ·)) {A : Set (Set ℕ)}
    (ad : ADFamily A) (strong : StrongMd ℵ₁ A) (size : #A ≤ ℵ₁) :
    MADValue C.Algebra ℵ₁ := by
  have inf : Infinite A := aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans strong.2.1)
  refine ⟨⟨A,fun a => checkSubset _ a.val,inf,size,ground_ad ad,fun v hv => ?_⟩,
    fun _ => countable_ad_escape⟩
  have link := C.frechetKnaster isRegular_aleph_one aleph0_lt_aleph_one
  have eq := FrechetKnaster.preserves_md isRegular_aleph_one aleph0_lt_aleph_one link strong hv
  simp only [finiteOn_eq,meetValue] at eq
  exact eq

theorem ed_separation {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) (ground : boundingNumber = ℵ₁) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), C.ContinuumValue ∧
      BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) ℵ₁ ∧
      SharedValues C.Algebra κ ∧ TailPair C.Algebra different κ κ ∧
      ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair C.Algebra (avoided h) κ κ := by
  obtain ⟨C,c,d,v,t⟩ := ed_values reg (aleph0_lt_aleph_one.trans big) pow
  exact ⟨C,c,C.small_b ground,d,v,t⟩

end StemIteration
end InfinitaryCombinatorics.Forcing
