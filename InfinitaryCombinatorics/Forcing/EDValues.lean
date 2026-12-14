import InfinitaryCombinatorics.Forcing.EDPreservation
import InfinitaryCombinatorics.Forcing.BoundingValues

/-! Exact values without CH. Goodness supplies a ground envelope for
the checked reals which a given name can dominate on a positive part. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal


variable {P : Type} [Preorder P]

theorem SigmaFrechetLinked.envelope (h : SigmaFrechetLinked P)
    {v : ℕ → ℕ → Completion P} (hv : PartitionName v) :
    ∃ g, ∀ x, leStar (checkName _ x) v ≠ ⊥ → EventuallyLE x g := by
  obtain ⟨H,_,small,cov⟩ := GoodAt.iff_cover.mp (h.good hv)
  obtain ⟨g,hg⟩ := countable_functions_bounded
    (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp small))
  refine ⟨g,fun x pos => ?_⟩
  rw [leStar_ground x hv] at pos
  obtain ⟨y,hy,l⟩ := cov x pos
  exact l.trans (hg _ hy)

set_option maxHeartbeats 500000 in
theorem SigmaFrechetLinked.bounding_one (h : SigmaFrechetLinked P)
    (b : boundingNumber = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Completion P)) ℵ₁ := by
  obtain ⟨F,hu,size⟩ := csInf_mem unboundedCardinals_nonempty
  refine ⟨⟨checkName (Completion P) '' F,mk_image_le.trans (size.trans b).le,
    forall_mem_image.mpr (fun x _ => check_partition x),?_⟩,fun _ s => small_bounded s⟩
  intro v hv
  obtain ⟨x,hx,zero⟩ := h.unbounded hu hv
  exact bot_unique ((iInf_le_of_le (checkName (Completion P) x) (iInf_le _ (mem_image_of_mem (checkName (Completion P)) hx))).trans_eq zero)

theorem SigmaFrechetLinked.dominating_continuum (h : SigmaFrechetLinked P)
    (cc : CCC P) (small : #P ≤ 𝔠) (d : dominatingNumber = 𝔠) :
    DominatingValue PartitionName PartitionName (leStar (B := Completion P)) 𝔠 := by
  have size : #{v : ℕ → ℕ → Completion P | PartitionName v} ≤ 𝔠 :=
    (mk_set_le _).trans (cc.baire_size small)
  refine ⟨⟨_,size,fun _ hv => hv,fun v hv => top_unique
    (le_iSup_of_le v (le_iSup_of_le hv (leStar_self hv).ge))⟩,?_⟩
  intro J lt f hf
  choose g hg using fun j => h.envelope (hf j)
  obtain ⟨x,hx⟩ := Invariants.small_not_dominating (D := range g)
    (mk_range_le.trans_lt (lt.trans_eq d.symm))
  exact ⟨_,check_partition x,fun j => by
    by_contra nz
    exact hx _ (mem_range_self j) (hg j x nz)⟩

theorem EventuallyDifferent.values (b : boundingNumber = ℵ₁) (d : dominatingNumber = 𝔠) :
    BoundingValue PartitionName PartitionName (leStar (B := Completion EventuallyDifferent.Poset)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion EventuallyDifferent.Poset)) 𝔠 :=
  ⟨EventuallyDifferent.sigmaFrechet.bounding_one b,
    EventuallyDifferent.sigmaFrechet.dominating_continuum
      (Stem.sigmaCentered _).sigmaLinked.knaster.ccc (Stem.size _) d⟩
end InfinitaryCombinatorics.Forcing
