import InfinitaryCombinatorics.Invariants.Classical
import Mathlib.SetTheory.Cardinal.Regular

namespace InfinitaryCombinatorics.Formalizations.Classics
open Set Cardinal Invariants

/-- Decompose a witness into small pieces indexed by its cofinality. -/
theorem small_cover {F : Set (ℕ → ℕ)} {κ : Cardinal} (he : #F = κ) (hk : ℵ₀ ≤ κ) :
    ∃ S : Set κ.ord.ToType, #S = κ.ord.cof ∧ ∃ D : S → Set (ℕ → ℕ),
      (∀ i, #(D i) < κ) ∧ ∀ f ∈ F, ∃ i, f ∈ D i := by
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType κ).trans he.symm)
  obtain ⟨S,hs,hc⟩ := Order.exists_cof_eq (α := κ.ord.ToType)
  rw [Ordinal.cof_toType] at hc
  refine ⟨S,hc,fun i => (fun x => (e x).val) '' Iic i.val, fun i => ?_, ?_⟩
  · apply mk_image_le.trans_lt
    exact (mk_Iic_lt i.val (by rw [mk_ord_toType, Ordinal.type_toType])
      (by rw [mk_ord_toType]; exact hk)).trans_eq (mk_ord_toType κ)
  · intro f hf
    obtain ⟨x,hx,hle⟩ := hs (e.symm ⟨f,hf⟩)
    exact ⟨⟨x,hx⟩,_,hle,congrArg Subtype.val (e.apply_symm_apply ⟨f,hf⟩)⟩

theorem small_bound {F : Set (ℕ → ℕ)} (h : #F < boundingNumber) :
    ∃ g, ∀ f ∈ F, EventuallyLE f g := by
  by_contra hn
  exact h.not_ge (csInf_le' ⟨F,hn,rfl⟩)

theorem bounding_regular : boundingNumber.IsRegular := by
  refine ⟨aleph0_lt_boundingNumber.le, ?_⟩
  obtain ⟨F,hf,he⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  obtain ⟨S,hs,D,hd,hcov⟩ := small_cover he aleph0_lt_boundingNumber.le
  by_contra! h
  choose g hg using fun i => small_bound (hd i)
  obtain ⟨b,hb⟩ := small_bound (F := range g) (mk_range_le.trans_lt (hs.trans_lt h))
  apply hf
  refine ⟨b,fun f hm => ?_⟩
  obtain ⟨i,hi⟩ := hcov f hm
  exact (hg i f hi).trans (hb _ (mem_range_self i))

theorem bounding_le_cof_dominating : boundingNumber ≤ dominatingNumber.ord.cof := by
  obtain ⟨F,hf,he⟩ := exists_minimum_dominating
  obtain ⟨S,hs,D,hd,hcov⟩ := small_cover he
    (aleph0_lt_boundingNumber.le.trans bounding_le_dominating)
  by_contra! h
  choose g hg using fun i => small_not_dominating (hd i)
  obtain ⟨b,hb⟩ := small_bound (F := range g) (mk_range_le.trans_lt (hs.trans_lt h))
  obtain ⟨f,hm,hle⟩ := hf b
  obtain ⟨i,hi⟩ := hcov f hm
  exact hg i f hi ((hb _ (mem_range_self i)).trans hle)

end InfinitaryCombinatorics.Formalizations.Classics
