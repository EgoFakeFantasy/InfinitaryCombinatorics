import InfinitaryCombinatorics.Principles.ShelahGuessing.Meeting
import InfinitaryCombinatorics.Principles.ShelahGuessing.Indexing

/-! # Capturing infinitely many values of a map

Adding all singletons handles a countable range, where the map can have
large fibres. In the uncountable-range case the original meeting family
suffices. No injectivity assumption is made on the map being tested.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal
universe u
variable {χ : Cardinal.{u}}

theorem H.hit_functions (h : H ℵ₁ χ) (hχ : ℵ₀ ≤ χ) :
    ∃ D : Set (Set (Point χ)), #D ≤ χ ∧ (∀ t ∈ D, #t ≤ ℵ₀) ∧
      ∀ (Y : Type u) (f : Y → Point χ), ℵ₁ ≤ #Y →
        ∃ t ∈ D, ℵ₀ ≤ #(f ⁻¹' t) := by
  obtain ⟨F,hf,ht,hm⟩ := h
  let single := fun x : Point χ => ({x} : Set (Point χ))
  have hs : #(range single) ≤ χ := mk_range_le.trans_eq (mk_ord_toType _)
  refine ⟨F ∪ range single,(mk_union_le _ _).trans
    ((add_le_add hf hs).trans_eq (add_eq_self hχ)),?_,?_⟩
  · rintro t (h | ⟨x,rfl⟩)
    · exact (ht _ h).le
    · exact (mk_singleton _).trans_le one_lt_aleph0.le
  intro Y f hy
  rcases lt_or_ge #(range f) ℵ₁ with hsmall | hlarge
  · have hbig : ∃ y : range f, ℵ₀ ≤ #(f ⁻¹' {y.val}) := by
      by_contra! hn
      have hb := union_le le_rfl (lt_aleph_one_iff.mp hsmall) (fun y => (hn y).le)
      have hu : (univ : Set Y) ⊆ ⋃ y : range f, f ⁻¹' {y.val} :=
        fun y _ => mem_iUnion.mpr ⟨⟨f y,mem_range_self y⟩,rfl⟩
      exact (aleph0_lt_aleph_one.trans_le hy).not_ge
        (mk_univ.ge.trans ((mk_le_mk_of_subset hu).trans hb))
    obtain ⟨y,he⟩ := hbig
    exact ⟨_,Or.inr (mem_range_self y.val),he⟩
  obtain ⟨t,hmem,hbig⟩ := meet_large hm hlarge
  have hi : f ⁻¹' (t ∩ range f) ⊆ f ⁻¹' t := fun _ ha => ha.1
  exact ⟨t,Or.inl hmem,hbig.trans ((mk_preimage_of_subset_range f _ inter_subset_right).trans
    (mk_le_mk_of_subset hi))⟩

/-- A small subset of an infinite set can be padded inside it to size ω. -/
theorem extend_countable {X : Type u} {B A : Set X} (hb : B ⊆ A)
    (hc : #B ≤ ℵ₀) (ha : ℵ₀ ≤ #A) : ∃ U ⊆ A, #U = ℵ₀ ∧ B ⊆ U := by
  obtain ⟨L,hl,he⟩ := le_mk_iff_exists_subset.mp ha
  exact ⟨B ∪ L,union_subset hb hl,le_antisymm (mk_union_le_aleph0.mpr ⟨hc,he.le⟩)
    (he.ge.trans (mk_le_mk_of_subset subset_union_right)),subset_union_left⟩

end InfinitaryCombinatorics.ShelahGuessing
