import InfinitaryCombinatorics.PCF.ApproachLadders
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Increasing sequences in an uncountable spectrum

Choose one index for each label and order the representatives by their
labels. The order being enumerated thus lives in the universe of the
original indices. A bounded strictly increasing sequence of length ω₁
above ℵ₁ has singular supremum of cofinality ℵ₁.
-/

namespace InfinitaryCombinatorics.PCF

open Set Cardinal
universe u

/-- Extract ω₁ many strictly increasing labels while retaining the
original indices, even when different indices have the same label. -/
theorem increasing_of_uncountable_labels {X : Type u} {b : X → Cardinal.{u}}
    (many : ¬ (range b).Countable) :
    ∃ e : Point (ℵ₁ : Cardinal.{u}) → X, StrictMono (b ∘ e) := by
  obtain ⟨R,eq,inj⟩ := exists_image_eq_injOn_of_subset_range (Subset.rfl : range b ⊆ range b)
  have size : ℵ₁ ≤ #R := by
    refine aleph_one_le_iff.mpr (lt_of_not_ge fun h => many ?_)
    rw [← eq]
    exact (le_aleph0_iff_set_countable.mp h).image b
  let f (x : R) := b x.val
  have hi : Function.Injective f := fun x y h => Subtype.ext (inj x.property y.property h)
  let : LinearOrder R := LinearOrder.lift' f hi
  have hf : StrictMono f := fun _ _ h => h
  have : WellFoundedLT R := hf.wellFoundedLT
  obtain ⟨e,he,_⟩ := ladder_in_set (χ := ℵ₁) (S := (Set.univ : Set R))
    (by rw [mk_univ]; exact size)
  exact ⟨fun i => (e i).val,hf.comp he⟩

/-- The supremum has the exact cofinality of the sequence. No continuity
of the labels at limit indices is required. -/
theorem singular_of_increasing_labels {b : Point (ℵ₁ : Cardinal.{u}) → Cardinal.{u}}
    {u₀ : Cardinal.{u}} (hg : StrictMono b) (large : ∀ i, ℵ₁ < b i)
    (bound : ∀ i, b i ≤ u₀) :
    ∃ L ≤ u₀, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ (∀ i, b i < L) ∧
      ∀ ξ < L, ∃ i, ξ < b i := by
  have ne : Nonempty (Point (ℵ₁ : Cardinal.{u})) := point_nonempty isRegular_aleph_one
  have : NoMaxOrder (Point (ℵ₁ : Cardinal.{u})) :=
    Cardinal.noMaxOrder isRegular_aleph_one.aleph0_le
  let L := ⨆ i, b i
  have bounded : BddAbove (range b) := ⟨u₀,forall_mem_range.mpr bound⟩
  have below (i) : b i < L := by
    obtain ⟨j,hj⟩ := exists_gt i
    exact (hg hj).trans_le (le_ciSup bounded j)
  have cofinal (ξ) (hξ : ξ < L) : ∃ i, ξ < b i := by
    by_contra! hn
    exact hξ.not_ge (ciSup_le' hn)
  have cof : L.ord.cof = ℵ₁ := (cof_ord_of_cardinal_sequence hg below cofinal).trans
    ((Ordinal.cof_toType _).trans isRegular_aleph_one.cof_ord)
  obtain ⟨i⟩ := ne
  have big := (large i).trans (below i)
  exact ⟨L,ciSup_le' bound,⟨aleph0_lt_aleph_one.le.trans big.le,(cof.trans_lt big).ne⟩,
    cof,below,cofinal⟩

end InfinitaryCombinatorics.PCF
