import Formalizations.MeetingMADInner.NativePrerequisites
import InfinitaryCombinatorics.MAD.SplitCofinality

/-! # Concrete reader input for the immutable global book

The output is a family of actual sequences indexed by a type of size at
most the splitting number.  Every countable (including finite) subset of
the literal splitting index order is covered.  Boundedness of sequences
uses the actual `split_index_bound` theorem, not regularity of s. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen

private theorem sIndex_card : #SIndex = R0.splittingNumber := mk_ord_toType _

theorem splitting_cof_gt_omega : ℵ₀ < R0.splittingNumber.ord.cof := by
  by_contra! h
  obtain ⟨F,hF,hsize⟩ := Order.exists_cof_eq SIndex
  have hFcount : F.Countable := le_aleph0_iff_set_countable.mp
    (hsize.trans_le ((Ordinal.cof_toType R0.splittingNumber.ord).trans_le h))
  let : Infinite SIndex := aleph0_le_mk_iff.mp (sIndex_card.symm ▸ aleph0_lt_splittingNumber.le)
  have hFne : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := hF (Classical.choice (inferInstance : Nonempty SIndex))
    exact ⟨x,hx⟩
  obtain ⟨u,hu⟩ := hFcount.exists_eq_range hFne
  obtain ⟨i,hi⟩ := split_index_bound u
  obtain ⟨x,hx,hix⟩ := hF i
  rw [hu] at hx
  obtain ⟨n,rfl⟩ := hx
  exact (hi n).not_ge hix

theorem reader_sequences_of_countableCoverFormula (cover : CountableCoverFormula.{0}) :
    ∃ T : Type, #T ≤ #SIndex ∧
      ∃ u : T → ℕ → SIndex,
        ∀ Y : Set SIndex, Y.Countable → ∃ t, Y ⊆ range (u t) := by
  have hco : Order.cof (FixedSets SIndex ℵ₀) = R0.splittingNumber :=
    countableCof_eq_of_uncountable_cof cover aleph0_lt_splittingNumber splitting_cof_gt_omega
  obtain ⟨F,hF,hsize⟩ := Order.exists_cof_eq (FixedSets SIndex ℵ₀)
  have hcard : #F ≤ #SIndex := by rw [hsize,hco,sIndex_card]
  have henum (t : F) : ∃ u : ℕ → SIndex, t.val.val = range u := by
    have hc := le_aleph0_iff_set_countable.mp t.val.property.le
    have hi : t.val.val.Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp t.val.property.ge)
    exact hc.exists_eq_range hi.nonempty
  choose u hu using henum
  refine ⟨F,hcard,u,?_⟩
  intro Y hY
  let : Infinite SIndex := aleph0_le_mk_iff.mp (sIndex_card.symm ▸ aleph0_lt_splittingNumber.le)
  let f : ℕ ↪ SIndex := Infinite.natEmbedding SIndex
  let Z : Set SIndex := Y ∪ range f
  have hZcount : Z.Countable := hY.union (countable_range _)
  have hZinf : Z.Infinite := (infinite_range_of_injective f.injective).mono (subset_union_right)
  have hZcard : #Z = ℵ₀ := le_antisymm (le_aleph0_iff_set_countable.mpr hZcount)
    (aleph0_le_mk_iff.mpr hZinf.to_subtype)
  obtain ⟨t,ht,htop⟩ := hF ⟨Z,hZcard⟩
  refine ⟨⟨t,ht⟩,?_⟩
  rw [← hu ⟨t,ht⟩]
  exact subset_union_left.trans htop

theorem reader_sequences_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0}) :
    ∃ T : Type, #T ≤ #SIndex ∧
      ∃ u : T → ℕ → SIndex,
        ∀ Y : Set SIndex, Y.Countable → ∃ t, Y ⊆ range (u t) :=
  reader_sequences_of_countableCoverFormula (countableCoverFormula_of_noInnerMeasurable no)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.splitting_cof_gt_omega
#print axioms Formalizations.MeetingMADInner.reader_sequences_of_countableCoverFormula
#print axioms Formalizations.MeetingMADInner.reader_sequences_of_noInnerMeasurable