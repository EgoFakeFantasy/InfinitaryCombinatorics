import Formalizations.MeetingMADInner.SingularCompletedReaders

/-! # Exact physical relative-prefix geometry for a successor frame -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF

variable {κ : Cardinal.{0}} {Y : Set SIndex} (P : Planks Y κ)

theorem slab_convex (hY : ReaderTimeConvex Y) (j : P.roots) :
    ReaderTimeConvex (P.slab j.val) := by
  intro a ha b hb c hac hcb
  have hcY := hY a (P.sub _ j.property ha) b (P.sub _ j.property hb) c hac hcb
  obtain ⟨i,hi,hc⟩ := P.cover c hcY
  rcases lt_trichotomy i j.val with lt | eq | gt
  · exact False.elim ((P.before i hi j.val j.property lt c hc).not_ge
      ((P.ge j.val j.property a ha).trans hac))
  · simpa only [eq] using hc
  · exact False.elim ((P.before j.val j.property i hi gt b hb).not_ge
      ((P.ge i hi c hc).trans hcb))

theorem relativePrefix_inside (j : P.roots) : RelativeBlockPrefix P j ⊆ Y :=
  union_subset inter_subset_left (P.sub _ j.property)

/-- The entire previous-coordinate part of a point outside its own
child plank is exactly the prefix before that plank's true root. -/
theorem earlier_part_eq (j : P.roots) {i : SIndex} (hi : i ∈ P.slab j.val) :
    (Y ∩ Iio i) \ P.slab j.val = Y ∩ Iio j.val := by
  apply Subset.antisymm
  · rintro z ⟨⟨hz,hzi⟩,hn⟩
    obtain ⟨k,hk,hzk⟩ := P.cover z hz
    refine ⟨hz,?_⟩
    rcases lt_trichotomy k j.val with lt | eq | gt
    · exact P.before k hk j.val j.property lt z hzk
    · exact False.elim (hn (eq ▸ hzk))
    · exact False.elim ((P.before j.val j.property k hk gt i hi).not_ge
        ((P.ge k hk z hzk).trans (show z ≤ i from hzi.le)))
  · rintro z ⟨hz,hzj⟩
    exact ⟨⟨hz,hzj.trans_le (P.ge j.val j.property i hi)⟩,
      fun hh => hzj.not_ge (P.ge j.val j.property z hh)⟩

theorem noEarlierPrefix_at_empty_index (I : RootIndex P) (β : LocalIndex κ)
    (he : ¬ (Iio β).Nonempty) : Y ∩ Iio (I.point β).val = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x,hx,_⟩ := earlierBlock_of_point P I β z hz
  exact he ⟨x,hx⟩

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.slab_convex
#print axioms Formalizations.MeetingMADInner.earlier_part_eq
#print axioms Formalizations.MeetingMADInner.noEarlierPrefix_at_empty_index