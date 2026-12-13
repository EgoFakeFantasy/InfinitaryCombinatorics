import InfinitaryCombinatorics.Invariants.Strong

/-! The splitting relation presents both the splitting and reaping numbers.
The challenge must be infinite. The response need not be infinite. -/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Relational

abbrev InfiniteReal := {a : Set ℕ // a.Infinite}

def SplitReal (x : InfiniteReal) (s : Set ℕ) : Prop := R0.Splits s x.val

theorem dominates_splitReal {D : Set (Set ℕ)} :
    Dominates SplitReal D ↔ R0.Splitting D :=
  ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x.val x.property⟩

theorem unbounded_splitReal {F : Set InfiniteReal} :
    Relational.Unbounded SplitReal F ↔ Unreaped (Subtype.val '' F) := by
  constructor
  · intro h
    refine ⟨forall_mem_image.mpr fun a _ => a.property,fun s => ?_⟩
    by_contra! n
    exact h ⟨s,fun a ha => n _ (mem_image_of_mem _ ha)⟩
  · rintro h ⟨s,hs⟩
    obtain ⟨_,⟨a,ha,rfl⟩,n⟩ := h.2 s
    exact n (hs a ha)

theorem dominating_splitReal : dominating SplitReal = R0.splittingNumber := by
  obtain ⟨D,hd,e⟩ := R0.exists_minimal_splitting
  have h := dominates_splitReal.mpr hd
  obtain ⟨S,hs,eq⟩ := minimumSize_attained ⟨_,h⟩
  exact le_antisymm ((minimumSize_le h).trans_eq e)
    ((R0.splittingNumber_le (dominates_splitReal.mp hs)).trans_eq eq)

theorem bounding_splitReal : bounding SplitReal = reapingNumber := by
  obtain ⟨F,hf,e⟩ := exists_minimum_unreaped
  let f : F → InfiniteReal := fun a => ⟨a.val,hf.1 _ a.property⟩
  have h : Relational.Unbounded SplitReal (range f) := by
    rintro ⟨s,hs⟩
    obtain ⟨a,ha,miss⟩ := hf.2 s
    exact miss (hs (f ⟨a,ha⟩) (mem_range_self (f := f) (⟨a,ha⟩ : F)))
  obtain ⟨D,hd,eq⟩ := minimumSize_attained ⟨_,h⟩
  exact le_antisymm ((minimumSize_le h).trans (mk_range_le.trans_eq e))
    ((minimumSize_le (unbounded_splitReal.mp hd)).trans (mk_image_le.trans_eq eq))

theorem unbounded_unsplit {D : Set (Set ℕ)} :
    Relational.Unbounded (Dual SplitReal) D ↔ R0.Splitting D := by
  rw [← dominates_dual,dual_dual,dominates_splitReal]

end InfinitaryCombinatorics.Invariants
