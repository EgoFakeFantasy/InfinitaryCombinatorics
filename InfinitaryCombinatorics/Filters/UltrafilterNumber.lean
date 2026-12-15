import InfinitaryCombinatorics.Filters.Points

/-! Bases ordered by exact inclusion and the ultrafilter number. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal SetIdeal

def UltrafilterBase (A : Set (Set ℕ)) :=
  ∃ J : SetIdeal ℕ, Admissible J ∧ J.IsUltrafilterDual ∧
    (∀ a ∈ A, a ∈ dual J) ∧ ∀ s ∈ dual J, ∃ a ∈ A, a ⊆ s

noncomputable def ultrafilterNumber := minimumSize UltrafilterBase

theorem UltrafilterBase.unreaped {A} (h : UltrafilterBase A) : Unreaped A := by
  obtain ⟨J,hj,hu,ha,hb⟩ := h
  refine ⟨fun a hm => hj.free a (ha a hm),fun s => ?_⟩
  rcases hu.eventually_or_eventually_not (· ∈ s) with h|h
  · obtain ⟨a,hm,hs⟩ := hb s h
    exact ⟨a,hm,fun he => he.2 (almostSubset_of_subset hs)⟩
  · obtain ⟨a,hm,hs⟩ := hb sᶜ h
    exact ⟨a,hm,fun he => he.1 (finite_empty.subset fun _ e => hs e.1 e.2)⟩

theorem exists_minimum_ultrafilter_base :
    ∃ A, UltrafilterBase A ∧ #A = ultrafilterNumber := by
  obtain ⟨J,hu,hfin⟩ := PcfProject.exists_ultrafilterDual_ideal_extending
    (PcfProject.Ideal.finiteSet ℕ) PcfProject.Ideal.finiteSet_isProper
  have hj : Admissible J := ⟨hu.1,fun x => hfin _ (finite_singleton x)⟩
  exact minimumSize_attained ⟨{s | s ∈ dual J},J,hj,hu,fun _ h => h,
    fun s hs => ⟨s,hs,Subset.rfl⟩⟩

theorem ultrafilter_bounds : reapingNumber ≤ ultrafilterNumber ∧ ultrafilterNumber ≤ 𝔠 := by
  obtain ⟨A,ha,e⟩ := exists_minimum_ultrafilter_base
  rw [← e]
  exact ⟨minimumSize_le ha.unreaped,by
    simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le A⟩

end InfinitaryCombinatorics.Invariants
