import InfinitaryCombinatorics.MAD.AlephPlanks
import InfinitaryCombinatorics.Principles.ShelahGuessing.Meeting

/-! # From countable meeting families to rows of order type ω

A countable meeting set can have arbitrary countable order type. Replace
each such set by at most 𝔟 increasing rows before assigning them to
later positions. The threshold θ limits the sample needed in the prefix.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants
open scoped Ordinal

variable {θ κ : Cardinal.{0}} {W : Set SIndex}

def HitAt (θ : Cardinal.{0}) (W : Set SIndex) (κ : Cardinal.{0}) : Prop :=
  ∃ Q : Set (Set SIndex), #Q ≤ κ ∧ (∀ Z ∈ Q, Z ⊆ W ∧ OT Z = ω) ∧
    ∀ V ⊆ W, θ ≤ #V → ∃ Z ∈ Q, (Z ∩ V).Infinite

theorem Hit.at_aleph0 (h : Hit W κ) : HitAt ℵ₀ W κ := by
  obtain ⟨Q,q,r,t⟩ := h
  exact ⟨Q,q,r,fun V v n => t V v (infinite_coe_iff.mp (aleph0_le_mk_iff.mp n))⟩

theorem hitAt_of_meeting (b : boundingNumber ≤ κ) (hh : ShelahGuessing.H θ κ)
    (size : #W ≤ κ) : HitAt θ W κ := by
  obtain ⟨C,c,m⟩ := hh.on_set W size
  choose Q l s p using fun i : C =>
    countable_hit (le_aleph0_iff_set_countable.mp (m.shape _ i.property).2)
  refine ⟨⋃ i, Q i,union_bound (aleph0_lt_boundingNumber.le.trans b) c Q
    (fun i => (l i).trans b),?_,?_⟩
  · intro T t
    obtain ⟨i,z⟩ := mem_iUnion.mp t
    exact ⟨(s i _ z).1.trans (m.shape _ i.property).1,(s i _ z).2⟩
  intro Y y d
  obtain ⟨Z,z,e⟩ := m.hit Y y d
  obtain ⟨T,t,r⟩ := p ⟨Z,z⟩ (Z ∩ Y) inter_subset_left
    (infinite_coe_iff.mp (aleph0_le_mk_iff.mp e))
  exact ⟨T,mem_iUnion.mpr ⟨_,t⟩,r.mono (inter_subset_inter_right _ inter_subset_right)⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
