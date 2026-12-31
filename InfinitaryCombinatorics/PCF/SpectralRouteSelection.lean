import InfinitaryCombinatorics.PCF.SpectralRouteBudget

/-!
# Selecting one downward graph at all thresholds

For a given parent, keep the edges whose lower endpoint can witness
the selected comparison. Each label pays for all its incoming edges
simultaneously modulo its own lower ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {S : Set I} {ν : Cardinal.{u}}

/-- 对 ν 的一个生成元而言几乎处处成立的条件，可以加在任意
承载 ν 的支撑上。反向只需支撑的单调性。 -/
theorem OnSupport.inter_local {V W : Set I} (h : OnSupport a S ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (gen : Generates a ν V)
    (high : ((belowIdeal a ν).localize (· ∈ V)).Eventually (· ∈ W)) :
    OnSupport a (S ∩ W) ν := by
  apply (support_test hr hp gen).mpr
  intro small
  apply (support_test hr hp gen).mp h
  have bad : (belowIdeal a ν).Small (fun i => i ∉ W ∧ i ∈ V) := high
  apply (belowIdeal a ν).subset_small ((belowIdeal a ν).union_small small bad)
  rintro i ⟨hi, hv⟩
  by_cases hw : i ∈ W
  · exact Or.inl ⟨⟨hi, hw⟩, hv⟩
  · exact Or.inr ⟨hw, hv⟩

/-- The filtered relation still resolves every actual support. -/
theorem SpectralRoute.select (h : SpectralRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {V : X → Set I} {W : X → Set I} (gen : ∀ y, Generates a (b y) (V y))
    (high : ∀ y, ((belowIdeal a (b y)).localize (· ∈ (V y))).Eventually (· ∈ (W y))) :
    SpectralRoute a b (fun y x => R y x ∧ OnSupport a (W y) (b x)) := by
  intro y S hs
  have hit := hs.inter_local hr hp (gen y) (high y)
  obtain ⟨i,p,q⟩ | ⟨x,p,l,s⟩ := h _ _ hit
  · exact Or.inl ⟨i,p.1,q⟩
  exact Or.inr ⟨x,⟨p,s.mono inter_subset_right⟩,l,s.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
