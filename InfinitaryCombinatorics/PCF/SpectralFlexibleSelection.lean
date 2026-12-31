import InfinitaryCombinatorics.PCF.SpectralFlexibleTable

/-!
# Selection retains local moves

Diagonal exits lift from the selected intersection to the given
support by monotonicity.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop}

/-- The filtered relation still resolves every actual support. -/
theorem FlexibleRoute.select (h : FlexibleRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {V : X → Set I} {W : X → Set I} (gen : ∀ y, Generates a (b y) (V y))
    (high : ∀ y, ((belowIdeal a (b y)).localize (· ∈ (V y))).Eventually (· ∈ (W y))) :
    FlexibleRoute a b (fun y x => R y x ∧ OnSupport a (W y) (b x)) := by
  intro y S hs
  have hit := hs.inter_local hr hp (gen y) (high y)
  obtain ⟨i,p,q⟩ | free | ⟨x,p,l,s⟩ := h _ _ hit
  · exact Or.inl ⟨i,p.1,q⟩
  · exact Or.inr (Or.inl (free.mono inter_subset_left))
  exact Or.inr <| Or.inr ⟨x,⟨p,s.mono inter_subset_right⟩,l,s.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
