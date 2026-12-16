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
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The filtered relation still resolves every actual support. -/
theorem FlexibleRoute.select (h : FlexibleRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {V : X → Set I} {W : X → Set I} (gen : ∀ y, Generates a (b y) (V y))
    (high : ∀ y, ((belowIdeal a (b y)).localize (· ∈ (V y))).Eventually (· ∈ (W y))) :
    FlexibleRoute a b (fun y x => R y x ∧ OnSupport a (W y) (b x)) := by
  rintro y S ⟨U,hu,pos,hc⟩
  have hit : OnSupport a (S ∩ W y) (b y) := by
    refine ⟨U,hu,fun sm => pos ?_,hc⟩
    have ev := positive_threshold a hu hc le_rfl _ (high y)
    have own := (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (gen y) hu hc)
    apply U.subset_small (U.union_small sm (U.union_small own ev))
    intro i e
    exact or_iff_not_imp_right.mpr fun m => ⟨e,by_contra fun p =>
      m (Or.inr ⟨p,not_not.mp (fun z => m (Or.inl z))⟩)⟩
  obtain ⟨i,p,q⟩ | free | ⟨x,p,l,s⟩ := h _ _ hit
  · exact Or.inl ⟨i,p.1,q⟩
  · exact Or.inr (Or.inl (free.mono inter_subset_left))
  exact Or.inr <| Or.inr ⟨x,⟨p,s.mono inter_subset_right⟩,l,s.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
