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
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The filtered relation still resolves every actual support. -/
theorem SpectralRoute.select (h : SpectralRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {V : X → Set I} {W : X → Set I} (gen : ∀ y, Generates a (b y) (V y))
    (high : ∀ y, ((belowIdeal a (b y)).localize (· ∈ (V y))).Eventually (· ∈ (W y))) :
    SpectralRoute a b (fun y x => R y x ∧ OnSupport a (W y) (b x)) := by
  rintro y S ⟨U,hu,pos,hc⟩
  have hit : OnSupport a (S ∩ W y) (b y) := by
    refine ⟨U,hu,fun sm => pos ?_,hc⟩
    have ev := positive_threshold a hu hc le_rfl _ (high y)
    have own := (hu.small_or_compl_small _).resolve_left (ultra_generator hr hp (gen y) hu hc)
    apply U.subset_small (U.union_small sm (U.union_small own ev))
    intro i e
    exact or_iff_not_imp_right.mpr fun m => ⟨e,by_contra fun p =>
      m (Or.inr ⟨p,not_not.mp (fun z => m (Or.inl z))⟩)⟩
  obtain ⟨i,p,q⟩ | ⟨x,p,l,s⟩ := h _ _ hit
  · exact Or.inl ⟨i,p.1,q⟩
  exact Or.inr ⟨x,⟨p,s.mono inter_subset_right⟩,l,s.mono inter_subset_left⟩

end InfinitaryCombinatorics.PCF
