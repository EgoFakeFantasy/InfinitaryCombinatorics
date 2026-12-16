import InfinitaryCombinatorics.PCF.SpectralRoute

/-!
# The first exit from a tested group

A path can stay inside one test for arbitrarily many steps.
Only its first exit matters: it enters the spectrum of the part
of the one-step budget lying outside that test.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

private theorem route_split_vertex {x : X} (h : OnSupport a S (b x)) (T : Set I) :
    OnSupport a T (b x) ∨ OnSupport a (S \ T) (b x) := by
  obtain ⟨U,hu,pos,ht⟩ := h
  by_cases sm : U.Small (· ∈ T)
  · right
    refine ⟨U,hu,fun bad => pos (U.subset_small (U.union_small sm bad) ?_),ht⟩
    exact fun _ p => or_iff_not_imp_left.mpr fun e => ⟨p,e⟩
  exact Or.inl ⟨U,hu,sm,ht⟩

/-- The estimate for the complete orbit uses just the first-step error. -/
theorem route_split (hr : ∀ i, (a i).IsRegular) (us : UnsplitSpectrum a T)
    (step : ∀ y x, OnSupport a T (b y) → R y x → OnSupport a H (b x)) (S : Set I) :
    spectralExpansion a b (routeRow a b R) S ⊆
      T ∪ spectralExpansion a b (routeRow a b R) ((S ∪ H) \ T) := by
  rintro i ⟨y,hy,x,p,eq⟩
  let D := (S ∪ H) \ T
  have trace : OnSupport a T (b x) ∨
      ∃ z, OnSupport a D (b z) ∧ Relation.ReflTransGen R z x := by
    clear eq
    induction p with
    | refl =>
      obtain ht | hd := route_split_vertex (hy.mono (show S ⊆ S ∪ H from subset_union_left)) T
      · exact Or.inl ht
      exact Or.inr ⟨_,hd,.refl⟩
    | tail _ e ih =>
      obtain ht | ⟨z,hz,q⟩ := ih
      · obtain hs | hd := route_split_vertex ((step _ _ ht e).mono
          (show H ⊆ S ∪ H from subset_union_right)) T
        · exact Or.inl hs
        exact Or.inr ⟨_,hd,.refl⟩
      exact Or.inr ⟨z,hz,.tail q e⟩
  obtain ht | ⟨z,hz,q⟩ := trace
  · left
    by_contra hi
    exact us _ ht (eq ▸ (show OnSupport a Tᶜ (a i) from subset_pcfClosure hr Tᶜ hi))
  exact Or.inr ⟨z,hz,x,q,eq⟩

end InfinitaryCombinatorics.PCF
