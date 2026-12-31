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
    {R : X → X → Prop} {T H : Set I}

/-- The estimate for the complete orbit uses just the first-step error. -/
theorem route_split (hr : ∀ i, (a i).IsRegular) (us : UnsplitSpectrum a T)
    (step : ∀ y x, OnSupport a T (b y) → R y x → OnSupport a H (b x)) (S : Set I) :
    spectralExpansion a b (routeRow a b R) S ⊆
      T ∪ spectralExpansion a b (routeRow a b R) ((S ∪ H) \ T) := by
  rintro i ⟨y,hy,x,p,eq⟩
  let D := (S ∪ H) \ T
  have first (x) (hit : OnSupport a (S ∪ H) (b x)) :
      OnSupport a T (b x) ∨ OnSupport a D (b x) :=
    (hit.split T).imp_left fun t => t.mono inter_subset_right
  have trace : OnSupport a T (b x) ∨
      ∃ z, OnSupport a D (b z) ∧ Relation.ReflTransGen R z x := by
    clear eq
    induction p with
    | refl =>
      obtain ht | hd := first _ (hy.mono subset_union_left)
      · exact Or.inl ht
      exact Or.inr ⟨_,hd,.refl⟩
    | tail _ e ih =>
      obtain ht | ⟨z,hz,q⟩ := ih
      · obtain hs | hd := first _ ((step _ _ ht e).mono subset_union_right)
        · exact Or.inl hs
        exact Or.inr ⟨_,hd,.refl⟩
      exact Or.inr ⟨z,hz,.tail q e⟩
  obtain ht | ⟨z,hz,q⟩ := trace
  · left
    by_contra hi
    exact us _ ht (eq ▸ (show OnSupport a Tᶜ (a i) from subset_pcfClosure hr Tᶜ hi))
  exact Or.inr ⟨z,hz,x,q,eq⟩

end InfinitaryCombinatorics.PCF
