import InfinitaryCombinatorics.PCF.SpectralFlexibleTrail

/-!
# The first paid exit

While a trail remains in a test, the local rule can be queried
with that same test. Only edges departing from it cost anything.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- No union is taken across the choices available at an unpaid step. -/
theorem flexible_split (hr : ∀ i, (a i).IsRegular) (us : UnsplitSpectrum a T)
    (step : ∀ y x, OnSupport a T (b y) → R y x → OnSupport a H (b x)) (S : Set I) :
    spectralExpansion a b (flexibleRow a b R) S ⊆
      T ∪ spectralExpansion a b (flexibleRow a b R) ((S ∪ H) \ T) := by
  rintro i ⟨y,hy,w⟩
  have first (x) (hit : OnSupport a (S ∪ H) (b x)) :
      OnSupport a T (b x) ∨ OnSupport a ((S ∪ H) \ T) (b x) :=
    (hit.split T).imp_left fun t => t.mono inter_subset_right
  obtain ht|out := first y (hy.mono subset_union_left)
  · clear hy
    change FlexibleTrail a b R i y at w
    induction y using (InvImage.wf b Cardinal.lt_wf).induction with
    | h y ih =>
      cases w with
      | root eq =>
        left
        by_contra hi
        exact us _ ht (eq ▸ (show OnSupport a Tᶜ (a i) from subset_pcfClosure hr Tᶜ hi))
      | @edge _ x r lt sub =>
        obtain hit|out := first x ((step y x ht r).mono subset_union_right)
        · exact ih x lt hit sub
        exact Or.inr ⟨x,out,sub⟩
      | localStep f low seen sub =>
        exact ih (f T us ht) (low T us ht) (seen T us ht) (sub T us ht)
  exact Or.inr ⟨y,out,w⟩

end InfinitaryCombinatorics.PCF
