import InfinitaryCombinatorics.PCF.SpectralFlexibleSplit

/-!
# Paying only for the fixed edges

The induction decreases the true threshold. In particular there is
no assumption on the possible depth of locally justified moves.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {S : Set I}

/-- One-step control suffices even when all levels are used at once. -/
theorem RouteControl.flexible_small (h : RouteControl a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {τ : Cardinal.{u}} (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ (spectralExpansion a b (flexibleRow a b R) S)) := by
  refine small_of_generator_split (F := spectralExpansion a b (flexibleRow a b R))
    hr hp spectralExpansion_empty ?_ hs
  intro μ hμ
  obtain ⟨T, H, ht, us, hex, step⟩ := h μ hμ
  exact ⟨T, Set.ofPred H, ht, hex, flexible_split hr us step⟩

/-- All routes together give a transfer table. -/
theorem RouteControl.flexible_table (h : RouteControl a b R) (route : FlexibleRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (all : ∀ ν, Possible a ν → ν ∈ range b) (ok : ∀ y, Possible a (b y)) :
    (∀ y, Generates a (b y) (flexibleRow a b R y)) ∧
      SpectralTransfer a b (flexibleRow a b R) := by
  have bound : SpectralExpansionBound a b (flexibleRow a b R) := by
    intro ν hn
    obtain ⟨T,ht⟩ := progressive_generator hr hp hn
    exact ⟨T,ht,h.flexible_small hr hp ht.small⟩
  refine ⟨?_, bound.transfer hr hp ok⟩
  intro y
  apply (bound.generates_iff hr hp (ok y)).mpr
  intro hy
  obtain ⟨i, outside, inside⟩ := route.meets hr all (y := y) hy
  exact outside inside

end InfinitaryCombinatorics.PCF
