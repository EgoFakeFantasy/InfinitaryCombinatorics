import InfinitaryCombinatorics.PCF.SpectralRouteSplit

/-!
# Every finite descent is paid by one common bound

Induction is on a cofinality threshold, not on a bound on path
length. It therefore works for unrestricted variation of the path
with the coordinate and does not need a countably complete ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {S : Set I}

/-- One-step control suffices even when all levels are used at once. -/
theorem RouteControl.small (h : RouteControl a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {τ : Cardinal.{u}} (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ (spectralExpansion a b (routeRow a b R) S)) := by
  refine small_of_generator_split (F := spectralExpansion a b (routeRow a b R))
    hr hp spectralExpansion_empty ?_ hs
  intro μ hμ
  obtain ⟨T, H, ht, us, hex, step⟩ := h μ hμ
  exact ⟨T, Set.ofPred H, ht, hex, route_split hr us step⟩

/-- All routes together give a transfer table. -/
theorem RouteControl.table (h : RouteControl a b R) (route : SpectralRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ok : ∀ y, Possible a (b y)) :
    (∀ y, Generates a (b y) (routeRow a b R y)) ∧
      SpectralTransfer a b (routeRow a b R) := by
  have bound : SpectralExpansionBound a b (routeRow a b R) := by
    intro ν hn
    obtain ⟨T,ht⟩ := progressive_generator hr hp hn
    exact ⟨T,ht,h.small hr hp ht.small⟩
  refine ⟨?_, bound.transfer hr hp ok⟩
  intro y
  apply (bound.generates_iff hr hp (ok y)).mpr
  intro hy
  obtain ⟨i, outside, inside⟩ := route.meets (y := y) hy
  exact outside inside

end InfinitaryCombinatorics.PCF
