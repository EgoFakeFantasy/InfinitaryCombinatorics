import InfinitaryCombinatorics.Principles.MorassTwo.OrdinalDiagram

/-! # A covering cone on a continuous chain of κ small ordinals

The terminal ordinal may be as large as any order of cardinality κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo

universe u

/-- One common target, covered by the comparison maps from the proper stages. -/
structure OrdinalCone {κ : Ordinal.{u}} (d : OrdinalDiagram κ κ) (δ : Ordinal.{u}) where
  leg : ∀ i, (d.width i).ToType ↪o δ.ToType
  compose : ∀ i j (ij : i < j) x, leg j (d.leg i j ij x) = leg i x
  cover : ∀ z, ∃ i, z ∈ Set.range (leg i)

end InfinitaryCombinatorics.MorassTwo
