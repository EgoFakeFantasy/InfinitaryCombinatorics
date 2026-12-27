import InfinitaryCombinatorics.Principles.Morass

/-! # Continuous chains of small ordinals

The transition into a limit can omit points individually. Their
ranges taken together must cover the entire limit order.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo

universe u

/-- The comparison data carried by one moving coordinate. -/
structure OrdinalDiagram (κ Γ : Ordinal.{u}) where
  length_le : Γ ≤ κ
  width : Γ.ToType → Ordinal.{u}
  narrow : ∀ i, width i < κ
  leg : ∀ i j, i < j → ((width i).ToType ↪o (width j).ToType)
  compose : ∀ i j k (ij : i < j) (jk : j < k) x,
    leg j k jk (leg i j ij x) = leg i k (ij.trans jk) x
  cover : ∀ j, (∃ i, i < j) → (¬ ∃ i, LastBefore i j) →
    ∀ z : (width j).ToType, ∃ i, ∃ ij : i < j, z ∈ Set.range (leg i j ij)

end InfinitaryCombinatorics.MorassTwo
