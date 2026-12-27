import InfinitaryCombinatorics.Principles.MorassTwo.OrdinalDiagram

/-! # Ordered systems with branching

The order of construction can interleave branches. An edge records
a requested comparison. Specified predecessors of one vertex must
factor through one another. At a nonzero limit they must be cofinal
both in time and, by their combined images, in the stronger sense
of covering the target order.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo

universe u

structure OrdinalForest (κ Γ : Ordinal.{u}) where
  length_le : Γ ≤ κ
  width : Γ.ToType → Ordinal.{u}
  narrow : ∀ i, width i < κ
  edge : Γ.ToType → Γ.ToType → Prop
  earlier : ∀ {i j}, edge i j → i < j
  leg : ∀ i j, edge i j → ((width i).ToType ↪o (width j).ToType)
  factor : ∀ {i j k} (a : edge i k) (b : edge j k), i < j →
    ∃ c : edge i j, ∀ x, leg j k b (leg i j c x) = leg i k a x
  parent : ∀ {p j}, LastBefore p j → ∃ i, edge i j ∧ ∀ r, edge r j → r ≤ i
  limit : ∀ j, (∃ i, i < j) → (¬ ∃ i, LastBefore i j) →
    (∀ k < j, ∃ i, edge i j ∧ k < i) ∧
    ∀ z : (width j).ToType, ∃ i, ∃ e : edge i j, z ∈ Set.range (leg i j e)

end InfinitaryCombinatorics.MorassTwo
