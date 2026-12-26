import InfinitaryCombinatorics.Principles.Diamond

/-! # Diamond relative to a specified collection of sets

For an inner model, the tests for stationarity range over its clubs
and the targets range over its subsets of the ordinal. The sequence
itself must have a graph in that model. These conditions specialize
to ordinary diamond when the collections are full.
-/

namespace InfinitaryCombinatorics
open Set
universe u
variable {X : Type u} [LinearOrder X]

/-- All the clubs from the given collection meet the set. -/
def StationaryRelative (sets : Set X → Prop) (S : Set X) : Prop :=
  ∀ C, sets C → IsClub C → (S ∩ C).Nonempty

/-- Pointwise trace requirement for one specified sequence. -/
def GuessesRelative (sets : Set X → Prop) (S : Set X) (d : X → Set X) : Prop :=
  (∀ i, d i ⊆ Iio i) ∧ ∀ A, sets A →
    StationaryRelative sets {i | i ∈ S ∧ d i = A ∩ Iio i}

/-- The whole graph, as well as all tests, belongs to the indicated collections. -/
def DiamondRelative (sets : Set X → Prop) (graphs : (X → Set X) → Prop) (S : Set X) : Prop :=
  ∃ d, graphs d ∧ GuessesRelative sets S d

variable {S : Set X} {sets : Set X → Prop} {graphs : (X → Set X) → Prop}

theorem StationaryRelative.full_iff (all : ∀ C, sets C) :
    StationaryRelative sets S ↔ Stationary S :=
  ⟨fun h C => h C (all C),fun h C _ => h C⟩

theorem DiamondRelative.full_iff (all : ∀ C, sets C) (allGraphs : ∀ d, graphs d) :
    DiamondRelative sets graphs S ↔ DiamondOn S := by
  constructor
  · rintro ⟨d,_,s,g⟩
    exact ⟨d,s,fun A => (StationaryRelative.full_iff all).mp (g A (all A))⟩
  rintro ⟨d,s,g⟩
  exact ⟨d,allGraphs d,s,fun A _ => (StationaryRelative.full_iff all).mpr (g A)⟩

/-- The forward implication requires no assumption on other graphs. -/
theorem GuessesRelative.diamond {d : X → Set X} (h : GuessesRelative sets S d)
    (all : ∀ A, sets A) : DiamondOn S :=
  ⟨d,h.1,fun A => (StationaryRelative.full_iff all).mp (h.2 A (all A))⟩

theorem Stationary.relative (h : Stationary S) (sets : Set X → Prop) :
    StationaryRelative sets S := fun C _ => h C

end InfinitaryCombinatorics
