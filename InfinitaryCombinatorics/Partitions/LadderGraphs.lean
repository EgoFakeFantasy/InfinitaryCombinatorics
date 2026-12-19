import InfinitaryCombinatorics.Foundations.OrdinalLadders
import InfinitaryCombinatorics.Partitions.PairColoring

/-! The lower-neighbour, ladder-like and regressive colouring conditions. -/

namespace InfinitaryCombinatorics
open Set
universe u

/-- Lower neighbours, written in the ambient ordinal rather than the vertex subtype. -/
def lowerNeighbors {κ : Ordinal.{u}} (G : SimpleGraph (Set.Iio κ)) (α : Set.Iio κ) :
    Set Ordinal.{u} := {β | ∃ hβ : β < κ, β < α.val ∧ G.Adj ⟨β, hβ⟩ α}

def LadderLike {κ : Ordinal.{u}} (G : SimpleGraph (Set.Iio κ)) : Prop :=
  ∀ α, (lowerNeighbors G α).Finite ∨
    ∃ C : Ladder α.val, lowerNeighbors G α = Set.range C.seq

/-- Uncountable chromaticity is stated via absence of a Nat-valued proper coloring. -/
def HajnalMate {κ : Ordinal.{u}} (G : SimpleGraph (Set.Iio κ)) : Prop :=
  LadderLike G ∧ ¬ Nonempty (G.Coloring ℕ)

def RegressiveUncolorable {κ : Ordinal.{u}} (G : SimpleGraph (Set.Iio κ)) : Prop :=
  ¬ ∃ c : G.Coloring (Set.Iio κ), ∀ α, Order.IsSuccLimit α.val → (c α).val < α.val

end InfinitaryCombinatorics
