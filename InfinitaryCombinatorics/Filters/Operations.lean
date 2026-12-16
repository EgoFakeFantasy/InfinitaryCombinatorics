import InfinitaryCombinatorics.Filters.Points
import InfinitaryCombinatorics.Filters.Constructions
import InfinitaryCombinatorics.MAD.Ideal

/-! Compare orthogonality for ideals and for almost disjoint families.
This entry re-exports the ideal constructions for existing clients. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set
universe u
variable {X : Type u} (J : SetIdeal X)

theorem orthogonal_small (s : Set X) :
    (orthogonal J).Small (· ∈ s) ↔ s ∈ MADTheory.Orthogonal {a : Set X | J.Small (· ∈ a)} := Iff.rfl

end InfinitaryCombinatorics.SetIdeal
