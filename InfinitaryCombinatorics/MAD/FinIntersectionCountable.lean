import InfinitaryCombinatorics.Invariants.CountableSplitting
import InfinitaryCombinatorics.MAD.FinIntersection

/-! Cardinal characteristics: every countable family is finitely intersecting, and `ℵ₁ ≤ 𝔰 ≤ 𝔠` for
the splitting number. -/

namespace InfinitaryCombinatorics
open Set Cardinal

/-- Countability alone suffices: no AD hypothesis and no restriction on the base type. -/
theorem finIntersecting_of_countable {X : Type*} (A : Set (Set X)) (hA : A.Countable) :
    R0.FinIntersecting A := by
  apply R0.finIntersecting_of_nonsplitting_traces
  intro C hS
  exact Splitting_not_countable hS (hA.image (R0.trace C))

end InfinitaryCombinatorics
