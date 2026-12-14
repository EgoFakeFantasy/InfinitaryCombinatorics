import InfinitaryCombinatorics.Forcing.SacksMaster
import InfinitaryCombinatorics.Forcing.MasterReading
import InfinitaryCombinatorics.Forcing.Preservation

/-! A local countable cover suffices to prevent a new countable
cofinal sequence. The cover depends on a stronger condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks
variable {X : Type} {v : ℕ → X → Algebra}

theorem countable_cover (hv : PartitionName v) (p : Poset) :
    ∃ q ≤ p, ∃ S : Set X, S.Countable ∧ ∀ n, cone q ≤ event (v n) (· ∈ S) :=
  properOnClub.countable_cover hv p

theorem no_collapse (hv : PartitionName v) (big : ℵ₀ < #X) :
    (⨅ x, ⨆ i, v i x) = ⊥ :=
  properOnClub.no_collapse hv big

theorem no_countable_cofinal [Preorder X] (hv : PartitionName v) (big : ℵ₀ < Order.cof X) :
    (⨅ x, ⨆ i, event (v i) (fun y => x ≤ y)) = ⊥ :=
  properOnClub.no_countable_cofinal hv big

end Sacks

end InfinitaryCombinatorics.Forcing
