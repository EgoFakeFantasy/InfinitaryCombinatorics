import InfinitaryCombinatorics.Forcing.Boolean.Cover
import InfinitaryCombinatorics.Forcing.Boolean.Substitution
import InfinitaryCombinatorics.Forcing.Preservation
import InfinitaryCombinatorics.Forcing.Completion
import InfinitaryCombinatorics.Forcing.Random

/-! A Project formula consuming external Judah–Shelah goodness.
The two indices are host types. Each response is coded by the set of
indices it hits, with the original Boolean values as membership weights. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open Invariants.Relational Cardinal
universe u

variable {B X Y I J N : Type u} [CompleteBooleanAlgebra B] {R : X → Y → Prop}
  {θ κ : Cardinal.{u}} {f : I → X}

/-- The estimate and formula have literally the same coefficient algebra. -/
theorem no_cover {w : N → X → B} (good : Good R θ w)
    (hf : Strong R κ f) (hk : κ.IsRegular) (le : θ ≤ κ)
    (small : #J < #I) (names : J → N) :
    value (coverArgs fun j i => w (names j) (f i)) cover = ⊥ := by
  rw [cover_value]
  exact good.noCover hf hk le small names

/-- A family of partition names for ground responses. The chain condition
produces the small witness sets. They are not supplied by the caller. -/
theorem ground_no_cover [Nontrivial B] (cc : ChainCondition θ B)
    (hf : Strong R κ f) (hk : κ.IsRegular) (le : θ ≤ κ)
    (small : #J < #I) {w : J → Y → B} (hw : PartitionName w) :
    value (coverArgs fun j i => event (w j) (R (f i))) cover = ⊥ := by
  have good : Good R θ (fun j x => event (w j) (R x)) :=
    fun j => cc.good_ground R (hw.1 j) (hw.2 j)
  exact no_cover good hf hk le small id

open MeasureTheory in
/-- Concrete random forcing, for an arbitrary nonzero finite measure.
A response is allowed to depend on the generic via its partition. -/
theorem random_no_cover {Ω X Y I J : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {R : X → Y → Prop} {f : I → X} (hf : Strong R ℵ₁ f) (small : #J < #I)
    {w : J → Y → Completion (Random.Poset μ)} (hw : PartitionName w) :
    value (coverArgs fun j i => event (w j) (R (f i))) cover = ⊥ := by
  letI : Nonempty (Random.Poset μ) :=
    ⟨⟨_, MeasurableSet.univ, NeZero.ne (μ Set.univ)⟩⟩
  exact ground_no_cover (Random.ccc μ).completion hf isRegular_aleph_one le_rfl small hw

end InfinitaryCombinatorics.Forcing.Boolean
