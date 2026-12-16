import InfinitaryCombinatorics.Forcing.Boolean.Eventually
import InfinitaryCombinatorics.Forcing.Boolean.ZFC
import InfinitaryCombinatorics.Forcing.RandomBounding

/-! A single ground bound works in every point quotient. Choose it
before passing to a point, using the Boolean completion of random forcing. -/

namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory.Definitional.Project MeasureTheory Invariants
variable {Ω : Type} [MeasurableSpace Ω]

/-- The ground function is uniform over all points. Its assignment codes
the graph of the name and the region strictly above the chosen bound. -/
theorem random_ground_bound (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    {v : ℕ → ℕ → Completion (Random.Poset μ)} (hv : PartitionName v) :
    ∃ g : ℕ → ℕ, ∀ U : Point (Completion (Random.Poset μ)),
      U.model.Models YesMetaZFC.SetTheory.ZFC ∧
      Formula.satisfies (U.env (Eventually.params v (checkName _ g))) Eventually.formula := by
  let _ : Nonempty (Random.Poset μ) :=
    ⟨⟨_, MeasurableSet.univ, NeZero.ne (μ Set.univ)⟩⟩
  obtain ⟨g,hg⟩ := (Random.bounding μ).global_bound (Random.ccc μ).completion hv
  refine ⟨g, fun U => ⟨U.models_zfc, ?_⟩⟩
  rw [U.truth, Eventually.formula_value, hg]
  exact U.top

end InfinitaryCombinatorics.Forcing.Boolean
