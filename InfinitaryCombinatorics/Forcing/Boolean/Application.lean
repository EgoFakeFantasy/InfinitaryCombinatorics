import InfinitaryCombinatorics.Forcing.Boolean.Preservation
import InfinitaryCombinatorics.Forcing.Boolean.Soundness

/-! A consumer at the Project semantics boundary. The quantified
candidates and responses are interpreted inside the point quotient. -/

namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory.Definitional.Project
open Invariants.Relational Cardinal MeasureTheory

theorem Point.random_not_satisfies_cover {Ω X Y I J : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    (U : Point (Completion (Random.Poset μ)))
    {R : X → Y → Prop} {f : I → X} (hf : Strong R ℵ₁ f) (small : #J < #I)
    {w : J → Y → Completion (Random.Poset μ)} (hw : PartitionName w) :
    ¬ Formula.satisfies
      (U.env (coverArgs fun j i => event (w j) (R (f i)))) cover := by
  rw [U.truth, random_no_cover μ hf small hw]
  exact U.bot

end InfinitaryCombinatorics.Forcing.Boolean
