import InfinitaryCombinatorics.Forcing.Boolean

open Set Cardinal InfinitaryCombinatorics

open Forcing Forcing.Boolean Invariants.Relational MeasureTheory in
example {Ω X Y I J : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NeZero μ] (U : Point (Completion (Forcing.Random.Poset μ)))
    {R : X → Y → Prop} {f : I → X} (hf : Strong R ℵ₁ f) (small : #J < #I)
    {w : J → Y → Completion (Forcing.Random.Poset μ)} (hw : PartitionName w) :
    ¬ YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
      (U.env (coverArgs fun j i => event (w j) (R (f i)))) cover :=
  U.random_not_satisfies_cover μ hf small hw
