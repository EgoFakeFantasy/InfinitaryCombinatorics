import Formalizations.UniversalNull.CrossColumn

/-! Splitting a tuple before or after adjoining a common input. The
identity holds on the whole triple random extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace
variable {Ω Γ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Γ] [CountablyGenerated Δ]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure Γ} [IsProbabilityMeasure γ]
    {δ : Measure Δ} [IsProbabilityMeasure δ]

open KeyFiltration DiagonalDensity

abbrev asComplete (e : A ≃o B) := CompleteLatticeHom.OrderIso.toCompleteLatticeHom e

theorem asComplete_apply (e : A ≃o B) (v : A) : asComplete e v = e v := rfl

theorem exchange_test (γ : Measure Γ) [IsProbabilityMeasure γ] (A : Type u)
    [CompleteBooleanAlgebra A] {H : Set Ω} (m : MeasurableSet H) :
    exchange γ μ A (inputEvent μ (Extension γ A) H) =
      extend γ _ (inputEvent μ A H) := by
  rw [← rebase_test (μ := μ) (extend γ A) m,exchange_second]

variable {I J : Type} [Fintype I] [Fintype J]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

theorem split_base (I J : Type) [Fintype I] [Fintype J] (v : A) :
    splitTuple A b a I J (extend _ _ v) =
      extend _ _ (extend _ _ v) := by
  rw [← pick_base b a (inLeft I J),split_prefix]

theorem split_rebase (I J : Type) [Fintype I] [Fintype J]
    (i : CompleteLatticeHom A B) (v : Extension (inputs b a (I ⊕ J)) A) :
    splitTuple B b a I J (rebase _ i v) =
      rebase _ (rebase _ i) (splitTuple A b a I J v) := by
  apply (flatten _ _ B).injective
  rw [flatten_natural]
  apply (present _ B).injective
  rw [split_eq,rebase_eq,rebase_eq,split_eq]
  exact congrArg (present _ B) (changeInput_rebase (joinInputs I J).measurable
    (join_preserving (I := I) (J := J) b a).quasiMeasurePreserving i v)

set_option maxHeartbeats 900000 in
theorem split_exchange (γ : Measure Γ) [IsProbabilityMeasure γ] (I J : Type)
    [Fintype I] [Fintype J] (v : Extension γ (Extension (inputs b a (I ⊕ J)) A)) :
    splitTuple (Extension γ A) b a I J (exchange (inputs b a (I ⊕ J)) γ A v) =
      rebase (inputs b a J) (asComplete (exchange (inputs b a I) γ A))
        (crossColumn γ (splitTuple A b a I J) v) := by
  let p := (splitTuple (Extension γ A) b a I J).comp
    (asComplete (exchange (inputs b a (I ⊕ J)) γ A))
  let q := (rebase (inputs b a J) (asComplete (exchange (inputs b a I) γ A))).comp
    (crossColumn γ (splitTuple A b a I J))
  have pq : p = q := by
    apply random_ext
    · intro z
      have k : (asComplete (exchange (inputs b a I) γ A)).comp (extend γ _) =
          rebase (inputs b a I) (extend γ A) := CompleteLatticeHom.ext (exchange_first γ)
      simp only [p,q,CompleteLatticeHom.comp_apply,asComplete_apply,exchange_first,split_rebase,
        cross_old,rebase_comp,k]
    intro H m
    simp only [p,q,CompleteLatticeHom.comp_apply,asComplete_apply,exchange_test _ _ m,split_base,
      cross_eq,rebase_test _ m,rebase_comm]
  exact DFunLike.congr_fun pq v

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
