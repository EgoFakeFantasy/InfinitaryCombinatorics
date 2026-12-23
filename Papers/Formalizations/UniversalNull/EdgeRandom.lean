import Formalizations.UniversalNull.PathEndpoints

/-! Action of a common random input on arbitrary incidences in a diagram. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {R W X Y Z H K : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra Z]
    [CompleteBooleanAlgebra H] [CompleteBooleanAlgebra K]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ]

def Endpoint.enter (X : Type u) [CompleteBooleanAlgebra X] : Endpoint X (Extension γ X) :=
  ⟨extend γ X,extend_inj _⟩

def Endpoint.random (f : Endpoint X Y) : Endpoint (Extension γ X) (Extension γ Y) :=
  ⟨rebase γ f.map,rebase_inj _ _ f.inj⟩

theorem Endpoint.enter_strict (X : Type u) [CompleteBooleanAlgebra X] :
    (Endpoint.enter γ X).Strict :=
  ⟨fullProbability _ _⟩

theorem Endpoint.random_square (f : Endpoint X Y) :
    f.Lifts (f.random γ) (Endpoint.enter γ X) (Endpoint.enter γ Y) :=
  PathSquare.random _ f.inj

theorem Endpoint.Strict.random {f : Endpoint X Y} (h : f.Strict) : (f.random γ).Strict :=
  Endpoint.lift_strict (f.random_square γ) h

theorem Endpoint.random_then (f : Endpoint X Y) (g : Endpoint Y Z) :
    (f.thenMap g).random γ = (f.random γ).thenMap (g.random γ) :=
  Endpoint.ext fun v => (rebase_comp γ f.map g.map v).symm

theorem Endpoint.random_id (X : Type u) [CompleteBooleanAlgebra X] :
    (Endpoint.ident X).random γ = Endpoint.ident (Extension γ X) :=
  Endpoint.ext (rebase_id _)

theorem Endpoint.enter_comm (f : Endpoint X Y) :
    (Endpoint.enter γ X).thenMap (f.random γ) = f.thenMap (Endpoint.enter γ Y) := rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
