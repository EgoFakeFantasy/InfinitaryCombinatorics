import Formalizations.UniversalNull.GrowingCompatible

/-! Explicit density in the top and the local algebras. These are
the continuity conditions one needs when using a limit as the next
stage of a longer chain. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I κ : Type u} [LinearOrder κ] {s : CutLaw} {G : Routes I}

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D)
variable [WellFoundedLT κ] (p : E.Regular)

theorem Growing.dense_top (z : E.tops.limit) (n : z ≠ ⊥) :
    ∃ r x, (E.into p r).out.map x ≠ ⊥ ∧ (E.into p r).out.map x ≤ z :=
  E.tops.dense z n

theorem Growing.dense_y (i) (z : (E.limit.cut i).Y) (n : z ≠ ⊥) :
    ∃ t : A.atMark i, ∃ x, (E.enter i t).y.map x ≠ ⊥ ∧ (E.enter i t).y.map x ≤ z :=
  (E.y i).dense z n

theorem Growing.dense_x (i) (z : (E.limit.cut i).X) (n : z ≠ ⊥) :
    ∃ t : A.atMark i, ∃ x, (E.enter i t).x.map x ≠ ⊥ ∧ (E.enter i t).x.map x ≤ z :=
  (E.x i).dense z n

theorem Growing.dense_pos (i) (F : Type) [PinSet F] (z : (E.limit.cut i).A F) (n : z ≠ ⊥) :
    ∃ t : A.atMark i, ∃ x, (E.enter i t).arrow.pos F x ≠ ⊥ ∧
      (E.enter i t).arrow.pos F x ≤ z :=
  ((E.column i).sampler.aChain F).dense z n

theorem Growing.dense_u (i) (F : Type) [PinSet F] (z : (E.limit.cut i).U F) (n : z ≠ ⊥) :
    ∃ t : A.atMark i, ∃ x, (E.enter i t).arrow.u F x ≠ ⊥ ∧
      (E.enter i t).arrow.u F x ≤ z :=
  ((E.column i).sampler.uChain F).dense z n


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
