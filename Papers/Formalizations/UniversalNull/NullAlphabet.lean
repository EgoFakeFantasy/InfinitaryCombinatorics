import Formalizations.UniversalNull.GroveDigits
import Formalizations.UniversalNull.NullProduct
import Formalizations.UniversalNull.NullLimit
import Formalizations.UniversalNull.NullRandom
import Mathlib.Topology.ClopenBox

/-! The countable alphabet of clopen subsets of Cantor space. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

abbrev Window := Clopens Bits

theorem countable_windows : Countable Window :=
  Clopens.countable_iff_secondCountable.mpr inferInstance

def windowAt : ℕ → Window := by
  letI : Countable Window := countable_windows
  exact (exists_surjective_nat Window).choose

theorem windowAt_surj : Function.Surjective windowAt := by
  letI : Countable Window := countable_windows
  exact (exists_surjective_nat Window).choose_spec

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
