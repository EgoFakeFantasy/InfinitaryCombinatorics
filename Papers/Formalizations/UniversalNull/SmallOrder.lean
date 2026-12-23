import Formalizations.UniversalNull.TableEstimate

/-! The size of the stationary index order is fixed before the
preparations are chosen. No index set of types is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

abbrev TableAlphabet (s : CutLaw) := Shrink.{0} (AllTables.{0} s)

def smallBound (_s : CutLaw) : Cardinal.{0} := 𝔠

theorem smallBound_big (s : CutLaw) : 𝔠 ≤ smallBound s := le_rfl

theorem small_enough (s : CutLaw) : EnoughTables s (2 ^ smallBound s) :=
  continuum_enough s

abbrev SmallIndex (s : CutLaw) := PCF.Point (Order.succ (2 ^ smallBound s))

theorem small_wide (s : CutLaw) : WideOrder (SmallIndex s) (2 ^ smallBound s) :=
  wide_window _ (smallBound_big s)

instance (s : CutLaw) : Nonempty (SmallIndex s) :=
  PCF.point_nonempty (isRegular_succ
    (aleph0_le_continuum.trans ((smallBound_big s).trans (cantor _).le)))

instance (s : CutLaw) : NoMaxOrder (SmallIndex s) :=
  Cardinal.noMaxOrder (aleph0_le_continuum.trans (small_wide s).big |>.trans (Order.lt_succ _).le)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
