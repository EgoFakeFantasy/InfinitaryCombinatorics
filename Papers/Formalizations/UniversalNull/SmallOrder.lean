import Formalizations.UniversalNull.SmallTables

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

def smallBound (s : CutLaw) : Cardinal.{0} :=
  max 𝔠 (max #Layout.{0} #(TableAlphabet s))

theorem smallBound_big (s : CutLaw) : 𝔠 ≤ smallBound s := le_max_left _ _

theorem small_enough (s : CutLaw) : EnoughTables s (2 ^ smallBound s) := by
  have l := (cantor (smallBound s)).le
  constructor
  · exact (le_max_of_le_right (le_max_left _ _)).trans l
  intro a b
  let f (t : WitnessTable s a b) : AllTables.{0} s := ⟨a,b,t⟩
  have i : Function.Injective f := by
    intro x y e
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
  let g : AllTables.{0} s ≃ TableAlphabet s := equivShrink _
  exact ⟨TableAlphabet s,(le_max_of_le_right (le_max_right _ _)).trans l,
    ⟨⟨g ∘ f,g.injective.comp i⟩⟩⟩

abbrev SmallIndex (s : CutLaw) := PCF.Point (Order.succ (2 ^ smallBound s))

theorem small_wide (s : CutLaw) : WideOrder (SmallIndex s) (2 ^ smallBound s) :=
  wide_window _ (smallBound_big s)

instance (s : CutLaw) : Nonempty (SmallIndex s) :=
  PCF.point_nonempty (isRegular_succ
    (aleph0_le_continuum.trans ((smallBound_big s).trans (cantor _).le)))

instance (s : CutLaw) : NoMaxOrder (SmallIndex s) :=
  Cardinal.noMaxOrder (aleph0_le_continuum.trans (small_wide s).big |>.trans (Order.lt_succ _).le)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
