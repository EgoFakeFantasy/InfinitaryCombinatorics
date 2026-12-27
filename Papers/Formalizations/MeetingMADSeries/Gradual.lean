import Formalizations.MeetingMADSeries.Additive
import Formalizations.MeetingMADAdditive.GradualDichotomy

namespace Formalizations.MeetingMADSeries

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.MADTheory
open Formalizations.MeetingMAD Formalizations.MeetingMADAdditive
open scoped NNReal

/-- The exact square-cone criterion for proper gradually fragmented
ideals on the original natural-number domain. The tall branch is
excluded by a literal proper tall summable subideal. -/
theorem gradually_fragmented_square_iff_nontall {C : RowSystem}
    (P : NaturalPartition C) {φ : FragmentedNorm C}
    (hp : (fragmentedIdeal φ).IsProper) (hg : GraduallyFragmented φ) :
    Katetov (fragmentedIdeal φ) squareIdeal ↔ ¬ Tall (fragmentedIdeal φ) := by
  constructor
  · intro h ht
    obtain ⟨v,_,_,hv,hmap⟩ := gradually_fragmented_summable_subideal P hp ht hg
    have hfin : ∀ U : Set ℕ, U.Finite → (summableIdeal v).Small (· ∈ U) := by
      intro U hU
      rw [summable_eq_exh]
      exact (weight_submeasure v).finite_exh hU
    exact no_tall_pIdeal_below_square (summableIdeal v) hfin hv (summable_pIdeal v)
      ((show Katetov (summableIdeal v) (fragmentedIdeal φ) from ⟨id,hmap⟩).trans h)
  · intro hn
    exact ((gradually_fragmented_edFin_iff_nontall P hp hg).mpr hn).trans edFin_katetov_square

/-- Every ordinary MAD is already nonreducible to a nontall
fragmented ideal; no inner-model premise is needed. -/
theorem fragmented_nontall_every_mad {C : RowSystem} (P : NaturalPartition C)
    {φ : FragmentedNorm C} (hn : ¬ Tall (fragmentedIdeal φ))
    {A : Set (Set ℕ)} (hA : MAD A) :
    ¬ Katetov (generatedIdeal A) (fragmentedIdeal φ) := by
  intro h
  exact (mad_iff_not_katetov_fin hA.1).mp hA
    (h.trans (fragmented_nontall_katetov_fin P hn))

#print axioms gradually_fragmented_square_iff_nontall
#print axioms fragmented_nontall_every_mad

end Formalizations.MeetingMADSeries
