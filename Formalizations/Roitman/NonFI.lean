import Formalizations.Roitman.Bridge
import Formalizations.Classics.Intervals
import Formalizations.R0.Predecessor

namespace InfinitaryCombinatorics.Formalizations.Roitman
open Cardinal Invariants MADTheory

/-- At the first uncountable dominating number we may require a
minimum-size MAD witness to fail finite intersecting. The witness
comes from the R0 replacement theorem, not a claim about every MAD. -/
theorem exists_nonFI_mad_of_d_eq_aleph_one (hd : dominatingNumber = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = ℵ₁ ∧ ¬ _root_.R0.FinIntersecting A := by
  have ha := a_eq_aleph_one_of_d_eq_aleph_one hd
  have hs : _root_.R0.splittingNumber ≤ almostDisjointnessNumber :=
    Classics.splitting_le_dominating.trans_eq (hd.trans ha.symm)
  obtain ⟨A, hA, he, hn⟩ := R0.nonFinIntersecting_mad_size_a_iff.mpr hs
  exact ⟨A, hA, he.trans ha, hn⟩

end InfinitaryCombinatorics.Formalizations.Roitman
