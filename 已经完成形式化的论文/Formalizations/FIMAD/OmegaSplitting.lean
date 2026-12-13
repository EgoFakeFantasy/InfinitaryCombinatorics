import Formalizations.FIMAD.DowCardinal
import InfinitaryCombinatorics.Invariants.Splitting

/-! Simultaneous splitting and the cardinal configuration used by the paper.
The configuration is an explicit hypothesis; no forcing model is postulated. -/

set_option autoImplicit false

namespace InfinitaryCombinatorics.Formalizations.FIMAD
open Set Cardinal
open InfinitaryCombinatorics.Formalizations.R0 (almostDisjointnessNumber)

export InfinitaryCombinatorics.Invariants (
  risingSelector
  risingSelector_mem
  risingSelector_strictMono
  exists_simultaneous_splitter
  OmegaSplitting
  omegaSplittingCardinals
  omegaSplittingNumber
  omegaSplitting_univ
  omegaSplittingCardinals_nonempty
  exists_minimum_omegaSplitting
  splittingNumber_le_omegaSplittingNumber
  omegaSplittingNumber_le_continuum)
namespace OmegaSplitting
export InfinitaryCombinatorics.Invariants.OmegaSplitting (splitting)
end OmegaSplitting

theorem no_fi_mad_of_omegaSplitting_lt_dp (h : omegaSplittingNumber < dowNumber) :
    ¬ ∃ A : Set (Set ℕ), MAD A ∧ R0.FinIntersecting A :=
  no_fi_mad_of_s_lt_dp (splittingNumber_le_omegaSplittingNumber.trans_lt h)

theorem almostDisjointnessNumber_le_continuum :
    almostDisjointnessNumber ≤ 2 ^ ℵ₀ := by
  obtain ⟨A, hA, hc⟩ := InfinitaryCombinatorics.Formalizations.R0.exists_minimum_mad_nat
  have h : #A ≤ #(Set ℕ) := Cardinal.mk_subtype_le _
  simpa only [hc, Cardinal.mk_set, Cardinal.mk_nat] using h

/-- All characteristic values actually used in the paper follow from the
BMZ configuration; the configuration's relative consistency remains upstream. -/
theorem consequences_of_bmz_configuration
    (hs : omegaSplittingNumber = ℵ₁)
    (hd : dowNumber = 2 ^ ℵ₀) (hc : (2 : Cardinal.{0}) ^ ℵ₀ = Cardinal.aleph 2) :
    R0.splittingNumber = ℵ₁ ∧
    almostDisjointSeparationNumber = 2 ^ ℵ₀ ∧
    boundingNumber = 2 ^ ℵ₀ ∧ almostDisjointnessNumber = 2 ^ ℵ₀ ∧
    ¬ ∃ A : Set (Set ℕ), MAD A ∧ R0.FinIntersecting A := by
  have hs' : R0.splittingNumber = ℵ₁ := le_antisymm
    (hs ▸ splittingNumber_le_omegaSplittingNumber) aleph_one_le_splittingNumber
  have hca : 2 ^ ℵ₀ ≤ almostDisjointSeparationNumber :=
    hd ▸ dowNumber_le_almostDisjointSeparationNumber
  have hab := almostDisjointSeparationNumber_le_boundingNumber
  have hba := boundingNumber_le_almostDisjointnessNumber
  have hac := almostDisjointnessNumber_le_continuum
  refine ⟨hs', le_antisymm (hab.trans (hba.trans hac)) hca,
    le_antisymm (hba.trans hac) (hca.trans hab),
    le_antisymm hac (hca.trans (hab.trans hba)), ?_⟩
  apply no_fi_mad_of_omegaSplitting_lt_dp
  rw [hs, hd, hc]
  exact Cardinal.aleph_lt_aleph.mpr one_lt_two

end InfinitaryCombinatorics.Formalizations.FIMAD
