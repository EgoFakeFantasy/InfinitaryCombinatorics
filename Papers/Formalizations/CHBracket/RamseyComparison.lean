import Formalizations.CHBracket.MeasureToRamsey
import Formalizations.CHBracket.MeasureToOmega
import Formalizations.CHBracket.OmegaResult
import Formalizations.CHBracket.GraphMeasure

/-!
# Comparing the large-cardinal hypotheses at the same cardinal

Author: Haoxuan Ye

The original measure produces both kinds of embedding witnesses.
Each of the two embedding hypotheses separately yields the three
conditions of §9.1. We do not compare the two embedding hypotheses
to one another.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket

open Cardinal Cubical Cubical.Ramsey
variable {κ : Cardinal.{0}}

theorem Cubical.IsMeasurable.omegaOneRamsey (h : IsMeasurable κ) : OmegaOneRamsey κ :=
  omegaOne_of_measure h.some

theorem Cubical.IsMeasurable.all_sources (h : IsMeasurable κ) :
    IsStronglyRamsey κ ∧ OmegaOneRamsey κ ∧ OmegaOneRamseyFilter κ ∧
    FilterReflection κ ∧ SectionNine κ ∧ LocalMeasures κ :=
  ⟨h.stronglyRamsey,h.omegaOneRamsey,omegaFilter_of_measure h.some,
    filterReflection_of_measure h.some,sectionNine_of_strong h.stronglyRamsey,
    h.omegaOneRamsey.sectionNine.localMeasures⟩

open InfinitaryCombinatorics.Constructible.Universe in
theorem Native.all_sources (h : V.{0}.SatisfiesSentence Native.hasMeasure) :
    ∃ κ : Cardinal.{0}, IsStronglyRamsey κ ∧ OmegaOneRamsey κ ∧
      OmegaOneRamseyFilter κ ∧ FilterReflection κ ∧ SectionNine κ ∧ LocalMeasures κ := by
  obtain ⟨κ,m⟩ := Native.measure_sentence.mp h
  exact ⟨κ,m.all_sources⟩

namespace Object.Unordered
open InfinitaryCombinatorics.Forcing

theorem omegaOne_exists [OrderBot (Stage κ)] (h : OmegaOneRamsey κ) :
    ∃ T : System.{0} (WithTop (Stage κ)), CS.Iterates T (@Chip (Stage κ) _) ∧
      Bound κ (T.BA ⊤) :=
  local_exists h.sectionNine.localMeasures

theorem filter_exists [OrderBot (Stage κ)] (h : OmegaOneRamseyFilter κ) :
    ∃ T : System.{0} (WithTop (Stage κ)), CS.Iterates T (@Chip (Stage κ) _) ∧
      Bound κ (T.BA ⊤) :=
  local_exists h.sectionNine.localMeasures

end Object.Unordered
end InfinitaryCombinatorics.Formalizations.CHBracket
end
