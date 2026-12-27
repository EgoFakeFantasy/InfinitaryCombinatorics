import Formalizations.MeetingMADNegativeInner.NativeHarmonicNegative
import Formalizations.MeetingMADNegativeInner.NativeFinalRelativeConsistency

/-! The literal fixed harmonic source negative consistency, obtained
from the proved actual weighted history, not a new forcing assumption. -/
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.CountableSupport

namespace Formalizations.MeetingMADNegativeInner

/-- Bare syntactic consistency gives an actual ZFC model with no inner
measurable and the fixed harmonic Katetov upper bound for every MAD. -/
theorem exists_harmonic_negative_no_inner_measurable_model
    (hcon : Consistent ZFC) :
    ∃ (N : Structure.{0}) (C : N.Models ZFC),
      N.SatisfiesSentence harmonicAllMadSentence ∧
      N.SatisfiesSentence noTransitiveZfcInLSentence ∧
      ¬ Im_measurable_d (ZFC.models_zf_l C) := by
  obtain ⟨N,C,hfixed,_,hno,hmodel⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact ⟨N,C,fixed_dyadic_implies_harmonic_all_mad C hfixed,hno,hmodel⟩

theorem harmonic_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = harmonicAllMadSentence ∨ s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,harm,hno,_⟩ := exists_harmonic_negative_no_inner_measurable_model hcon
  exact joint_consistency_of_model C harmonicAllMadSentence harm hno

#print axioms exists_harmonic_negative_no_inner_measurable_model
#print axioms harmonic_no_inner_measurable_consistency
end Formalizations.MeetingMADNegativeInner
