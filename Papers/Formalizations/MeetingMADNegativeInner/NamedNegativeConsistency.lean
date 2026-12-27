import Formalizations.MeetingMADNegativeInner.NativeDensityZeroTransfer
import Formalizations.MeetingMADNegativeInner.NativeNoTraceNullSentence
import Formalizations.MeetingMADNegativeInner.NativeHarmonicRelativeConsistency
import Formalizations.MeetingMADNegativeInner.NativeNoRandomMadSentence

/-! All of these fixed named consequences hold in one and the same
actual model, not merely in separate consistency extensions. -/
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.CountableSupport

namespace Formalizations.MeetingMADNegativeInner

theorem exists_named_negative_no_inner_measurable_model (hcon : Consistent ZFC) :
    ∃ (N : Structure.{0}) (C : N.Models ZFC),
      N.SatisfiesSentence fixedDyadicAllMadSentence ∧
      N.SatisfiesSentence harmonicAllMadSentence ∧
      N.SatisfiesSentence noZMadSentence ∧
      N.SatisfiesSentence noTraceNullMadSentence ∧
      N.SatisfiesSentence noRandomIndestructibleMadSentence ∧
      N.SatisfiesSentence noLaflammeMadSentence ∧
      N.SatisfiesSentence noTransitiveZfcInLSentence ∧
      ¬Im_measurable_d (ZFC.models_zf_l C) := by
  obtain ⟨N,C,dyadic,laf,no,anti⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact ⟨N,C,dyadic,fixed_dyadic_implies_harmonic_all_mad C dyadic,
    fixed_dyadic_implies_no_z_mad C dyadic,
    fixed_dyadic_implies_no_trace_null_mad C dyadic,
    fixed_dyadic_implies_no_random_indestructible_mad C dyadic,laf,no,anti⟩

theorem named_negative_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = fixedDyadicAllMadSentence ∨
      s = harmonicAllMadSentence ∨ s = noZMadSentence ∨
      s = noTraceNullMadSentence ∨ s = noRandomIndestructibleMadSentence ∨
      s = noLaflammeMadSentence ∨
      s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,dyadic,harm,density,trace,random,laf,no,_⟩ := exists_named_negative_no_inner_measurable_model hcon
  apply FirstOrderSemantics.consistent_l (M := N)
  refine ⟨C.1,fun s hs => ?_⟩
  rcases hs with hz | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact C.2 s hz
  · exact dyadic
  · exact harm
  · exact density
  · exact trace
  · exact random
  · exact laf
  · exact no

#print axioms exists_named_negative_no_inner_measurable_model
#print axioms named_negative_no_inner_measurable_consistency
end Formalizations.MeetingMADNegativeInner
