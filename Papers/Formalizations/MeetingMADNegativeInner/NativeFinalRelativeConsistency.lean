import Formalizations.MeetingMADNegativeInner.GroundCHObject
import Formalizations.MeetingMADNegativeInner.NativeNoLaflammeSentence
import Formalizations.MeetingMADNegativeGlobal.NativeWeightedHistory

/-! The bare syntactic consistency conclusion. The source is an arbitrary
countable constructible model obtained from consistency, not a hypothesis
of an externally well-founded or transitive ZFC model. The actual indexed
forcing iteration is supplied by `weighted_history_final`; the same chosen
ground provides the sufficient first-order no-inner-measurable assertion
in every actual set-generic extension. -/
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Jensen

namespace Formalizations.MeetingMADNegativeInner

/-- From ordinary syntactic Con(ZFC), obtain an actual model of ZFC with
the fixed canonical dyadic Katetov bound for every infinite MAD, hence
no Laflamme MAD, and no inner model with a measurable cardinal. -/
theorem exists_negative_mad_no_inner_measurable_model_of_consistency
    (hcon : Consistent ZFC) :
    ∃ (N : Structure.{0}) (C : N.Models ZFC),
      N.SatisfiesSentence fixedDyadicAllMadSentence ∧
      N.SatisfiesSentence noLaflammeMadSentence ∧
      N.SatisfiesSentence noTransitiveZfcInLSentence ∧
      ¬ Im_measurable_d (ZFC.models_zf_l C) := by
  obtain ⟨M,C,⟨e,he⟩,vl,hn,gch,hd,pres⟩ :=
    exists_countable_l_diamond_ground_with_object_preservation hcon
  obtain ⟨om,w1,w2,S,hw,h1,h2,r1,r2,stat,cofs,diam⟩ := hd
  obtain ⟨P,pow,ch⟩ := ground_ch_object C hw h1 gch
  obtain ⟨D,V,U,O,hU,hfixed⟩ :=
    Formalizations.MeetingMADNegativeGlobal.StageFactor.weighted_history_final C e he vl hw h1 h2 pow ch
      (fun a ha => ((cofs a).mp ha).2) diam
  have hno := pres O hU
  exact ⟨extension_l M (ZFC.models_zf_l C) D V D U,
    preserves_zfc_l O C hU,hfixed,
    fixed_dyadic_implies_no_laflamme (preserves_zfc_l O C hU) hfixed,hno.1,hno.2⟩

/-- The stronger literal fixed-ideal negative result, in pure first-order
syntax, consistent together with a sufficient no-inner-measurable sentence. -/
theorem fixed_dyadic_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = fixedDyadicAllMadSentence ∨ s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,hfixed,_,hno,_⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact fixed_dyadic_joint_consistency_of_model C hfixed hno

/-- The desired bare-Con(ZFC) negative consistency including no inner
measurable: every MAD ideal is contained in a proper F-sigma ideal. -/
theorem no_laflamme_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s = noLaflammeMadSentence ∨ s = noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,hfixed,_,hno,_⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact no_laflamme_joint_consistency_of_dyadic_model C hfixed hno

#print axioms exists_negative_mad_no_inner_measurable_model_of_consistency
#print axioms fixed_dyadic_no_inner_measurable_consistency
#print axioms no_laflamme_no_inner_measurable_consistency

end Formalizations.MeetingMADNegativeInner
