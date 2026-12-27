import Formalizations.MeetingMADNegativeInner.NativeHarmonicFlatten
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

/-! Exact named harmonic source consequence of the fixed dyadic model.
The object harmonic predicate uses all actual finite common-denominator
tests for the integer reciprocal weights 1/(x+1). This is the usual
harmonic summability condition, without an assumed internal real-number
library or any external standardness of the model. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HarmonicReduction_d / harmonicReduction_m (w A h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧
    ∀ X, Mad.idealSmall_sat_l(w,A,X) → ∃ Y,
      dyadicPreimage_sat_l(w,h,X,Y) ∧ harmonicSmall_sat_l(w,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HarmonicAllMad_d / harmonicAllMad_m () bound in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧
    ∀ A, madFamily_sat_l(w,A) → ∃ h, harmonicReduction_sat_l(w,A,h)⟫

noncomputable def harmonicAllMadSentence : Sentence :=
  ⟨harmonicAllMad_m,harmonicAllMad_m_freeClosed⟩

/-- Compose any literal fixed dyadic Katetov map with the inverse
flattening. Its preimage is the actual physical image of the dyadic
preimage, so harmonic smallness is proved by the exact equivalence. -/
theoremₛ harmonic_reduction_from_dyadic {w K W A h : M.Domain}
    (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (red : DyadicReduction_d pairs w K W A h) :
    ∃ f, HarmonicReduction_d pairs w A f := by
  obtain_dep ⟨F,bij,order⟩ := grid_flatten Z hw grid
  have transfer := dyadic_harmonic_flatten_equivalence Z hw grid bij order
  obtainₛ f,fn,law := ⟪y ∈ w ↦ x ∈ w | ∃ p ∈ W,
    entry_sat_l(p,y,F) ∧ entry_sat_l(p,x,h)⟫ using pairs
  case total =>
    intro y yw
    obtain_dep ⟨p,pW,py⟩ := bij.2 y yw
    obtain_dep ⟨x,xw,px⟩ := red.1.2.2 p pW
    exact ⟨x,p,pW,py,px⟩
  case unique =>
    rintro y _ x x' ⟨p,pW,py,px⟩ ⟨p',p'W,py',px'⟩
    have e := bij.1.2 p p' y py py'
    subst p'
    exact red.1.1.2 p x x' px px'
  case bound =>
    rintro y x _ ⟨p,pW,py,px⟩
    exact red.1.output_mem_of_pairMember px
  refine ⟨f,fn,?_⟩
  intro X Xsmall
  obtain_dep ⟨U,pre,small⟩ := red.2 X Xsmall
  have UW : M.MemberSubset U W := fun p hp => ((pre p).mp hp).1
  obtain_dep ⟨V,im⟩ := grid_image_exists Z (X:=U) bij.1.1
  refine ⟨V,?_,(transfer U V UW im).mp small⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨p,pU,py⟩ := (im y).mp hy
    obtain_dep ⟨pW,x,xX,px⟩ := (pre p).mp pU
    have yw := bij.1.1.output_mem_of_pairMember py
    exact ⟨yw,x,xX,(law y x).mpr ⟨yw,p,pW,py,px⟩⟩
  · rintro ⟨yw,x,xX,yx⟩
    obtain_dep ⟨_,p,pW,py,px⟩ := (law y x).mp yx
    exact (im y).mpr ⟨p,(pre p).mpr ⟨pW,x,xX,px⟩,py⟩

theorem harmonic_all_mad_sentence_iff :
    M.SatisfiesSentence harmonicAllMadSentence ↔
      ∃ w, M.IsOmega w ∧ ∀ A, MadFamily_d pairs w A → ∃ h, HarmonicReduction_d pairs w A h := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro H
    let f := fun _ : FreeVarId => Classical.choice M.nonempty
    exact (harmonicAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mp (H f)
  · intro H f
    exact (harmonicAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr H

include Z in
theorem fixed_dyadic_implies_harmonic_all_mad
    (h : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence harmonicAllMadSentence := by
  obtain_dep ⟨w,K,W,hw,grid,all⟩ := (fixed_dyadic_sentence_iff Z).mp h
  apply (harmonic_all_mad_sentence_iff Z).mpr
  refine ⟨w,hw,fun A ha => ?_⟩
  obtain_dep ⟨f,red⟩ := all A ha
  exact harmonic_reduction_from_dyadic Z hw grid red

#print axioms harmonic_reduction_from_dyadic
#print axioms fixed_dyadic_implies_harmonic_all_mad
end Formalizations.MeetingMADNegativeInner
