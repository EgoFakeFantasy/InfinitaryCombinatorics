import Formalizations.MeetingMADNegativeInner.NativeGridImages
import Formalizations.MeetingMADNegativeInner.DyadicKatetovSentence

/-! Literal asymptotic-density-zero ideal on the *physical* omega.
The criterion uses finite cardinal products, expressing
`m |X ∩ k| ≤ k` for every m and all sufficiently large k. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W A F h X : M.Domain}

variable (M : Structure.{u}) in
set_predicate DensitySection_d / densitySection_m (X k R) in M :=
  ⟪∀ x, x ∈ R ↔ x ∈ X ∧ x ∈ k⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DensityZeroSmall_d / densityZeroSmall_m (w X) in M using I :=
  ⟪X ⊆ w ∧ ∀ m ∈ w, ∃ b ∈ w, ∀ k ∈ w, b ∈ k → ∃ R T,
    densitySection_sat_l(X,k,R) ∧ Formula.satisfies_isCartesianProduct_iff(T,m,R) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(T,k)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DensityZeroReduction_d / densityZeroReduction_m (w A h) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧
    ∀ X, Mad.idealSmall_sat_l(w,A,X) → ∃ Y,
      dyadicPreimage_sat_l(w,h,X,Y) ∧ densityZeroSmall_sat_l(w,Y)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate DensityZeroAllMad_d / densityZeroAllMad_m () bound in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ ∀ A, madFamily_sat_l(w,A) →
    ∃ h, densityZeroReduction_sat_l(w,A,h)⟫

noncomputable def noZMadSentence : Sentence :=
  ⟨densityZeroAllMad_m,densityZeroAllMad_m_freeClosed⟩

include Z in
theorem density_section_exists (X k : M.Domain) : ∃ R, DensitySection_d M X k R := by
  obtainₛ R,law := ⟪x ∈ X | x ∈ k⟫
  exact ⟨R,law⟩

theorem no_z_mad_sentence_iff : M.SatisfiesSentence noZMadSentence ↔
    ∃ w, M.IsOmega w ∧ ∀ A, MadFamily_d pairs w A → ∃ h, DensityZeroReduction_d pairs w A h := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro H
    let f := fun _ : FreeVarId => Classical.choice M.nonempty
    exact (densityZeroAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mp (H f)
  · intro H f
    exact (densityZeroAllMad_sat_l pairs Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr H

/-- Composition of a true dyadic reduction with the inverse of the
physical grid enumeration. The image lemma is kept separate from the
set-function construction and its exact preimage identity. -/
theorem density_zero_reduction_of_grid (bij : M.IsSetBijectionFromTo pairs F W w)
    (red : DyadicReduction_d pairs w K W A h)
    (imageSmall : ∀ X Y, DyadicSmall_d pairs w K W X → GridImage_d M F X Y → DensityZeroSmall_d pairs w Y) :
    ∃ g, DensityZeroReduction_d pairs w A g := by
  obtainₛ g,fn,law := ⟪x ∈ w ↦ y ∈ w | ∃ p ∈ W, entry_sat_l(p,x,F) ∧ entry_sat_l(p,y,h)⟫ using pairs
  case total =>
    intro x xw
    obtain ⟨p,pW,px⟩ := bij.2 x xw
    obtain ⟨y,yw,py⟩ := red.1.2.2 p pW
    exact ⟨y,p,pW,px,py⟩
  case unique =>
    rintro x xw y z ⟨p,pW,px,py⟩ ⟨q,qW,qx,qz⟩
    have eq := bij.1.2 p q x px qx
    subst q
    exact red.1.1.2 p y z py qz
  case bound => rintro x y xw ⟨p,pW,px,py⟩; exact red.1.output_mem_of_pairMember py
  refine ⟨g,fn,fun X sm => ?_⟩
  obtain ⟨V,pre,small⟩ := red.2 X sm
  obtain ⟨Y,im⟩ := grid_image_exists Z bij.1.1
  refine ⟨Y,fun x => ⟨?_,?_⟩,imageSmall V Y small im⟩
  · intro hx
    obtain ⟨p,hp,px⟩ := (im x).mp hx
    obtain ⟨pW,y,yX,py⟩ := (pre p).mp hp
    have xw := bij.1.1.output_mem_of_pairMember px
    exact ⟨xw,y,yX,(law x y).mpr ⟨xw,p,pW,px,py⟩⟩
  · rintro ⟨xw,y,yX,xy⟩
    obtain ⟨_,p,pW,px,py⟩ := (law x y).mp xy
    exact (im x).mpr ⟨p,(pre p).mpr ⟨pW,y,yX,py⟩,px⟩

#print axioms no_z_mad_sentence_iff
#print axioms density_zero_reduction_of_grid
end Formalizations.MeetingMADNegativeInner
