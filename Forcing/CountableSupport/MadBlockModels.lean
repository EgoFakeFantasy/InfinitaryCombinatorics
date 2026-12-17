import MadBlockSentence
import BlockModels

/-! Tight MAD witnesses and small 𝔞 in the two finite support models. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


open Stem

theoremₛ EventuallyDifferent.derives_mad_iteration :
    Derives ZFC (Mad.Blocks.forced EventuallyDifferent.formula) :=
  Mad.Blocks.derives _ EventuallyDifferent.chain
    (Mad.Blocks.step _ EventuallyDifferent.ordered
      (Limit.sigma_order EventuallyDifferent.ordered Limit.ed))

theoremₛ AntiLocalization.derives_mad_iteration :
    Derives ZFC (Mad.Blocks.forced AntiLocalization.formula) :=
  Mad.Blocks.derives _ AntiLocalization.chain
    (Mad.Blocks.step _ AntiLocalization.ordered
      (Limit.sigma_order AntiLocalization.ordered Limit.anti))

namespace Stem

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TightModel_d / tightModel_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.madLeast_sat_l(w,k) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ Mad.Blocks.family_sat_l(w,A)) ∧
    Values.splitLeast_sat_l(w,k) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ omegaSplit_sat_l(w,X)) ∧
    Values.unbLeast_sat_l(w,k) ∧ Values.domLeast_sat_l(w,c) ∧
    Values.reapLeast_sat_l(w,c) ∧ twoWays_sat_l(w,c)⟫

noncomputable def tightModel : Sentence := ⟨tightModel_m,tightModel_m_freeClosed⟩

theoremₛ tight_model {θ : UnarySchema 2} (spec : Definable.IsCCC.{u} θ)
    (keep : Derives ZFC (Mad.Blocks.forced θ))
    (old : Definable.Result.{u} θ splitModel false) :
    Definable.Result.{u} θ tightModel false := by
  intro G z enum onto w κ γ P δ b F K D V ch it hd hv U gen η
  have ez := preserves_zfc_l (it.1.stages γ D V hd hv).order z gen
  obtain_dep ⟨v,k,c,Q,base,s,rows,bn,rest⟩ := (splitModel_sat_l (pairing ez) ez.1 η).mp
    (old G z enum onto ch it hd hv gen η)
  obtain_dep ⟨A,cap,keepA⟩ := Mad.Blocks.small z θ spec keep ch it hd hv gen ez base.1 base.2.1
  exact (tightModel_sat_l (pairing ez) ez.1 η).mpr ⟨v,k,c,Q,base,
    Mad.Blocks.least ez base.1 bn cap keepA,⟨A,cap,keepA⟩,s,rows,bn,rest⟩

theoremₛ ed_tight : Definable.Result.{u} EventuallyDifferent.formula tightModel false :=
  tight_model EventuallyDifferent.chain EventuallyDifferent.derives_mad_iteration ed_split

theoremₛ anti_tight : Definable.Result.{u} AntiLocalization.formula tightModel false :=
  tight_model AntiLocalization.chain AntiLocalization.derives_mad_iteration anti_split

end Stem

end InfinitaryCombinatorics.CountableSupport
