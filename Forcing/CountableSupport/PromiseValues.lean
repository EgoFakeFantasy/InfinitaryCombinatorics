import PromiseSentence
import StemDifference
import WeakValue

/-! The bounding and dominating numbers separate in both ω₂-stage iterations over CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Separated_d / separated_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.unbLeast_sat_l(w,k) ∧
    Values.domLeast_sat_l(w,c) ∧ Values.reapLeast_sat_l(w,c) ∧ twoWays_sat_l(w,c)⟫

noncomputable def separated : Sentence := ⟨separated_m,separated_m_freeClosed⟩

/-- Keep the actual witnesses to both large minima and both
eventual-difference tests. Use their very same ω and first successor. -/
theoremₛ separate {θ : UnarySchema 2} (spec : Definable.IsCCC.{u} θ)
    (keep : Derives ZFC (WeakBounding.forced θ))
    (old : Definable.Result.{u} θ difference false) :
    Definable.Result.{u} θ separated false := by
  intro G z enum onto w κ γ P δ b F K D V ch it hd hv U gen η
  have ez := preserves_zfc_l (it.1.stages γ D V hd hv).order z gen
  obtain_dep ⟨v,k,c,Q,base,both⟩ := (difference_sat_l (pairing ez) ez.1 η).mp
    (old G z enum onto ch it hd hv gen η)
  exact (separated_sat_l (pairing ez) ez.1 η).mpr ⟨v,k,c,Q,base,
    WeakBounding.one z spec keep ch it hd hv gen ez base.1 base.2.1,both⟩

theoremₛ ed_separated : Definable.Result.{u} EventuallyDifferent.formula separated false :=
  separate EventuallyDifferent.chain EventuallyDifferent.derives_weak_iteration ed_difference

theoremₛ anti_separated : Definable.Result.{u} AntiLocalization.formula separated false :=
  separate AntiLocalization.chain AntiLocalization.derives_weak_iteration anti_difference

end Stem

end InfinitaryCombinatorics.CountableSupport
