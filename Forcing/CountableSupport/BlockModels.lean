import BlockValue
import PromiseValues

/-! In both models the ground family still splits all countable sequences. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


open Stem

theoremₛ EventuallyDifferent.derives_block_iteration :
    Derives ZFC (BlockSplitting.forced EventuallyDifferent.formula) :=
  BlockSplitting.derives _ EventuallyDifferent.chain
    (BlockSplitting.step _ EventuallyDifferent.ordered
      (Limit.sigma_order EventuallyDifferent.ordered Limit.ed))

theoremₛ AntiLocalization.derives_block_iteration :
    Derives ZFC (BlockSplitting.forced AntiLocalization.formula) :=
  BlockSplitting.derives _ AntiLocalization.chain
    (BlockSplitting.step _ AntiLocalization.ordered
      (Limit.sigma_order AntiLocalization.ordered Limit.anti))

namespace Stem

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SplitModel_d / splitModel_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.splitLeast_sat_l(w,k) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ omegaSplit_sat_l(w,X)) ∧
    Values.unbLeast_sat_l(w,k) ∧ Values.domLeast_sat_l(w,c) ∧
    Values.reapLeast_sat_l(w,c) ∧ twoWays_sat_l(w,c)⟫

noncomputable def splitModel : Sentence := ⟨splitModel_m,splitModel_m_freeClosed⟩

theoremₛ split_model {θ : UnarySchema 2} (spec : Definable.IsCCC.{u} θ)
    (keep : Derives ZFC (BlockSplitting.forced θ))
    (old : Definable.Result.{u} θ separated false) :
    Definable.Result.{u} θ splitModel false := by
  intro G z enum onto w κ γ P δ b F K D V ch it hd hv U gen η
  have ez := preserves_zfc_l (it.1.stages γ D V hd hv).order z gen
  obtain_dep ⟨v,k,c,Q,base,rest⟩ := (separated_sat_l (pairing ez) ez.1 η).mp
    (old G z enum onto ch it hd hv gen η)
  obtain ⟨s,os⟩ := BlockSplitting.one z spec keep ch it hd hv gen ez base.1 base.2.1
  exact (splitModel_sat_l (pairing ez) ez.1 η).mpr ⟨v,k,c,Q,base,s,os,rest⟩

theoremₛ ed_split : Definable.Result.{u} EventuallyDifferent.formula splitModel false :=
  split_model EventuallyDifferent.chain EventuallyDifferent.derives_block_iteration ed_separated

theoremₛ anti_split : Definable.Result.{u} AntiLocalization.formula splitModel false :=
  split_model AntiLocalization.chain AntiLocalization.derives_block_iteration anti_separated

end Stem

end InfinitaryCombinatorics.CountableSupport
