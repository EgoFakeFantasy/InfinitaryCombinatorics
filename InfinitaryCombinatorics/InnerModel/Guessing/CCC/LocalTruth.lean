import InfinitaryCombinatorics.InnerModel.Guessing.CCC.LocalSyntax

/-! # Truth of the local conclusion in each generic extension -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {B R z b w κ μ d t : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (C : M.Models ZFC) (g : Generic_d M B R z U)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "E" => extension_l M Z B R z U
local_alias "D" => preserves_zfc_l O C g
local_alias "W" => ZFC.models_zf_l D
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable {χ ν : M.Domain}

include O C g in
theoremₛ local_target (pr : Bool)
    (params : Parameters I w χ μ ν d) (hc : Ccc_d M I w B R z) (hb : U b)
    (j : Ground M E) (check : ∀ a s, Check_d M b a s → Qval_d M B R z U s (j.val a))
    (bad : if pr then HasMeeting I w ν χ ∧ ¬ LocalPr I w μ ν else ¬ ObjectG I w ν μ) :
    Target J pr (j.val w) (j.val χ) (j.val μ) (j.val ν) (j.val d) := by
  obtain ⟨hw,wc,cc,next,one,cf⟩ := params
  have ci : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have reg := ZFC.hartogs_regular_l I C hw ci next
  have wm := (next.2 w (hw.isOrdinal k)).mpr ci.2
  have params' : Parameters J (j.val w) (j.val χ) (j.val μ) (j.val ν) (j.val d) :=
    ⟨j.omega C D hw,j.mem.mpr wc,(preserve_infinite O C g hw hc hb j check ci).1,
      preserve_hartogs O C g hw hc hb j check ci next,
      preserve_hartogs O C g hw hc hb j check (omega_le C hw) one,
      preserve_cofinality O C g hw hc hb j check cf⟩
  cases pr
  · exact ⟨params',preserve_not_g O C g hw hc hb j check wm reg bad⟩
  exact ⟨params',preserve_not_pr O C g hw hc hb j check wc cc next one
    bad.1 bad.2⟩

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
