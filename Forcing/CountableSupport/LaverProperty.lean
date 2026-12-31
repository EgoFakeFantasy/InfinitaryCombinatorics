import LaverCapture
import SlalomSentence
import WeakIteration

/-! Object-theory Laver property for Laver forcing and its iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

theoremₛ narrow_step : Narrow.Step.{u} formula := by
  apply Narrow.step_of_tables _ ordered
  intro N C η sat
  obtain_dep ⟨w,hw,pos⟩ := (TreeFactor.formula_iff C test η).mp sat
  have pre := (ordered.valid N C η sat).1
  refine ⟨⟨pre.1,pre.2,?_⟩,?_⟩
  · intro p _ h
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) _
      ((pos.2.2.2 p _).mp h).2.1).elim
  intro z a W hz test
  have eq := Structure.IsOmega.eq_l C.1 hw hz
  subst z
  exact table_capture C hw pos test

/-- Every row of any countable-support iteration of Laver forcing
has the Laver property over the ground. -/
theoremₛ derives_laver_iteration : Derives ZFC (Narrow.forced formula) :=
  Narrow.derives _ presentation.projections narrow_step

end Laver
end InfinitaryCombinatorics.CountableSupport
