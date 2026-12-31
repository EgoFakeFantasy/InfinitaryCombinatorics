import MathiasCapture
import SlalomSentence
import WeakIteration

/-! Object-theory Laver property of Mathias iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

theoremₛ narrow_step : Narrow.Step.{u} formula := by
  apply Narrow.step_of_tables _ ordered
  intro N C η sat
  obtain_dep ⟨w,hw,pos⟩ := (formula_iff C η).mp sat
  have pre := (order_top C hw pos).1
  refine ⟨⟨pre.1,pre.2,?_⟩,?_⟩
  · intro p _ h
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) _
      ((pos.2.2.1 p _).mp h).2.1).elim
  intro z a W hz test
  have eq := Structure.IsOmega.eq_l C.1 hw hz
  subst z
  exact table_capture C hw pos test

/-- All stages of the countable-support iteration of full
Mathias forcing have the Laver property, at arbitrary length. -/
theoremₛ derives_laver_iteration : Derives ZFC (Narrow.forced formula) :=
  Narrow.derives _ presentation.projections narrow_step

end Mathias

end InfinitaryCombinatorics.CountableSupport
