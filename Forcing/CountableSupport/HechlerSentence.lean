import NaturalPrefix
import LocalizationSentence

/-! At length ω₂ the Hechler iteration forces 𝔟 = 𝔡 = ℵ₂.
Neither the preservation argument nor the value computation uses CH. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

theoremₛ hechler_generic {ω κ γ b δ F K D V} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema Hechler.formula))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η bdTwo_m :=
  bd_generic Z Hechler.chain hw one two it hd hv gen
    (fun reg wg => Hechler.exact_values Z hw it reg wg hd hv gen) η

theoremₛ derives_hechlerBD : Derives ZFC (bdForced Hechler.formula) := by
  apply derive_bd
  intro G z ω κ γ b δ F K D V hw one two it hd hv U gen
  exact hechler_generic z hw one two it hd hv gen

theoremₛ hechler_model : ∃ N : Structure.{1}, N.Models (withSentence bdTwo) := by
  obtain_dep ⟨G,z,_,_,ω,κ,γ,_,_,_,_,_,D,V,U,data,_,it,hd,hv,_,gen,ez⟩ :=
    Definable.long_model Hechler.formula false Hechler.ordered
  refine ⟨extension_l G (ZFC.models_zf_l z) D V D U,ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => hechler_generic z data.1 data.2.1 data.2.2.1 it hd hv gen ⟨Fin.elim0,f⟩

theoremₛ hechler_consistent : Consistent (withSentence bdTwo) := by
  obtain ⟨_,h⟩ := hechler_model
  exact FirstOrderSemantics.consistent_l h

end Values
end InfinitaryCombinatorics.CountableSupport
