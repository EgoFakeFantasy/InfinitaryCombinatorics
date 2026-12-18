import DiagramRelations

/-! Absoluteness for all parameters and all inputs, including malformed graphs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace DiagramCodes
open Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B D E F G H I J L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "prod" => M.IsCartesianProduct pairs
theoremₛ avoidance_iff (hw : M.IsOmega w) :
    FormulaAt_d M avoidance c f x ↔ Avoid_d pairs w c f x := by
  rw [read_avoidance Z]
  refine ⟨?_,fun h => ⟨w,hw,h⟩⟩
  rintro ⟨v,hv,h⟩
  exact omega_eq Z hv hw ▸ h

theoremₛ localization_iff (hw : M.IsOmega w) :
    FormulaAt_d M localization h f s ↔
      (func f w w → Rows_d pairs w h s ∧ WidthCoding.Captures M w f s) := by
  rw [read_localization Z]
  refine ⟨?_,fun h => ⟨w,hw,h⟩⟩
  rintro ⟨v,hv,h⟩
  have eq := omega_eq Z hv hw
  subst v
  exact h

theoremₛ abs_difference : Absolute.{u} difference.code.erase := by
  apply (absolute_iff difference).mpr
  intro M K Z C e inj full w x y
  rw [read_difference Z,read_difference C]
  unfold Difference_d
  rw [function_iff Z C e inj full,function_iff Z C e inj full,matches_iff Z C e inj full]

theoremₛ abs_domination : Absolute.{u} domination.code.erase := by
  apply (absolute_iff domination).mpr
  intro M K Z C e inj full w x y
  rw [read_domination Z,read_domination C]
  unfold Domination_d
  rw [inj.eq_iff,function_iff Z C e inj full,function_iff Z C e inj full,eventually_iff Z C e inj full]

theoremₛ abs_avoidance : Absolute.{u} avoidance.code.erase := by
  apply (absolute_iff avoidance).mpr
  intro M K Z C e inj full c x y
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  have nat := image_omega_kp_l e inj full (ZFC.models_zf_l Z) (ZF.modelsKP (ZFC.models_zf_l C)) hw
  rw [avoidance_iff Z hw,avoidance_iff C nat,image_avoid Z C e inj full hw nat]

theoremₛ abs_localization : Absolute.{u} localization.code.erase := by
  apply (absolute_iff localization).mpr
  intro M K Z C e inj full h f s
  obtain_dep ⟨w,hw⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  have nat := image_omega_kp_l e inj full (ZFC.models_zf_l Z) (ZF.modelsKP (ZFC.models_zf_l C)) hw
  rw [localization_iff Z hw,localization_iff C nat,function_iff Z C e inj full,
    image_rows Z C e inj full hw nat,captures_iff Z C e inj full]

noncomputable def diagramReduction : Sentence :=
  reduction difference domination avoidance localization

/-- Instantiate the simultaneous forcing theorem with the four
specific relation codes, with no remaining schema assumptions. -/
theoremₛ derives_diagramReduction : Derives ZFC diagramReduction :=
  derives_reduction _ _ _ _ abs_difference abs_domination abs_avoidance abs_localization reflexive

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
