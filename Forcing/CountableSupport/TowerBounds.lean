import TowerRecursion
import ClassicalIteration

/-! The ZFC bounds 𝔭 ≤ 𝔱 ≤ 𝔥 for strict towers, including existence. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate Size_d / size_m (w t) in M using I :=
  ⟪∃ S, Formula.satisfies_cardinalLessOrEqual_iff(S,t) ∧ tower_sat_l(w,S)⟫

set_predicate Bounds_d / bounds_m () in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    (∃ p t h, pAt_sat_l(w,p) ∧ tAt_sat_l(w,t) ∧ hAt_sat_l(w,h)) ∧
    ∀ p t h, pAt_sat_l(w,p) → tAt_sat_l(w,t) → hAt_sat_l(w,h) → p ⊆ t ∧ t ⊆ h⟫
end

theoremₛ p_le_t (hw : M.IsOmega w) (pn : PAt_d pairs w p) (tn : TAt_d pairs w t) : sub p t := by
  rcases KP.ordinal_trichotomy_l kp pn.1.1 tn.1.1 with eq | lt | gt
  · subst eq; exact fun _ => id
  · exact tn.1.1.transitive.memberSubset lt
  obtain_dep ⟨S,size,tower⟩ := tn.2.1
  exact (pn.2.2 t gt S size (centered Z hw tower)).elim

theoremₛ from_miss (hw : M.IsOmega w) (hn : HAt_d pairs w h) :
    ∃ S, card S h ∧ Tower_d pairs w S := by
  apply Classical.byContradiction
  intro no
  have closed : Closed pairs w h := fun S size tower => no ⟨S,size,tower⟩
  obtain_dep ⟨G,size,dense,B,big,miss⟩ := hn.2.1
  exact miss (distribute Z hw hn.1.1 closed big size dense)

theoremₛ t_le_h (hw : M.IsOmega w) (tn : TAt_d pairs w t) (hn : HAt_d pairs w h) : sub t h := by
  rcases KP.ordinal_trichotomy_l kp tn.1.1 hn.1.1 with eq | lt | gt
  · subst eq; exact fun _ => id
  · exact hn.1.1.transitive.memberSubset lt
  obtain_dep ⟨S,size,tower⟩ := from_miss Z hw hn
  exact (tn.2.2 h gt S size tower).elim

theoremₛ exists_numbers (hw : M.IsOmega w) :
    ∃ p t h, PAt_d pairs w p ∧ TAt_d pairs w t ∧ HAt_d pairs w h := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtain_dep ⟨p,h,_,_,pn,hn,_⟩ := existence Z hw power
  let ρ := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := {
    code := closedₛ size_m (.bound 1) .newest }
  have rel t : φ.denote ρ t ↔ Size_d pairs w t :=
    readₛ size_sat_l pairs Z.1 (ρ.push t) (.bound 1) .newest
  obtain_dep ⟨t,tn⟩ := least_size Z (W := Tower_d pairs w) φ ρ rel hn.1.1 (from_miss Z hw hn)
  exact ⟨p,t,h,pn,tn,hn⟩

noncomputable def bounds : Sentence := ⟨bounds_m,bounds_m_freeClosed⟩

theoremₛ derives_bounds : Derives ZFC bounds := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N C
  rw [Structure.satisfiesSentence_iff]
  intro f
  let I := kpair_interpretation_l N C.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l C)))
  exact (bounds_sat_l I C.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr fun _ hw =>
    ⟨exists_numbers C hw,fun _ _ _ pn tn hn => ⟨p_le_t C hw pn tn,t_le_h C hw tn hn⟩⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
