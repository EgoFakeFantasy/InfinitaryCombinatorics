import DiagramAvoidance
import CategoryIdentities
import CategoryEquality

/-! Fix graph domains, a random alphabet and a divergent slalom width across extensions. -/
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
open RandomCode

variable (I : kpair_convention_l.Interpretation M) in
/-- All coding data can be fixed before forcing. -/
set_predicate Layout_d / layout_m (w N c h) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isCartesianProduct_iff(N,w,w) ∧
    (∃ E J, kpair_sat_l(c,E,J) ∧ RandomCode.alphabet_sat_l(w,E) ∧ RandomCode.partition_sat_l(w,J)) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧
    ∀ m ∈ w, ∃ t ∈ w, ∀ i ∈ w, i ∉ t → ∃ b ∈ w, entry_sat_l(i,b,h) ∧ m ∈ b⟫

theoremₛ layout (hw : M.IsOmega w) : ∃ N c h, Layout_d pairs w N c h := by
  obtainₛ N,rect := ⟪w × w⟫ using pairs
  obtain_dep ⟨E,alpha⟩ := alphabet Z hw
  obtain_dep ⟨J,part⟩ := partition Z hw
  obtain_dep ⟨c,tag⟩ := pairs.total E J
  obtainₛ h,fn,read := ⟪i ∈ w ↦ j ∈ w | Formula.satisfies_isSuccessor_iff(j,i)⟫ using pairs
  case total => exact fun i hi => (hw.1.2 i hi).elim fun j p => ⟨j,p.1⟩
  case unique => exact fun _ _ _ _ a b => a.eq Z.1 b
  case bound =>
    intro i j hi s
    obtain_dep ⟨k,sk,hk⟩ := hw.1.2 i hi
    exact (s.eq Z.1 sk).symm ▸ hk
  refine ⟨N,c,h,hw,rect,⟨E,J,tag,alpha,part⟩,fn,fun m hm => ⟨m,hm,?_⟩⟩
  intro i hi late
  obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
  have sj := ((read i j).mp ij).2
  refine ⟨j,hj,ij,(sj m).mpr ?_⟩
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hm hi with eq | lt | gt
  · exact .inr (fun _ => eq ▸ Iff.rfl)
  · exact .inl lt
  exact (late gt).elim

variable {K : Structure.{u}} (C : K.Models ZFC)
    (e : M.Domain → K.Domain) (inj : Function.Injective e)
    (full : ∀ a y, K.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include Z C inj full

theoremₛ image_layout (h₀ : Layout_d pairs w N c h) :
    Layout_d (pairing C) (e w) (e N) (e c) (e h) := by
  obtain ⟨hw,rect,⟨E,J,key,alpha,part⟩,fn,grow⟩ := h₀
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l C)) hw
  have mem {a b} : K.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  refine ⟨nat,image_product_l e inj full rect,
    ⟨e E,e J,image_kpair_l e full key,image_alphabet Z C e inj full hw nat alpha,
      image_partition Z C e inj full part⟩,image_function_l e inj full fn,?_⟩
  intro x hx
  obtain ⟨m,hm,rfl⟩ := (full w x).mp hx
  obtain_dep ⟨t,ht,ok⟩ := grow m hm
  refine ⟨e t,mem.mpr ht,fun y hy late => ?_⟩
  obtain ⟨i,hi,rfl⟩ := (full w y).mp hy
  obtain_dep ⟨v,hv,iv,mv⟩ := ok i hi (fun h => late (mem.mpr h))
  exact ⟨e v,mem.mpr hv,(image_entry_iff_l e inj full (KP.exists_pair kp) C.1 i v h).mp iv,
    mem.mpr mv⟩

end DiagramCodes
end InfinitaryCombinatorics.CountableSupport
