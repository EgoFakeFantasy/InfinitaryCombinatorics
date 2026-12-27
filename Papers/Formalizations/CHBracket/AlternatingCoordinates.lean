import Formalizations.CHBracket.AlternatingRule

/-!
# The schedule is exactly the ordinal sum of pairs

Ordinal division, including at nonstandard indices, leaves no unused
coordinate. At a limit length κ the two coordinates associated to
each γ in κ are still in κ.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

open YesMetaZFC.SetTheory.Internal
include Z

theoremₛ parity {α} (h : S.IsOrdinal α) :
    ∃ γ, Oc_tag_d pairs 0 γ α ∨ Oc_tag_d pairs 1 γ α := by
  obtain ⟨t,e,one,s⟩ := num_exists_l kp 2
  have two : S.IsOrdinalTwo t := ⟨e,one,s⟩
  obtain ⟨γ,r,⟨o,rt,b,m,a⟩,_⟩ := ZF.ordinalDivision_existsUnique_pair zf pairs h
    (two.isOrdinal kp) ⟨e,s.predecessor_mem⟩
  refine ⟨γ,?_⟩
  rcases (s r).mp rt with re | eq
  · obtain ⟨z,hz,sz⟩ := one
    have eq := ( (sz r).mp re ).resolve_left (hz r)
    have er := Z.1.eq_of_same_members r z eq
    exact .inl ⟨o,t,r,b,two,er.symm ▸ hz,rt,m,a⟩
  · have er := Z.1.eq_of_same_members r e eq
    exact .inr ⟨o,t,r,b,two,er.symm ▸ one,rt,m,a⟩

theoremₛ pair {γ} (o : S.IsOrdinal γ) :
    ∃ α β, Oc_tag_d pairs 0 γ α ∧ Oc_tag_d pairs 1 γ β ∧ S.SuccessorOf β α := by
  obtain ⟨β,odd⟩ := oc_odd_l pairs zf o
  obtain ⟨_,t,e,α,two,one,et,m,a⟩ := odd
  have s := (ZF.ordinalAddition_one_iff zf pairs one).mp a
  obtain ⟨z,hz,sz⟩ := one
  have zt := (show S.IsOrdinalTwo t from two).isOrdinal kp |>.transitive.memberSubset et
    z sz.predecessor_mem
  exact ⟨α,β,⟨o,t,z,α,two,hz,zt,m,(ZF.ordinalAddition_zero_iff zf pairs hz).mpr rfl⟩,
    ⟨o,t,e,α,two,⟨z,hz,sz⟩,et,m,a⟩,s⟩

theoremₛ first {γ α δ} (o : S.IsOrdinal δ) (e : Oc_tag_d pairs 0 γ α)
    (s : S.SuccessorOf δ α) : ¬ ∃ Y, Target_d pairs δ Y := by
  rintro ⟨Y,β,η,t,f,_⟩
  have eq := Structure.SuccessorOf.predecessor_eq Z.1 (o.mem s.predecessor_mem) s t
  subst β
  exact Nat.zero_ne_one (Oc_tag_d.injective_l zf pairs e f).1

theoremₛ coordinates {ω κ γ} (hw : S.IsOmega ω)
    (lim : S.IsLimitOrdinal κ) (i : S.mem γ κ) :
    ∃ α β δ Y, S.mem δ κ ∧ Oc_tag_d pairs 0 γ α ∧ S.SuccessorOf β α ∧
      Oc_tag_d pairs 1 γ β ∧ S.SuccessorOf δ β ∧ S.SuccessorOf Y γ ∧
      (¬ ∃ X, Target_d pairs β X) ∧ Target_d pairs δ Y := by
  obtain ⟨α,β,e,o,s⟩ := pair Z (lim.1.mem i)
  obtainₛ δ, d := ⟪succₛ(β)⟫
  obtainₛ Y, y := ⟪succₛ(γ)⟫
  have h := Oc_tag_d.below_l pairs zf o hw lim i
  exact ⟨α,β,δ,Y,oc_succ_in_lim_l kp lim h d,e,s,o,d,y,first Z (lim.1.mem h) e s,
    β,γ,d,o,y⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
