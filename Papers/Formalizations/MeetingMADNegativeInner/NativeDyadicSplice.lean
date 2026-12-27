import Formalizations.MeetingMADNegativeInner.NativeDyadicOne

namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- A mixed sequence which takes every rank value from one of two
bounded-budget sequences still has bounded dyadic mass. -/
theoremₛ dyadic_union_budget {w f g f' : M.Domain} (hw : M.IsOmega w)
    (old : DyadicBudget_d pairs w f) (other : DyadicBudget_d pairs w g)
    (fn' : M.IsSetFunctionFromTo pairs f' w w)
    (cover : ∀ i r, Entry_d M i r f' → Entry_d M i r f ∨ Entry_d M i r g) :
    DyadicBudget_d pairs w f' := by
  obtain_dep ⟨fn,K,hK,bound⟩ := old
  obtain_dep ⟨gn,M0,hM0,boundg⟩ := other
  let o := hw.isOrdinal kp
  obtain_dep ⟨L,hL,kL,mL⟩ : ∃ L, M.mem L w ∧
      M.MemberSubset K L ∧ M.MemberSubset M0 L := by
    rcases o.compare_eq_l Z.1 hK hM0 with eq | lt | gt
    · subst M0
      exact ⟨K,hK,fun _ h => h,fun _ h => h⟩
    · exact ⟨M0,hM0,(o.mem hM0).transitive K lt,fun _ h => h⟩
    · exact ⟨K,hK,fun _ h => h,(o.mem hK).transitive M0 gt⟩
  obtain_dep ⟨a,empty,ha⟩ := hw.1.1
  obtain_dep ⟨b,hb,hw_b⟩ := hw.1.2 a ha
  obtain_dep ⟨I,hI,hw_I⟩ := hw.1.2 b hw_b
  have aI : M.mem a I := (hI a).mpr (.inl hb.predecessor_mem)
  have bI : M.mem b I := hI.predecessor_mem
  have ne : a ≠ b := fun e => empty a (e.symm ▸ hb.predecessor_mem)
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs I L
  have finI : Finite_d pairs w I := ⟨I,hw_I,CantorMass.refl Z I⟩
  have finL : Finite_d pairs w L := ⟨L,hL,CantorMass.refl Z L⟩
  obtain_dep ⟨K',hK',dK⟩ := ZF.finite_product_l pairs zf hw finI finL prodD
  refine ⟨fn',K',hK',?_⟩
  intro n hn
  obtain_dep ⟨X,P,H,code,pow,prod,hsize⟩ := bound n hn
  obtain_dep ⟨Y,P',Hg,codeg,pow',prodg,hsizeg⟩ := boundg n hn
  have pe : P = P' := Z.1.eq_of_same_members P P' (fun x => (pow x).trans (pow' x).symm)
  subst P'
  obtain_dep ⟨X',code'⟩ := dyadic_mass_exists Z hw fn' hn
  have cov p (hp : M.mem p X') : M.mem p X ∨ M.mem p Y := by
    obtain_dep ⟨i,hi,r,c,B,q,ir,cr,bn,bl,cq,iq⟩ := (code' p).mp hp
    rcases cover i r ir with h | h
    · exact Or.inl ((code p).mpr ⟨i,hi,r,c,B,q,h,cr,bn,bl,cq,iq⟩)
    · exact Or.inr ((codeg p).mpr ⟨i,hi,r,c,B,q,h,cr,bn,bl,cq,iq⟩)
  obtain_dep ⟨H0,prod0⟩ := ZF.exists_cartesianProduct zf pairs L P
  have old0 : M.CardinalLessOrEqual pairs X H0 :=
    CantorMass.trans Z hsize (CantorMass.product Z prod prod0 (CantorMass.inc Z kL) (CantorMass.refl Z P))
  have other0 : M.CardinalLessOrEqual pairs Y H0 :=
    CantorMass.trans Z hsizeg (CantorMass.product Z prodg prod0 (CantorMass.inc Z mL) (CantorMass.refl Z P))
  obtain_dep ⟨W,prodW⟩ := ZF.exists_cartesianProduct zf pairs I H0
  have mid := two_cover_card Z aI bI ne cov old0 other0 prodW
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs D P
  obtain_dep ⟨H',prodH'⟩ := ZF.exists_cartesianProduct zf pairs K' P
  have last := CantorMass.trans Z mid
    (CantorMass.trans Z (CantorMass.unassoc Z prodD prodV prod0 prodW)
      (CantorMass.product Z prodV prodH' dK (CantorMass.refl Z P)))
  exact ⟨X',P,H',code',pow,prodH',last⟩

/-- Actual model-internal initial-prefix splice of two rank sequences. -/
theoremₛ budget_splice {w f g j : M.Domain} (hw : M.IsOmega w)
    (old : DyadicBudget_d pairs w f) (other : DyadicBudget_d pairs w g) :
    ∃ f', DyadicBudget_d pairs w f' ∧
      (∀ i r, Entry_d M i r f' ↔ M.mem i w ∧
        ((M.mem i j ∧ Entry_d M i r f) ∨ (¬M.mem i j ∧ Entry_d M i r g))) := by
  have fn := old.1
  have gn := other.1
  obtainₛ f',fn',read := ⟪i ∈ w ↦ r ∈ w |
    (i ∈ j ∧ entry_sat_l(i,r,f)) ∨ (i ∉ j ∧ entry_sat_l(i,r,g))⟫ using pairs
  case total =>
    intro i hi
    by_cases h : M.mem i j
    · obtain_dep ⟨r,_,ir⟩ := fn.2.2 i hi
      exact ⟨r,.inl ⟨h,ir⟩⟩
    · obtain_dep ⟨r,_,ir⟩ := gn.2.2 i hi
      exact ⟨r,.inr ⟨h,ir⟩⟩
  case unique =>
    intro i _ r s hr hs
    rcases hr with ⟨h,ir⟩ | ⟨h,ir⟩ <;> rcases hs with ⟨k,is⟩ | ⟨k,is⟩
    · exact fn.1.2 i r s ir is
    · exact (k h).elim
    · exact (h k).elim
    · exact gn.1.2 i r s ir is
  case bound =>
    intro i r _ hr
    exact hr.elim (fun h => fn.output_mem_of_pairMember h.2)
      (fun h => gn.output_mem_of_pairMember h.2)
  refine ⟨f',dyadic_union_budget Z hw old other fn' (fun i r ir => ?_),read⟩
  exact ((read i r).mp ir).2.elim (fun h => .inl h.2) (fun h => .inr h.2)

end Formalizations.MeetingMADNegativeInner

