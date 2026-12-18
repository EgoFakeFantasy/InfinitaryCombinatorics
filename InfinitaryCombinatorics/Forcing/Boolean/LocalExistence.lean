import InfinitaryCombinatorics.Forcing.Boolean.LocalCofinality

/-! Exact domain of the localization dominating number, and its category lower bound. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory WidthCoding
section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate LocalCof_d / localCof_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ S N a v n l,
    spectrum_sat_l(w,S,N,a,v,n,l) ∧
    ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
      ((∃ k, locDom_sat_l(w,h,k)) ↔
        ∃ o ∈ w, Formula.satisfies_isEmpty_iff(o) ∧ WidthCoding.above_sat_l(w,h,o)) ∧
      ∀ k, locDom_sat_l(w,h,k) →
        (Formula.satisfies_extensionalEq_iff_eq(l,k) ∨ l ∈ k) ∧
        ∀ e, diffBound_sat_l(w,e) → (Formula.satisfies_extensionalEq_iff_eq(e,k) ∨ e ∈ k)⟫
end

def localCof : Sentence := ⟨localCof_m,localCof_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {P w h b d c : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

/-- There is a dominating localization family precisely when zero
width occurs only on a bounded initial part of the internal ω. -/
theoremₛ loc_dom_exists_iff (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (bn : BoundAt_d pairs w b) (dn : DomAt_d pairs w d)
    (width : M.IsSetFunctionFromTo pairs h w w) :
    (∃ k, LocDom_d pairs w h k) ↔
      ∃ o, M.mem o w ∧ (∀ j, ¬ M.mem j o) ∧ WidthCoding.Above_d M w h o := by
  constructor
  · rintro ⟨k,loc⟩
    obtain_dep ⟨o,empty,ho⟩ := hw.1.1
    refine ⟨o,ho,empty,?_⟩
    apply Classical.byContradiction
    intro no
    have lim : Liminf_d M w h o := ⟨ho,no,fun j hj => (empty j hj).elim⟩
    exact (zero_loc_dom Z hw width lim empty).2 k loc
  rintro ⟨o,_,empty,up⟩
  by_cases grow : Diverges M w h
  · obtain_dep ⟨_,k,_,loc,_⟩ := loc_spectrum Z hw width grow py card bn dn
    exact ⟨k,loc⟩
  obtain_dep ⟨m,lim⟩ := finite_liminf Z hw grow
  refine ⟨c,positive_loc_dom Z hw py card width lim ?_⟩
  apply Classical.byContradiction
  intro no
  have eq := Z.1.eq_of_same_members m o (fun j =>
    iff_of_false (fun hj => no ⟨j,hj⟩) (empty j))
  subst m
  exact lim.2.1 up

end Iteration

theoremₛ derives_localCof : Derives ZFC localCof := by
  apply Iteration.derive
  intro M z η
  apply (localCof_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtain_dep ⟨P,c,S,N,a,v,n,l,b,d,py,card,spec,bn,dn,_⟩ := realizes z w hw
  exact ⟨S,N,a,v,n,l,spec,fun h width =>
    ⟨Iteration.loc_dom_exists_iff z hw py card
      (Iteration.bound_at z hw bn) (Iteration.dom_at z hw dn) width,
      fun _ => Iteration.cof_le_loc z hw spec.1 spec.2.2.2.2 dn width⟩⟩

end InfinitaryCombinatorics.Forcing.Boolean
