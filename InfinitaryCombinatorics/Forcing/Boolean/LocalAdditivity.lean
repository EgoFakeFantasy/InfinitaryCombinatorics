import InfinitaryCombinatorics.Forcing.Boolean.LocalClassification
import CategoryEstimates

/-! Bounding for localization below category additivity and eventual difference. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate LocalAdd_d / localAdd_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ S N a v n l,
    spectrum_sat_l(w,S,N,a,v,n,l) ∧
      ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
        ∃ m, locBound_sat_l(w,h,m) ∧
          (Formula.satisfies_extensionalEq_iff_eq(m,a) ∨ m ∈ a) ∧
          ∀ e, diffDom_sat_l(w,e) → (Formula.satisfies_extensionalEq_iff_eq(m,e) ∨ m ∈ e)⟫

def localAdd : Sentence := ⟨localAdd_m,localAdd_m_freeClosed⟩

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k h m e : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

theoremₛ local_matches (ord : M.IsOrdinal k) (width : M.IsSetFunctionFromTo pairs h w w)
    (small : BelowLocBound_d pairs w h k) : MatchesAt_d pairs w k := by
  apply matches_of_captures Z hw ord width
  intro X size family
  obtain_dep ⟨s,sl,all⟩ := small X size family
  exact ⟨s,((slot_iff Z).mp sl).2,fun g hg =>
    (caught_iff Z).mp (Classical.byContradiction (all g hg))⟩

theoremₛ loc_le_diff (width : M.IsSetFunctionFromTo pairs h w w)
    (loc : LocBound_d pairs w h m) (ed : DiffDom_d pairs w e) : m = e ∨ M.mem m e := by
  rcases KP.ordinal_trichotomy_l kp loc.1.1 ed.1.1 with eq | lt | em
  · exact .inl eq
  · exact .inr lt
  obtain_dep ⟨A,size,family,cover⟩ := ed.2.1
  obtain_dep ⟨g,fg,hit⟩ := local_matches Z hw ed.1.1 width (loc.2.2 e em) A size family
  obtain_dep ⟨y,hy,avoid⟩ := cover g fg
  exact ((different_iff Z hw g y).mp avoid (hit y hy)).elim

end Iteration

/-- Every internal width has a bounding number. Even at a finite
liminf this number is at most the additivity of the meager ideal. -/
theoremₛ derives_localAdd : Derives ZFC localAdd := by
  apply Iteration.derive
  intro M z η
  apply (localAdd_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtain_dep ⟨P,c,S,N,a,v,n,l,b,d,py,card,spec,bn,dn,_⟩ := realizes z w hw
  have ub := Iteration.bound_at z hw bn
  refine ⟨S,N,a,v,n,l,spec,fun h width => ?_⟩
  have ex : ∃ m, LocBound_d (pairing z) w h m := by
    by_cases grow : Growing_d (pairing z) w h
    · obtain_dep ⟨m,_,loc,_⟩ :=
        Iteration.loc_spectrum z hw width grow.2 py card ub (Iteration.dom_at z hw dn)
      exact ⟨m,loc⟩
    obtain_dep ⟨_,_,_,m,_,_,loc,_⟩ := Iteration.finite_case z hw py card width grow
    exact ⟨m,loc⟩
  obtain_dep ⟨m,loc⟩ := ex
  have least : (Iteration.locSystem (pairing z) w h).dual.Minimum (pairing z) m := loc
  have mb := least.le z bn.1.1 (Iteration.loc_upper_bound z hw ub h)
  exact ⟨m,loc,add_lower z hw spec.1 spec.2.1 bn spec.2.2.1 loc.1.1 mb
    (fun i hi => Iteration.local_matches z hw (loc.1.1.mem hi) width (loc.2.2 i hi)),
    fun _ => Iteration.loc_le_diff z hw width loc⟩

end InfinitaryCombinatorics.Forcing.Boolean
