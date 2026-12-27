import Formalizations.MeetingMADNegativeInner.NativeLocalRowMenu
import YesMetaZFC.SetTheory.CumulativeOmega

/-! A fixed actual finite cost envelope for all packet localizers. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable (I : kpair_convention_l.Interpretation M) in
set_predicate MenuCost_d / menuCost_m (w i k) in M using I :=
  ⟪∃ s B, Formula.satisfies_isSuccessor_iff(s,i) ∧ Formula.satisfies_isPowerSet_iff(B,s) ∧
    ∃ n ∈ w, s ⊆ n ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,n) ∧
      ∃ P, Formula.satisfies_isCartesianProduct_iff(P,n,n) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(P,k) ∧ ∃ z, z ∈ k⟫

variable {w : M.Domain}

theoremₛ menu_cost_exists (hw : M.IsOmega w) :
    ∃ c, Narrow.Positive_d pairs w c ∧ ∀ i k, Entry_d M i k c → MenuCost_d pairs w i k := by
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {code := closedₛ menuCost_m (.bound 2) (.bound 1) .newest}
  have law i k : φ.denote ρ i k ↔ MenuCost_d pairs w i k :=
    readₛ menuCost_sat_l pairs Z.1 ((ρ.push i).push k) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨c,cf,chosen⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨s,ss,hs⟩ := hw.1.2 i hi
    obtain_dep ⟨B,pow⟩ := ZF.exists_powerSet zf s
    have fs : Finite_d pairs w s := ⟨s,hs,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨m,hm,cap⟩ := ZF.finite_power_l zf pairs hw fs pow
    have bigger : ∃ n, M.mem n w ∧ M.MemberSubset s n ∧ M.MemberSubset m n := by
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 hs hm with eq | lt | gt
      · exact ⟨s,hs,fun _ h => h,fun x hx => eq.symm ▸ hx⟩
      · exact ⟨m,hm,((hw.isOrdinal kp).mem hm).transitive.memberSubset lt,fun _ h => h⟩
      · exact ⟨s,hs,fun _ h => h,((hw.isOrdinal kp).mem hs).transitive.memberSubset gt⟩
    obtain_dep ⟨n,hn,sn,mn⟩ := bigger
    obtain_dep ⟨f,inc⟩ := ZF.exists_inclusionInjection zf pairs mn
    obtain_dep ⟨g,gi⟩ := cap
    have bn : M.CardinalLessOrEqual pairs B n := ZF.exists_compositionInjection zf pairs gi inc
    obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct zf pairs n n
    have nf : Finite_d pairs w n := ⟨n,hn,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
    obtain_dep ⟨l,hl,hP⟩ := ZF.finite_product_l pairs zf hw nf nf prod
    obtain_dep ⟨k,sk,hk⟩ := hw.1.2 l hl
    obtain_dep ⟨f,fi⟩ := hP
    obtain_dep ⟨g,gi⟩ := ZF.exists_inclusionInjection zf pairs
      (show M.MemberSubset l k from fun x hx => (sk x).mpr (Or.inl hx))
    exact ⟨k,hk,(law i k).mpr ⟨s,B,ss,pow,n,hn,sn,bn,P,prod,
      ZF.exists_compositionInjection zf pairs fi gi,l,sk.predecessor_mem⟩⟩)
  have exactLaw : ∀ i k, Entry_d M i k c → MenuCost_d pairs w i k :=
    fun i k ik => (law i k).mp (chosen i k ik)
  refine ⟨c,⟨cf,?_⟩,exactLaw⟩
  intro i k ik
  obtain_dep ⟨s,B,ss,pow,n,hn,sn,bn,P,prod,cap,pos⟩ := exactLaw i k ik
  exact pos

#print axioms menu_cost_exists
end Formalizations.MeetingMADNegativeInner
