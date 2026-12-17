import InfinitaryCombinatorics.Forcing.Boolean.FiniteLocalization

/-! All localization widths in the same model, including finite liminf. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open WidthCoding

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate FiniteCase_d / finiteCase_m (w h c) in M using I :=
  ⟪∃ m ∈ w, liminf_sat_l(w,h,m) ∧ ∃ n ∈ w, Formula.satisfies_isSuccessor_iff(n,m) ∧
    locBound_sat_l(w,h,n) ∧
    ((∃ j, j ∈ m) → locDom_sat_l(w,h,c)) ∧
    (Formula.satisfies_isEmpty_iff(m) →
      (∀ f s, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → slalom_sat_l(w,h,s) →
        ¬ caught_sat_l(w,f,s)) ∧ ∀ a, ¬ locDom_sat_l(w,h,a))⟫

set_predicate FiniteLaws_d / finiteLaws_m () bound in M using I :=
  ⟪∀ w P c, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCardinalOf_iff(c,P) → ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
    ¬ growing_sat_l(w,h) → FiniteCase_d(w,h,c)⟫

set_predicate AllLocal_d / allLocal_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    boundAt_sat_l(w,c) ∧ familiesAt_sat_l(w,c) ∧ ∀ h,
      Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
        (growing_sat_l(w,h) ∧ locBound_sat_l(w,h,c) ∧ locDom_sat_l(w,h,c)) ∨
        FiniteCase_d(w,h,c)⟫
end

def finiteLaws : Sentence := ⟨finiteLaws_m,finiteLaws_m_freeClosed⟩
def allLocal : Sentence := ⟨allLocal_m,allLocal_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}}

theoremₛ finite_case (z : M.Models ZFC) {w P c h} (hw : M.IsOmega w)
    (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf (pairing z) c P)
    (width : M.IsSetFunctionFromTo (pairing z) h w w) (no : ¬ Growing_d (pairing z) w h) :
    FiniteCase_d (pairing z) w h c := by
  obtain_dep ⟨m,lim⟩ := finite_liminf z hw (h := h) (fun grow => no ⟨width,grow⟩)
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 m lim.1
  exact ⟨m,lim.1,lim,n,hn,sn,finite_loc_bound z hw power width lim sn hn,
    positive_loc_dom z hw power cont width lim,zero_loc_dom z hw width lim⟩

theoremₛ classify_local (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η localWidths.formula) :
    Formula.satisfies η allLocal.formula := by
  obtain_dep ⟨w,k,c,P,hd,next,b,all,values⟩ := (localWidths_sat_l (pairing z) z.1 η).mp sat
  refine (allLocal_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,b,all,?_⟩
  intro h width
  by_cases grow : Growing_d (pairing z) w h
  · exact .inl ⟨grow,values h grow⟩
  exact .inr (finite_case z hd.1 hd.2.2.2.1 hd.2.2.2.2.1 width grow)

end Iteration

theoremₛ derives_finiteLaws : Derives ZFC finiteLaws := by
  apply Iteration.derive
  intro M z η
  exact (finiteLaws_sat_l (pairing z) z.1 η).mpr
    fun _ _ _ hw power cont _ => Iteration.finite_case z hw power cont

def buildLocalizationAll := Definable.chainResult Localization.formula allLocal

theoremₛ derives_buildLocalizationAll : Derives ZFC buildLocalizationAll := by
  apply Definable.derives_chain_result _ _ Localization.chain
  apply Iteration.localization_result.map
  exact Iteration.read_small (c := localWidths) fun z η sat =>
    let row := (Iteration.widths_read z η sat).1
    ⟨Iteration.classify_local z η row,row⟩

def allLocalTheory : SetTheory.Theory :=
  YesMetaZFC.SetTheory.Theory.insert allLocal localWidthsTheory

theoremₛ localization_all_model : ∃ M : Structure.{1}, M.Models allLocalTheory := by
  obtain_dep ⟨M,h⟩ := localization_widths_model
  have z : M.Models ZFC := ⟨h.1,fun s hs => h.2 s (.inr (.inr (.inr (.inr (.inl hs)))))⟩
  refine ⟨M,h.1,fun s hs => ?_⟩
  rcases hs with rfl | prev
  · have sat := h.2 localWidths (.inl rfl)
    rw [Structure.satisfiesSentence_iff] at sat ⊢
    exact fun f => Iteration.classify_local z ⟨Fin.elim0,f⟩ (sat f)
  exact h.2 _ prev

theorem localization_all_concrete : Consistent allLocalTheory := by
  obtain ⟨_,h⟩ := localization_all_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
