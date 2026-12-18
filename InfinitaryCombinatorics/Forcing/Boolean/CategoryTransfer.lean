import InfinitaryCombinatorics.Forcing.Boolean.CategorySplittingLaws
import InfinitaryCombinatorics.Forcing.Boolean.LocalExistence

/-! Category, difference and localization transfers for the concrete iterations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate LowCover_d / lowCover_m (w k) in M using I :=
  ⟪(∃ S N, space_sat_l(w,S,N) ∧ add_sat_l(w,S,N,k) ∧ cov_sat_l(w,S,N,k)) ∧
    diffDom_sat_l(w,k) ∧ ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
      WidthCoding.positive_sat_l(w,h) → antiDom_sat_l(w,h,k)⟫

set_predicate HighNon_d / highNon_m (w c) in M using I :=
  ⟪(∃ S N, space_sat_l(w,S,N) ∧ non_sat_l(w,S,N,c) ∧ cof_sat_l(w,S,N,c)) ∧
    diffBound_sat_l(w,c) ∧ ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
      WidthCoding.positive_sat_l(w,h) → antiBound_sat_l(w,h,c)⟫

set_predicate LowLocalization_d / lowLocalization_m (w k) in M using I :=
  ⟪∀ h, growing_sat_l(w,h) → locBound_sat_l(w,h,k)⟫

set_predicate HighLocalization_d / highLocalization_m (w c) in M using I :=
  ⟪∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
    (locDom_sat_l(w,h,c) ↔
      ∃ o ∈ w, Formula.satisfies_isEmpty_iff(o) ∧ WidthCoding.above_sat_l(w,h,o))⟫

end

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w P k c b : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

/-- Either a small reaping family or a small dominating family bounds the cover. -/
theoremₛ low_cover (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (one : FirstUncountable_d pairs w k) (bn : BoundAt_d pairs w k)
    (low : DomAt_d pairs w k ∨ ReapingAt_d pairs w k) : LowCover_d pairs w k := by
  obtain_dep ⟨S,N,space⟩ := universe_exists Z hw
  obtain_dep ⟨_,v,_,_,_,cv,_⟩ := BaireCategory.existence Z hw space py card
  have ad := add_one Z hw space (read_first Z one) (read_bound Z hw bn)
  have eq : v = k := by
    have le : v = k ∨ M.mem v k := low.elim
      (fun d => cov_le_d Z hw space cv (read_dom Z hw d))
      (fun r => cov_le_reaping Z hw space cv r)
    rcases le with e | lt
    · exact e
    rcases add_le_cov Z hw space ad cv with e | gt
    · exact e.symm
    exact (KP.mem_irrefl_d kp k (one.1.1.transitive v lt k gt)).elim
  subst v
  have dd := (difference_iff Z hw space k).2.mp cv
  exact ⟨⟨S,N,space,ad,cv⟩,dd,fun _ fh pos => (anti_iff Z hw fh pos k).2.mpr dd⟩

theoremₛ high_non (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (bn : BoundAt_d pairs w c) : HighNon_d pairs w c := by
  obtain_dep ⟨S,N,space⟩ := universe_exists Z hw
  obtain_dep ⟨_,_,_,_,_,cv,_⟩ := BaireCategory.existence Z hw space py card
  obtain ⟨_,_,_,hn,cof⟩ := at_high_b Z hw space py card (read_bound Z hw bn) cv
  have db := (difference_iff Z hw space c).1.mp hn
  exact ⟨⟨S,N,space,hn,cof⟩,db,fun _ fh pos => (anti_iff Z hw fh pos c).1.mpr db⟩

theoremₛ low_localization (one : FirstUncountable_d pairs w k) (bn : BoundAt_d pairs w k) :
    LowLocalization_d pairs w k := by
  intro h grow
  refine ⟨bn.1,loc_upper_bound Z hw bn h,?_⟩
  rintro i hi A ⟨f,hf⟩ sub
  obtain_dep ⟨g,hg⟩ := one.2.2 i hi
  exact countable_localization Z grow.1 grow.2 A
    (ZF.exists_compositionInjection zf pairs hf hg) sub

/-- The bound works for all eventually positive widths, including bounded
ones and widths that oscillate between small and arbitrarily large values. -/
theoremₛ high_localization (py : M.IsPowerSetOf P w) (card : M.IsCardinalOf pairs c P)
    (bn : BoundAt_d pairs w b) (dn : DomAt_d pairs w c) :
    HighLocalization_d pairs w c := by
  intro h width
  have ex := loc_dom_exists_iff Z hw py card bn dn width
  refine ⟨fun num => ex.mp ⟨c,num⟩,fun pos => ?_⟩
  obtain_dep ⟨_,_,⟨A,_,sub,hit⟩,_⟩ := ex.mpr pos
  exact ⟨card.1,⟨A,slalom_size Z hw py card sub,sub,hit⟩,
    fun _ lt => loc_lower_dom Z hw dn h lt⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
