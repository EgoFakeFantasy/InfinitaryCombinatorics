import InfinitaryCombinatorics.Forcing.Boolean.TreeCategory
import CategorySmallCover

/-! Joint spectrum for dominating iterations with the Laver property. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate DominatingFour_d / dominatingFour_m () bound in M using I :=
  ⟪∃ w k c P S N, baseValues_sat_l(w,k,c,P) ∧ spectrum_sat_l(w,S,N,k,k,c,c) ∧
    diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,k) ∧
    (∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) → WidthCoding.positive_sat_l(w,h) →
      antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,k)) ∧
    lowLocalization_sat_l(w,k) ∧ highLocalization_sat_l(w,c)⟫

def dominatingFour : Sentence := ⟨dominatingFour_m,dominatingFour_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
include Z

/-- An eventual-difference dominating family of size ℵ₁ cannot be
localized in a single slalom. A common match would contradict domination. -/
theoremₛ low_from_difference {w k} (hw : M.IsOmega w)
    (one : FirstUncountable_d pairs w k) (dd : DiffDom_d pairs w k) :
    LowLocalization_d pairs w k := by
  intro h grow
  refine ⟨dd.1,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    have below : BelowLocBound_d pairs w h k :=
      (InternalRelation.below_iff (S := (locSystem pairs w h).dual)).mpr no
    obtain_dep ⟨A,size,family,cover⟩ := dd.2.1
    obtain_dep ⟨g,fg,hit⟩ := local_matches Z hw dd.1.1 grow.1 below A size family
    obtain_dep ⟨y,hy,avoid⟩ := cover g fg
    exact (different_iff Z hw g y).mp avoid (hit y hy)
  rintro i hi A ⟨f,hf⟩ sub
  obtain_dep ⟨g,hg⟩ := one.2.2 i hi
  exact countable_localization Z grow.1 grow.2 A
    (ZF.exists_compositionInjection zf pairs hf hg) sub

/-- Shared calculation for histories with b = d = c and a small
meager cover. Each quantity refers to the same copy of Baire space. -/
theoremₛ dominating_four {w k c P} (η : Env M 0)
    (hd : LongDom_d pairs w k c P) (next : NextCard_d pairs k c) (bn : BoundAt_d pairs w c)
    (small : Formula.satisfies η covOne.formula) :
    Formula.satisfies η dominatingFour.formula := by
  have ⟨hw,one,_,py,card,d⟩ := hd
  obtain_dep ⟨v,j,S,N,hv,hj,space,cv⟩ := (covOne_sat_l pairs Z.1 η).mp small
  obtain ⟨eq,same⟩ := WeakBounding.same_first Z hw (read_first Z one) hv hj
  subst v j
  have spec := at_high_b Z hw space py card (read_bound Z hw bn) cv
  obtain ⟨db,dd,anti⟩ := difference_values Z hw space spec.2.2.2.1 cv
  exact (dominatingFour_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,to_base Z hd next,spec,db,dd,anti,
    low_from_difference Z hw one dd,high_localization Z hw py card bn d⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
