import InfinitaryCombinatorics.Forcing.Boolean.IdealSplitting
import InfinitaryCombinatorics.Forcing.Boolean.GroupwiseValues
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteGroupwise

/-! Null and category values in dominating extensions with the Laver property. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

/-- Values shared by the countable-support Mathias and Laver
iterations. The uniformity of the null ideal is left as n. -/
set_predicate DomChart_d / domChart_m (w k c P n) in M using I :=
  ⟪∃ S N, diagramValues_sat_l(w,P,c,S,N,k,k,n,c,k,k,c,c,c,c)⟫

set_predicate DominatingNine_d / dominatingNine_m () bound in M using I :=
  ⟪∃ w k c P n, baseValues_sat_l(w,k,c,P) ∧ DomChart_d(w,k,c,P,n)⟫

set_predicate HighUniformity_d / highUniformity_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ DomChart_d(w,k,c,P,c)⟫
end

def dominatingNine : Sentence := ⟨dominatingNine_m,dominatingNine_m_freeClosed⟩
def highUniformity : Sentence := ⟨highUniformity_m,highUniformity_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

theoremₛ null_ends {w P k c} (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (low : LowLocalization_d pairs w k) (high : HighLocalization_d pairs w c) :
    CantorMass.Add_d pairs w P k ∧ CantorMass.Cof_d pairs w P c := by
  obtain_dep ⟨t,width,_⟩ := Narrow.successor_width Z hw
  have grow : Growing_d pairs w t := ⟨width.1.1,width.2⟩
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  have dom := (high t grow.1).mpr ⟨o,ho,empty,grow.2 o ho⟩
  exact ⟨(null_loc_iff Z hw py grow k).1.mpr (low t grow),
    (null_loc_iff Z hw py grow c).2.mpr dom⟩

theoremₛ read_null_cover {w k P}
    (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w) (py : M.IsPowerSetOf P w)
    (η : Env M 0) (compact : Formula.satisfies η CantorMass.compactOne.formula) :
    CantorMass.Cov_d pairs w P k := by
  obtain_dep ⟨v,j,Q,hv,first,pq,cv,_⟩ := (CantorMass.compactOne_sat_l pairs Z.1 η).mp compact
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first Z hw one hv first
  subst v j
  have eq := Z.1.eq_of_same_members Q P (fun x => (pq x).trans (py x).symm)
  subst Q
  exact cv

theoremₛ dominating_nine (η : Env M 0)
    (prior : Formula.satisfies η (joint largeTwo dominatingFour).formula)
    (compact : Formula.satisfies η CantorMass.compactOne.formula) :
    Formula.satisfies η dominatingNine.formula := by
  obtain ⟨large,four⟩ := (joint_iff η largeTwo dominatingFour).mp prior
  obtain_dep ⟨v,j,d,Q,hd,next,bn,_⟩ := (largeTwo_sat_l pairs Z.1 η).mp large
  obtain_dep ⟨w,k,c,P,S,N,base,cat,_,_,_,low,high⟩ := (dominatingFour_sat_l pairs Z.1 η).mp four
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base (to_base Z hd next)
  have ⟨hw,one,_,py,cont⟩ := base
  obtain ⟨ad,cof⟩ := null_ends Z hw py low high
  obtain_dep ⟨_,n,_,hn⟩ := CantorMass.middle Z hw py cof
  have cv := read_null_cover Z hw one py η compact
  exact (dominatingNine_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,n,base,S,N,py,cont,
    ⟨ad,cv,hn,cof⟩,cat,read_bound Z hw bn,read_dom Z hw hd.2.2.2.2.2⟩

/-- The extra Mathias real forces the last value via simultaneous
splitting. The upper bound is non(𝒩) ≤ cof(𝒩) = 𝔠. -/
theoremₛ mathias_diagram (η : Env M 0)
    (prior : Formula.satisfies η mathiasMad.formula)
    (nine : Formula.satisfies η dominatingNine.formula) :
    Formula.satisfies η highUniformity.formula := by
  obtain_dep ⟨v,j,d,Q,hd,next,_,tn,_⟩ := (mathiasTwo_sat_l pairs Z.1 η).mp (mathias_read Z η prior).1
  obtain_dep ⟨w,k,c,P,n,base,S,N,py,cont,nulls,cat,bn,dn⟩ :=
    (dominatingNine_sat_l pairs Z.1 η).mp nine
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base (to_base Z hd next)
  have lo := simultaneous_le_non_null Z base.1 py tn nulls.2.2.1
  have hi := (CantorMass.inequalities Z base.1 py nulls).2.2.2
  have eq := equal_between Z tn.1.1 lo hi
  subst n
  exact (highUniformity_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,S,N,py,cont,nulls,cat,bn,dn⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
