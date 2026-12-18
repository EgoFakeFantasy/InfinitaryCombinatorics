import InfinitaryCombinatorics.Forcing.Boolean.ConcreteNullCovers
import RandomUniformity

/-! The two Cichoń diagrams from the same old positive set argument. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

/-- In Miller, both uniformities are small and both cofinalities
are large. The bounding and dominating numbers are different. -/
set_predicate MillerDiagram_d / millerDiagram_m () bound in M using I :=
  ⟪∃ w k c P S N, baseValues_sat_l(w,k,c,P) ∧
    diagramValues_sat_l(w,P,c,S,N,k,k,k,c,k,k,k,c,k,c)⟫

/-- Laver has small null uniformity but large meager uniformity. -/
set_predicate LaverDiagram_d / laverDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ domChart_sat_l(w,k,c,P,k)⟫
end

def millerDiagram : Sentence := ⟨millerDiagram_m,millerDiagram_m_freeClosed⟩
def laverDiagram : Sentence := ⟨laverDiagram_m,laverDiagram_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

theoremₛ read_null_small {w k P}
    (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w) (py : M.IsPowerSetOf P w)
    (η : Env M 0) (small : Formula.satisfies η RandomIteration.small.formula) :
    CantorMass.Non_d pairs w P k := by
  obtain_dep ⟨v,j,Q,hv,first,pq,h⟩ := (RandomIteration.small_sat_l pairs Z.1 η).mp small
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first Z hw one hv first
  subst v j
  have eq := Z.1.eq_of_same_members Q P (fun x => (pq x).trans (py x).symm)
  subst Q
  exact h

/-- The missing covering number follows from add(𝒩) ≤ cov(𝒩) ≤ 𝔯.
The two ends of the null spectrum come from the localization results. -/
theoremₛ miller_diagram (η : Env M 0)
    (prior : Formula.satisfies η millerDense.formula)
    (four : Formula.satisfies η millerFour.formula)
    (small : Formula.satisfies η RandomIteration.small.formula) :
    Formula.satisfies η millerDiagram.formula := by
  obtain_dep ⟨v,j,d,Q,hd,next,nums,_⟩ := (millerDense_sat_l pairs Z.1 η).mp prior
  obtain_dep ⟨w,k,c,P,S,N,base,cat,_⟩ := (millerFour_sat_l pairs Z.1 η).mp four
  obtain ⟨rfl,rfl,rfl,rfl⟩ := align_base Z base (to_base Z hd next)
  have ⟨hw,one,_,py,cont,dn⟩ := hd
  have non := read_null_small Z hw base.2.1 py η small
  obtain ⟨ad,cof⟩ := null_ends Z hw py (low_localization Z hw one nums.1)
    (high_localization Z hw py cont nums.1 dn)
  obtain_dep ⟨v,_,cv,_⟩ := CantorMass.middle Z hw py cof
  have lo := (CantorMass.inequalities Z hw py ⟨ad,cv,non,cof⟩).1
  have hi := cov_null_le_reaping Z hw py cv nums.2.2.1
  have eq := equal_between Z base.2.1.1 lo hi
  subst v
  exact (millerDiagram_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,py,cont,⟨ad,cv,non,cof⟩,cat,
    read_bound Z hw nums.1,read_dom Z hw dn⟩

theoremₛ laver_diagram (η : Env M 0)
    (nine : Formula.satisfies η dominatingNine.formula)
    (small : Formula.satisfies η RandomIteration.small.formula) :
    Formula.satisfies η laverDiagram.formula := by
  obtain_dep ⟨w,k,c,P,_,base,S,N,py,cont,⟨ad,cv,_,cof⟩,cat,bn,dn⟩ :=
    (dominatingNine_sat_l pairs Z.1 η).mp nine
  have non := read_null_small Z base.1 base.2.1 py η small
  exact (laverDiagram_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,S,N,py,cont,⟨ad,cv,non,cof⟩,cat,bn,dn⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
