import InfinitaryCombinatorics.Forcing.Boolean.CichonDiagram
import InfinitaryCombinatorics.Forcing.Boolean.ConcretePerfectTight

/-! Collapse of the Cichoń diagram at a common localization value. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate ConstantDiagram_d / constantDiagram_m (w c P m) in M using I :=
  ⟪∃ S N, diagramValues_sat_l(w,P,c,S,N,m,m,m,m,m,m,m,m,m,m)⟫

set_predicate SmallDiagram_d / smallDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ ConstantDiagram_d(w,c,P,k)⟫

set_predicate LargeDiagram_d / largeDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ ConstantDiagram_d(w,c,P,c)⟫
end

def smallDiagram : Sentence := ⟨smallDiagram_m,smallDiagram_m_freeClosed⟩
def largeDiagram : Sentence := ⟨largeDiagram_m,largeDiagram_m_freeClosed⟩

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w c P m h : M.Domain}
local_alias "pairs" => pairing Z
include Z

/-- Any common localization value for a growing width determines
all ten characteristics, without a hypothesis on the continuum. -/
theoremₛ constant_diagram (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (grow : Growing_d pairs w h)
    (ub : LocBound_d pairs w h m) (dom : LocDom_d pairs w h m) :
    ConstantDiagram_d pairs w c P m := by
  obtain_dep ⟨Q,e,S,N,a,v,n,l,A,V,U,L,b,d,⟨power,_,small,meager,bn,dn⟩,
    ⟨ab,av',_,dl,ul,_⟩,_,av,an,vl,nl,aa,_,_,ll,bu,vd,bd,_⟩ := diagram Z w hw
  have eq := Z.1.eq_of_same_members Q P (fun x => (power x).trans (py x).symm)
  subst Q
  have ub' : (locSystem pairs w h).dual.Minimum pairs a :=
    (null_loc_iff Z hw py grow a).1.mp small.1
  have dom' : (locSystem pairs w h).Minimum pairs l :=
    (null_loc_iff Z hw py grow l).2.mp small.2.2.2
  have am := ub'.unique Z ub
  have lm := dom'.unique Z dom
  subst a l
  have ord := ub.1.1
  have trans {x y z} (hz : M.IsOrdinal z) (xy : x = y ∨ M.mem x y)
      (yz : y = z ∨ M.mem y z) : x = z ∨ M.mem x z := by
    rcases xy with rfl | a
    · exact yz
    rcases yz with rfl | b
    · exact .inr a
    exact .inr (hz.transitive _ b _ a)
  have vm := equal_between Z ord av vl
  have nm := equal_between Z ord an nl
  have bm := equal_between Z ord (trans bn.1.1 aa ab)
    (trans ord bd (trans ord dl ll))
  subst b
  have dm := equal_between Z ord bd (trans ord dl ll)
  subst d
  have am' := equal_between Z ord aa ab
  have lm' := equal_between Z ord dl ll
  subst A L
  have vm' := equal_between Z ord av' vd
  have um := equal_between Z ord bu ul
  subst v n V U
  exact ⟨S,N,py,cont,small,meager,bn,dn⟩

theoremₛ small_diagram (η : Env M 0) (sat : Formula.satisfies η perfectFour.formula) :
    Formula.satisfies η smallDiagram.formula := by
  obtain_dep ⟨w,k,c,P,_,_,base,_,_,_,_,_,all⟩ := (perfectFour_sat_l pairs Z.1 η).mp sat
  have ⟨hw,_,_,py,cont⟩ := base
  obtain_dep ⟨t,width,_⟩ := Narrow.successor_width Z hw
  have grow : Growing_d pairs w t := ⟨width.1.1,width.2⟩
  obtain ⟨ub,dom⟩ := all t grow
  exact (smallDiagram_sat_l pairs Z.1 η).mpr
    ⟨w,k,c,P,base,constant_diagram Z hw py cont grow ub dom⟩

theoremₛ large_diagram (η : Env M 0) (sat : Formula.satisfies η localWidths.formula) :
    Formula.satisfies η largeDiagram.formula := by
  obtain_dep ⟨w,k,c,P,hd,next,_,_,all⟩ := (localWidths_sat_l pairs Z.1 η).mp sat
  have base := to_base Z hd next
  have ⟨hw,_,_,py,cont⟩ := base
  obtain_dep ⟨t,width,_⟩ := Narrow.successor_width Z hw
  have grow : Growing_d pairs w t := ⟨width.1.1,width.2⟩
  obtain ⟨ub,dom⟩ := all t grow
  exact (largeDiagram_sat_l pairs Z.1 η).mpr
    ⟨w,k,c,P,base,constant_diagram Z hw py cont grow ub dom⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
