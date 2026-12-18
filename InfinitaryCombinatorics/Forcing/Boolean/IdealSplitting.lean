import InfinitaryCombinatorics.Forcing.Boolean.CategorySplittingLaws
import InfinitaryCombinatorics.Forcing.Boolean.CichonDiagram
import CantorSplitting

/-! Both ideals, simultaneous splitting and reaping in object ZFC. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate IdealSplitting_d / idealSplitting_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ P c S N a v n l A V U L b d s t r,
    diagramValues_sat_l(w,P,c,S,N,a,v,n,l,A,V,U,L,b,d) ∧
    splitAt_sat_l(w,s) ∧ omegaSplitAt_sat_l(w,t) ∧ reapingAt_sat_l(w,r) ∧
    (Formula.satisfies_extensionalEq_iff_eq(s,t) ∨ s ∈ t) ∧
    (Formula.satisfies_extensionalEq_iff_eq(t,n) ∨ t ∈ n) ∧
    (Formula.satisfies_extensionalEq_iff_eq(t,U) ∨ t ∈ U) ∧
    (Formula.satisfies_extensionalEq_iff_eq(v,r) ∨ v ∈ r) ∧
    (Formula.satisfies_extensionalEq_iff_eq(V,r) ∨ V ∈ r)⟫

def idealSplitting : Sentence := ⟨idealSplitting_m,idealSplitting_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w P t n v r : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ simultaneous_le_non_null (py : M.IsPowerSetOf P w)
    (tn : OmegaSplitAt_d pairs w t) (hn : CantorMass.Non_d pairs w P n) :
    t = n ∨ M.mem t n := by
  obtain_dep ⟨X,size,pos⟩ := hn.2.1
  have split := CantorMass.simultaneous Z hw py pos
  have num : (simultaneous pairs w).Minimum pairs t := tn
  exact num.le Z hn.1.1 ⟨X,size,split.1,fun _ rows => omega_upper Z hw split rows⟩

theoremₛ cov_null_le_reaping (py : M.IsPowerSetOf P w)
    (cv : CantorMass.Cov_d pairs w P v) (rn : ReapingAt_d pairs w r) : v = r ∨ M.mem v r := by
  obtain_dep ⟨A,size,good⟩ := rn.2.1
  exact CantorMass.cov_le_reap Z hw py cv rn.1.1 ⟨A,size,(reaping_iff Z hw A).mp good⟩
end Iteration

/-- 𝔰 ≤ 𝔰ω ≤ min(non(𝒩), non(ℳ)), max(cov(𝒩), cov(ℳ)) ≤ 𝔯. -/
theoremₛ derives_idealSplitting : Derives ZFC idealSplitting := by
  apply Iteration.derive
  intro M z η
  apply (idealSplitting_sat_l (pairing z) z.1 η).mpr
  intro w hw
  obtain_dep ⟨P,c,S,N,a,v,n,l,A,V,U,L,b,d,values,_⟩ := Iteration.diagram z w hw
  have ⟨py,_,nulls,cat,_⟩ := values
  obtain_dep ⟨_,_,s,_,_,_,hs,_⟩ := Characteristics.existence z hw py
  have sn := Iteration.split_at z hw hs
  obtain_dep ⟨t,tn⟩ := Iteration.simultaneous_min z hw cat.1 cat.2.2.2.1
  obtain_dep ⟨r,rn⟩ := Iteration.reaping_min z hw py
  exact ⟨P,c,S,N,a,v,n,l,A,V,U,L,b,d,s,t,r,values,sn,tn,rn,
    Iteration.split_le_simultaneous z hw sn tn,
    Iteration.simultaneous_le_non_null z hw py tn nulls.2.2.1,
    Iteration.simultaneous_le_non z hw cat.1 tn cat.2.2.2.1,
    Iteration.cov_null_le_reaping z hw py nulls.2.1 rn,
    Iteration.cov_le_reaping z hw cat.1 cat.2.2.1 rn⟩

end InfinitaryCombinatorics.Forcing.Boolean
