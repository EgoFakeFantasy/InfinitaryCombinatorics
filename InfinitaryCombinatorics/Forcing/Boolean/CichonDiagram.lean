import InfinitaryCombinatorics.Forcing.Boolean.NullLocal
import CategoryIdentities
import YesMetaZFC.SetTheory.Combinatorics.Dominating

/-! The classical Cichoń diagram in one object ZFC sentence. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate NullLocalization_d / nullLocalization_m () bound in M using I :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∀ h, growing_sat_l(w,h) → ∀ m,
      (CantorMass.add_sat_l(w,P,m) ↔ locBound_sat_l(w,h,m)) ∧
      (CantorMass.cof_sat_l(w,P,m) ↔ locDom_sat_l(w,h,m))⟫

/-- Lowercase a,v,n,l refer to the null ideal. Uppercase A,V,U,L
refer to the meager ideal. Both spectra use the same internal ω. -/
set_predicate DiagramValues_d / diagramValues_m (w P c S N a v n l A V U L b d) in M using I :=
  ⟪Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    CantorMass.spectrum_sat_l(w,P,a,v,n,l) ∧ BaireCategory.spectrum_sat_l(w,S,N,A,V,U,L) ∧
    Values.unbLeast_sat_l(w,b) ∧ Values.domLeast_sat_l(w,d)⟫

set_predicate CichonDiagram_d / cichonDiagram_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) → ∃ P c S N a v n l A V U L b d,
    DiagramValues_d(w,P,c,S,N,a,v,n,l,A,V,U,L,b,d) ∧
    BaireCategory.equations_sat_l(A,V,U,L,b,d) ∧
    w ∈ a ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,v) ∨ a ∈ v) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,n) ∨ a ∈ n) ∧
    (Formula.satisfies_extensionalEq_iff_eq(v,l) ∨ v ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n,l) ∨ n ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a,A) ∨ a ∈ A) ∧
    (Formula.satisfies_extensionalEq_iff_eq(v,U) ∨ v ∈ U) ∧
    (Formula.satisfies_extensionalEq_iff_eq(V,n) ∨ V ∈ n) ∧
    (Formula.satisfies_extensionalEq_iff_eq(L,l) ∨ L ∈ l) ∧
    (Formula.satisfies_extensionalEq_iff_eq(b,U) ∨ b ∈ U) ∧
    (Formula.satisfies_extensionalEq_iff_eq(V,d) ∨ V ∈ d) ∧
    (Formula.satisfies_extensionalEq_iff_eq(b,d) ∨ b ∈ d) ∧
    (Formula.satisfies_extensionalEq_iff_eq(l,c) ∨ l ∈ c)⟫
end

def nullLocalization : Sentence := ⟨nullLocalization_m,nullLocalization_m_freeClosed⟩
def cichonDiagram : Sentence := ⟨cichonDiagram_m,cichonDiagram_m_freeClosed⟩

/-- Bartoszyński's characterizations, uniformly for all widths tending
to infinity, including widths in a forcing extension. -/
theoremₛ derives_nullLocalization : Derives ZFC nullLocalization := by
  apply Iteration.derive
  intro M z η
  apply (nullLocalization_sat_l (pairing z) z.1 η).mpr
  exact fun w P hw power h grow => Iteration.null_loc_iff z hw power grow

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
open YesMetaZFC.SetTheory.Combinatorics

theoremₛ diagram : CichonDiagram_d pairs := by
  intro w hw
  obtain_dep ⟨P,c,S,N,A,V,U,L,b,d,py,cont,cat,bn,dn,_,_,_,bu,vd,_,_,_⟩ :=
    BaireCategory.realizes Z w hw
  obtain_dep ⟨a,v,n,l,small,wa,ab,_,lc⟩ :=
    null_spectrum Z hw py cont (bound_at Z hw bn) (dom_at Z hw dn)
  obtain ⟨av,an,vl,nl⟩ := CantorMass.inequalities Z hw py small
  obtain ⟨space,ad,cv,non,cof⟩ := cat
  obtain ⟨ub,dom,_⟩ := difference_values Z hw space non cv
  obtain ⟨vu,vn⟩ := null_cross Z hw py small ub dom
  obtain_dep ⟨h,width,_⟩ := Narrow.successor_width Z hw
  have grow : Growing_d pairs w h := ⟨width.1.1,width.2⟩
  have loc := (null_loc_iff Z hw py grow a).1.mp small.1
  have cover := (null_loc_iff Z hw py grow l).2.mp small.2.2.2
  have aa := BaireCategory.add_lower Z hw space ad bn cv loc.1.1 ab
    (fun i hi => local_matches Z hw (loc.1.1.mem hi) grow.1 (loc.2.2 i hi))
  have ll := (cof_le_loc Z hw space cof dn grow.1 cover).1
  obtain ⟨bc,bnd⟩ := (Characteristics.b_number Z hw space.2 b).mp bn
  obtain ⟨dc,dom'⟩ := (Characteristics.d_number Z hw space.2 d).mp dn
  have bd := ev_b_le_d_l pairs (ZFC.models_zf_l Z) hw space.2 bc dc bnd dom'
  have category : BaireCategory.Spectrum_d pairs w S N A V U L := ⟨space,ad,cv,non,cof⟩
  exact ⟨P,c,S,N,a,v,n,l,A,V,U,L,b,d,⟨py,cont,small,category,bn,dn⟩,
    BaireCategory.equations Z hw category bn dn,wa,av,an,vl,nl,aa,vu,vn,ll,bu,vd,bd,lc⟩

end Iteration

/-- Simultaneous existence, all the arrows, and the min/max
identities in the original first-order derivation kernel. -/
theoremₛ derives_cichonDiagram : Derives ZFC cichonDiagram := by
  apply Iteration.derive
  intro M z η
  exact (cichonDiagram_sat_l (pairing z) z.1 η).mpr (Iteration.diagram z)

end InfinitaryCombinatorics.Forcing.Boolean
