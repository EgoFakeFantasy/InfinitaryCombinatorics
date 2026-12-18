import InfinitaryCombinatorics.Forcing.Boolean.CohenChart
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteFamilies

/-! Cohen matrix model with its full diagram, splitting, reaping and width calculations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open BaireCategory Characteristics Definable
open YesMetaZFC.SetTheory.Combinatorics

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate CohenExtremes_d / cohenExtremes_m (w k c P) in M using I :=
  ⟪CohenChart_d(w,k,c,P) ∧ jointIndep_sat_l(w,c,P) ∧
    splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k) ∧
    diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,c) ∧
    (∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) → WidthCoding.positive_sat_l(w,h) →
      antiBound_sat_l(w,h,k) ∧ antiDom_sat_l(w,h,c)) ∧
    lowLocalization_sat_l(w,k) ∧ highLocalization_sat_l(w,c)⟫

set_predicate CohenConsequences_d / cohenConsequences_m () bound in M using I :=
  ⟪∀ w k c P, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(k,w) →
    Formula.satisfies_isPowerSet_iff(P,w) → Formula.satisfies_isCardinalOf_iff(c,P) →
    CountableSupport.Matrix.witness_sat_l(w,c) → CohenExtremes_d(w,k,c,P)⟫

set_predicate CohenDiagram_d / cohenDiagram_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ CountableSupport.Matrix.witness_sat_l(w,c) ∧
    CohenExtremes_d(w,k,c,P)⟫
end

def cohenConsequences : Sentence := ⟨cohenConsequences_m,cohenConsequences_m_freeClosed⟩
def cohenDiagram : Sentence := ⟨cohenDiagram_m,cohenDiagram_m_freeClosed⟩
def buildCohenDiagram := CountableSupport.Matrix.cohenBuild (joint cohenValues cohenDiagram)
def cohenDiagramTheory := YesMetaZFC.SetTheory.Theory.insert cohenDiagram (withSentence cohenValues)

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P S N : M.Domain}
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
include Z

theoremₛ reaping_of_cover (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (cont : M.IsCardinalOf pairs c P) (space : Space_d pairs w S N)
    (cv : Cov_d pairs w S N c) : ReapingAt_d pairs w c := by
  obtain_dep ⟨r,rn⟩ := reaping_min Z hw py
  rcases cov_le_reaping Z hw space cv rn with e | cr
  · exact e ▸ rn
  obtain_dep ⟨A,_,good⟩ := rn.2.1
  have sub : M.MemberSubset A P := fun x hx => (py x).mpr (good.1 x hx).1
  obtain_dep ⟨u,hu⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨v,hv⟩ := cont.2.symm zf pairs
  obtain_dep ⟨s,ss,hit⟩ := rn.2.2 c cr A (ZF.exists_compositionInjection zf pairs hu hv.1) good.1
  obtain_dep ⟨x,hx,no⟩ := good.2 s ss
  exact (no (hit x hx)).elim

theoremₛ splitting_of_non (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (py : M.IsPowerSetOf P w) (space : Space_d pairs w S N) (hn : Non_d pairs w S N k) :
    SplitAt_d pairs w k ∧ OmegaSplitAt_d pairs w k ∧ PAt_d pairs w k ∧ HAt_d pairs w k := by
  obtain_dep ⟨_,_,s,_,_,_,hs,_⟩ := Characteristics.existence Z hw py
  have sn := split_at Z hw hs
  obtain ⟨sc,sp⟩ := (split_number Z hw py s).mp hs
  have lo := (first_successor Z hw one).2.2 s sc (sp_s_gt_omega_l pairs Z hw py sc sp)
  obtain_dep ⟨t,tn⟩ := simultaneous_min Z hw space hn
  have st := split_le_simultaneous Z hw sn tn
  have tk := simultaneous_le_non Z hw space tn hn
  have sk : s = k ∨ M.mem s k := by
    rcases st with eq | lt
    · exact eq.symm ▸ tk
    rcases tk with eq | gt
    · exact .inr (eq ▸ lt)
    exact .inr (one.1.transitive t gt s lt)
  have eq := equal_between Z one.1 lo sk
  subst s
  have eq := equal_between Z one.1 st tk
  subst t
  exact ⟨sn,tn,ph_of_small_s Z hw py one hs⟩

/-- No ground, CH or cofinality assumption in this calculation. -/
theoremₛ cohen_values (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (py : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (wits : CountableSupport.Matrix.Witness_d pairs w c) : CohenExtremes_d pairs w k c P := by
  obtain_dep ⟨S,N,_,_,nulls,cat,bn,dn⟩ := matrix_chart Z hw one py cont wits
  have high := reaping_of_cover Z hw py cont cat.1 cat.2.2.1
  obtain ⟨s,t,p,h⟩ := splitting_of_non Z hw one py cat.1 cat.2.2.2.1
  obtain ⟨db,dd,anti⟩ := difference_values Z hw cat.1 cat.2.2.2.1 cat.2.2.1
  have first : FirstUncountable_d pairs w k := ⟨one.isCardinal zf pairs,
    one.not_cardinalLessOrEqual (ZF.modelsKP zf),fun a ha => (one.2 a (one.1.mem ha)).mp ha⟩
  have bound := bound_at Z hw bn
  exact ⟨⟨S,N,py,cont,nulls,cat,bn,dn⟩,⟨hw,py,cont,high,
    ultra_at Z hw high (power_ultra Z hw py cont),
    indep_at Z hw py cont (continuum_large Z hw py cont) high⟩,
    s,t,p,h,db,dd,anti,low_localization Z hw first bound,
    high_localization Z hw py cont bound (dom_at Z hw dn)⟩

theoremₛ cohen_diagram (η : Env M 0)
    (sat : Formula.satisfies η CountableSupport.Matrix.two.formula) :
    Formula.satisfies η (joint cohenValues cohenDiagram).formula := by
  obtain_dep ⟨w,k,c,P,base,hit⟩ := (CountableSupport.Matrix.two_sat_l pairs Z.1 η).mp sat
  have h := cohen_values Z base.1 base.2.1 base.2.2.2.1 base.2.2.2.2 hit
  apply (joint_iff η _ _).mpr
  refine ⟨?_,(cohenDiagram_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,hit,h⟩⟩
  obtain ⟨one,next⟩ := read_cardinals Z base
  obtain_dep ⟨S,N,py,card,_,_,bn,dn⟩ := h.1
  exact (cohenValues_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,
    ⟨base.1,one,py,card,next.2.1,h.2.2.1,h.2.1.2.2.2.1⟩,bound_at Z base.1 bn,dom_at Z base.1 dn⟩

end Iteration

theoremₛ derives_cohenConsequences : Derives ZFC cohenConsequences := by
  apply Iteration.derive
  intro N z η
  exact (cohenConsequences_sat_l (pairing z) z.1 η).mpr fun _ _ _ _ => Iteration.cohen_values z

theoremₛ derives_buildCohenDiagram : Derives ZFC buildCohenDiagram := by
  apply CountableSupport.Matrix.derives_cohen_build
  intro N z h η
  obtain_dep ⟨U,ξ,nz,eq⟩ := Iteration.lift_assignment z η
  exact (eq (joint cohenValues cohenDiagram)).mp (Iteration.cohen_diagram nz ξ ((eq CountableSupport.Matrix.two).mpr
    ((CountableSupport.Matrix.two_sat_l (pairing z) z.1 η).mpr h)))

theoremₛ cohen_diagram_model : ∃ N : Structure.{1}, N.Models cohenDiagramTheory := by
  obtain_dep ⟨N,h⟩ := CountableSupport.Matrix.model_of_build derives_buildCohenDiagram
  exact ⟨N,Iteration.read_joint h id⟩

theorem cohen_diagram_concrete : Consistent cohenDiagramTheory := by
  obtain ⟨_,h⟩ := cohen_diagram_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
