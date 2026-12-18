import InfinitaryCombinatorics.Forcing.Boolean.AntiClassification
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteDifference

/-! The universal width quantifier is evaluated in the final model.
It includes the identity and successor widths as well as new widths. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open WidthCoding

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate AntiAll_d / antiAll_m (w c) in M using I :=
  ⟪∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) → positive_sat_l(w,h) →
    antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate AntiTwo_d / antiTwo_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ nextCard_sat_l(k,c) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ diffBound_sat_l(w,c) ∧
    diffDom_sat_l(w,c) ∧ antiAll_sat_l(w,c)⟫

end

def antiTwo : Sentence := ⟨antiTwo_m,antiTwo_m_freeClosed⟩
def antiTheory := YesMetaZFC.SetTheory.Theory.insert antiTwo differenceTheory

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w c : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
include Z hw

theoremₛ anti_all (bound : DiffBound_d pairs w c) (dom : DiffDom_d pairs w c) :
    AntiAll_d pairs w c := by
  intro h width pos
  obtain ⟨b,d⟩ := anti_iff Z hw width pos c
  exact ⟨b.mpr bound,d.mpr dom⟩

theoremₛ anti_identity (all : AntiAll_d pairs w c) {h}
    (id : M.IsSetFunctionFromTo pairs h w w) (same : ∀ i, M.mem i w → Entry_d M i i h) :
    AntiBound_d pairs w h c ∧ AntiDom_d pairs w h c := by
  apply all h id
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  exact ⟨j,hj,sj.predecessor_mem,j,same j hj,fun no => no i sj.predecessor_mem⟩

theoremₛ anti_successor (all : AntiAll_d pairs w c) :
    ∃ h, SuccessorWidth_d pairs w h ∧ AntiBound_d pairs w h c ∧ AntiDom_d pairs w h c := by
  obtainₛ h,fn,read := ⟪i ∈ w ↦ j ∈ w | Formula.satisfies_isSuccessor_iff(j,i)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,sj,_⟩ := hw.1.2 i hi
    exact ⟨j,sj⟩
  case unique => exact fun _ _ _ _ a b => Structure.SuccessorOf.eq Z.1 a b
  case bound =>
    intro i j hi sj
    obtain_dep ⟨l,sl,hl⟩ := hw.1.2 i hi
    exact Structure.SuccessorOf.eq Z.1 sl sj ▸ hl
  refine ⟨h,⟨fn,fun i hi => ?_⟩,all h fn ?_⟩
  · obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
    exact ⟨j,hj,ij,((read i j).mp ij).2⟩
  intro i hi
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨k,_,jk⟩ := fn.2.2 j hj
  exact ⟨j,hj,sj.predecessor_mem,k,jk,fun no => no j ((read j k).mp jk).2.predecessor_mem⟩

omit Z hw in
theoremₛ anti_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Stem.difference.formula) :
    Formula.satisfies η antiTwo.formula ∧ Formula.satisfies η differenceTwo.formula := by
  have row := (difference_read z η sat).1
  obtain_dep ⟨w,k,c,P,common,next,u,i,b,d⟩ := (differenceTwo_sat_l (pairing z) z.1 η).mp row
  exact ⟨(antiTwo_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,c,P,common,next,u,i,b,d,anti_all z common.1 b d⟩,row⟩

omit Z hw in
theoremₛ realize_anti {θ : UnarySchema 2} (proof : Definable.Result.{1} θ Stem.difference false)
    (ordered : Definable.Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models antiTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (Definable.long_model _ false ordered)
  have joint := extend h anti_read
  have old := difference_model h
  exact ⟨N,h.1,fun s hs => hs.elim (fun e => joint.2 s (.inl e)) (old.2 s)⟩

end Iteration

def buildEDWidths := Definable.chainResult EventuallyDifferent.formula antiTwo
def buildAntiWidths := Definable.chainResult AntiLocalization.formula antiTwo

theoremₛ derives_buildEDWidths : Derives ZFC buildEDWidths :=
  Definable.derives_chain_result _ _ EventuallyDifferent.chain
    (Stem.ed_difference.map (Iteration.read_small (c := differenceTwo) Iteration.anti_read))

theoremₛ derives_buildAntiWidths : Derives ZFC buildAntiWidths :=
  Definable.derives_chain_result _ _ AntiLocalization.chain
    (Stem.anti_difference.map (Iteration.read_small (c := differenceTwo) Iteration.anti_read))

theorem ed_widths_concrete : Consistent antiTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_anti Stem.ed_difference EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_widths_concrete : Consistent antiTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_anti Stem.anti_difference AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
