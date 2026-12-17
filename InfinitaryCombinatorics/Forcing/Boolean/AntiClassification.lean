import InfinitaryCombinatorics.Forcing.Boolean.AntiTukey

/-! The anti-localization minima for every internal width. For
finite support all real functions avoid every slalom eventually.
The dominating minimum is then one and no unbounded family exists. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open WidthCoding

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate AntiClassification_d / antiClassification_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    ∀ h, Formula.satisfies_isFunctionFromTo_iff(h,w,w) →
      (positive_sat_l(w,h) → ∀ κ, (antiBound_sat_l(w,h,κ) ↔ diffBound_sat_l(w,κ)) ∧
        (antiDom_sat_l(w,h,κ) ↔ diffDom_sat_l(w,κ))) ∧
      (¬ positive_sat_l(w,h) → (∀ κ, ¬ antiBound_sat_l(w,h,κ)) ∧
        ∃ o l, Formula.satisfies_isEmpty_iff(o) ∧ Formula.satisfies_isSuccessor_iff(l,o) ∧
          antiDom_sat_l(w,h,l))⟫
end

def antiClassification : Sentence := ⟨antiClassification_m,antiClassification_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w h s : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

theoremₛ sparse_avoid (off : ¬ Positive_d M w h) (sl : Slalom_d pairs w h s) (f : M.Domain) :
    Different_d pairs w s f := by
  apply (different_iff Z hw _ _).mpr
  intro hits
  apply off
  intro m hm
  obtain_dep ⟨i,hi,mi,x,hx,ix,_⟩ := hits m hm
  obtain_dep ⟨k,_,ik,A,_,⟨e,inj⟩,read⟩ := sl.2 i hi
  obtain_dep ⟨t,tk,_⟩ := inj.1.2.2 x ((read x hx).mpr ix)
  exact ⟨i,hi,mi,k,ik,fun empty => empty t tk⟩

theoremₛ finite_support (width : M.IsSetFunctionFromTo pairs h w w) (off : ¬ Positive_d M w h) :
    (∀ κ, ¬ AntiBound_d pairs w h κ) ∧
    ∃ o l, (∀ x, ¬ M.mem x o) ∧ M.SuccessorOf l o ∧ AntiDom_d pairs w h l := by
  obtainₛ f,ff := ⟪idₛ(w)⟫ using pairs
  constructor
  · rintro κ ⟨_,⟨A,_,good,hit⟩,_⟩
    obtain_dep ⟨s,hs,no⟩ := hit f ff.1.1
    exact no (sparse_avoid Z hw off (good _ hs) f)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨l,succ,hl⟩ := hw.1.2 o ho
  have zero x (hx : M.mem x l) : x = o :=
    Z.1.eq_of_same_members _ _ (((succ x).mp hx).resolve_left (empty x))
  have card : M.IsCardinal pairs l := by
    refine ⟨(hw.isOrdinal kp).mem hl,?_⟩
    rintro x hx ⟨e,bij⟩
    obtain_dep ⟨a,ha,_⟩ := bij.2 o succ.predecessor_mem
    exact empty a (zero _ hx ▸ ha)
  obtain_dep ⟨A,unit⟩ := KP.exists_singleton kp f
  obtain_dep ⟨g,fg,_⟩ := ZF.exists_constantFunction zf pairs (source := A) succ.predecessor_mem
  have size : M.CardinalLessOrEqual pairs A l :=
    ⟨g,fg,fun x y _ hx hy => ((unit x).mp (fg.input_mem_of_pairMember hx)).trans
      ((unit y).mp (fg.input_mem_of_pairMember hy)).symm⟩
  refine ⟨o,l,empty,succ,card,⟨A,size,fun x hx => ((unit x).mp hx).symm ▸ ff.1.1,
    fun s sl => ⟨f,(unit f).mpr rfl,sparse_avoid Z hw off sl f⟩⟩,?_⟩
  rintro μ lt X ⟨j,inj⟩ _
  have no i a : ¬ Entry_d M i a o := by
    rintro ⟨p,_,hp⟩
    exact empty p hp
  refine ⟨o,⟨⟨fun p hp => (empty p hp).elim,fun i a ia => (no i a ia).elim⟩,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨k,hk,ik⟩ := width.2.2 i hi
    exact ⟨k,hk,ik,o,fun x hx => (empty x hx).elim,
      ZF.exists_inclusionInjection zf pairs (fun x hx => (empty x hx).elim),
      fun x _ => iff_of_false (empty x) (no i x)⟩
  intro x hx
  obtain_dep ⟨a,ha,_⟩ := inj.1.2.2 x hx
  exact (empty a (zero _ lt ▸ ha)).elim

end Iteration

theoremₛ derives_antiClassification : Derives ZFC antiClassification := by
  apply Iteration.derive
  intro M z η
  exact (antiClassification_sat_l (pairing z) z.1 η).mpr
    fun _ hw _ width => ⟨fun pos => Iteration.anti_iff z hw width pos,
      Iteration.finite_support z hw width⟩

end InfinitaryCombinatorics.Forcing.Boolean
