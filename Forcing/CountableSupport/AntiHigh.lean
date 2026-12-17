import StemHigh
import YesMetaZFC.SetTheory.Card.FiniteFiber

/-! Anti-localization with the identity width, including the empty
slot at zero. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem
open Localization
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

theoremₛ anti_read (ω s F : M.Domain) :
    Admits (M := M) antiStemTest ω s F ↔ AntiStem_d pairs ω s F := by
  unfold Admits antiStemTest
  exact readₛ antiStem_sat_l pairs Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push s).push F)
    (.bound 2) (.bound 1) .newest

include Z in
theoremₛ avoid_read (ω v f : M.Domain) :
    Admits (M := M) avoidTest ω v f ↔ Avoid_d M ω v f := by
  unfold Admits avoidTest
  exact readₛ avoid_sat_l M Z.1
    (((⟨Surface.sp_cons ω Fin.elim0, fun _ => ω⟩ : Env M 1).push v).push f)
    (.bound 2) (.bound 1) .newest

theoremₛ slalom_fn {P f} (py : M.IsPowerSetOf P ω) (sl : Slalom_d pairs ω f ω) :
    M.IsSetFunctionFromTo pairs f ω P := by
  obtain_dep ⟨Q,pq,fn,_⟩ := sl
  exact fn.mono_target_l pairs (fun x hx => (py x).mpr ((pq x).mp hx))

/-- The exclusion set at i is a finite union of sets of size at most i. -/
theoremₛ anti_side (hw : M.IsOmega ω) : HighSide pairs antiStemTest avoidTest ω := by
  intro s F h
  obtain ⟨seq,fin,all⟩ := (anti_read Z ω s F).mp h
  refine ⟨seq,?_,fun t ht => (anti_read Z ω t F).mpr ⟨ht,fin,all⟩⟩
  intro i hi
  obtainₛ P, py := ⟪𝒫(ω)⟫
  have fn f hf := slalom_fn Z py (all f hf)
  obtainₛ g,fg,read := ⟪f ∈ F ↦ x ∈ P | entry_sat_l(i,x,f)⟫ using pairs
  case total => exact fun f hf => ((fn f hf).2.1 i).mp hi
  case unique => exact fun f hf => (fn f hf).1.2 i
  case bound => exact fun f x hf ix => (fn f hf).output_mem_of_pairMember ix
  obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction zf pairs fg.1 fg.2.1
  have pick x (hx : M.mem x B) : ∃ f, M.mem f F ∧ Entry_d M i x f := by
    obtain_dep ⟨f,fx⟩ := (ran x).mp hx
    exact ⟨f,(read f x).mp fx⟩
  have tiny : Finite_d pairs ω B := by
    obtain_dep ⟨n,hn,size⟩ := fin
    exact ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) size fg.1 fg.2.1 ran⟩
  obtainₛ A, un := ⟪⋃B⟫
  have small := ZF.finite_union_family_l pairs zf hw tiny (fun x hx => by
    obtain_dep ⟨f,hf,ix⟩ := pick x hx
    obtain_dep ⟨_,_,_,width⟩ := all f hf
    exact ⟨i,hi,width i x ix⟩) un
  obtain_dep ⟨m,hm,sub⟩ := ZF.finite_nat_bound_l pairs zf hw small (by
    intro a ha
    obtain_dep ⟨x,hx,ax⟩ := (un a).mp ha
    obtain_dep ⟨f,hf,ix⟩ := pick x hx
    exact (py x).mp ((fn f hf).output_mem_of_pairMember ix) a ax)
  refine ⟨m,hm,fun a ha ma v va f hf => (avoid_read Z ω v f).mpr ?_⟩
  intro j _ y x jy jx
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M va jy
  intro ax
  have xb := (ran x).mpr ⟨f,(read f x).mpr ⟨hf,jx⟩⟩
  have am := sub a ((un a).mpr ⟨x,xb,ax⟩)
  exact KP.mem_irrefl_d kp a (((hw.isOrdinal kp).mem ha).transitive m ma a am)

end Stem

end InfinitaryCombinatorics.CountableSupport
