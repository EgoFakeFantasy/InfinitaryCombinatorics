import InfinitaryCombinatorics.Forcing.Boolean.IterationDifference
import WidthMaps

/-! Internal Galois–Tukey equivalence of anti-localization and
eventual difference for every width with infinite support. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw

open WidthCoding
variable {h s : M.Domain}

omit hw in
theoremₛ slalom_space (h : M.Domain) : ∃ A, ∀ s, M.mem s A ↔ Slalom_d pairs w h s := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  obtainₛ A,law := ⟪s ∈ Q | slalom_sat_l(w,h,s)⟫ using pairs
  refine ⟨A,fun s => ⟨fun hs => ((law s).mp hs).2,fun sl => (law s).mpr ⟨(pq s).mpr ?_,sl⟩⟩⟩
  intro v hv
  obtain_dep ⟨i,x,ix⟩ := sl.1.1 v hv
  have ⟨hi,hx⟩ := sl.1.2 i x ⟨v,ix,hv⟩
  exact (prod v).mpr ⟨i,hi,x,hx,ix⟩

omit hw in
theoremₛ singleton_slots {U D} (width : M.IsSetFunctionFromTo pairs h w w)
    (seq : Enumeration pairs w h U D) (fn : M.IsSetFunctionFromTo pairs s U w) :
    Slalom_d pairs w h s := by
  refine ⟨⟨fn.1.1,fun i x ix => ⟨seq.1.1 i (fn.input_mem_of_pairMember ix),
    fn.output_mem_of_pairMember ix⟩⟩,fun i hi => ?_⟩
  obtain_dep ⟨k,hk,ik⟩ := width.2.2 i hi
  obtainₛ A,law := ⟪x ∈ w | entry_sat_l(i,x,s)⟫
  refine ⟨k,hk,ik,A,fun x hx => ((law x).mp hx).1,?_,
    fun x hx => ⟨fun ha => ((law x).mp ha).2,fun ix => (law x).mpr ⟨hx,ix⟩⟩⟩
  by_cases hit : M.mem i U
  · obtain_dep ⟨l,il,t,tl⟩ := seq.2.1 i hit
    have tk := width.1.2 i l k il ik ▸ tl
    obtain_dep ⟨f,ff,_⟩ := ZF.exists_constantFunction zf pairs (source := A) tk
    refine ⟨f,ff,fun x y a xa ya => ?_⟩
    exact fn.1.2 i x y ((law x).mp (ff.input_mem_of_pairMember xa)).2
      ((law y).mp (ff.input_mem_of_pairMember ya)).2
  exact ZF.exists_inclusionInjection zf pairs
    (fun x hx => (hit (fn.input_mem_of_pairMember ((law x).mp hx).2)).elim)

def antiSystem (I : kpair_convention_l.Interpretation M) (w h : M.Domain) :=
  comparison I w (Slalom_d I w h) (Different_d I w)

def diffSystem (I : kpair_convention_l.Interpretation M) (w : M.Domain) :=
  functions I w (Different_d I w)

theoremₛ anti_to_diff (width : M.IsSetFunctionFromTo pairs h w w) :
    (antiSystem pairs w h).Reduces (diffSystem pairs w) pairs := by
  obtain_dep ⟨_,space⟩ := slalom_space Z (w := w) h
  apply to_functions Z hw (different_iff Z hw) width space
  intro s sl i hi
  obtain_dep ⟨k,hk,ik,A,_,cap,read⟩ := sl.2 i hi
  exact ⟨k,hk,ik,A,cap,fun x hx => (read x hx).mpr⟩

theoremₛ diff_to_anti (width : M.IsSetFunctionFromTo pairs h w w) (pos : Positive_d M w h) :
    (diffSystem pairs w).Reduces (antiSystem pairs w h) pairs := by
  obtain_dep ⟨_,space⟩ := slalom_space Z (w := w) h
  exact of_functions Z hw (different_iff Z hw) pos space (fun seq => singleton_slots Z width seq)

theoremₛ anti_iff (width : M.IsSetFunctionFromTo pairs h w w) (pos : Positive_d M w h)
    (κ : M.Domain) :
    (AntiBound_d pairs w h κ ↔ DiffBound_d pairs w κ) ∧
    (AntiDom_d pairs w h κ ↔ DiffDom_d pairs w κ) := by
  have left := anti_to_diff Z hw width
  have right := diff_to_anti Z hw width pos
  exact ⟨InternalRelation.equivalent Z right.dual left.dual,
    InternalRelation.equivalent Z left right⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
