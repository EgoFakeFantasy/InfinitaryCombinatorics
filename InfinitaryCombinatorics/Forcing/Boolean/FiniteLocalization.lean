import InfinitaryCombinatorics.Forcing.Boolean.LocalStatements
import FiniteLocalValues

/-! Exact localization values at finite liminf, including cofinally many empty slots. -/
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
variable {h m n : M.Domain}

theoremₛ finite_loc_bound (power : M.IsPowerSetOf P w)
    (width : M.IsSetFunctionFromTo pairs h w w) (lim : Liminf_d M w h m)
    (sn : M.SuccessorOf n m) (hn : M.mem n w) : LocBound_d pairs w h n := by
  obtain_dep ⟨D,cap,family,escape⟩ := escaping_codes Z hw power width lim sn hn
  refine ⟨⟨(hw.isOrdinal kp).mem hn,?_⟩,⟨D,cap,family,fun s sl => ?_⟩,?_⟩
  · intro a lt eq
    obtain_dep ⟨f,hf⟩ := eq.symm zf pairs
    exact ZF.finite_ordinal_not_le_l pairs zf hw n hn a lt ⟨f,hf.1⟩
  · obtain_dep ⟨f,hf,miss⟩ := escape s ((slot_iff Z).mp sl).2
    exact ⟨f,hf,fun hit => miss ((caught_iff Z).mp hit)⟩
  intro a lt A size good
  obtain_dep ⟨s,graph,slots,all⟩ := capture_below Z width lim
    (below_successor Z hw lim.1 sn lt size) good
  exact ⟨s,(slot_iff Z).mpr ⟨graph,slots⟩,fun f hf bad => bad ((caught_iff Z).mpr (all f hf))⟩

theoremₛ positive_loc_dom (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (width : M.IsSetFunctionFromTo pairs h w w) (lim : Liminf_d M w h m)
    (pos : ∃ j, M.mem j m) : LocDom_d pairs w h c := by
  obtain_dep ⟨A,space⟩ := slalom_space Z (w := w) h
  refine ⟨cont.1,⟨A,slalom_size Z hw power cont (h := h) (fun s => (space s).mp),
    fun s => (space s).mp,?_⟩,?_⟩
  · intro f ff
    obtain_dep ⟨X,unit⟩ := KP.exists_singleton kp f
    obtain_dep ⟨j,hj⟩ := pos
    obtain_dep ⟨i,fi,_⟩ := ZF.exists_constantFunction zf pairs (source := X) hj
    have small : M.CardinalLessOrEqual pairs X m :=
      ⟨i,fi,fun x y _ hx hy => ((unit x).mp (fi.input_mem_of_pairMember hx)).trans
        ((unit y).mp (fi.input_mem_of_pairMember hy)).symm⟩
    obtain_dep ⟨s,graph,slots,all⟩ := capture_below Z width lim small
      (fun x hx => ((unit x).mp hx).symm ▸ ff)
    exact ⟨s,(space s).mpr ((slot_iff Z).mpr ⟨graph,slots⟩),
      (caught_iff Z).mpr (all f ((unit f).mpr rfl))⟩
  intro μ lt X size good
  obtain_dep ⟨f,ff,miss⟩ := narrow_escape Z hw power cont lt lim.1 (narrow Z hw width lim) size
    (fun s hs => ((slot_iff Z).mp (good s hs)).2)
  exact ⟨f,ff,fun s hs hit => miss s hs ((caught_iff Z).mp hit)⟩

theoremₛ zero_loc_dom (width : M.IsSetFunctionFromTo pairs h w w)
    (lim : Liminf_d M w h m) (empty : ∀ j, ¬ M.mem j m) :
    (∀ f s, M.IsSetFunctionFromTo pairs f w w → Slalom_d pairs w h s → ¬ Caught_d pairs w f s) ∧
      ∀ a, ¬ LocDom_d pairs w h a := by
  have miss f s (ff : M.IsSetFunctionFromTo pairs f w w) (sl : Slalom_d pairs w h s) :
      ¬ Caught_d pairs w f s :=
    fun hit => no_capture Z hw width lim empty ((slot_iff Z).mp sl).2 ff ((caught_iff Z).mp hit)
  refine ⟨miss,?_⟩
  rintro a ⟨_,⟨A,_,family,hit⟩,_⟩
  obtainₛ f,fn := ⟪idₛ(w)⟫ using pairs
  obtain_dep ⟨s,hs,caught⟩ := hit f fn.1.1
  exact miss f s fn.1.1 (family s hs) caught

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
