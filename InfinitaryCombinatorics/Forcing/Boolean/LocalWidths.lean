import InfinitaryCombinatorics.Forcing.Boolean.AntiTukey
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteFamilies
import LocalReduction

/-! Localization and its dual, compared by maps belonging to the model. -/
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
variable {h t s f : M.Domain}

omit hw in
theoremₛ caught_iff : Caught_d pairs w f s ↔ Captures M w f s := by
  constructor
  · intro hit
    apply Classical.byContradiction
    intro no
    apply hit
    intro k hk
    apply Classical.byContradiction
    intro none
    exact no ⟨k,hk,fun i hi ge a ha ia => Classical.byContradiction
      fun miss => none ⟨i,hi,ge,a,ha,ia,miss⟩⟩
  rintro ⟨k,hk,law⟩ bad
  obtain_dep ⟨i,hi,ge,a,ha,ia,miss⟩ := bad k hk
  exact miss (law i hi ge a ha ia)

omit hw in
theoremₛ slot_iff :
    Slalom_d pairs w h s ↔ M.IsSetRelationOn pairs s w ∧ Bounded pairs w h s := by
  constructor
  · rintro ⟨graph,sl⟩
    refine ⟨graph,fun i hi => ?_⟩
    obtain_dep ⟨k,hk,ik,A,_,cap,read⟩ := sl i hi
    exact ⟨k,hk,ik,A,cap,fun x hx => (read x hx).mpr⟩
  rintro ⟨graph,sl⟩
  refine ⟨graph,fun i hi => ?_⟩
  obtain_dep ⟨k,hk,ik,A,⟨f,inj⟩,covers⟩ := sl i hi
  obtainₛ B, test := ⟪x ∈ w | entry_sat_l(i,x,s)⟫
  obtain_dep ⟨e,he⟩ := ZF.exists_inclusionInjection zf pairs (source := B) (target := A)
    (fun x hx => covers x ((test x).mp hx).1 ((test x).mp hx).2)
  exact ⟨k,hk,ik,B,fun x hx => ((test x).mp hx).1,
    ZF.exists_compositionInjection zf pairs he inj,
    fun x hx => (test x).trans ⟨And.right,fun h => ⟨hx,h⟩⟩⟩

def locSystem (I : kpair_convention_l.Interpretation M) (w h : M.Domain) :=
  WidthCoding.localization I w (Slalom_d I w h) (Caught_d I w)

theoremₛ local_to_local (fh : M.IsSetFunctionFromTo pairs h w w)
    (ft : M.IsSetFunctionFromTo pairs t w w) (grow : Diverges M w h) :
    (locSystem pairs w h).Reduces (locSystem pairs w t) pairs := by
  obtain_dep ⟨_,src⟩ := slalom_space Z (w := w) h
  obtain_dep ⟨_,tgt⟩ := slalom_space Z (w := w) t
  exact local_reduction Z hw fh ft grow (fun _ _ => caught_iff Z) src tgt
    (fun _ graph slots => (slot_iff Z).mpr ⟨graph,slots⟩)
    (fun _ sl => ((slot_iff Z).mp sl).2)

theoremₛ loc_iff (fh : M.IsSetFunctionFromTo pairs h w w) (ft : M.IsSetFunctionFromTo pairs t w w)
    (gh : Diverges M w h) (gt : Diverges M w t) (a : M.Domain) :
    (LocBound_d pairs w h a ↔ LocBound_d pairs w t a) ∧
      (LocDom_d pairs w h a ↔ LocDom_d pairs w t a) := by
  have left := local_to_local Z hw fh ft gh
  have right := local_to_local Z hw ft fh gt
  exact ⟨InternalRelation.equivalent Z right.dual left.dual,
    InternalRelation.equivalent Z left right⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
