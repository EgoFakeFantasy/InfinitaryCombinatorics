import InfinitaryCombinatorics.Forcing.Boolean.DifferenceCategory
import InfinitaryCombinatorics.Forcing.Boolean.LocalExistence
import CantorCross

/-! The two null ideal characterizations and both cross inequalities. -/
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
variable {h a v n l b d : M.Domain}

/-- The maps are sets of the same model as the width h. The
schedule for the reverse map is independent of the null set. -/
theoremₛ null_reductions (power : M.IsPowerSetOf P w) (grow : Growing_d pairs w h) :
    (CantorMass.inclusion pairs w P).Reduces (locSystem pairs w h) pairs ∧
    (locSystem pairs w h).Reduces (CantorMass.inclusion pairs w P) pairs := by
  obtain_dep ⟨_,slots⟩ := slalom_space Z (w := w) h
  refine ⟨CantorMass.to_local Z hw power grow.1 slots
    (fun _ s => ((slot_iff Z).mp s).2) (fun _ _ => (caught_iff Z).mp),?_⟩
  obtain_dep ⟨t,ft,scale⟩ := CantorMass.schedule Z hw
  obtain_dep ⟨_,slots'⟩ := slalom_space Z (w := w) t
  exact (local_to_local Z hw grow.1 ft grow.2).trans Z
    (CantorMass.from_local Z hw power ft scale slots'
      (fun _ graph bound => (slot_iff Z).mpr ⟨graph,bound⟩)
      (fun _ _ => (caught_iff Z).mpr))

theoremₛ null_loc_iff (power : M.IsPowerSetOf P w) (grow : Growing_d pairs w h) (m : M.Domain) :
    (CantorMass.Add_d pairs w P m ↔ LocBound_d pairs w h m) ∧
    (CantorMass.Cof_d pairs w P m ↔ LocDom_d pairs w h m) := by
  obtain ⟨a,b⟩ := null_reductions Z hw power grow
  exact ⟨(CantorMass.add_iff pairs).trans (InternalRelation.equivalent Z b.dual a.dual),
    (CantorMass.cof_iff pairs).trans (InternalRelation.equivalent Z a b)⟩

theoremₛ null_spectrum (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (bn : BoundAt_d pairs w b) (dn : DomAt_d pairs w d) :
    ∃ a v n l, CantorMass.Spectrum_d pairs w P a v n l ∧ M.mem w a ∧
      (a = b ∨ M.mem a b) ∧ (d = l ∨ M.mem d l) ∧ (l = c ∨ M.mem l c) := by
  obtain_dep ⟨t,width,_⟩ := Narrow.successor_width Z hw
  have grow : Growing_d pairs w t := ⟨width.1.1,width.2⟩
  obtain_dep ⟨a,l,ub,dom,wa,ab,dl,lc⟩ := loc_spectrum Z hw grow.1 grow.2 power cont bn dn
  have add := (null_loc_iff Z hw power grow a).1.mpr ub
  have cof := (null_loc_iff Z hw power grow l).2.mpr dom
  obtain_dep ⟨v,n,cov,non⟩ := CantorMass.middle Z hw power cof
  exact ⟨a,v,n,l,⟨add,cov,non,cof⟩,wa,ab,dl,lc⟩

theoremₛ null_cross (power : M.IsPowerSetOf P w) (spec : CantorMass.Spectrum_d pairs w P a v n l)
    (ub : DiffBound_d pairs w b) (dom : DiffDom_d pairs w d) :
    (v = b ∨ M.mem v b) ∧ (d = n ∨ M.mem d n) := by
  obtain ⟨left,right⟩ := CantorMass.cross Z hw power (different_iff Z hw)
  exact ⟨left.le Z ((CantorMass.cov_iff pairs).mp spec.2.1) ub,
    right.le Z dom ((CantorMass.non_iff pairs).mp spec.2.2.1)⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
