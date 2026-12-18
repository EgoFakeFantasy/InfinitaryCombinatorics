import InfinitaryCombinatorics.Forcing.Boolean.TreeCategory
import OldSlaloms

/-! Exact localization numbers from the Sacks property. -/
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
variable {h a t s Y : M.Domain}

/-- The range of the word witnessing each width constraint is small.
This passes from pointwise containment to the relational-system interface. -/
theoremₛ slalom_of_fits (width : Narrow.Budget_d pairs w h)
    (pos : Narrow.Positive_d pairs w a) (fit : Narrow.Fits_d pairs w a h s) :
    Slalom_d pairs w h s := by
  refine (slot_iff Z).mpr ⟨fit.1,?_⟩
  intro i hi
  obtain_dep ⟨n,hn,in'⟩ := width.1.1.2.2 i hi
  obtain_dep ⟨m,_,im⟩ := pos.1.2.2 i hi
  obtain_dep ⟨t,ft,hit⟩ := fit.2 i n m in' im
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs ft.1 ft.2.1
  have small : M.CardinalLessOrEqual pairs n n := ZF.exists_inclusionInjection zf pairs (fun _ e => e)
  exact ⟨n,hn,in',R,small_range Z ((hw.isOrdinal kp).mem hn) small ft.1 ft.2.1 ran,
    fun x _ ix => (ran x).mpr (hit x ix)⟩

theoremₛ trace_dom (dn : DomAt_d pairs w k) (width : Narrow.Budget_d pairs w h)
    (size : M.CardinalLessOrEqual pairs Y k)
    (ty : ∀ s, M.mem s Y → ∃ a, Narrow.Positive_d pairs w a ∧ Narrow.Fits_d pairs w a h s)
    (trace : Narrow.Traces_d pairs w Y) : LocDom_d pairs w h k := by
  refine ⟨dn.1,⟨Y,size,?_,?_⟩,fun _ lt => loc_lower_dom Z hw dn h lt⟩
  · intro s hs
    obtain_dep ⟨a,pos,fit⟩ := ty s hs
    exact slalom_of_fits Z hw width pos fit
  intro f ff
  obtain_dep ⟨s,hs,sub⟩ := trace f ff
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  refine ⟨s,hs,(caught_iff Z).mpr ⟨o,ho,?_⟩⟩
  rintro i _ _ x _ ⟨p,ix,hp⟩
  exact ⟨p,ix,sub p hp⟩

/-- The width h came from the ground, but t may be new. -/
theoremₛ trace_all (one : FirstUncountable_d pairs w k) (dn : DomAt_d pairs w k)
    (η : Env M 0) (sat : Formula.satisfies η Narrow.traceOne.formula)
    (grow : Growing_d pairs w t) : LocDom_d pairs w t k := by
  obtain_dep ⟨x,j,h,Y,hx,hj,width,size,ty,trace⟩ := (Narrow.traceOne_sat_l pairs Z.1 η).mp sat
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first Z hw (read_first Z one) hx hj
  subst x j
  exact (loc_iff Z hw width.1.1 grow.1 width.2 grow.2 k).2.mp
    (trace_dom Z hw dn width size ty trace)

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
