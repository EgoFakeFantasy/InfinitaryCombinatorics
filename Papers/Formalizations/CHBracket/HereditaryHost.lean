import Formalizations.CHBracket.OmegaEquivalence
import Formalizations.CHBracket.HereditaryTheory

/-!
# Actual sets H(θ) at successor heights

A transitive cover of size at most λ bounds rank below λ⁺ by
regularity. This realizes the class used in the reflection proof
as a transitive set, with exactly the same membership structure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Reflection
variable {θ : Cardinal.{0}}

theorem Light.increase {x : Z} (h : Light κ x) (t : κ ≤ θ) : Light θ x := by
  obtain ⟨s,m,a,b⟩ := h
  exact ⟨s,m.trans (lift_le.mpr t),a,b⟩

theorem Light.rank_bound {x : Z} (h : Light κ x) (l : ℵ₀ ≤ κ) :
    x.rank < (Order.succ κ).ord := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    let f := fun i : ↥x => i.val.rank
    have a : Cardinal.lift.{0} #(↥x) < (Ordinal.lift.{1} (Order.succ κ).ord).cof := by
      rw [← Ordinal.lift_cof,(isRegular_succ l).cof_ord]
      simpa using h.size.trans_lt (Cardinal.lift_lt.mpr (Order.lt_succ κ))
    have b := Ordinal.lift_iSup_add_one_lt_of_lt_cof (f := f) a
      (fun i => ih _ i.property (h.down i.property))
    have e : ZFSet.range (fun i : ↥x => i.val) = x := by
      apply ZFSet.ext
      intro z
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨i,u⟩ => u ▸ i.property,fun u => ⟨⟨_,u⟩,rfl⟩⟩
    have eq := ZFSet.rank_range (fun i : ↥x => i.val)
    rw [e] at eq
    rw [eq]
    exact b

def carrier (κ : Cardinal.{0}) :=
  ZFSet.sep (Light κ) (ZFSet.vonNeumann (Order.succ κ).ord)

variable (l : ℵ₀ ≤ κ)
include l

theorem carrier_iff {x : Z} : x ∈ carrier κ ↔ Light κ x := by
  rw [carrier,ZFSet.mem_sep,ZFSet.mem_vonNeumann]
  exact ⟨And.right,fun t => ⟨t.rank_bound l,t⟩⟩

theorem carrier_inhabited : Nonempty ↥(carrier κ) :=
  ⟨⟨∅,(carrier_iff l).mpr (light_empty l)⟩⟩

theorem carrier_transitive : (carrier κ).IsTransitive :=
  fun _ a _ b => (carrier_iff l).mpr (((carrier_iff l).mp a).down b)

def carrierIso : MembershipIso (structureOn (carrier κ) (carrier_inhabited l)) (ambient l) where
  f := ⟨fun x => ⟨_,(carrier_iff l).mp x.property⟩,fun x => ⟨_,(carrier_iff l).mpr x.property⟩,
    fun _ => rfl,fun _ => rfl⟩
  exactMem _ _ := Iff.rfl

def host : World where
  U := carrier κ
  transitive := carrier_transitive l
  inhabited := carrier_inhabited l
  theory := (carrierIso l).models (theory l) (by
    constructor
    intro x y h
    exact Subtype.ext (ZFSet.ext fun z =>
      ⟨fun u => (h ⟨z,(carrier_transitive l).subset_of_mem x.property u⟩).mp u,
       fun u => (h ⟨z,(carrier_transitive l).subset_of_mem y.property u⟩).mpr u⟩))

theorem host_level : HLevel (Order.succ κ) (host l) := by
  intro x
  exact (carrier_iff l).trans ⟨fun h => ⟨_,Order.lt_succ κ,h⟩,
    fun ⟨_,t,h⟩ => h.increase (Order.lt_succ_iff.mp t)⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
