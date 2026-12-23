import Formalizations.UniversalNull.FamilyTrace

/-! An arbitrary family over the ordinary traces is also represented
internally, with cardinality bounded by the original internal index set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {U : Viewer Prop} {F N H K : U.model.Domain} {L : SetIdeal Bits}

abbrev Viewer.pairing (U : Viewer Prop) :=
  kpair_interpretation_l U.model U.extensional
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l U.models_zfc)))

theorem Viewer.write_family (g : U.tracedFamily F → Set Bits) :
    ∃ R, ∀ (i : U.tracedFamily F) (x : Bits),
      EdgeRel_d U.model R (U.storeSet i.val) (U.realPoint x) ↔ x ∈ g i := by
  let J := {p : U.tracedFamily F × Bits // p.2 ∈ g p.1}
  obtain ⟨R,h⟩ := U.small_edges (fun p : J => U.storeSet p.val.1.val)
    (fun p => U.realPoint p.val.2)
  refine ⟨R,fun i x => (h _ _).trans ⟨?_,fun m => ⟨⟨(i,x),m⟩,rfl,rfl⟩⟩⟩
  rintro ⟨⟨⟨j,y⟩,m⟩,b,c⟩
  have l : i = j := Subtype.ext (U.store_inj b)
  have d : x = y := U.real_inj c
  rwa [d,l]

theorem Viewer.bound_family (a : U.onlyReals F) (g : U.tracedFamily F → Set Bits) :
    ∃ H, U.model.CardinalLessOrEqual U.pairing H F ∧
      ∀ Y, U.model.mem Y H ↔ ∃ i, Y = U.storeSet (g i) := by
  obtain ⟨R,r⟩ := Viewer.write_family g
  have f (i : U.tracedFamily F) : FiberSet_d U.model (U.proj (powerName Prop)) R
      (U.storeSet i.val) (U.storeSet (g i)) := by
    intro z
    by_cases k : U.model.mem z (U.proj (powerName Prop))
    · obtain ⟨x,rfl⟩ := U.all_plain k
      rw [U.mem_storeSet,r,and_iff_right k]
    exact iff_of_false (fun m => k (U.store_sub _ _ m)) (fun m => k m.1)
  obtain ⟨H,size,e⟩ := collect_fibers U.models_zfc F R (U.proj (powerName Prop))
  refine ⟨H,size,fun Y => (e _).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,m,b⟩
    obtain ⟨i,rfl⟩ := (Viewer.family_trace a y).mp m
    exact ⟨i,U.extensional.eq_of_same_members _ _ fun z => (b z).trans (f i z).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,i.property,f i⟩

theorem Viewer.codesIdeal.closed (h : U.codesIdeal K L) (a : U.onlyReals F)
    (k : ∀ H, U.model.CardinalLessOrEqual U.pairing H F → ¬ BadFamily_d U.model K H) :
    ClosedUnion L (U.tracedFamily F) := by
  intro g b
  obtain ⟨H,size,e⟩ := Viewer.bound_family a g
  by_contra n
  refine k H size ⟨?_,_,Viewer.trace_union g e,fun m => n ((h.entry _).mp m)⟩
  intro Y m
  obtain ⟨i,rfl⟩ := (e _).mp m
  exact (h.entry _).mpr (b i)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
