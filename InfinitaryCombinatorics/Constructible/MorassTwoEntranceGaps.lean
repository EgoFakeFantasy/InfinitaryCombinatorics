import InfinitaryCombinatorics.Constructible.MorassTwoTowers
import InfinitaryCombinatorics.Constructible.MorassTwoPivot
import InfinitaryCombinatorics.Principles.MorassTwo.EntranceGaps
import MorassTwoFiniteEntrances

/-! # Which inputs jump on a coded arrow?

The gap set is taken on the represented source row. Its internal
code is read point for point in both directions, without identifying
external finiteness with finiteness in the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}


namespace Drawing
variable (C : Drawing E D H θ)

theorem arrow_gap_iff (e : Arrow C.native) (z : M.Domain) :
    ArrowGap_d (C.code e) z ↔ ∃ x ∈ e.gaps, z = E.point x := by
  constructor
  · rintro ⟨_,d,y,hy,prior⟩
    obtain ⟨x,m,rfl,rfl⟩ := C.code_pair e d
    obtain ⟨v,lt,rfl⟩ := E.below hy
    obtain ⟨_,_,c,b⟩ := C.label_d.mpr (e.maps m)
    have mem := (C.rows.stage.row (E.point_mem _) c).1.transitive _ b _ hy
    refine ⟨x,⟨m,v,C.label_d.mp ⟨_,_,c,mem⟩,lt,?_⟩,rfl⟩
    exact fun _ hv vx => E.point_lt.mp (prior _ (E.point_lt.mpr vx) _ (C.rep_code e _ hv))
  rintro ⟨x,⟨m,v,_,lt,prior⟩,rfl⟩
  refine ⟨_,C.rep_code e _ m,_,E.point_lt.mpr lt,?_⟩
  intro u ux w r
  obtain ⟨a,ma,rfl,rfl⟩ := C.code_pair e r
  exact E.point_lt.mpr (prior _ ma (E.point_lt.mp ux))

theorem exact_cuts_iff (e : Arrow C.native) (X : M.Domain) :
    ExactCuts_d X (C.code e) ↔ ∀ z, M.mem z X ↔ ∃ x ∈ e.gaps, z = E.point x :=
  ⟨fun h z => (h z).symm.trans (C.arrow_gap_iff e z),
    fun h z => (C.arrow_gap_iff e z).trans (h z).symm⟩

end Drawing
end InfinitaryCombinatorics.Constructible
