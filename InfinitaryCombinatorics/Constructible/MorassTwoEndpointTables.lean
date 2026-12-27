import InfinitaryCombinatorics.Constructible.MorassTwoEndpointSpectrum
import InfinitaryCombinatorics.Constructible.MorassTwoDirectPresentation

/-! # Reading the projected endpoint system in L

Keep the ordinary input code V in both constructions. The induced
diagram uses the actual collapsed columns. The completed system has
ordinal last width succ β, where β is the first successor cardinal in L.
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


namespace Universe
variable {α β : Ordinal.{u}} {D U V G R F A m T J : L.{u}.Domain}

def EndpointDrawing (α β : Ordinal.{u}) (V D U G R F A m : L.{u}.Domain) : Prop :=
  CapLift_d D (inner.val α) U V (inner.val α) ∧
  AtTop innerZF (inner.val α) (inner.val β) D U V G ∧
  InducedLimit_d D U V (inner.val α) (inner.val β) R F A ∧
  ∃ C : Drawing inner.coordinates F (inner.axis β) (inner.axis β),
    (∀ i x, x ∈ C.native.L i ↔ x ≤ i) ∧
    (∃ p, C.ReadsPath m p ∧ C.HasPosition p (inner.axis β) ∧ ∀ i, p.val i = i) ∧
    EndpointSpectrum β C

theorem endpoint_drawing_iff (h : RegularInL α) (s : SuccessorInL α β) :
    EndpointDiagram_d (pairs innerZF) (inner.val α) (inner.val β) V D U G R F A m ↔
      EndpointDrawing α β V D U G R F A m := by
  have ht := (successor_iff _ _).mpr s
  have hb : RegularInL β := ⟨h.1.trans (inner.lt.mp (h.base.next ht).1),(h.base.next ht).2.reg⟩
  constructor
  · rintro ⟨u,b,g,w,k,d,t⟩
    have a := (openProjection_iff innerZF).mp b
    have n := (a.panel_bounds h.base ht g).2.2
    have pan : PanelLimit innerZF D (inner.val α) U V (inner.val α) G (inner.val β) R F :=
      ⟨⟨a.toLimitProjection,g.1⟩,g.2.1⟩
    have z : RowDomain inner.coordinates F (inner.axis β) (inner.axis β) := by
      refine ⟨pan.stage,?_⟩
      rintro j x ⟨_,_,c,r⟩
      exact ht.1.transitive _ (n _ (inner.coordinates.point_mem j) _ _ c) _ r
    obtain ⟨_,r⟩ := z.picture.read_path k.path
    exact ⟨u,a,g,z.picture,z.picture.endpoint_rows_iff.mp w,
      ⟨_,r,(path_position_in_L_iff hb r).mp k,r.identity_iff.mp d⟩,
      (endpoint_spectrum_iff z.picture hb).mp t⟩
  rintro ⟨u,a,g,C,w,⟨_,r,k,d⟩,t⟩
  exact ⟨u,(openProjection_iff innerZF).mpr a,g,C.endpoint_rows_iff.mpr w,
    (path_position_in_L_iff hb r).mpr k,r.identity_iff.mpr d,
    (endpoint_spectrum_iff C hb).mpr t⟩

def EndpointTables (α β : Ordinal.{u}) (V J G F T : L.{u}.Domain) : Prop :=
  L.SuccessorOf J (inner.val β) ∧ L.SuccessorOf G (inner.val α) ∧
  CapLift_d F J T V G ∧ ProjectedOnCode inner α β (Order.succ β) F T V

theorem endpoint_system_iff (h : RegularInL α) (s : SuccessorInL α β)
    (st : Diagram_d V (inner.val (Order.succ α))) :
    EndpointSystem_d (pairs innerZF) (inner.val α) (inner.val β) V J G F T ↔
      EndpointTables α β V J G F T := by
  have ht := (successor_iff _ _).mpr s
  have eq := projectedOnCode_iff (D := F) (U := T) (V := V) h.base ht (Order.le_succ β)
  constructor
  · rintro ⟨j,g,c,t⟩
    have proj := c.2.2.2.2.1
    have r := same_successor innerZF j (inner.successor β)
    have q := same_successor innerZF g (inner.successor α)
    exact ⟨j,g,c,eq.mp ⟨r ▸ t,q ▸ proj,st⟩⟩
  rintro ⟨j,g,c,t⟩
  have r := same_successor innerZF j (inner.successor β)
  exact ⟨j,g,c,r.symm ▸ (eq.mpr t).1⟩

end Universe
end InfinitaryCombinatorics.Constructible
