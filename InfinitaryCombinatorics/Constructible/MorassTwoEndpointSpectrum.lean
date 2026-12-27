import InfinitaryCombinatorics.Constructible.MorassTwoRankFilter
import MorassTwoEndpointLaw

/-! # The native endpoint rows and their exact spectrum

Every row is the closed initial interval of its index, and the last
path is the identity. The predecessor orders and the spectrum quantify
over paths with a code in the same model.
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
variable {C : Drawing E D H H} {p : C.native.Path} {m : M.Domain}

theorem ReadsPath.identity_iff (r : C.ReadsPath m p) :
    (∀ i, M.mem i (E.val H) → Rd_entry_d i i m) ↔ ∀ i, p.val i = i := by
  refine ⟨fun h i => E.point_inj (r.write.eq (r.at_point i) (h _ (E.point_mem i))),?_⟩
  intro h x hx
  obtain ⟨i,rfl⟩ := E.points hx
  simpa only [h i] using r.at_point i

theorem endpoint_rows_iff (C : Drawing E D H H) :
    (∀ i, M.mem i (E.val H) → ∀ w B, Cell_d D i w B → M.SuccessorOf w i) ↔
      ∀ i x, x ∈ C.native.L i ↔ x ≤ i := by
  constructor
  · intro h i x
    have it := E.point_mem i
    obtain ⟨_,_,c⟩ := C.rows.stage.cell it
    rw [← C.label_d,← E.le_d,← Le_d.pred E.zf (h _ it _ _ c)]
    exact ⟨C.rows.stage.point it c,fun a => ⟨_,_,c,a⟩⟩
  intro h i it w B c
  obtain ⟨j,rfl⟩ := E.points it
  obtain ⟨s,_,u⟩ := KP.ordinal_successor_l (ZF.modelsKP E.zf) ((E.ordinal H).mem it)
  have eq : w = s := by
    apply E.zf.1.eq_of_same_members
    intro x
    rw [Le_d.pred E.zf u]
    constructor
    · intro m
      obtain ⟨y,l,rfl⟩ := C.label_of_code (i := j) ⟨_,_,c,m⟩
      exact E.le_d.mpr ((h j y).mp l)
    intro e
    obtain ⟨y,rfl⟩ := E.points (e.inside (E.ordinal H) it)
    exact C.rows.stage.point it c (C.label_d.mpr ((h j y).mpr (E.le_d.mp e)))
  exact eq.symm ▸ u

end Drawing

namespace Universe
variable {β ξ : Ordinal.{u}} {F : L.{u}.Domain}
variable (C : Drawing inner.coordinates F (inner.axis β) (inner.axis β))

def EndpointSpectrum (β : Ordinal.{u})
    (C : Drawing inner.coordinates F (inner.axis β) (inner.axis β)) : Prop :=
  ∀ ξ : Ordinal.{u}, (∃ p, (∃ n, C.ReadsPath n p) ∧ C.HasPosition p (inner.axis ξ)) ↔ ξ ≤ β

theorem coded_position_iff (h : RegularInL β) :
    (∃ n, Position_d F (inner.val β) n (inner.val ξ)) ↔
      ∃ p, (∃ n, C.ReadsPath n p) ∧ C.HasPosition p (inner.axis ξ) := by
  constructor
  · rintro ⟨_,k⟩
    obtain ⟨_,r⟩ := C.read_path k.path
    exact ⟨_,⟨_,r⟩,(path_position_in_L_iff h r).mp k⟩
  rintro ⟨_,⟨_,r⟩,k⟩
  exact ⟨_,(path_position_in_L_iff h r).mpr k⟩

theorem endpoint_spectrum_iff (h : RegularInL β) :
    (∀ x, (∃ n, Position_d F (inner.val β) n x) ↔ Le_d x (inner.val β)) ↔
      EndpointSpectrum β C := by
  have eq (δ : Ordinal.{u}) : Le_d (inner.val δ) (inner.val β) ↔ δ ≤ β :=
    ⟨fun u => inner.le.mp (u.sub (inner.ordinal β)),fun t =>
      Le_d.of_sub innerZF (inner.ordinal δ) (inner.ordinal β) (inner.le.mpr t)⟩
  constructor
  · intro k δ
    exact (coded_position_iff C h).symm.trans ((k _).trans (eq δ))
  intro k x
  constructor
  · rintro ⟨n,u⟩
    obtain ⟨δ,rfl⟩ := inner_ordinals (u.ordinal innerZF)
    exact (eq δ).mpr ((k δ).mp ((coded_position_iff C h).mp ⟨n,u⟩))
  intro l
  obtain ⟨δ,rfl⟩ := inner_ordinals (l.ord (inner.ordinal β))
  exact (coded_position_iff C h).mpr ((k δ).mpr ((eq δ).mp l))

end Universe
end InfinitaryCombinatorics.Constructible
