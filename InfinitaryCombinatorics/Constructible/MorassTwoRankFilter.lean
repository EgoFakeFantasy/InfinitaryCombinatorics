import InfinitaryCombinatorics.Constructible.MorassTwoMeetsPath

/-! # Comparing two native paths modulo clubs of L

The coordinates are genuine ordinal types. In both filter tests it is
essential to quantify over the club codes in L. Neither test assumes
the two paths are in the same diagram.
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


open YesMetaZFC.SetTheory.Ideal

namespace Drawing
variable {F m n : M.Domain} {C : Drawing E D H θ} {B : Drawing E F H θ}
variable {p : C.native.Path} {q : B.native.Path}

theorem often_iff (r : C.ReadsPath m p) (s : B.ReadsPath n q) :
    OftenLE_d (E.val H) m n ↔ ∀ A, Oc_club_d (E.val H) A →
      ∃ i : H.ToType, M.mem (E.point i) A ∧ p.val i ≤ q.val i := by
  constructor
  · intro h A c
    obtain ⟨x,mx,_,_,u,v,l⟩ := h _ c
    obtain ⟨i,rfl,rfl⟩ := r.decode u
    obtain rfl := s.write.eq v (s.at_point i)
    exact ⟨i,mx,E.le_d.mp l⟩
  intro h A c
  obtain ⟨i,v,t⟩ := h _ c
  exact ⟨_,v,_,_,r.at_point i,s.at_point i,E.le_d.mpr t⟩

theorem club_iff (r : C.ReadsPath m p) (s : B.ReadsPath n q) :
    ClubLE_d (E.val H) m n ↔ ∃ A, Oc_club_d (E.val H) A ∧
      ∀ i : H.ToType, M.mem (E.point i) A → p.val i ≤ q.val i := by
  constructor
  · rintro ⟨A,c,t⟩
    exact ⟨A,c,fun i k => E.le_d.mp (t _ k _ _ (r.at_point i) (s.at_point i))⟩
  rintro ⟨A,c,h⟩
  refine ⟨A,c,?_⟩
  intro x mx _ _ u v
  obtain ⟨i,rfl,rfl⟩ := r.decode u
  obtain rfl := s.write.eq v (s.at_point i)
  exact E.le_d.mpr (h i mx)

end Drawing

namespace Universe
variable {α β ξ η : Ordinal.{u}} {D F m n : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis β) (inner.axis β)}
variable {B : Drawing inner.coordinates F (inner.axis β) (inner.axis β)}
variable {p : C.native.Path} {q : B.native.Path}

theorem compare_positions_in_L (h : RegularInL β)
    (d : NarrowLevels_d D (inner.val β) (inner.val β))
    (e : NarrowLevels_d F (inner.val β) (inner.val β))
    (r : C.ReadsPath m p) (s : B.ReadsPath n q)
    (a : C.HasPosition p (inner.axis ξ)) (b : B.HasPosition q (inner.axis η)) :
    ((∀ A, Oc_club_d (inner.val β) A → ∃ i : β.ToType, L.mem (inner.point i) A ∧
      p.val i ≤ q.val i) ↔ ξ ≤ η) ∧
    ((∃ A, Oc_club_d (inner.val β) A ∧ ∀ i : β.ToType, L.mem (inner.point i) A →
      p.val i ≤ q.val i) ↔ ξ ≤ η) := by
  have x := (path_position_in_L_iff h r).mpr a
  have y := (path_position_in_L_iff h s).mpr b
  have le : Le_d (inner.val ξ) (inner.val η) ↔ ξ ≤ η :=
    ⟨fun t => inner.le.mp (fun _ m => t.below (inner.ordinal η) m),
      fun t => Le_d.of_sub innerZF (inner.ordinal ξ) (inner.ordinal η) (inner.le.mpr t)⟩
  exact ⟨(Drawing.often_iff r s).symm.trans
    ((x.often_iff y h.base C.rows.stage.diag B.rows.stage.diag d e).trans le),
    (Drawing.club_iff r s).symm.trans
    ((x.club_iff y h.base C.rows.stage.diag B.rows.stage.diag d e).trans le)⟩

end Universe
end InfinitaryCombinatorics.Constructible
