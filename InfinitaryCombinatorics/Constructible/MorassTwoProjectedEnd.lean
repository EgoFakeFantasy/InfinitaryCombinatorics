import InfinitaryCombinatorics.Constructible.MorassTwoResetLift
import InfinitaryCombinatorics.Constructible.MorassTwoPanels

/-! # Reading both completed diagrams on the same axes

The component at the new top represents all terminal actions.
Its ordinary level diagram is the prescribed one, read through
the successor of the original stage axis.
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


namespace Coordinates
variable (E : Coordinates M) (I B : E.Axis.{u}) {J G : M.Domain}
variable (jt : M.SuccessorOf J (E.val B)) (gh : M.SuccessorOf G (E.val I))

def EndAt (F U V A T : M.Domain) : Prop :=
  let _ : OrderTop (E.extend B jt).ToType := E.addTop B jt
  (∃ P, Append_d U (E.val I) T (E.val B) P) ∧
  Realizes_d F U A (E.val I) (E.val B) T ∧
  ∃ Y : E.Axis.{u}, ∃ C : Drawing E F (E.extend B jt) Y,
    ∃ S : Stages C.native (E.extend I gh).ToType,
      C.ReadsFamily (J := E.extend I gh) T S.θ S.F ∧
        ∃ W : RowDomain E V (E.extend I gh) (E.extend B jt), S.IsProjection W.diagram

theorem end_at_iff (axes : ∀ a, M.IsOrdinal a → ∃ P : E.Axis.{u}, E.val P = a)
    {F U V A T : M.Domain} (view : Diagram_d V G) :
    Diagram_d F J ∧ ProjectedEnd_d F U V A (E.val I) (E.val B) J G T ↔
      E.EndAt I B jt gh F U V A T := by
  let X := E.extend B jt
  let _ : OrderTop X.ToType := E.addTop B jt
  constructor
  · rintro ⟨d,t⟩
    have st : Stage E.zf F J := ⟨E.ordinal X,d⟩
    obtain ⟨_,o,b⟩ := label_space st
    obtain ⟨Y,rfl⟩ := axes _ o
    have rows : RowDomain E F X Y := ⟨st,fun i => b _ (E.point_mem i)⟩
    obtain ⟨a,r,h⟩ := (rows.picture.end_iff (J := E.extend I gh) (a := E.val I)
      (U := U) (A := A) (T := T) view).mp t
    exact ⟨a,r,Y,rows.picture,h⟩
  rintro ⟨a,r,_,C,h⟩
  exact ⟨C.rows.stage.diag,(C.end_iff (J := E.extend I gh) (a := E.val I)
    (U := U) (A := A) (T := T) view).mpr ⟨a,r,h⟩⟩

end Coordinates

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V L₀ J G R F A T : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem reset_lift_in_L_iff (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₀ (inner.val δ))
    (jt : L.SuccessorOf J (inner.val δ)) (gh : L.SuccessorOf G (inner.val γ)) {Q : L.{u}.Domain} :
    ResetLift_d D U V (inner.val γ) (inner.val δ) J G R Q A F T ↔
      C.Induced (J := inner.axis γ) S (inner.axis δ) U V R Q A ∧
      DirectLower_d Q (inner.val δ) F ∧
      inner.coordinates.EndAt (inner.axis γ) (inner.axis δ) jt gh F U V A T := by
  have e := inner.coordinates.end_at_iff (inner.axis γ) (inner.axis δ) jt gh (fun _ o => by
    obtain ⟨ξ,rfl⟩ := inner_ordinals o
    exact ⟨inner.axis ξ,rfl⟩) (F := F) (U := U) (A := A) (T := T) (ctx.successor_view gh)
  exact and_congr (induced_in_L_iff r ctx) (and_congr_right fun _ => e)

theorem reset_lift_in_L (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₀ (inner.val δ))
    (jt : L.SuccessorOf J (inner.val δ)) (gh : L.SuccessorOf G (inner.val γ))
    (h : RegularInL γ) (resets : ResetsAt_d V (inner.val γ)) :
    ∃ R Q A F T, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R Q A ∧
      DirectLower_d Q (inner.val δ) F ∧
      inner.coordinates.EndAt (inner.axis γ) (inner.axis δ) jt gh F U V A T := by
  obtain ⟨_,_,_,a⟩ := ctx.induce_regular h.base
  obtain ⟨_,_,l⟩ := ctx.reset_lift resets jt gh a
  exact ⟨_,_,_,_,_,(reset_lift_in_L_iff r ctx jt gh).mp l⟩

end Universe
end InfinitaryCombinatorics.Constructible
