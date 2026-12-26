import InfinitaryCombinatorics.Constructible.MorassTwoVerticalRow
import InfinitaryCombinatorics.Constructible.MorassTwoAtlasDiagram
import MorassTwoColumnLaw

/-! # Reading every point row of a projected limit

One family and one table code all the native direct limits.
In the constructible universe the axes are actual ordinal segments.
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


variable {J B : E.Axis.{u}} {U V L₁ R : M.Domain}

namespace Drawing
variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}

def ReadsColumns (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (B : E.Axis.{u}) (U V R : M.Domain) : Prop :=
  Table_d R (E.val B) ∧ ∀ (y : B.ToType) w T, Cell_d R (E.point y) w T →
    ∃ W : E.Axis.{u}, E.val W = w ∧ ∃ p, Ancestors_d V (E.val J) (E.point y) p ∧
      ∃ τ : J.ToType → H.ToType, (∀ i, Rd_entry_d (E.point i) (E.point (τ i)) p) ∧
        ∃ F : S.VerticalRow τ W.ToType, C.ReadsVertical U p T F

theorem ReadsFamily.columns_iff (r : C.ReadsFamily U S.θ S.F)
    (axes : ∀ a, M.IsOrdinal a → ∃ P : E.Axis.{u}, E.val P = a)
    (ctx : LimitProjection E.zf D (E.val H) U V (E.val J) L₁ (E.val B)) :
    ColumnRows_d D U V (E.val J) (E.val B) R ↔ C.ReadsColumns S B U V R := by
  constructor
  · intro cols
    refine ⟨cols.1,?_⟩
    intro y w T c
    obtain ⟨p,h,b⟩ := cols.2 _ (E.point_mem y) _ _ c
    obtain ⟨W,rfl⟩ := axes _ b.1
    obtain ⟨τ,_,v⟩ := r.projection_path (ctx.along h)
    exact ⟨W,rfl,p,h,τ,v,(r.vertical_iff (W := W) (ctx.along h) v).mp b⟩
  intro native
  refine ⟨native.1,?_⟩
  intro y m w T c
  obtain ⟨z,rfl⟩ := E.points m
  obtain ⟨W,rfl,p,h,τ,v,a⟩ := native.2 z w T c
  exact ⟨p,h,(r.vertical_iff (W := W) (ctx.along h) v).mpr a⟩

end Drawing

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V L₀ R : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem columns_in_L_iff (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₀ (inner.val δ)) :
    ColumnRows_d D U V (inner.val γ) (inner.val δ) R ↔
      C.ReadsColumns (J := inner.axis γ) S (inner.axis δ) U V R :=
  r.columns_iff (B := inner.axis δ) (fun _ o => by
    obtain ⟨ξ,rfl⟩ := inner_ordinals o
    exact ⟨inner.axis ξ,rfl⟩) ctx

end Universe
end InfinitaryCombinatorics.Constructible
