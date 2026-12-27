import InfinitaryCombinatorics.Constructible.MorassTwoNativeIntervals

/-! # Inducing a diagram in L from interval comparisons

The points and the quantifiers over stages, thresholds and horizontal
arrows are read on the drawing. Columns, labels and jump records are
the ones coded by the original model.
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
variable (C : Drawing E D H θ) {U V L₀ : M.Domain} {I B : E.Axis.{u}}

def intervalRows (U V : M.Domain) (I B : E.Axis.{u}) : Prop :=
  ∀ y : B.ToType, Exposed_d V (E.val I) (E.point y) →
    ∀ p, Ancestors_d V (E.val I) (E.point y) p →
    ∃ J δ G, ColumnLabels_d D U (E.val I) p J δ G ∧
      ∃ k : I.ToType, ∃ w < y, ∀ t, Column_d D U p t →
        ((∃ l, ColumnTag_d J G t l) ∨ (IntervalTail_d D U p J G t ∧
          LateRecord_d D U V (E.val I) (E.point y) p (E.point k) (E.point w) t)) →
        (∃ r, Column_d D U p r ∧
          LateRecord_d D U V (E.val I) (E.point y) p (E.point k) (E.point w) r ∧
          ColumnLt_d r t ∧ ColumnInterval_d D U p J G r t) → C.visits V J G t I y

theorem interval_rows_iff
    (ctx : LimitProjection E.zf D (E.val H) U V (E.val I) L₀ (E.val B)) :
    RowIntervals_d D U V (E.val I) (E.val B) ↔ C.intervalRows U V I B := by
  constructor
  · intro h y a p b
    obtain ⟨J,δ,G,labels,_,l,_,m,test⟩ := h _ (E.point_mem y) a p b
    obtain ⟨k,rfl⟩ := E.points l
    obtain ⟨w,wy,rfl⟩ := E.below m
    exact ⟨J,δ,G,labels,k,w,wy,fun t c d e =>
      (C.visit_iff ctx y labels.2.1 b c).mp (test t c d e)⟩
  intro h y yt a p b
  obtain ⟨y',rfl⟩ := E.points yt
  obtain ⟨J,δ,G,labels,k,w,wy,test⟩ := h y' a p b
  exact ⟨J,δ,G,labels,_,E.point_mem k,_,E.point_lt.mpr wy,fun t c d e =>
    (C.visit_iff ctx y' labels.2.1 b c).mpr (test t c d e)⟩

end Drawing

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V L₀ : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem interval_induction_in_L (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₀ (inner.val δ))
    (ln : L.IsLimitOrdinal (inner.val α))
    (test : C.intervalRows U V (inner.axis γ) (inner.axis δ)) :
    ∃ R F A, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R F A := by
  have h := (C.interval_rows_iff (I := inner.axis γ) (B := inner.axis δ) ctx).mpr test
  obtain ⟨_,_,_,out⟩ := ctx.from_intervals ln h
  exact ⟨_,_,_,(induced_in_L_iff r ctx).mp out⟩

end Universe
end InfinitaryCombinatorics.Constructible
