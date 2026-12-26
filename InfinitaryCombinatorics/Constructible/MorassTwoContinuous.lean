import InfinitaryCombinatorics.Constructible.MorassTwoProlong

/-! # Represented towers at continuous proper limits

Both directions keep the given internal graphs. The cofinality,
left-embedding and prolongation tests use native arrows on one drawing.
All cardinal inequalities are interpreted in the original model.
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
namespace Coordinates
variable (E : Coordinates M)
variable {κ θ U H V N T L : M.Domain}

def NativeOpenTower (κ D θ U H : M.Domain) : Prop :=
  M.mem H κ ∧ M.IsLimitOrdinal H ∧ M.mem θ κ ∧ M.IsLimitOrdinal θ ∧
  NarrowLevels_d D θ κ ∧ (∀ j, M.mem j H → Light_d (pairs E.zf) κ U j) ∧
    ∃ A B P : E.Axis.{v}, E.val A = θ ∧ E.val B = H ∧ E.val P = κ ∧
      ∃ C : Drawing E D A P, ∃ S : Stages C.native B.ToType,
        C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ ∀ x, ∃ i, x < S.θ i

theorem openTower_iff (ok : M.IsOrdinal κ) :
    OpenTower_d (pairs E.zf) κ D θ U H ↔ E.NativeOpenTower κ D θ U H := by
  constructor
  · rintro ⟨hk,l,tk,t,d,n,s,g,c,w⟩
    obtain ⟨A,rfl⟩ := E.axis_of_ordinal t.1
    obtain ⟨B,rfl⟩ := E.axis_of_ordinal l.1
    obtain ⟨P,rfl⟩ := E.axis_of_ordinal ok
    have row : RowDomain E D A P := by
      refine ⟨⟨t.1,d⟩,?_⟩
      rintro i x ⟨_,_,u,m⟩
      exact ok.transitive _ (n _ (E.point_mem i) _ _ u) _ m
    obtain ⟨S,r⟩ := (row.picture.stages_iff (J := B) c.1).mp s
    exact ⟨hk,l,tk,t,n,w,A,B,P,rfl,rfl,rfl,row.picture,S,r,r.spans_iff.mp g,
      r.cofinal_rows_iff.mp c⟩
  rintro ⟨hk,l,tk,t,n,w,A,B,P,rfl,rfl,rfl,C,S,r,g,c⟩
  exact ⟨hk,l,tk,t,C.rows.stage.diag,n,r.write,r.spans_iff.mpr g,r.cofinal_rows_iff.mpr c,w⟩

/-- Every reading of the extended tower sees exactly the earlier
embeddings prolonged to its newest target. -/
def NativeContinuous (κ D θ U H V N T L : M.Domain) : Prop :=
  DirectLower_d D θ V ∧ (∃ F, Append_d U H T θ F) ∧ E.NativeTower κ V N T L H θ ∧
    ∀ {A B P : E.Axis.{v}} (C : Drawing E V A P) (S : Stages C.native B.ToType),
      E.val B = L → C.ReadsFamily T S.θ S.F → ∀ z : B.ToType, E.point z = H →
        E.point (S.θ z) = θ → S.Spans ∧ S.DirectAt z

theorem continuous_iff (ok : M.IsOrdinal κ) :
    Continuous_d (pairs E.zf) κ D θ U H V N T L ↔ E.NativeContinuous κ D θ U H V N T L := by
  constructor
  · rintro ⟨low,⟨F,add⟩,ends,sp,q⟩
    refine ⟨low,⟨F,add⟩,(E.tower_iff ok).mp q,?_⟩
    rintro A B P C S rfl r z rfl rfl
    exact ⟨r.spans_iff.mp sp,(r.direct_iff (k := z) add).mp ends⟩
  rintro ⟨low,⟨F,add⟩,q,all⟩
  have tower := (E.tower_iff ok).mpr q
  obtain ⟨_,_,_,_,_,A,B,P,rfl,rfl,rfl,C,S,r,z,rfl,rfl⟩ := q
  obtain ⟨sp,d⟩ := all C S rfl r z rfl rfl
  exact ⟨low,⟨F,add⟩,(r.direct_iff (k := z) add).mpr d,r.spans_iff.mpr sp,tower⟩

theorem NativeOpenTower.close {w : M.Domain} (base : Base E.zf w κ)
    (h : E.NativeOpenTower κ D θ U H) :
    ∃ V N T L, E.NativeContinuous κ D θ U H V N T L := by
  obtain ⟨V,N,T,L,p⟩ := ((E.openTower_iff base.ord).mpr h).close base
  exact ⟨V,N,T,L,(E.continuous_iff base.ord).mp p⟩

end Coordinates

theorem Universe.continuous_in_L {α : Ordinal.{u}} (h : Universe.RegularInL α)
    {D θ U H : Universe.L.{u}.Domain}
    (t : Universe.inner.coordinates.NativeOpenTower (Universe.inner.val α) D θ U H) :
    ∃ V N T L, Universe.inner.coordinates.NativeContinuous (Universe.inner.val α) D θ U H V N T L :=
  Coordinates.NativeOpenTower.close _ h.base t

end InfinitaryCombinatorics.Constructible
