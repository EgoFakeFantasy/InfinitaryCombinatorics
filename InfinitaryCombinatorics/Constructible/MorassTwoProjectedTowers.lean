import InfinitaryCombinatorics.Constructible.MorassTwoProjection

/-! # The projected proper stages

One drawing carries the entrance rule, the limits and the
projected gap-one table. All three tables are internal.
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
variable (E : Coordinates M) (K : E.Axis.{u})
variable {U V P : M.Domain}

def ProjectedTower (P D U V : M.Domain) : Prop :=
  NarrowLevels_d D (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) U i) ∧
  ∃ C : Drawing E D K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily U S.θ S.F ∧ S.Spans ∧ (∀ x, ∃ i, x < S.θ i) ∧
    (∀ j, C.RowRule S P j) ∧ S.Rooted ∧
    ∃ W : RowDomain E V K K, S.IsProjection W.diagram

theorem projected_tower_iff :
    (ProperTables_d (pairs E.zf) (E.val K) D U ∧
      (∀ j, M.mem j (E.val K) → Respects_d P D U j) ∧ Rooted_d U (E.val K) ∧
      Projects_d U V (E.val K) ∧ Diagram_d V (E.val K)) ↔
      E.ProjectedTower K P D U V := by
  rw [← and_assoc, E.long_tower_iff K]
  constructor
  · rintro ⟨⟨n,w,C,S,r,sp,c,h⟩,root,p⟩
    exact ⟨n,w,C,S,r,sp,c,h,r.rooted_iff.mp root,r.projection_iff.mp p⟩
  rintro ⟨n,w,C,S,r,sp,c,h,root,p⟩
  exact ⟨⟨n,w,C,S,r,sp,c,h⟩,r.rooted_iff.mpr root,r.projection_iff.mpr p⟩

theorem projected_tower {w : M.Domain} (base : Base E.zf w (E.val K)) (P : M.Domain) :
    ∃ D U V, E.ProjectedTower K P D U V := by
  obtain ⟨D,U,V,s⟩ := projected_towers base P
  exact ⟨D,U,V,(E.projected_tower_iff K).mp s⟩

end Coordinates

theorem Universe.projected_tower_in_L {α : Ordinal.{u}} (h : Universe.RegularInL α)
    (P : Universe.L.{u}.Domain) :
    ∃ D U V, Universe.inner.coordinates.ProjectedTower (Universe.inner.axis α) P D U V :=
  Universe.inner.coordinates.projected_tower (Universe.inner.axis α) h.base P

end InfinitaryCombinatorics.Constructible
