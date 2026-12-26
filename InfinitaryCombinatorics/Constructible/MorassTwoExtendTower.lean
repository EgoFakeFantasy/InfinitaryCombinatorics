import InfinitaryCombinatorics.Constructible.MorassTwoPivot

/-! # Extending any given tower

The input uses the regular tower definition. The availability of
all left branches is a consequence of the row laws. All old cells
are preserved in the chosen representatives.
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
variable {U P T N H j a D' : M.Domain}

def TowerExtension (P D U j D' T : M.Domain) : Prop :=
  NarrowLevels_d D' (E.val K) (E.val K) ∧
  (∀ i, M.mem i (E.val K) → Light_d (pairs E.zf) (E.val K) T i) ∧
  Keeps_d D U j D' T ∧
  ∃ C : Drawing E D' K K, ∃ S : Stages C.native K.ToType,
    C.ReadsFamily T S.θ S.F ∧ (∀ x, ∃ i, x < S.θ i) ∧
      ∀ i, M.mem j (E.point i) → C.RowRule S P i

theorem tower_extension_iff :
    TowerExtension_d (pairs E.zf) (E.val K) P D U j D' T ↔ E.TowerExtension K P D U j D' T := by
  constructor
  · rintro ⟨s,keep,h⟩
    obtain ⟨n,l,C,S,r,_,co⟩ := (E.proper_pair_iff K).mp s
    exact ⟨n,l,keep,C,S,r,co,fun i p => r.row_rule_iff.mp (h _ (E.point_mem i) p)⟩
  rintro ⟨n,l,keep,C,S,r,co,h⟩
  refine ⟨(E.proper_pair_iff K).mpr ⟨n,l,C,S,r,r.all_left,co⟩,keep,?_⟩
  intro k u p
  obtain ⟨i,rfl⟩ := E.points u
  exact r.row_rule_iff.mpr (h i p)

theorem NativeTower.extend {w : M.Domain} (base : Base E.zf w (E.val K))
    (t : E.NativeTower (E.val K) D N U H j a) (P : M.Domain) :
    ∃ D' T, E.TowerExtension K P D U j D' T := by
  obtain ⟨D',T,s⟩ := ((E.tower_iff base.ord).mpr t).extend_all base P
  exact ⟨D',T,(E.tower_extension_iff K).mp s⟩

end Coordinates

namespace Universe

theorem extend_tower_in_L {α : Ordinal.{u}} {D U N H j a : L.{u}.Domain}
    (h : RegularInL α) (t : inner.coordinates.NativeTower (inner.val α) D N U H j a)
    (P : L.{u}.Domain) : ∃ D' T, inner.coordinates.TowerExtension (inner.axis α) P D U j D' T :=
  Coordinates.NativeTower.extend inner.coordinates (inner.axis α) h.base t P

end Universe
end InfinitaryCombinatorics.Constructible
