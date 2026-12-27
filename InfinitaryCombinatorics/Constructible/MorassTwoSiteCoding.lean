import InfinitaryCombinatorics.Principles.MorassTwo.OrdinalDiagram
import InfinitaryCombinatorics.Constructible.MorassTwoNativeChange
import InfinitaryCombinatorics.Constructible.MorassTwoSiteRun
import InfinitaryCombinatorics.Constructible.MorassIndex

/-! # Representing a continuous chain by a model table

Only the actual entries of a single internal table are used to
represent the diagram. The external ordinals need not be all the
ordinals of the ambient model.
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
namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {Γ κ : Ordinal.{u}}
variable {B : M.Domain} {d : OrdinalDiagram κ Γ}

structure ReadsPlan (E : Ordinals.{u,v} M) (B : M.Domain) (d : OrdinalDiagram κ Γ) : Prop where
  rows : Morass.Table_d B (E.val Γ)
  unique : ∀ j, M.mem j (E.val Γ) → ∀ i t s,
    Map_d B i j t → Map_d B i j s → t = s
  width : ∀ i, ∃ A, Cell_d B (E.point i) (E.val (d.width i)) A
  leg : ∀ i j (ij : i < j), ∃ t, Map_d B (E.point i) (E.point j) t ∧
    E.Represents t (d.leg i j ij)

namespace ReadsPlan
variable (a : E.ReadsPlan B d)
include a

theorem cell {i : Γ.ToType} {w A : M.Domain} (c : Cell_d B (E.point i) w A) :
    w = E.val (d.width i) := by
  obtain ⟨_,q⟩ := a.width i
  exact (a.rows.eq (E.point_mem i) c q).1

theorem represents {i j : Γ.ToType} {t : M.Domain}
    (m : Map_d B (E.point i) (E.point j) t) :
    E.Represents t (d.leg i j (E.point_lt.mp m.1)) := by
  obtain ⟨_,n,r⟩ := a.leg i j (E.point_lt.mp m.1)
  exact a.unique _ (E.point_mem j) _ _ _ n m ▸ r

end ReadsPlan

end Ordinals
end InfinitaryCombinatorics.Constructible
