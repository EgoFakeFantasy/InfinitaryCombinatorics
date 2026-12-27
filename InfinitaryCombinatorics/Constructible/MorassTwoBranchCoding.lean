import InfinitaryCombinatorics.Principles.MorassTwo.OrdinalForest
import InfinitaryCombinatorics.Constructible.MorassTwoNativeSites

/-! # Exact internal representation of a branching plan

The relation and all comparisons are read from the indicated table.
An edge must have a representing graph there, and an entry cannot
introduce an extra edge.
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
variable {B : M.Domain} {d : OrdinalForest κ Γ}

structure ReadsForest (E : Ordinals.{u,v} M) (B : M.Domain) (d : OrdinalForest κ Γ) : Prop where
  rows : Morass.Table_d B (E.val Γ)
  unique : ∀ j, M.mem j (E.val Γ) → ∀ i t s, Map_d B i j t → Map_d B i j s → t = s
  width : ∀ i, ∃ A, Cell_d B (E.point i) (E.val (d.width i)) A
  edge : ∀ {i j : Γ.ToType} {t}, Map_d B (E.point i) (E.point j) t → d.edge i j
  leg : ∀ i j (ij : d.edge i j), ∃ t, Map_d B (E.point i) (E.point j) t ∧
    E.Represents t (d.leg i j ij)

namespace ReadsForest
variable (a : E.ReadsForest B d)
include a

theorem cell {i : Γ.ToType} {w A : M.Domain} (c : Cell_d B (E.point i) w A) :
    w = E.val (d.width i) := by
  obtain ⟨_,q⟩ := a.width i
  exact (a.rows.eq (E.point_mem i) c q).1

theorem represents {i j : Γ.ToType} {t : M.Domain}
    (m : Map_d B (E.point i) (E.point j) t) :
    E.Represents t (d.leg i j (a.edge m)) := by
  obtain ⟨_,n,r⟩ := a.leg i j (a.edge m)
  exact a.unique _ (E.point_mem j) _ _ _ n m ▸ r

end ReadsForest

end Ordinals
end InfinitaryCombinatorics.Constructible
