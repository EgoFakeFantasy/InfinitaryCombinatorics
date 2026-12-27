import InfinitaryCombinatorics.Constructible.MorassTwoSiteDecode

/-! # Markings of the completed diagram in native coordinates

Retain a physical stage, a lower coordinate, and the marking at that
coordinate. The width in this statement is the actual width of the
lower table, not the width of the abstract order being marked.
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

variable {b : OrdinalDiagram κ κ} {P D U J Y : M.Domain}

def PlacedMark (E : Ordinals.{u,v} M) (P D : M.Domain) (b : OrdinalDiagram κ κ)
    (l i x : κ.ToType) (w : Ordinal.{u}) (p : (b.width l).ToType ↪o w.ToType) : Prop :=
  w < κ ∧ ∃ F V f A, SiteAt_d P (E.point l) F V (E.point i) (E.point x) f ∧
    Cell_d D (E.point x) (E.val w) A ∧ E.Represents f p

theorem ReadsPlan.placed (a : E.ReadsPlan B b) (run : SiteRun E.zf (E.val κ) B P (E.val κ))
    (v : SiteTable_d (pairs E.zf) (E.val κ) B P D U J Y) (l : κ.ToType) :
    ∃ i x : κ.ToType, ∃ w : Ordinal.{u}, ∃ p, E.PlacedMark P D b l i x w p := by
  obtain ⟨_,_,_,_,_,e,old,_⟩ := run.atSite _ (E.point_mem l)
  obtain ⟨i,rfl⟩ := E.points (old.1.small (E.ordinal κ))
  obtain ⟨x,rfl⟩ := E.points (old.label (E.ordinal κ))
  obtain ⟨_,c⟩ := a.width l
  obtain ⟨_,_,_,_,_,row,_⟩ := id v
  obtain ⟨_,_,r,f⟩ := (row _ _ _ _ _ _ e).2.2 _ _ c
  obtain ⟨w,wk,rfl⟩ := (E.members κ _).mp (v.1.2.1 _ (E.point_mem x) _ _ r)
  obtain ⟨p,u⟩ := represents_iff.mpr f
  exact ⟨i,x,w,p,wk,_,_,_,_,e,r,u⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
