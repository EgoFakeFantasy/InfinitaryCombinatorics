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

variable {σ : Ordinal.{u}}

/-- A common interpretation for vertices of a chain or a branching plan. -/
def MarkedAt (E : Ordinals.{u,v} M) (P D : M.Domain) (l : Γ.ToType)
    (i x : κ.ToType) (w : Ordinal.{u}) (p : σ.ToType ↪o w.ToType) : Prop :=
  w < κ ∧ ∃ F V f A, SiteAt_d P (E.point l) F V (E.point i) (E.point x) f ∧
    Cell_d D (E.point x) (E.val w) A ∧ E.Represents f p

theorem place_at {l : Γ.ToType} {C : M.Domain}
    (run : SiteRun E.zf (E.val κ) B P (E.val Γ))
    (v : ProperTables_d (pairs E.zf) (E.val κ) D U) (r : ForestRecord_d B P D U)
    (c : Cell_d B (E.point l) (E.val σ) C) :
    ∃ i x : κ.ToType, ∃ w : Ordinal.{u}, ∃ p : σ.ToType ↪o w.ToType,
      E.MarkedAt P D l i x w p := by
  obtain ⟨_,_,_,_,_,e,old,_⟩ := run.atSite _ (E.point_mem l)
  obtain ⟨i,rfl⟩ := E.points (old.1.small (E.ordinal κ))
  obtain ⟨x,rfl⟩ := E.points (old.label (E.ordinal κ))
  obtain ⟨_,_,a,f⟩ := (r.1 _ _ _ _ _ _ e).2.2 _ _ c
  obtain ⟨w,wk,rfl⟩ := (E.members κ _).mp (v.2.1 _ (E.point_mem x) _ _ a)
  obtain ⟨p,u⟩ := represents_iff.mpr f
  exact ⟨i,x,w,p,wk,_,_,_,_,e,a,u⟩

def PlacedMark (E : Ordinals.{u,v} M) (P D : M.Domain) (b : OrdinalDiagram κ κ)
    (l i x : κ.ToType) (w : Ordinal.{u}) (p : (b.width l).ToType ↪o w.ToType) : Prop :=
  E.MarkedAt P D l i x w p

theorem ReadsPlan.placed (a : E.ReadsPlan B b) (run : SiteRun E.zf (E.val κ) B P (E.val κ))
    (v : SiteTable_d (pairs E.zf) (E.val κ) B P D U J Y) (l : κ.ToType) :
    ∃ i x : κ.ToType, ∃ w : Ordinal.{u}, ∃ p, E.PlacedMark P D b l i x w p := by
  obtain ⟨_,c⟩ := a.width l
  exact place_at run v.1 v.2.2.2.2.2 c

end Ordinals
end InfinitaryCombinatorics.Constructible
