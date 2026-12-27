import InfinitaryCombinatorics.Constructible.MorassTwoClockPlan

/-! # The spectrum for all coded diagrams on the same tower

All the additional plans are quantified after fixing the maps
of the tower. The choice of a new level sequence and its lifted
marks is made separately for each coded cone.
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
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

variable {F V : M.Domain}

def RealizesCones (E : Ordinals.{u,v} M) (κ θ γ ξ η : Ordinal.{u}) (F q d : M.Domain) : Prop :=
  StemFamily_d F (E.val κ) (E.val ξ) d ∧
    ∀ Γ C, ∀ B : OrdinalDiagram κ κ, ∀ Q : OrdinalCone B γ, E.ReadsCone Γ C B Q →
      ∃ p t R, E.ClockPlan C F d q p t R θ ξ η Q

def ClockTower (E : Ordinals.{u,v} M) (κ θ γ : Ordinal.{u}) (F V x g q d : M.Domain) : Prop :=
  ∃ ξ ν η : Ordinal.{u}, ∃ p : γ.ToType ↪o ν.ToType, ∃ s : γ.ToType ↪o η.ToType,
    ∃ t : ν.ToType ↪o η.ToType, x = E.val ξ ∧ E.LateAnchor κ θ ξ F V g q d p s t ∧
      E.RealizesCones κ θ γ ξ η F q d

theorem clock_tower_read (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    ClockTower_d (pairs E.zf) (E.val κ) (E.val θ) (E.val γ) F V x g q d ↔
      E.ClockTower κ θ γ F V x g q d := by
  constructor
  · rintro ⟨top,stems,plans⟩
    have gt := E.lt.mp ((late_top_iff base ht (E.ordinal γ)).mpr ⟨_,_,_,_,_,_,top⟩)
    obtain ⟨ξ,_,_,_,_,_,rfl,h⟩ := late_anchor_iff.mp top
    refine ⟨ξ,_,_,_,_,_,rfl,h,stems,?_⟩
    intro Γ C B Q cone
    have kt := h.1.1.2.1.trans h.1.1.2.2.1
    obtain ⟨_,_,_,tm⟩ := plans Γ C (cone.plan kt gt)
    exact ⟨_,_,_,(h.plan_iff cone gt).mp tm⟩
  rintro ⟨ξ,_,_,_,_,_,rfl,h,stems,plans⟩
  refine ⟨late_anchor_iff.mpr ⟨ξ,_,_,_,_,_,rfl,h⟩,stems,?_⟩
  intro Γ C plan
  obtain ⟨_,_,cone⟩ := read_cone base plan
  obtain ⟨_,_,_,v⟩ := plans Γ C _ _ cone
  exact ⟨_,_,_,(h.plan_iff cone (E.lt.mp plan.small)).mpr v⟩

theorem clock_spectrum (base : Base E.zf (E.val omega0) (E.val κ))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val θ) (E.val κ)) :
    γ < θ ↔ ∃ F V x g q d, E.ClockTower κ θ γ F V x g q d := by
  rw [← E.lt,clock_tower_iff base ht (E.ordinal γ)]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => clock_tower_read base ht

end Ordinals
end InfinitaryCombinatorics.Constructible
