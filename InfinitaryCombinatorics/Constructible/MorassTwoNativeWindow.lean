import InfinitaryCombinatorics.Constructible.MorassTwoWindowLift
import InfinitaryCombinatorics.Constructible.MorassTwoTwinPlacement
import InfinitaryCombinatorics.Constructible.MorassTwoNativeTwinShift

/-! # Native comparison squares and the lifted terminal pair

Lift the same internal data and recover the strict inequalities
between the old height, the second image and the new height as
inequalities of actual ordinals. No ambient cardinality is identified
with the cardinality computed by the model.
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

theorem vertical_arc_iff {N A B : M.Domain}
    {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
    {g₀ : β.ToType ↪o ν.ToType}
    (st : Stage E.zf D N) (xn : M.mem x N) (yn : M.mem y N)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (ff : E.Represents f f₀) (gg : E.Represents g g₀) (ss : E.Represents s s₀) :
    VerticalArc_d D U i x f j y g s ↔
      ∃ m d, ∃ d₀ : δ.ToType ↪o ν.ToType, Leg_d U i j m ∧
        PointGraph_d D x y m d ∧ E.Represents d d₀ ∧
        ∀ u v, d₀ u = g₀ v ↔ ∃ r, f₀ r = u ∧ s₀ r = v := by
  constructor
  · rintro ⟨m,d,leg,pg,sq⟩
    obtain ⟨_,dd⟩ := represents_iff.mpr (pg.arrow st xn yn cx cy)
    exact ⟨m,d,_,leg,pg,dd,(ff.mark_pullback ss dd gg).mp sq⟩
  rintro ⟨m,d,_,leg,pg,dd,sq⟩
  exact ⟨m,d,leg,pg,(ff.mark_pullback ss dd gg).mpr sq⟩

theorem window_extension {H L J P Q A B : M.Domain}
    (base : Base E.zf (E.val omega0) (E.val κ))
    (op : OpenTower_d (pairs E.zf) (E.val κ) D (E.val α) U H)
    (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (marks : TwinMarked_d D (E.val α) U H J P Q A B (E.val δ) (E.val γ))
    (suc : M.SuccessorOf L H) :
    ∃ θ < κ, ∃ ξ < θ, α < ξ ∧ ∃ V R K p q G Y W C F T,
      TwinFront_d (pairs E.zf) (E.val κ) D (E.val α) U H J P Q L V (E.val θ) (E.val ξ) R K p q ∧
      M.SuccessorOf G (E.val θ) ∧
      SmallLift_d (pairs E.zf) (E.val κ) D U V H (E.val θ) G L Y W C F T := by
  obtain ⟨V,_,_,R,K,p,q,G,Y,W,C,F,T,front,gt,lift⟩ :=
    op.window_lift base root moves marks suc
  obtain ⟨θ,tk,rfl⟩ := (E.members κ _).mp front.1.2.2.2.1
  obtain ⟨ξ,xt,rfl⟩ := (E.members θ _).mp front.2.2.2.2.2.1
  exact ⟨θ,tk,ξ,xt,E.lt.mp front.2.2.2.2.1,V,R,K,p,q,G,Y,W,C,F,T,front,gt,lift⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
