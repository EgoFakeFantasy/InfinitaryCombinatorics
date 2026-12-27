import InfinitaryCombinatorics.Constructible.MorassTwoPairEndpointL
import InfinitaryCombinatorics.Constructible.MorassTwoRailLaw

/-! # The two ordinal marks and all the horizontal maps at once

Fix the witnesses of a marked square. Its two point maps are independent
of the horizontal arrow being transported. One is itself a horizontal
arrow. Both the forward equation and its converse are read on ordinals.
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

variable {N H A B C G : M.Domain}
variable {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
  {g₀ : β.ToType ↪o ν.ToType} {p₀ : τ.ToType ↪o ξ.ToType}
  {t₀ : τ.ToType ↪o γ.ToType} {q₀ : γ.ToType ↪o η.ToType}

def HorizontalSquare (E : Ordinals.{u,v} M) (D U i j x y z w : M.Domain)
    (f₀ : σ.ToType ↪o δ.ToType) (g₀ : β.ToType ↪o ν.ToType)
    (p₀ : τ.ToType ↪o ξ.ToType) (q₀ : γ.ToType ↪o η.ToType)
    (s₀ : σ.ToType ↪o β.ToType) (t₀ : τ.ToType ↪o γ.ToType) : Prop :=
  ∃ m d n, ∃ d₀ : δ.ToType ↪o ν.ToType, ∃ n₀ : ξ.ToType ↪o η.ToType,
    Rail_d U i x z j y w m ∧ Leg_d D x y d ∧
    PointGraph_d D x y m d ∧ E.Represents d d₀ ∧ PointGraph_d D z w m n ∧ E.Represents n n₀ ∧
    (∀ u v, d₀ u = g₀ v ↔ ∃ a, f₀ a = u ∧ s₀ a = v) ∧
    (∀ u v, n₀ u = q₀ v ↔ ∃ a, p₀ a = u ∧ t₀ a = v) ∧
    ∀ e r, Rung_d D U i x z e j y w r →
      Image_d m x z e r ∧ ∃ e₀ : δ.ToType ↪o ξ.ToType, ∃ r₀ : ν.ToType ↪o η.ToType,
        E.Represents e e₀ ∧ E.Represents r r₀ ∧
        ∀ u v, n₀ u = r₀ v ↔ ∃ a, e₀ a = u ∧ d₀ a = v

theorem horizontal_square (ctx : UpperDiagram E.zf D N U H) (jh : M.mem j H)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (cz : Cell_d D z (E.val ξ) C) (cw : Cell_d D w (E.val η) G)
    (ff : E.Represents f f₀) (gg : E.Represents g g₀) (pp : E.Represents p p₀)
    (qq : E.Represents q q₀) (ss : E.Represents s s₀) (tt : E.Represents t t₀)
    (a : MarkedSquare_d D U i j x y z w f g p q s t) :
    E.HorizontalSquare D U i j x y z w f₀ g₀ p₀ q₀ s₀ t₀ := by
  obtain ⟨_,_,_,_,m,_,d,n,ci,cj,rail,_,_,leg,pg,pn,u,v,all⟩ := a
  obtain ⟨za,wb,yw⟩ := rail.bounds ctx jh ci cj
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ jh _ rail.1.1) _ _ ci) za
  have wn := ctx.low.down (ctx.bound _ jh _ _ cj) wb
  have yn := ctx.low.down wn yw
  obtain ⟨d₀,dd⟩ := represents_iff.mpr (ctx.low.arrow yn cx cy leg)
  obtain ⟨n₀,nn⟩ := represents_iff.mpr (pn.arrow ctx.low zn wn cz cw)
  refine ⟨m,d,n,d₀,n₀,rail,leg,pg,dd,pn,nn,(ff.mark_pullback ss dd gg).mp u,
    (pp.mark_pullback tt nn qq).mp v,?_⟩
  intro e r h
  obtain ⟨_,b,im,sq⟩ := all _ h.1
  obtain rfl := h.unique ctx jh b
  obtain ⟨e₀,ee⟩ := represents_iff.mpr (ctx.low.arrow zn cx cz h.1)
  obtain ⟨r₀,rr⟩ := represents_iff.mpr (ctx.low.arrow wn cy cw h.2.1)
  exact ⟨im,e₀,r₀,ee,rr,(ee.mark_pullback dd nn rr).mp sq⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
