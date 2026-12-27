import MorassTwoTwinSource

/-! # The second component of the common leg

Retain the intermediate point map. Its jump set is exactly the extra term
that one must allow in the comparison at the later coordinate.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ RangeBound_d.precompose (bound : RangeBound_d D w t)
    (a : Arrow_d α β u) (b : Arrow_d β γ t) (c : Arrow_d α γ v)
    (mul : Product_d u t v) : RangeBound_d D w v := by
  obtain ⟨_,l,s⟩ := bound
  refine ⟨_,l,?_⟩
  intro _ _ e
  obtain ⟨_,_,h⟩ := mul.middle a.fn b.fn c.fn e
  exact s _ _ h

theoremₛ TwinLeg_d.second (joint : TwinLeg_d D U i k x y z w m n e d)
    (ctx : UpperDiagram Z D N U H) (kh : M.mem k H)
    (step : SingleWitness_d D U j k r w n t) (p₀ : PointGraph_d D z r m u)
    (s₀ : RowMark_d D z σ f) (s₁ : RowMark_d D r σ p) (fd : Product_d f u p)
    (ch : MarkChange_d s p g t) (bd : RangeBound_d D w t) :
    ∃ v, PointGraph_d D z w e v ∧ Product_d u t v ∧ RangeBound_d D w v ∧
      TransportedChange_d s f g u v := by
  obtain ⟨l,_,a,A,c,C,_,ci,ck,h,gap,vert⟩ := joint
  have zw := gap.2.2.2.2.1
  have za := (h.1.fn.bound_l zw).1
  have zn := ctx.low.down (ctx.bound _ (ctx.ord.transitive _ kh _ l.1) _ _ ci) za
  have wn := step.action.dest ctx kh
  have rn := ctx.low.down wn step.2.1.1
  obtain ⟨α,_,cz,af⟩ := s₀
  obtain ⟨β,_,cr,ap⟩ := s₁
  obtain ⟨γ,_,cw⟩ := ctx.low.cell wn
  have au := p₀.arrow ctx.low zn rn cz cr
  have at' := ctx.low.arrow wn cr cw step.2.1
  obtain ⟨v,av,mul⟩ := arrow_product Z au at'
  refine ⟨v,⟨h.level zw,?_,_,_,_,_,cz,cw,av⟩,mul,bd.precompose au at' av mul,
    ch.transport Z (ctx.low.row zn cz).1 (ctx.low.row rn cr).1 (ctx.low.row wn cw).1
      af ap au at' av fd mul⟩
  intro b d lab k₀
  obtain ⟨b',h₁,h₂⟩ := mul.middle au.fn at'.fn av.fn k₀
  have v₀ : Label_d D r b' := ⟨_,_,cr,(au.fn.bound_l h₁).2⟩
  exact vert.2.1 _ _ _ _ _ (.inr za) lab p₀.1
    (p₀.2.1 _ _ lab h₁) (step.2.2.1 _ _ v₀ h₂)

end InfinitaryCombinatorics.Jensen.MorassTwo
