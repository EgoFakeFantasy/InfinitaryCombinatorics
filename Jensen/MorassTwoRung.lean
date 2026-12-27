import MorassTwoRail

/-! # Faithful transport of horizontal arrows

Between two prescribed pairs of coordinates the induced action on
the horizontal hom-set is total when there is an upper leg. It is
independent of the chosen leg and injective.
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

namespace Rung_d
variable (transport : Rung_d D U i x z e j y w r) (ctx : UpperDiagram Z D N U H) (jh : M.mem j H)
include transport ctx jh

theoremₛ image (l : Rail_d U i x z j y w m) : Image_d m x z e r := by
  obtain ⟨leg,_,_,p,im⟩ := transport
  exact (p.through ctx jh l).2.2.2 _ _ _ _ (.inl rfl) leg im

theoremₛ unique (p : Rung_d D U i x z e j y w s) : r = s := by
  obtain ⟨leg,_,_,l,im⟩ := transport
  obtain ⟨_,_,ci,za⟩ := l.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  exact ((ctx.stages.row jh cj).map ci l.1).image_eq (.inr za) leg l.2.2.2.1
    l.2.2.2.2 im (p.image ctx jh l)

theoremₛ injective (p : Rung_d D U i x z d j y w r) : e = d := by
  obtain ⟨leg,_,_,l,im⟩ := transport
  obtain ⟨_,_,ci,za⟩ := l.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  have an' := ctx.bound _ (ctx.ord.transitive _ jh _ l.1.1) _ _ ci
  exact ((ctx.stages.row jh cj).map ci l.1).image_inj ctx.low an' (ctx.bound _ jh _ _ cj)
    ⟨.inr za,leg,l.2.2.2.1,l.2.2.2.2,im⟩ p.1 (p.image ctx jh l)

theoremₛ pullback (l : Rail_d U i x z j y w m)
    (left : PointGraph_d D x y m f) (right : PointGraph_d D z w m p) :
    MarkPullback_d f e r p := by
  obtain ⟨_,_,ci,za⟩ := l.2.2.1
  obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
  have an' := ctx.bound _ (ctx.ord.transitive _ jh _ l.1.1) _ _ ci
  exact ((ctx.stages.row jh cj).map ci l.1).natural_square ctx.low an' (ctx.bound _ jh _ _ cj)
    ⟨.inr za,transport.1,l.2.2.2.1,l.2.2.2.2,transport.image ctx jh l⟩ left right

end Rung_d

theoremₛ Rung_d.compose (v : Rung_d D U i x z e j y w r)
    (u : Rung_d D U j y w r k h l s) (ctx : UpperDiagram Z D N U H)
    (kh : M.mem k H) : Rung_d D U i x z e k h l s := by
  obtain ⟨leg,_,_,p,a₀⟩ := v
  obtain ⟨_,last,_,q,b₀⟩ := u
  obtain ⟨_,_,ci,za⟩ := p.2.2.1
  obtain ⟨_,_,ck⟩ := ctx.stages.1.cell kh
  have ih := ctx.ord.transitive _ kh _ ((ctx.ord.mem kh).transitive _ q.1.1 _ p.1.1)
  have xa := (ctx.stages.ord ih ci).transitive _ za _ leg.1
  obtain ⟨m,o,t⟩ := ((ctx.stages.row kh ck).triple p.1.1 q.1.1 ci).1 _ _ p.1 q.1
  exact ⟨leg,last,m,⟨o,leg.1,p.2.2.1,
    t.1 _ _ _ (.inr xa) p.2.2.2.1 q.2.2.2.1,t.1 _ _ _ (.inr za) p.2.2.2.2 q.2.2.2.2⟩,
    t.2.2 _ _ _ _ _ _ _ (.inr za) leg p.2.2.2.1 p.2.2.2.2 a₀ b₀⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
