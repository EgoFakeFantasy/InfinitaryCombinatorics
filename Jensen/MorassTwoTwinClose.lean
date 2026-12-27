import MorassTwoTwinWindow
import MorassTwoTwinShift

/-! # Simultaneous comparison of both marked rows by one upper leg

The existential quantifier for the upper embedding is outside
both point actions. The lower and upper squares need not share a
label order or a comparison map.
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

set_predicate CarriesMark_d / morassTwoCarriesMark_m (F m x y f g b) in M :=
  ⟪∃ h, PointGraph_d(F,x,y,m,h) ∧ MarkPullback_d(b,f,g,h)⟫

set_predicate TwinArc_d / morassTwoTwinArc_m (D U i j x y z w f g p q s t) in M :=
  ⟪∃ a A c C m h, Cell_d(U,i,a,A) ∧ Cell_d(U,j,c,C) ∧ Leg_d(U,i,j,m) ∧
    LevelMap_d(a,c,m,h) ∧ TwinGap_d(h,x,y,z,w) ∧
    CarriesMark_d(D,m,x,y,f,g,s) ∧ CarriesMark_d(D,m,z,w,p,q,t)⟫

theoremₛ TwinArc_d.link (a : TwinArc_d D U i j x y z w f g p q s t) :
    TwinLink_d U i j x y z w := by
  obtain ⟨_,_,_,_,_,_,ci,cj,l,h,u,_⟩ := a
  exact ⟨_,_,_,_,_,_,ci,cj,l,h,u⟩

theoremₛ TwinChange_d.arc (a : TwinChange_d D U i j x y z w f g p q s t)
    (ctx : UpperDiagram Z D N U H) (jh : M.mem j H) :
    TwinArc_d D U i j x y z w f g p q s t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,one,_,next,joint,pg,_,_,_,u,v⟩ := a
  have kh := ctx.ord.transitive _ jh _ next.1.1
  have yn := one.action.dest ctx kh
  have leg := one.2.1
  obtain ⟨_,_,cx⟩ := ctx.low.cell (ctx.low.down yn leg.1)
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  obtain ⟨l,r,_,_,_,_,_,ci,cj,m,h,_⟩ := joint
  exact ⟨_,_,_,_,_,_,ci,cj,l,m,h,
    ⟨_,⟨m.level h.2.2.2.1,r,_,_,_,_,cx,cy,ctx.low.arrow yn cx cy leg⟩,u.1,u.2.1⟩,_,pg,v.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
