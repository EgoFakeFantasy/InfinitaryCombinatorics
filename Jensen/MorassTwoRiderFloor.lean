import MorassTwoUpperRider

/-! # A strictly lower path forces a gap at the floor

Show that every earlier value must stay strictly below
the later representative. Otherwise a smaller rider at
the original row already lies in the upper closure.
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

theoremₛ LeastRider_d.gap (h : LeastRider_d D θ S R A i p) (ctx : Transport Z D θ S R)
    (qa : M.mem q A) (path : Path_d D θ q) (below : Below_d D q p) :
    GapRider_d D θ S R p := by
  obtain ⟨j,js,ij,s,y,z,jy,jz,yz,_⟩ := h.1.under ctx path below
  obtain ⟨f,m⟩ := ctx.pick h.1.2.1 js ij
  have it := ctx.sub _ h.1.2.1
  have jt := ctx.sub _ js
  have mf := ctx.leg h.1.2.1 js m
  obtain ⟨x,ix⟩ := h.1.1.get it
  have xz := h.1.2.2 _ js _ _ _ m ix jz
  refine ⟨i,j,f,x,h.1,js,m,ix,z,xz,y,yz,?_⟩
  intro a ax b ab
  obtain ⟨t,r,ia⟩ := ctx.carried h.1.2.1 (ctx.bounds jt mf ab).1
  have v := r.later ctx js ij
  obtain ⟨_,jb⟩ := r.1.get jt
  obtain rfl := ctx.value jt mf (r.2.2 _ js _ _ _ m ia jb) ab
  obtain ⟨_,_,cj⟩ := ctx.cell jt
  have oy := (ctx.row jt cj).1.mem (ctx.point jt cj (path.point jy))
  have ob := (ctx.row jt cj).1.mem (ctx.point jt cj (r.1.point jb))
  apply Le_d.lt_of_not_rev Z ob oy
  intro le
  have upper : AboveRider_d D A t := ⟨q,qa,(s.up_to ctx v jy jb).mpr le⟩
  have h' := (h.1.up_to ctx r ix ia).mp (h.2.2 t r upper)
  obtain ⟨_,_,ci⟩ := ctx.cell it
  exact h'.not_lt Z ((ctx.row it ci).1.mem (ctx.point it ci (r.1.point ia))) ax

end InfinitaryCombinatorics.Jensen.MorassTwo
