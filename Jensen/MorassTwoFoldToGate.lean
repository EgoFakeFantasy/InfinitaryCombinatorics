import MorassTwoFoldRead

/-! # Every generated arrow has a horizontal path view

First move the panel to a selected upper stage. Bound the entire
horizontal source at a later selected row. A path through this bound
sees all values of the panel at once.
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

namespace IndexedFold
variable (ctx : IndexedFold Z D N U V H L θ p J S R Q E P B w A T)
include ctx

theoremₛ to_gate (bounds : RowBounds_d D S R) (leg : Leg_d E a N g) :
    Gate_d D N P B w a g := by
  obtain ⟨i,m,x,d,ix,t⟩ := ctx.late_graph leg
  have sx := ctx.chain.mark m ix
  have xn := ctx.chain.line.sub _ sx
  obtain ⟨y,sy,f,b,rf,pt,bound⟩ := bounds _ sx
  have yn := ctx.chain.line.sub _ sy
  have xf := ctx.chain.line.leg sx sy rf
  obtain ⟨q,s,yb⟩ := ctx.chain.line.carried sy pt
  obtain ⟨l,al,mul⟩ := ctx.low.compose yn t.src.leg xf
  obtain ⟨_,_,ca⟩ := ctx.low.cell leg.1
  have old := (ctx.previous (ctx.earlier_level leg.1)).mpr ca
  have arr := ctx.ordered ctx.nt old ctx.lastCell leg
  refine ⟨y,q,l,yn,(ctx.paths _).mpr ⟨y,s⟩,al,⟨_,_,ca,arr.fn⟩,?_⟩
  intro u v uv
  have a' := ctx.old_value m ix t.src.leg.1 ⟨_,_,ca,(arr.fn.bound_l uv).1⟩
  obtain ⟨_,uz,h⟩ := ctx.evaluate t a' uv
  obtain ⟨_,r,xz⟩ := ctx.chain.line.carried sx (ctx.low.bounds xn t.src.leg uz).2
  obtain ⟨_,yk⟩ := r.1.get yn
  have zk := r.2.2 _ sy _ _ _ rf xz yk
  exact ⟨_,_,mul _ _ _ uz zk,(r.later ctx.chain.line sy rf.1).shadow ctx.chain.line s
    yk yb (bound _ _ zk),(ctx.label_read m ix r xz).mp h⟩

end IndexedFold

end InfinitaryCombinatorics.Jensen.MorassTwo
