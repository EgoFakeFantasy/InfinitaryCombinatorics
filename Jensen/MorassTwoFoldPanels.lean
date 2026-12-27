import MorassTwoFoldArrows

/-! # A matching path at the first new horizontal level

Cofinality of the selected ancestor coordinates ensures that every
earlier horizontal row has already occurred in the upper diagram.
It also supplies late stages above any given earlier coordinate.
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

structure FoldLimit (Z : M.Models ZF) (D N U V H L θ p J S R Q E : M.Domain) : Prop
    extends PanelLimit Z D N U V H L θ Q E where
  anc : Ancestors_d V H N p
  rows : FoldRows_d D U H p N J S R

namespace FoldLimit
variable (ctx : FoldLimit Z D N U V H L θ p J S R Q E)
include ctx

theoremₛ chain : Fold Z D N U V H p J S R := ⟨ctx.along ctx.anc,ctx.rows⟩

theoremₛ nt : M.mem N θ := by
  obtain ⟨_,ih⟩ := ctx.lim.2.1
  obtain ⟨_,ix⟩ := ctx.anc.1.get ih
  exact ctx.at_level ctx.anc ix

theoremₛ earlier_level (an' : M.mem a N) : OldLevel_d U H a := by
  obtain ⟨i,m,_,ix,ax⟩ := ctx.rows.2.2.2.2.1 _ an'
  obtain ⟨_,_,ci,l⟩ := ctx.chain.col.coordinate ix
  have ih := ctx.chain.sub m
  exact ⟨i,ih,_,_,ci,(ctx.up.ord ih ci).transitive _ l _ ax⟩

theoremₛ higher_row (ih : M.mem i H) (an' : M.mem a N) :
    ∃ j, M.mem j J ∧ M.mem i j ∧ ∃ x, Rd_entry_d j x p ∧ M.mem a x := by
  obtain ⟨k,m,y,ky,ay⟩ := ctx.rows.2.2.2.2.1 _ an'
  obtain ⟨_,u,v⟩ := ctx.rows.2.2.1 _ ih
  obtain ⟨j,d,kj,t⟩ := ctx.chain.pair m u
  obtain ⟨x,jx⟩ := ctx.anc.1.get (ctx.chain.sub d)
  have yx := (ctx.rows.2.2.2.2.2 _ m _ d kj _ _ ky jx).1
  exact ⟨j,d,(ctx.ord.mem (ctx.chain.sub d)).transitive _ t _ v,x,jx,
    (ctx.low.ord.mem (ctx.chain.col.inside jx)).transitive _ yx _ ay⟩

theoremₛ smaller (m : M.mem i J) (ix : Rd_entry_d i x p) (ax : M.mem a x) :
    ∃ b C, Cell_d U i b C ∧ M.mem a b := by
  obtain ⟨_,_,ci,l⟩ := ctx.chain.col.coordinate ix
  exact ⟨_,_,ci,(ctx.up.ord (ctx.chain.sub m) ci).transitive _ l _ ax⟩

theoremₛ fixed_old (m : M.mem i J) (ix : Rd_entry_d i x p) (ax : M.mem a x) :
    Edge_d V i a H a := by
  obtain ⟨_,_,ci,l⟩ := ctx.smaller m ix ax
  obtain ⟨_,d⟩ := ctx.view.2.1 _ (ctx.chain.sub m) _ _ ci
  obtain ⟨_,g,f⟩ := ctx.top.fixed_map (Initial.inclusions ctx.top) ctx.hl (ctx.chain.sub m) d
  exact ⟨_,g,f _ l⟩

end FoldLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
