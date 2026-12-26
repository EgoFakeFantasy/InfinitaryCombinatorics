import MorassTwoRaiseReset
import MorassTwoReadBounded
import MorassTwoLastTable
import MorassTwoCopyAtlas

/-! # Reading terminal codes over a prescribed lower extension

First transfer the panel atlas over the new lower endpoint. Every
terminal code factors on strict levels through an old map and
one ordinary map of the prescribed projection.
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


theoremₛ LimitProjection.narrow_target (ctx : LimitProjection Z D N U V H L θ) :
    NarrowLevels_d U H θ := by
  intro i ih a A ci
  obtain ⟨_,jh,_,_,c,t⟩ := ctx.original_end ih ci
  exact ctx.lt jh c t

structure PanelRow (Z : M.Models ZF) (D N U V H L θ R E A F J : M.Domain) : Prop
    extends PanelLimit Z D N U V H L θ R E where
  family : PanelPieces_d D U V H R E A
  front : Stage Z F J
  tj : M.mem θ J
  keep : Copies_d θ E F

namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ cp : LowerCopy Z E F θ := ⟨ctx.target,ctx.keep⟩

theoremₛ ready : Atlas_d F U A H θ :=
  ctx.cp.atlas ctx.ord ctx.narrow_target (ctx.atlas ctx.family)

theoremₛ rooms (resets : ResetsAt_d V H) (at' : M.mem a θ) :
    Repeated_d F U A H θ a := by
  refine ⟨at',?_⟩
  intro i ih x y p t ay
  obtain ⟨_,_,c,l⟩ := t.2.1
  have h := ctx.lt ih c l
  obtain ⟨z,q,yz,t'⟩ := (ctx.repeats ctx.family resets at').2 _ ih _ _ _ (ctx.cp.back.piece h t) ay
  exact ⟨z,q,yz,ctx.cp.piece h t'⟩

theoremₛ inside_target (ih : M.mem i H) (c : Cell_d U i a B) : M.mem a J :=
  ctx.front.down ctx.tj (ctx.narrow_target _ ih _ _ c)

theoremₛ old_piece (ih : M.mem i H) (t : Piece_d F U A θ i x y m) :
    ∃ f, PanelCut Z D N U V H L θ R E i f m x y := by
  obtain ⟨_,_,c,l⟩ := t.2.1
  exact ctx.read_piece ctx.family (ctx.cp.back.piece (ctx.lt ih c l) t)

theoremₛ projected_terminal (ih : M.mem i H) (ci : Cell_d U i a B)
    (t : Terminal_d F U A H θ i a m) (s : LevelMap_d a θ m f) : Map_d V i H f := by
  obtain ⟨em,j,jh,ij,_,_,x,y,p,b,g,r,cj,piece,bnd,z,_,w,v⟩ := t
  have aj := ctx.inside_target ih ci
  obtain ⟨d,l,pr⟩ := bnd.prolong ctx.front (ctx.inside_target jh cj) (ctx.front.ord.mem aj)
  obtain ⟨_,cv⟩ := ctx.view.2.1 _ jh _ _ cj
  obtain ⟨u,uv,ul⟩ := ctx.put jh ci cv l
  have up : Map_d V i j u := ⟨ij,_,_,cv,uv⟩
  obtain ⟨q,cut⟩ := ctx.old_piece jh piece
  obtain ⟨h,e,a₀⟩ := ctx.top.compose ctx.hl up cut.ordinary
  obtain ⟨_,ch⟩ := ctx.last
  obtain ⟨_,vi⟩ := ctx.view.2.1 _ ih _ _ ci
  have back := pr.back bnd.2.1 ((ctx.ready.1.row jh cj).map ci l) (ctx.front.ord.mem aj)
  have fix : ∀ x, M.mem x y → Level_d g x x := by
    rcases z.2 with ⟨rfl,h⟩|⟨_,h⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ piece.1).elim
    exact h.2.1.1
  have eq : h = f := by
    refine graph_eq Z (ctx.top.arrow ctx.hl vi ch e).fn s.arrow.fn ?_
    intro t₀ y₀ z₀ m₀ n₀
    obtain ⟨d₀,d₁,d₂⟩ := ctx.top.mid ctx.hl up cut.ordinary e a₀ m₀
    have ta := (ul.arrow.fn.bound_l d₁).1
    have first := back.1 _ ta _ (ul.level d₁)
    have dx := bnd.2.1.lt ta first
    have sec := (cut.level (.inr dx)).mpr d₂
    have fin := w.1 _ _ _ (.inr dx) sec (fix _ (piece.2.2.2.lt dx sec))
    exact em.level_eq (.inr ta) (v.1 _ _ _ (.inr ta) first fin) (s.level n₀)
  exact eq ▸ e

end PanelRow

end InfinitaryCombinatorics.Jensen.MorassTwo
