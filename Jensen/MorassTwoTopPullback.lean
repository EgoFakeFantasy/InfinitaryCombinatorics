import MorassTwoMarkAtLimit
import MorassTwoTerminalRead

/-! # Terminal legs carry the actual limit marks

First identify the terminal row with the row of column ranks.
Then every realization of the prescribed level edge gives the same
pullback, including on points not selected by the source mark.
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

namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ row_mark (yt : M.mem y θ) (l : RowMark_d R y δ g) : RowMark_d F y δ g := by
  obtain ⟨_,_,c⟩ := ctx.cell yt
  obtain ⟨_,e⟩ := ctx.rank_row yt c
  obtain ⟨_,_,r,b⟩ := l
  obtain ⟨rfl,_⟩ := ctx.cols.1.eq yt e r
  exact ⟨_,_,(ctx.keep _ yt _ _).mpr c,b⟩

theoremₛ terminal_pullback (ci : Cell_d U i a B) (s : Edge_d V i x H y)
    (xa : M.mem x a) (t : Terminal_d F U A H θ i a m) (h : Level_d m x y)
    (target : LimitMark_d R y P C δ g) (site : MarkSite_d P C i x σ f b) :
    CarriesMark_d F m x y f g b := by
  have xj := ctx.front.down (ctx.inside_target s.lt ci) xa
  have yj := ctx.front.down ctx.tj (ctx.terminal s)
  obtain ⟨e,pg⟩ := t.1.point_graph ctx.front xj yj (.inr xa) h
  have read {u v} (d : Rd_entry_d u v e) : AtRow_d R y i u v := by
    obtain ⟨_,_,_,r,_,_,cx,_,ar⟩ := id pg
    have lab : Label_d F x u := ⟨_,r,cx,(ar.fn.bound_l d).1⟩
    exact ctx.terminal_point ci s xa t h lab (pg.2.1 _ _ lab d)
  refine ⟨e,pg,?_,?_⟩
  · intro j u z v ju jz uv
    exact (target.2 _ _ _ _ _ _ _ _ site (read uv)).mpr ⟨_,jz,ju⟩
  intro u z v uv zv
  obtain ⟨_,jz,ju⟩ := (target.2 _ _ _ _ _ _ _ _ site (read uv)).mp zv
  exact ⟨_,ju,jz⟩

end PanelRow

end InfinitaryCombinatorics.Jensen.MorassTwo
