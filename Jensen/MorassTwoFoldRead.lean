import MorassTwoFoldRectangle

/-! # Reading the same label in the two enumerations

Rank the carried paths. The given column table then reads the same
ordinal at every matched pair, including at the first selected occurrence.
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

theoremₛ Fold.index_numbered (chain : Fold Z D N U V H p J S R)
    (paths : Carriers_d D N S R P) (num : Numbered Z D N P B w)
    (col : ColumnRank_d D U p T v) : v = w ∧ FoldIndex_d D U p N J S R B T :=
  chain.index_eq paths num.wo ⟨num.fn,fun _ m => num.preimage m,
    fun _ _ _ m n => num.inj m n,fun _ _ _ _ m n => num.order m n⟩ col

structure IndexedFold (Z : M.Models ZF) (D N U V H L θ p J S R Q E P B w A T : M.Domain) : Prop
    extends FoldLimit Z D N U V H L θ p J S R Q E where
  lastCell : Cell_d E N w A
  rankCell : Cell_d Q N w T
  paths : Carriers_d D N S R P
  num : Numbered Z D N P B w
  idx : FoldIndex_d D U p N J S R B T

theoremₛ FoldLimit.number (ctx : FoldLimit Z D N U V H L θ p J S R Q E) :
    ∃ P B w A T, IndexedFold Z D N U V H L θ p J S R Q E P B w A T := by
  obtain ⟨w,A,e⟩ := ctx.cell ctx.nt
  obtain ⟨T,r⟩ := ctx.rank_row ctx.nt e
  have col := ctx.cell_rank (ctx.cols.2 _ ctx.nt _ _ r) ctx.anc
  obtain ⟨P,c⟩ := carriers_ex Z D N S R
  have least := ctx.chain.path_minimum (col.min Z)
  obtain ⟨B,_,num⟩ := (ctx.chain.line.line_of_minimum least c).enumerate
  obtain ⟨rfl,idx⟩ := ctx.chain.index_numbered c num col
  exact ⟨P,B,_,A,T,ctx,e,r,c,num,idx⟩

namespace IndexedFold
variable (ctx : IndexedFold Z D N U V H L θ p J S R Q E P B w A T)
include ctx

theoremₛ column_rank : ColumnRank_d D U p T w :=
  ctx.cell_rank (ctx.cols.2 _ ctx.nt _ _ ctx.rankCell) ctx.anc

theoremₛ label_read (m : M.mem i J) (ix : Rd_entry_d i x p)
    (r : Rider_d D N S R x q) (xu : Rd_entry_d x u q) :
    AtRow_d Q N i u v ↔ Rd_entry_d q v B := by
  obtain ⟨s,col,iu⟩ := ctx.chain.col.column ⟨_,ix,r.1.point xu⟩
  have link : LinkedColumn_d D U p N J S R s q := ⟨col,i,m,x,u,ix,iu,r,xu⟩
  constructor
  · intro h
    obtain ⟨_,iu',sv⟩ := ctx.read ctx.nt ctx.rankCell h
    obtain rfl := col.ext Z (ctx.column_rank.col sv) iu iu'
    obtain ⟨_,other,h⟩ := (ctx.idx _ _).mp sv
    exact ctx.chain.same_path other link ▸ h
  intro h
  exact ⟨_,_,ctx.rankCell,s,iu,(ctx.idx _ _).mpr ⟨q,link,h⟩⟩

end IndexedFold

end InfinitaryCombinatorics.Jensen.MorassTwo
