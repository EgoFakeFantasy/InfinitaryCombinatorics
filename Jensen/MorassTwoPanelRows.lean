import MorassTwoPanelTable
import MorassTwoProlongChoice

/-! # Reading the constructed graph rows

The lower table has exactly the induced maps. Its widths agree with
the rank table, and it copies every old cell below the supremum of
the upper endpoints.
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


namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ cell (yt : M.mem y θ) : ∃ v A, Cell_d E y v A := ctx.table.1.cell yt

theoremₛ previous (o : OldLevel_d U H y) :
    Cell_d E y w A ↔ Cell_d D y w A := by
  have yt : M.mem y θ := by
    obtain ⟨_,ih,_,_,c,l⟩ := o
    exact ctx.lt ih c l
  have f {v B} (c : Cell_d E y v B) : Cell_d D y v B :=
    (ctx.table.2 _ yt _ _ c).elim And.right (fun h => (h.1 o).elim)
  refine ⟨f,fun c => ?_⟩
  obtain ⟨_,_,d⟩ := ctx.cell yt
  obtain ⟨rfl,rfl⟩ := ctx.low.diag.1.eq (ctx.old_bound o) c (f d)
  exact d

theoremₛ register (yt : M.mem y θ) (xy : M.mem x y) (c : Cell_d E y v A) :
    Rd_entry_d x g A ↔ GeneratedLeg_d D U V H R x y g := by
  rcases ctx.table.2 _ yt _ _ c with ⟨o,d⟩|⟨_,_,r⟩
  · rw [ctx.generated_old o]
    exact ⟨fun t => ⟨xy,_,_,d,t⟩,ctx.low.entry (ctx.old_bound o) d⟩
  constructor
  · rintro ⟨t,k,h⟩
    obtain ⟨_,_,k',m⟩ := (r t).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    exact m
  intro m
  obtain ⟨_,k⟩ := (pairs Z).total x g
  exact ⟨_,k,(r _).mpr ⟨_,_,k,m⟩⟩

theoremₛ leg_iff (yt : M.mem y θ) :
    Leg_d E x y g ↔ GeneratedLeg_d D U V H R x y g := by
  constructor
  · rintro ⟨xy,_,_,c,h⟩
    exact (ctx.register yt xy c).mp h
  intro t
  obtain ⟨_,_,c⟩ := ctx.cell yt
  have xy : M.mem x y := by
    obtain ⟨_,_,_,_,h⟩ := t
    exact (ctx.top.rect_le ctx.hl h.src.rect).mp h.src.leg.1
  exact ⟨xy,_,_,c,(ctx.register yt xy c).mpr t⟩

theoremₛ leg (s : PanelGraph_d D U V H R x y i a b e g) : Leg_d E x y g :=
  (ctx.leg_iff (ctx.terminal s.src.rect.right)).mpr ⟨_,_,_,_,s⟩

theoremₛ rank_row (yt : M.mem y θ) (c : Cell_d E y w A) : ∃ T, Cell_d R y w T := by
  rcases ctx.table.2 _ yt _ _ c with ⟨o,d⟩|⟨_,h,_⟩
  · obtain ⟨_,_,t⟩ := ctx.get_row yt
    exact ⟨_,ctx.old_width o t d ▸ t⟩
  exact h

theoremₛ label_iff (yt : M.mem y θ) : Label_d E y v ↔ Label_d R y v := by
  obtain ⟨_,_,c⟩ := ctx.cell yt
  obtain ⟨_,t⟩ := ctx.rank_row yt c
  constructor
  · rintro ⟨_,_,d,h⟩
    exact ⟨_,_,t,(ctx.table.1.eq yt d c).1 ▸ h⟩
  rintro ⟨_,_,d,h⟩
  exact ⟨_,_,c,(ctx.cols.1.eq yt d t).1 ▸ h⟩

theoremₛ ordered (yt : M.mem y θ) (cx : Cell_d E x u A) (cy : Cell_d E y w B)
    (l : Leg_d E x y g) : Arrow_d u w g := by
  obtain ⟨_,_,_,_,h⟩ := (ctx.leg_iff yt).mp l
  obtain ⟨_,d⟩ := ctx.rank_row (ctx.terminal h.src.rect.left) cx
  obtain ⟨_,t⟩ := ctx.rank_row yt cy
  exact ctx.arrow h d t

theoremₛ rows : GraphRows_d E θ := by
  refine ⟨ctx.table.1,?_⟩
  intro y yt w A c
  obtain ⟨_,t⟩ := ctx.rank_row yt c
  exact ⟨ctx.row_ord yt t,fun _ xy _ _ _ d m => (ctx.ordered yt d c ⟨xy,_,_,c,m⟩).fn⟩

theoremₛ copies (cof : CofinalRows_d U H N) : Copies_d N D E :=
  fun _ l _ _ => ctx.previous (cof.2 _ l)

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
