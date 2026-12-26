import MorassTwoPanelSuccessor

/-! # Keeping the chosen split at all later representatives

A single pair of induced graphs witnesses the split. At a later
stage we recover the very same graphs from the local inclusion
and splitting arrow, and recover the same critical point.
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


structure VisibleFork (D U V H R x y i p g h z : M.Domain) : Prop where
  next : M.SuccessorOf y x
  high : Rd_entry_d p z h
  show_at : ∃ a b e f u v, PanelGraph_d D U V H R x y i a b e g ∧
    PanelGraph_d D U V H R x y i a b f h ∧ Critical_d D a u ∧ AtRow_d R x i u p ∧
    Rd_entry_d p v g ∧ M.mem v z

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ split_at (r : Rect_d V i a b H x y) (s : M.SuccessorOf y x)
    (crit : Critical_d D a u) (pt : AtRow_d R x i u p) :
    ∃ g h z, VisibleFork D U V H R x y i p g h z := by
  have bn := ctx.original r.right
  have an := ctx.original r.left
  obtain ⟨_,_,_,_,t,next,c,uw,leg,fix,ut,out⟩ := crit
  obtain rfl := same_successor Z (ctx.adjacent r s) next
  obtain ⟨_,l,incl⟩ := ctx.low.fixed_map (Initial.inclusions ctx.low) bn leg.1 c
  have left := incl _ uw
  have ul := (ctx.low.bounds bn l left).2
  have tl := (ctx.low.bounds bn leg ut).2
  have lt : M.mem u t := by
    obtain ⟨_,_,d⟩ := ctx.low.cell bn
    rcases (ctx.low.row bn d).1.compare_eq_l Z.1 (ctx.low.point bn d ul)
        (ctx.low.point bn d tl) with rfl|m|m
    · exact (out uw).elim
    · exact m
    exact (out ((ctx.low.row an c).1.transitive _ uw _ m)).elim
  obtain ⟨g,g'⟩ := ctx.graph ⟨r,l⟩
  obtain ⟨h,h'⟩ := ctx.graph ⟨r,leg⟩
  obtain ⟨_,low⟩ := ctx.point r.right ul
  obtain ⟨z,high⟩ := ctx.point r.right tl
  have cr : Critical_d D a u := ⟨_,_,_,_,_,next,c,uw,leg,fix,ut,out⟩
  exact ⟨g,h,z,s,ctx.natural h' ut pt high,_,_,_,_,_,_,g',h',cr,pt,
    ctx.natural g' left pt low,(ctx.strict (ctx.terminal r.right) low high).mp lt⟩

theoremₛ display (s : VisibleFork D U V H R x y i p g h z)
    (ij : M.mem i j) (jh : M.mem j H) :
    ∃ a b e f u v w A, PanelGraph_d D U V H R x y j a b e g ∧
      PanelGraph_d D U V H R x y j a b f h ∧ AtRow_d R x j u p ∧
      AtRow_d R y j v z ∧ Cell_d D a w A ∧ Fixed_d w e ∧ Fixed_d u f ∧ ¬ M.mem v w := by
  obtain ⟨_,_,_,_,_,_,l,r,cr,pt,lo,lt⟩ := s.show_at
  obtain ⟨_,_,_,l',_⟩ := ctx.advance l ij jh
  obtain ⟨_,_,_,r',_⟩ := ctx.advance r ij jh
  obtain rfl := ctx.top.uniq ctx.hl l'.src.rect.left r'.src.rect.left
  obtain rfl := ctx.top.uniq ctx.hl l'.src.rect.right r'.src.rect.right
  obtain ⟨_,c,d⟩ := ctx.critical_later l.src.rect.left l'.src.rect.left ij cr pt
  obtain ⟨_,u',q⟩ := ctx.evaluate l' d lo
  obtain ⟨_,v',t⟩ := ctx.evaluate r' d s.high
  obtain ⟨_,_,ca⟩ := ctx.low.cell (ctx.original l'.src.rect.left)
  have a₀ := ctx.adjacent l'.src.rect s.next
  have m := (ctx.strict (ctx.terminal l'.src.rect.right) q t).mpr lt
  exact ⟨_,_,_,_,_,_,_,_,l',r',d,t,ca,branches_at ctx.low
    (ctx.original l'.src.rect.right) a₀ ca c l'.src.leg r'.src.leg u' v' m⟩

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
