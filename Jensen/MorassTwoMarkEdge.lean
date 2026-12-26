import MorassTwoPanelLaw

/-! # A two-point test using only proper rows

Fix one stage, one level in it and one point. Compare its readings
at two ordinary terminal levels by moving the point to a common
proper stage, then testing one old horizontal arrow there.
Neither the induced point rows nor their ranks occur in the test.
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


set_predicate AtMark_d / morassTwoAtMark_m (D V H i a u x) in M :=
  ⟪Edge_d(V,i,a,H,x) ∧ Label_d(D,a,u)⟫

set_predicate LaterMark_d / morassTwoLaterMark_m (U i a u j b v) in M :=
  ⟪∃ m, Leg_d(U,i,j,m) ∧ Level_d(m,a,b) ∧ Point_d(m,a,u,v)⟫

set_predicate MarkEdge_d / morassTwoMarkEdge_m (D U V H i a u x y) in M :=
  ⟪∃ j b c v w e, Rect_d(V,j,b,c,H,x,y) ∧ LaterMark_d(U,i,a,u,j,b,v) ∧
    LaterMark_d(U,i,a,u,j,c,w) ∧ Leg_d(D,b,c,e) ∧ rd_entry0_sat_l(v,w,e)⟫

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ read_mark (r : Edge_d V i a H x) (s : Edge_d V j b H x) (ij : M.mem i j)
    (m : AtRow_d R x i u p) : ∃ v, LaterMark_d U i a u j b v ∧ AtRow_d R x j v p := by
  obtain ⟨_,h⟩ := ctx.path (ctx.terminal r)
  obtain ⟨_,l,t⟩ := (ctx.along h).lift (h.hit ctx.top ctx.hl r) (h.hit ctx.top ctx.hl s) ij
  obtain ⟨_,_,q,_⟩ := (ctx.part r s l t).fn.point (.inl rfl) t (ctx.source r m)
  exact ⟨_,⟨_,l,t,q⟩,ctx.follow r s l t m q⟩

theoremₛ mark_value (r : Edge_d V i a H x) (s : Edge_d V j b H x)
    (d : LaterMark_d U i a u j b v) (m : AtRow_d R x i u p) : AtRow_d R x j v p := by
  obtain ⟨_,l,t,z⟩ := d
  exact ctx.follow r s l t m z

end RankedLimit

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ mark_edge (s : Edge_d V i a H x) (t : Edge_d V i a H y)
    (l : AtRow_d R x i u p) (r : AtRow_d R y i u q) :
    MarkEdge_d D U V H i a u x y ↔ Edge_d E x p y q := by
  constructor
  · rintro ⟨_,_,_,_,_,_,m,h,k,g,e₀⟩
    obtain ⟨_,c⟩ := ctx.graph ⟨m,g⟩
    exact ⟨_,ctx.leg c,ctx.natural c e₀ (ctx.mark_value s m.left h l)
      (ctx.mark_value t m.right k r)⟩
  rintro ⟨_,h,pq⟩
  obtain ⟨_,_,_,_,g⟩ := (ctx.leg_iff (ctx.terminal t)).mp h
  obtain ⟨_,kh,ik,jk⟩ := higher Z ctx.lim s.lt g.src.idx
  obtain ⟨_,_,_,g',_⟩ := ctx.advance g jk kh
  obtain ⟨_,v,v'⟩ := ctx.read_mark s g'.src.rect.left ik l
  obtain ⟨_,w,w'⟩ := ctx.read_mark t g'.src.rect.right ik r
  obtain ⟨_,e,h'⟩ := ctx.evaluate g' v' pq
  obtain rfl := ctx.injective (ctx.terminal t) w' h'
  exact ⟨_,_,_,_,_,_,g'.src.rect,v,w,g'.src.leg,e⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
