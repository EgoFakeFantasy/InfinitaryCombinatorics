import MorassTwoPanelProduct

/-! # Agreement of induced arrows with all old registries

Agreement concerns graphs on the entire old source. The backward
direction moves an arbitrary representative beyond the stage which
already contains the target, then uses the ordinary inclusion.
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


set_predicate OldLevel_d / morassTwoOldLevel_m (U H y) in M :=
  ⟪∃ i ∈ H, ∃ a A, Cell_d(U,i,a,A) ∧ y ∈ a⟫

set_predicate GeneratedLeg_d / morassTwoGeneratedLeg_m (D U V H R x y g) in M :=
  ⟪∃ i a b e, PanelGraph_d(D,U,V,H,R,x,y,i,a,b,e,g)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ old_bound (t : OldLevel_d U H y) : M.mem y N := by
  obtain ⟨_,ih,_,_,c,l⟩ := t
  exact ctx.low.down (ctx.bound _ ih _ _ c) l

theoremₛ old_rect (ih : M.mem i H) (ci : Cell_d U i a A) (ya : M.mem y a)
    (xy : M.mem x y) : Rect_d V i x y H x y := by
  obtain ⟨_,d⟩ := ctx.view.2.1 _ ih _ _ ci
  obtain ⟨_,g,f⟩ := ctx.top.fixed_map (Initial.inclusions ctx.top) ctx.hl ih d
  exact ⟨_,g,f _ ((ctx.up.ord ih ci).transitive _ ya _ xy),f _ ya⟩

theoremₛ old_later (ci : Cell_d U i a A) (ya : M.mem y a) (ik : M.mem i k)
    (kh : M.mem k H) (ck : Cell_d U k b B) : M.mem y b := by
  have ab := (ctx.up.spans ctx.low ctx.ord ctx.bound _ kh _ ik _ _ _ _ ci ck).1
  exact (ctx.up.ord kh ck).transitive _ ab _ ya

end LimitProjection

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ old_width (o : OldLevel_d U H y) (c : Cell_d R y v T) (d : Cell_d D y w B) :
    v = w := by
  obtain ⟨_,ih,_,_,ci,l⟩ := o
  exact (ctx.old ctx.cols ih ci l d c).1

theoremₛ old_graph (ih : M.mem i H) (ci : Cell_d U i a A) (ya : M.mem y a)
    (l : Leg_d D x y e) : PanelGraph_d D U V H R x y i x y e e := by
  have p : Panel_d D V H x y i x y e := ⟨ctx.old_rect ih ci ya l.1,l⟩
  obtain ⟨g,t⟩ := ctx.graph p
  have xa := (ctx.up.ord ih ci).transitive _ ya _ l.1
  have yn := ctx.original p.rect.right
  obtain ⟨_,_,cx⟩ := ctx.low.cell (ctx.original p.rect.left)
  obtain ⟨_,_,cy⟩ := ctx.low.cell yn
  obtain ⟨_,_,_,_,rx,ry,f⟩ := t.2.1
  obtain ⟨rfl,h⟩ := ctx.old ctx.cols ih ci xa cx rx
  obtain ⟨rfl,k⟩ := ctx.old ctx.cols ih ci ya cy ry
  have eq : e = g := by
    refine (ctx.low.arrow yn cx cy l).ext Z f ?_
    intro u v w d b
    obtain ⟨p₀,q₀⟩ := ctx.low.bounds yn l d
    exact f.eq (ctx.natural t d ⟨_,_,rx,h _ p₀⟩ ⟨_,_,ry,k _ q₀⟩) b
  exact eq.symm ▸ t

theoremₛ generated_old (o : OldLevel_d U H y) :
    GeneratedLeg_d D U V H R x y g ↔ Leg_d D x y g := by
  obtain ⟨i,ih,_,_,ci,ya⟩ := o
  refine ⟨?_,fun h => ⟨_,_,_,_,ctx.old_graph ih ci ya h⟩⟩
  rintro ⟨j,_,_,_,q⟩
  have xy := (ctx.top.rect_le ctx.hl q.src.rect).mp q.src.leg.1
  obtain ⟨_,kh,ik,jk⟩ := higher Z ctx.lim ih q.src.idx
  obtain ⟨_,_,ck⟩ := ctx.up.1.cell kh
  have yb := ctx.old_later ci ya ik kh ck
  have r := ctx.old_rect kh ck yb xy
  obtain ⟨_,_,_,t,_⟩ := ctx.advance q jk kh
  obtain rfl := ctx.top.uniq ctx.hl r.left t.src.rect.left
  obtain rfl := ctx.top.uniq ctx.hl r.right t.src.rect.right
  exact ctx.graph_eq (ctx.old_graph kh ck yb t.src.leg) t ▸ t.src.leg

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
