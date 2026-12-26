import MorassTwoPanelValues

/-! # The induced arrow on two entire limit rows

Construct the actual set function, prove uniqueness, and show
that replacing the source by any later image leaves the whole
graph unchanged.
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


set_predicate RowArrow_d / morassTwoRowArrow_m (R x y g) in M :=
  ⟪∃ u v S T, Cell_d(R,x,u,S) ∧ Cell_d(R,y,v,T) ∧ Arrow_d(u,v,g)⟫

set_predicate PanelGraph_d / morassTwoPanelGraph_m (D U V H R x y i a b e g) in M :=
  ⟪Panel_d(D,V,H,x,y,i,a,b,e) ∧ RowArrow_d(R,x,y,g) ∧
    ∀ u v, rd_entry0_sat_l(u,v,g) → FromPanel_d(D,U,V,H,R,x,y,i,a,b,e,u,v)⟫

namespace PanelGraph_d
variable (graph₀ : PanelGraph_d D U V H R x y i a b e g)
include graph₀

theoremₛ src : Panel_d D V H x y i a b e := graph₀.1

theoremₛ read (t : Rd_entry_d u v g) : FromPanel_d D U V H R x y i a b e u v := graph₀.2.2 _ _ t

end PanelGraph_d

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ arrow (s : PanelGraph_d D U V H R x y i a b e g)
    (cx : Cell_d R x u S) (cy : Cell_d R y v T) : Arrow_d u v g := by
  obtain ⟨_,_,_,_,c,d,r⟩ := s.2.1
  obtain rfl := (ctx.cols.1.eq (ctx.terminal s.src.rect.left) c cx).1
  obtain rfl := (ctx.cols.1.eq (ctx.terminal s.src.rect.right) d cy).1
  exact r

theoremₛ graph (s : Panel_d D V H x y i a b e) :
    ∃ g, PanelGraph_d D U V H R x y i a b e g := by
  have xθ := ctx.terminal s.rect.left
  have yθ := ctx.terminal s.rect.right
  obtain ⟨w,S,cx⟩ := ctx.get_row xθ
  obtain ⟨z,T,cy⟩ := ctx.get_row yθ
  let I := pairs Z
  obtainₛ (point) g, fn, read := ⟪u ∈ w ↦ v ∈ z |
    FromPanel_d(D,U,V,H,R,x,y,i,a,b,e,u,v)⟫ using I
  case value =>
    intro u uw
    obtain ⟨v,m⟩ := ctx.total s ⟨_,_,cx,uw⟩
    obtain ⟨_,_,c,l⟩ := (ctx.domains s m).2
    exact ⟨v,(ctx.cols.1.eq yθ c cy).1 ▸ l,m,fun _ => ctx.single s m⟩
  refine ⟨g,s,⟨_,_,_,_,cx,cy,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,
    fun _ _ t => ((read _ _).mp t).2⟩
  exact fun _ _ _ _ l r => ctx.order s ((read _ _).mp l).2 ((read _ _).mp r).2

theoremₛ graph_eq (s : PanelGraph_d D U V H R x y i a b e g)
    (t : PanelGraph_d D U V H R x y i a b e h) : g = h := by
  obtain ⟨_,_,_,_,c,d,r⟩ := s.2.1
  exact r.ext Z (ctx.arrow t c d) fun _ _ _ l m => ctx.single s.src (s.read l) (t.read m)

theoremₛ graph_iff (s : PanelGraph_d D U V H R x y i a b e g) :
    Rd_entry_d u v g ↔ FromPanel_d D U V H R x y i a b e u v := by
  refine ⟨s.read,fun t => ?_⟩
  obtain ⟨_,_,_,_,c,_,r⟩ := s.2.1
  obtain ⟨_,_,d,h⟩ := (ctx.domains s.src t).1
  obtain ⟨_,m⟩ := r.get ((ctx.cols.1.eq (ctx.terminal s.src.rect.left) d c).1 ▸ h)
  exact ctx.single s.src (s.read m) t ▸ m

theoremₛ natural (s : PanelGraph_d D U V H R x y i a b e g)
    (h : Rd_entry_d p q e) (l : AtRow_d R x i p u) (r : AtRow_d R y i q v) :
    Rd_entry_d u v g :=
  (ctx.graph_iff s).mpr (ctx.from_value s.src ⟨_,_,l,h,r⟩)

theoremₛ preserve (s : PanelGraph_d D U V H R x y i a b e g)
    (t : Panel_d D V H x y j c d f) (m : Sends_d U i a b e j c d f) :
    PanelGraph_d D U V H R x y j c d f g := by
  obtain ⟨g',q⟩ := ctx.graph t
  have a₀ : PanelGraph_d D U V H R x y i a b e g' :=
    ⟨s.src,q.2.1,fun _ _ h => by
      obtain ⟨_,_,_,_,r,u,v⟩ := q.read h
      exact ⟨_,_,_,_,r,ctx.send_trans s.src r.rect m u,v⟩⟩
  exact ctx.graph_eq a₀ s ▸ q

theoremₛ advance (s : PanelGraph_d D U V H R x y i a b e g)
    (ij : M.mem i j) (jh : M.mem j H) :
    ∃ c d f, PanelGraph_d D U V H R x y j c d f g ∧ Sends_d U i a b e j c d f := by
  obtain ⟨_,_,_,t,l⟩ := ctx.send s.src ij jh
  exact ⟨_,_,_,ctx.preserve s t l,l⟩

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
