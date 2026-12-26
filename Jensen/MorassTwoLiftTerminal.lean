import MorassTwoPanelRow

/-! # Lifting every projected map to the prescribed endpoint

Factor at a reset and retain the inclusion. The prefix is then
bounded by the width immediately before that step. Cutting the
remaining ordinary map there and finishing by a lower left branch
recovers the given function on its entire strict source.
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


namespace PanelRow
variable (ctx : PanelRow Z D N U V H L θ R E A F J)
include ctx

theoremₛ cut_tail (s : ViaReset_d V H i f k r p q)
    (ck : Cell_d U k b B) (cr : Cell_d U r c C) :
    ∃ y t, Piece_d F U A θ r b y t ∧ PanelCut Z D N U V H L θ R E r q t b y := by
  have kh := ctx.ord.transitive _ s.2.2.1.1 _ s.1.1.predecessor_mem
  have bc := (ctx.up.spans ctx.low ctx.ord ctx.bound _ s.2.2.1.1 _
    s.1.1.predecessor_mem _ _ _ _ ck cr).1
  obtain ⟨_,v⟩ := ctx.view.2.1 _ s.2.2.1.1 _ _ cr
  obtain ⟨_,t⟩ := ctx.top.get ctx.hl s.2.2.1 ⟨_,_,v,bc⟩
  obtain ⟨_,m,cut⟩ := ctx.present ctx.family s.2.2.1 t
  exact ⟨_,_,ctx.cp.piece (ctx.narrow_target _ kh _ _ ck) m,cut⟩

theoremₛ lift_terminal (resets : ResetsAt_d V H) (bd : Space F J W K)
    (ci : Cell_d U i a B) (m : Map_d V i H f) :
    ∃ g, M.mem g K ∧ Terminal_d F U A H θ i a g ∧ LevelMap_d a θ g f := by
  obtain ⟨k,r,p,q,s⟩ := ctx.factor_reset resets m
  obtain ⟨z,ip,rq,pq⟩ := s
  have kr := z.1.predecessor_mem
  have kh := ctx.ord.transitive _ rq.1 _ kr
  have ir := (ctx.ord.mem rq.1).transitive _ kr _ ip.1
  obtain ⟨b,_,ck⟩ := ctx.up.1.cell kh
  obtain ⟨c,_,cr⟩ := ctx.up.1.cell rq.1
  have bc := (ctx.up.spans ctx.low ctx.ord ctx.bound _ rq.1 _ kr _ _ _ _ ck cr).1
  obtain ⟨y,t,piece,cut⟩ := ctx.cut_tail (i := i) (f := f) (p := p) (q := q)
    ⟨z,ip,rq,pq⟩ ck cr
  obtain ⟨u,l,v⟩ := (ctx.view.2.2 _ kh _ ip.1 _ _ _ _ ci ck _).mp ip
  have bnd := ctx.ready.1.bounded_before ctx.front rq.1 (ctx.inside_target rq.1 cr)
    z.1 ci ck cr bc kh l
  obtain ⟨_,_,cy⟩ := ctx.front.cell (ctx.front.down ctx.tj piece.1)
  obtain ⟨_,leg,_⟩ := ctx.front.fixed_map (Initial.inclusions ctx.front) ctx.tj piece.1 cy
  obtain ⟨d,_,ed,ld⟩ := bd.left ctx.front ctx.tj leg
  obtain ⟨w,_,ew,vw⟩ := bd.multiply ctx.front (ctx.inside_target kh ck) ctx.tj piece.2.2.2 ed
  obtain ⟨g,gk,eg,vg⟩ := bd.multiply ctx.front (ctx.inside_target m.1 ci) ctx.tj bnd.2.1 ew
  obtain ⟨_,vi⟩ := ctx.view.2.1 _ m.1 _ _ ci
  obtain ⟨_,ch⟩ := ctx.last
  refine ⟨g,gk,⟨eg,r,rq.1,ir,_,_,b,y,t,u,d,w,cr,piece,bnd,⟨ed,.inr ⟨_,ld⟩⟩,ew,vw,vg⟩,
    ctx.top.arrow ctx.hl vi ch m,?_⟩
  intro x e xe
  have pr := ctx.top.raise_map (Initial.inclusions ctx.top) (ctx.top.down ctx.hl rq.1) kr ip
  obtain ⟨_,a₀,c₀⟩ := ctx.top.mid ctx.hl pr rq m pq xe
  obtain ⟨xa,jb⟩ := v.arrow.fn.bound_l a₀
  have sec := (cut.level (.inr jb)).mpr c₀
  have fin := vw.1 _ _ _ (.inr jb) sec (ld.2.1.1 _ (piece.2.2.2.lt jb sec))
  exact vg.1 _ _ _ (.inr xa) (v.level a₀) fin

end PanelRow

end InfinitaryCombinatorics.Jensen.MorassTwo
