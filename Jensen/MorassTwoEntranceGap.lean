import MorassTwoCutProducts

/-! # How an entrance can interrupt a continuous reading

At a crossing, the only possible new gap is a true gap of the
entrance carried by a continuous horizontal arrow. This concerns one
specified reading. No restriction is placed on any other label.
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


set_predicate EntranceGap_d / morassTwoEntranceGap_m (D a m c j y) in M :=
  ⟪∃ d r, Leg_d(D,c,a,d) ∧ First_d(D,c,d,m) ∧ ArrowGap_d(d,r) ∧
    ((Same_d(c,j) ∧ Same_d(r,y)) ∨ ∃ h, Leg_d(D,c,j,h) ∧ ReadsCut_d(h,r,y))⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ at_entrance (q : SquareLeg_d D a m i c i a f g)
    (r : Right_d D a b c m) (h : ReadsCut_d f x y) (yz : Point_d m c y z)
    (no : ¬ EntranceGap_d D a m c c y) : ReadsCut_d g x z := by
  obtain ⟨d,leg,first⟩ := r.2.2.2.1
  have l := (ctx.low.bounds (ctx.source q.1) q.2.1 h.1).2
  obtain ⟨w,e⟩ := ctx.low.get ctx.src leg l
  obtain rfl := ctx.em.point_eq q.1 l yz (first _ _ l e)
  exact ctx.read_at_split q r leg first h ⟨e,fun t => no ⟨d,y,leg,first,t,.inl ⟨rfl,rfl⟩⟩⟩

theoremₛ through_entrance (q : SquareLeg_d D a m i j i v f g)
    (r : Right_d D a b c m) (ic : M.mem i c) (cj : M.mem c j)
    (h : ReadsCut_d f x y) (yz : Point_d m j y z) (no : ¬ EntranceGap_d D a m c j y) :
    ReadsCut_d g x z := by
  obtain ⟨l,p,s,t,left,right,mul,comp⟩ := ctx.factors q ic cj r.2.2.1.1
  have jn := ctx.source q.1
  have vn := ctx.target q.1 q.2.2.2.1
  obtain ⟨w,lw,pw⟩ := h.split ctx.low jn left.2.1 right.2.1 q.2.1 mul
  obtain ⟨d,leg,first⟩ := r.2.2.2.1
  have wl := (ctx.low.bounds jn right.2.1 pw.1).1
  obtain ⟨u,wu⟩ := ctx.low.get ctx.src leg wl
  have cut : ReadsCut_d d w u :=
    ⟨wu,fun gap => no ⟨d,w,leg,first,gap,.inr ⟨p,right.2.1,pw⟩⟩⟩
  have a₁ := ctx.read_at_split left r leg first lw cut
  have a₂ := ctx.read_tail right r (.inl rfl) pw (first _ _ wl wu) yz
  exact a₁.product a₂ ctx.low vn (ctx.image left) (ctx.image right) (ctx.image q) comp

theoremₛ fixed_source (q : SquareLeg_d D a m i j i v f g)
    (h : ReadsCut_d f x y) (block : PointInterval_d m j y t)
    (clear : ReadsCut_d g x z) (yz : Point_d m j y z)
    (fix : ∀ s, Label_d D i s → Point_d m i s s) : ReadsCut_d g x t := by
  obtain ⟨⟨_,ys,le⟩,below⟩ := block
  have jn := ctx.source q.1
  have lab := (ctx.low.bounds jn q.2.1 h.1).2
  obtain rfl := ctx.em.point_eq q.1 lab ys yz
  rcases le with rfl|lt
  · exact clear
  apply False.elim
  apply clear.2
  refine ⟨_,clear.1,t,lt,?_⟩
  intro s sx u su
  have sl := (ctx.low.bounds (ctx.target q.1 q.2.2.2.1) (ctx.image q) su).1
  obtain ⟨w,sw⟩ := ctx.low.get jn q.2.1 sl
  have wl := (ctx.low.bounds jn q.2.1 sw).2
  obtain ⟨_,_,e,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 wl
  have eq := ctx.low.value (ctx.target q.1 q.2.2.2.1) (ctx.image q)
    (ctx.lift_point q sw (fix s sl) e) su
  exact eq ▸ below _ ((ctx.low.strict jn q.2.1 sw h.1).mp sx) _ e

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
