import MorassTwoGapFrame
import MorassTwoAtlasSplit

/-! # Reflecting an immediate gap to its original pivot

At adjacent image levels a gap lies at the new pivot. The embedding
carries the old pivot there. Comparing the images of the two old
branches excludes the possibility that the old one was an inclusion.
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


set_predicate GapPreimage_d / morassTwoGapPreimage_m (D m i f t) in M :=
  ⟪∃ x, Label_d(D,i,x) ∧ Point_d(m,i,x,t) ∧ ArrowGap_d(f,x)⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ adjacent (q : SquareLeg_d D a m i j u v f g)
    (s : M.SuccessorOf v u) : M.SuccessorOf j i := by
  have oj := ctx.low.ord.mem (ctx.source q.1)
  have no {k} (ik : M.mem i k) (kj : M.mem k j) : False := by
    have ka : Le_d k a := .inr (q.1.below (ctx.low.ord.mem ctx.src) kj)
    obtain ⟨_,_,h,_⟩ := ctx.em.fn.level ka
    have uw := ctx.em.2.1.2.1 _ _ _ _ ik ka q.2.2.1 h
    have wv := ctx.em.2.1.2.1 _ _ _ _ kj q.1 h q.2.2.2.1
    exact ((Le_d.pred Z s).mp wv).not_lt Z
      (ctx.low.ord.mem (ctx.target (.inr (ctx.old q)) q.2.2.1)) uw
  rcases limit_or_next Z oj q.2.1.1 with lim|⟨_,s'⟩
  · obtain ⟨_,kj,ik⟩ := lim.2.2 _ q.2.1.1
    exact (no ik kj).elim
  rcases pred_cases Z s' q.2.1.1 with rfl|ik
  · exact s'
  exact (no ik s'.predecessor_mem).elim

theoremₛ preserve_smaller (q : SquareLeg_d D a m i j u v f g)
    (s : M.SuccessorOf v u) (r : Map_d D i j e)
    (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z e) (yz : M.mem y z)
    (cu : Cell_d D u w B) : Fixed_d w g := by
  have jn := ctx.source q.1
  have vn := ctx.target q.1 q.2.2.2.1
  obtain ⟨xl,yl⟩ := ctx.low.bounds jn q.2.1 xy
  have zl := (ctx.low.bounds jn r xz).2
  obtain ⟨_,_,h,_⟩ := ctx.em.fn.point (.inr (ctx.old q)) q.2.2.1 xl
  obtain ⟨_,_,p,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 yl
  obtain ⟨_,_,t,_⟩ := ctx.em.fn.point q.1 q.2.2.2.1 zl
  obtain ⟨_,r',im,_⟩ := ctx.em.fn.image q.1 q.2.2.1 q.2.2.2.1 r
  exact smaller_fixed ctx.low vn s cu (ctx.image q) r' (ctx.lift_point q xy h p)
    (ctx.em.2.2.2 _ _ _ _ _ _ _ _ q.1 r xz im h t)
    (ctx.em.2.1.2.2.1 _ _ _ _ _ q.1 yl zl yz p t)

theoremₛ reflect_adjacent (q : SquareLeg_d D a m i j u v f g)
    (s : M.SuccessorOf v u) (gap : ArrowGap_d g t) : GapPreimage_d D m i f t := by
  have vn := ctx.target q.1 q.2.2.2.1
  have un := ctx.low.down vn s.predecessor_mem
  have jn := ctx.source q.1
  have ij := q.2.1.1
  have next := ctx.adjacent q s
  obtain ⟨_,_,ci⟩ := ctx.low.cell (ctx.low.down jn ij)
  obtain ⟨_,_,cj⟩ := ctx.low.cell jn
  obtain ⟨x,p⟩ := split_index ctx.low jn next ci
  obtain ⟨_,_,r⟩ := p.branches ctx.low jn next ci cj
  obtain ⟨y,xy,out⟩ := r.shift.move
  have early : Critical_d D i x :=
    ⟨_,_,_,_,_,next,ci,r.shift.ca,r.right,r.shift.fix,xy,out⟩
  obtain ⟨_,_,px,_⟩ := ctx.em.fn.point (.inr (ctx.old q)) q.2.2.1 early.label
  have late := ctx.em.2.1.2.2.2 _ _ _ _ (ctx.old q) early q.2.2.1 px
  obtain rfl := late.unique (gap.adjacent ctx.low vn s (ctx.image q)) ctx.low ctx.lim un
  refine ⟨_,early.label,px,?_⟩
  rcases r.only _ q.2.1 with eq|eq
  · subst f
    have lt : M.mem x y := by
      have yb := (r.shift.arr.fn.bound_l xy).2
      rcases r.shift.ob.compare_eq_l Z.1 r.shift.ab yb with e|l|l
      · exact e ▸ r.shift.ca
      · exact (r.shift.ob.mem yb).transitive _ l _ r.shift.ca
      exact (out l).elim
    obtain ⟨_,_,cu⟩ := ctx.low.cell un
    obtain ⟨_,_,cv⟩ := ctx.low.cell vn
    exact (gap.not_fixed Z (ctx.low.arrow vn cu cv (ctx.image q)) (ctx.low.row un cu).1
      (ctx.preserve_smaller q s r.right (r.fix _ r.shift.ca) xy lt cu)).elim
  subst f
  exact (r.shift.gap_iff Z).mpr rfl

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
