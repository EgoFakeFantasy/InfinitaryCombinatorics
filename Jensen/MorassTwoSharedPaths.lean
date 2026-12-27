import MorassTwoSharedSteps
import MorassTwoPanelLaw

/-! # Reading an induced path using only old edges

Every single edge is witnessed by a projection rectangle and one old
horizontal edge on representatives of its endpoints. The witness is
allowed to depend on the edge. There is no equality claim about the
registries of arrows or the upper embeddings.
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

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ point_edge (yt : M.mem y θ) :
    Edge_d E x p y q ↔ ∃ i a b u v, Rect_d V i a b H x y ∧ Edge_d D a u b v ∧
      AtRow_d R x i u p ∧ AtRow_d R y i v q := by
  constructor
  · rintro ⟨g,l,h⟩
    have xt := ctx.target.transitive _ yt _ l.1
    obtain ⟨_,_,_,_,panel⟩ := (ctx.leg_iff yt).mp l
    obtain ⟨_,_,old⟩ := ctx.cover xt ((ctx.label_iff xt).mp (ctx.stage.bounds yt l h).1)
    obtain ⟨_,s,_⟩ := ctx.site xt old
    obtain ⟨i,ih,ki,ji⟩ := higher Z ctx.lim s.lt panel.src.idx
    obtain ⟨a,b,f,m,_⟩ := ctx.advance panel ji ih
    obtain ⟨u,up⟩ := ctx.later xt old ki ih
    obtain ⟨v,uv,vq⟩ := ctx.evaluate m up h
    exact ⟨i,a,b,u,v,m.src.rect,⟨f,m.src.leg,uv⟩,up,vq⟩
  rintro ⟨_,_,_,_,_,rect,⟨_,l,h⟩,up,vq⟩
  obtain ⟨_,m⟩ := ctx.graph ⟨rect,l⟩
  exact ⟨_,ctx.leg m,ctx.natural m h up vq⟩

end PanelLimit

namespace SharedSteps
variable (same : SharedSteps Z κ θ D U V L D' U' V' L')
variable (src : PanelLimit Z D κ U V κ L θ R E)
variable (dst : PanelLimit Z D' κ U' V' κ L' θ R' E')
include same src dst

theoremₛ same_columns (base : Base Z ω κ) : Copies_d θ R R' :=
  dst.same_rows (same.rows base src.cols) dst.cols

theoremₛ lift_point (base : Base Z ω κ) (xt : M.mem x θ) (p₀ : Pt_d E x p) :
    Pt_d E' x p := by
  obtain ⟨w,T,c,h⟩ := (src.label_iff xt).mp p₀
  exact (dst.label_iff xt).mpr ⟨w,T,((same.same_columns src dst base) _ xt _ _).mpr c,h⟩

theoremₛ lift_edge (base : Base Z ω κ) (yt : M.mem y θ) (e : Edge_d E x p y q) :
    Edge_d E' x p y q := by
  obtain ⟨i,a,b,u,v,r,s,m,n⟩ := (src.point_edge yt).mp e
  have cp := same.same_columns src dst base
  exact (dst.point_edge yt).mpr ⟨i,a,b,u,v,same.top.rect base r,
    (same.edges (src.original r.right)).mp s,cp.at_row (src.terminal r.left) m,cp.at_row yt n⟩

theoremₛ lift_path (base : Base Z ω κ) (h : Path_d E θ p) : Path_d E' θ p :=
  ⟨h.1,fun _ _ e => same.lift_point src dst base (h.idx e) (h.point e),
    fun _ _ _ _ ij ix jy => same.lift_edge src dst base (h.idx jy) (h.edge ij ix jy)⟩

theoremₛ path_iff (base : Base Z ω κ) : Path_d E θ p ↔ Path_d E' θ p :=
  ⟨same.lift_path src dst base,same.symm.lift_path dst src base⟩

end SharedSteps

end InfinitaryCombinatorics.Jensen.MorassTwo
