import MorassTwoTopPrefix

/-! # Two-point data determine the same final row

Fix a regular uncountable height. Two diagrams which agree on the
proper rectangles agree on every ancestor of their common final width.
A first mismatch would put one of the two paths strictly below the
other, hence realize it already at a smaller ordinal in one diagram.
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


set_predicate PathMismatch_d / morassTwoPathMismatch_m (V W H y) in M :=
  ⟪∃ p q, Ancestors_d(V,H,y,p) ∧ Ancestors_d(W,H,y,q) ∧ ¬ Same_d(p,q)⟫

theoremₛ PathMismatch_d.symm (h : PathMismatch_d V W H y) : PathMismatch_d W V H y := by
  obtain ⟨p,q,a,b,n⟩ := h
  exact ⟨q,p,b,a,fun e => n e.symm⟩

structure SharedTop (Z : M.Models ZF) (V W H L N θ : M.Domain) : Prop where
  left : Stage Z V L
  hl : M.mem H L
  last : ∃ A, Cell_d V H θ A
  right : Stage Z W N
  hn : M.mem H N
  other : ∃ A, Cell_d W H θ A
  same : SameRects_d V W H

namespace SharedTop
variable (ctx : SharedTop Z V W H L N θ)
include ctx

theoremₛ symm : SharedTop Z W V H N L θ :=
  ⟨ctx.right,ctx.hn,ctx.other,ctx.left,ctx.hl,ctx.last,ctx.same.symm⟩

theoremₛ ord : M.IsOrdinal θ := by
  obtain ⟨_,c⟩ := ctx.last
  exact (ctx.left.row ctx.hl c).1

theoremₛ path (yt : M.mem y θ) : ∃ p, Ancestors_d V H y p := by
  obtain ⟨_,c⟩ := ctx.last
  exact Ancestors_d.make ctx.left ctx.hl ⟨_,_,c,yt⟩

theoremₛ earlier (lim : M.IsLimitOrdinal H) (yt : M.mem y θ)
    (ap : Ancestors_d V H y p) (aq : Ancestors_d W H y q) (lt : Below_d W p q) :
    ∃ x, M.mem x y ∧ PathMismatch_d V W H x := by
  obtain ⟨_,_,_,ray⟩ := lt
  obtain ⟨x,xy,r,_⟩ := aq.prefix_image ctx.right ctx.hn lim
    (ctx.same.paths (proper_stage ctx.right ctx.hn) lim ap.1) ray
  obtain ⟨a,b⟩ := ctx.path (ctx.ord.transitive _ yt _ xy)
  refine ⟨x,xy,a,p,b,r,?_⟩
  intro eq
  subst a
  exact b.1.ne (b.below ap ctx.left ctx.hl lim xy) Z rfl

theoremₛ coincide (base : Base Z ω H) (yt : M.mem y θ)
    (ap : Ancestors_d V H y p) (aq : Ancestors_d W H y q) : p = q := by
  obtainₛ X, read := ⟪z ∈ θ | PathMismatch_d(V,W,H,z)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨z,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,p,q,ap,aq,no⟩⟩
  obtain ⟨zt,p',q',a,b,n⟩ := (read _).mp m
  have st := proper_stage ctx.right ctx.hn
  rcases compare_paths base st.diag (ctx.same.paths st base.lim a.1) b.1 with eq|lt|lt
  · exact n eq
  · obtain ⟨x,xz,d⟩ := ctx.earlier base.lim zt a b lt
    exact min x ((read _).mpr ⟨ctx.ord.transitive _ zt _ xz,d⟩) xz
  obtain ⟨x,xz,d⟩ := ctx.symm.earlier base.lim zt b a (ctx.same.symm.below b.1 lt)
  exact min x ((read _).mpr ⟨ctx.ord.transitive _ zt _ xz,d.symm⟩) xz

theoremₛ at_point (base : Base Z ω H) (yt : M.mem y θ)
    (ap : Ancestors_d V H y p) : Ancestors_d W H y p := by
  obtain ⟨q,aq⟩ := ctx.symm.path yt
  exact (ctx.coincide base yt ap aq).symm ▸ aq

theoremₛ edge (base : Base Z ω H) (e : Edge_d V i b H y) : Edge_d W i b H y := by
  obtain ⟨_,c⟩ := ctx.last
  have yt := ctx.left.point ctx.hl c (ctx.left.pts ctx.hl e).2
  obtain ⟨p,ap⟩ := ctx.path yt
  exact (ctx.at_point base yt ap).2 _ _ (ap.hit ctx.left ctx.hl e)

theoremₛ ordered (base : Base Z ω H) (r : Rect_d V i a b H x y)
    (xy : M.mem x y) : Rect_d W i a b H x y := by
  obtain ⟨_,c⟩ := ctx.last
  have yt := ctx.left.point ctx.hl c (ctx.left.pts ctx.hl r.right).2
  have xt := ctx.ord.transitive _ yt _ xy
  obtain ⟨p,ap⟩ := ctx.path xt
  obtain ⟨q,aq⟩ := ctx.path yt
  exact (ctx.at_point base yt aq).rect_of_ray (ctx.at_point base xt ap) ctx.right ctx.hn
    base.lim (ctx.same.ray ap.1 (ap.ray aq ctx.left ctx.hl xy r))

theoremₛ rect (base : Base Z ω H) (r : Rect_d V i a b H x y) :
    Rect_d W i a b H x y := by
  obtain ⟨_,c⟩ := ctx.last
  have xt := ctx.left.point ctx.hl c (ctx.left.pts ctx.hl r.left).2
  have yt := ctx.left.point ctx.hl c (ctx.left.pts ctx.hl r.right).2
  rcases ctx.ord.compare_eq_l Z.1 xt yt with rfl|xy|yx
  · obtain rfl := ctx.left.uniq ctx.hl r.left r.right
    obtain ⟨f,h,s⟩ := ctx.edge base r.left
    exact ⟨f,h,s,s⟩
  · exact ctx.ordered base r xy
  obtain ⟨f,h,s,t⟩ := r
  obtain ⟨g,k,u,v⟩ := ctx.ordered base (i := i) (a := b) (b := a) ⟨f,h,t,s⟩ yx
  exact ⟨g,k,v,u⟩

end SharedTop

end InfinitaryCombinatorics.Jensen.MorassTwo
