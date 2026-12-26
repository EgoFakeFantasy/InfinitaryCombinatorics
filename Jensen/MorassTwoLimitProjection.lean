import MorassTwoConstantColumns
import MorassTwoAncestors

/-! # Reading the rows below a limit in the projection

The only new data are in the ordinary projected diagram. The
transport of point representatives uses the previously constructed
upper embeddings, all strictly below the limit.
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


set_predicate ProjectionAt_d / morassTwoProjectionAt_m (D N U V H L θ) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(N) ∧ Diagram_d(D,N) ∧
    Formula.satisfies_isLimitOrdinal_iff(H) ∧ Stages_d(D,U,H) ∧
    NarrowLevels_d(U,H,N) ∧ Projects_d(U,V,H) ∧
    Formula.satisfies_isOrdinal_iff(L) ∧ Diagram_d(V,L) ∧ H ∈ L ∧
    ∃ A, Cell_d(V,H,θ,A)⟫

structure LimitProjection (Z : M.Models ZF) (D N U V H L θ : M.Domain) : Prop
    extends Projection Z D N U V H where
  lim : M.IsLimitOrdinal H
  top : Stage Z V L
  hl : M.mem H L
  last : ∃ A, Cell_d V H θ A

theoremₛ projectionAt_iff (Z : M.Models ZF) :
    ProjectionAt_d D N U V H L θ ↔ LimitProjection Z D N U V H L θ := by
  constructor
  · rintro ⟨o,d,l,u,n,v,h,t,m,c⟩
    exact ⟨⟨⟨o,d⟩,l.1,u,n,v⟩,l,⟨h,t⟩,m,c⟩
  intro g
  exact ⟨g.low.ord,g.low.diag,g.lim,g.up,g.bound,g.view,g.top.ord,g.top.diag,g.hl,g.last⟩

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ target : M.IsOrdinal θ := by
  obtain ⟨_,c⟩ := ctx.last
  exact (ctx.top.row ctx.hl c).1

theoremₛ along (m : Ancestors_d V H y p) : Along Z D N U V H p :=
  ⟨ctx.toProjection,ctx.lim,m.1⟩

theoremₛ path (yt : M.mem y θ) : ∃ p, Ancestors_d V H y p := by
  obtain ⟨_,c⟩ := ctx.last
  exact Ancestors_d.make ctx.top ctx.hl ⟨_,_,c,yt⟩

theoremₛ at_level (m : Ancestors_d V H y p) (ix : Rd_entry_d i x p) : M.mem y θ := by
  obtain ⟨_,c⟩ := ctx.last
  exact ctx.top.point ctx.hl c (ctx.top.pts ctx.hl (m.2 _ _ ix)).2

theoremₛ inside (m : Ancestors_d V H y p) (ix : Rd_entry_d i x p) : M.mem x N :=
  (ctx.along m).inside ix

theoremₛ lt (ih : M.mem i H) (c : Cell_d U i a A) (xa : M.mem x a) : M.mem x θ := by
  obtain ⟨_,d⟩ := ctx.view.2.1 _ ih _ _ c
  obtain ⟨_,g,f⟩ := ctx.top.fixed_map (Initial.inclusions ctx.top) ctx.hl ih d
  obtain ⟨_,e⟩ := ctx.last
  exact ctx.top.point ctx.hl e (ctx.top.bounds ctx.hl g (f _ xa)).2

theoremₛ fixed (m : Ancestors_d V H x p) (ih : M.mem i H) (c : Cell_d U i a A)
    (xa : M.mem x a) : Rd_entry_d i x p := by
  obtain ⟨_,d⟩ := ctx.view.2.1 _ ih _ _ c
  obtain ⟨_,g,f⟩ := ctx.top.fixed_map (Initial.inclusions ctx.top) ctx.hl ih d
  exact m.hit ctx.top ctx.hl ⟨_,g,f _ xa⟩

theoremₛ constant (m : Ancestors_d V H x p) (ih : M.mem i H) (c : Cell_d U i a A)
    (xa : M.mem x a) : ConstantTail_d H p i x := by
  refine ⟨ctx.fixed m ih c xa,?_⟩
  intro j jh ij
  obtain ⟨_,_,cj⟩ := ctx.up.1.cell jh
  have sp := ctx.up.spans ctx.low ctx.ord ctx.bound
  have inc := (sp _ jh _ ij _ _ _ _ c cj).1
  exact ctx.fixed m jh cj ((ctx.up.ord jh cj).transitive _ inc _ xa)

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
