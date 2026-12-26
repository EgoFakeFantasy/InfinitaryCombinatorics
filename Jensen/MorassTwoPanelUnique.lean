import MorassTwoPanelAtlas

/-! # Uniqueness of the lower diagram over a fixed projection

Rank tables need only agree on actual rows. No regularity is
necessary. Auxiliary code sets may contain different presentations
of the same maps.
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


theoremₛ LimitProjection.same_rows (ctx : LimitProjection Z D N U V H L θ)
    (l : ColumnRows_d D U V H θ R) (r : ColumnRows_d D U V H θ S) : Copies_d θ R S := by
  intro y yt w A
  constructor
  · intro t
    obtain ⟨_,_,c⟩ := l.1.cell yt
    obtain ⟨rfl,rfl⟩ := ctx.same_cell (r.2 _ yt _ _ t) (l.2 _ yt _ _ c)
    exact c
  intro t
  obtain ⟨_,_,c⟩ := r.1.cell yt
  obtain ⟨rfl,rfl⟩ := ctx.same_cell (l.2 _ yt _ _ t) (r.2 _ yt _ _ c)
  exact c

namespace Copies_d
variable (cp : Copies_d θ R S)
include cp

theoremₛ at_row (xt : M.mem x θ) (v₀ : AtRow_d R x i u v) : AtRow_d S x i u v := by
  obtain ⟨_,_,c,t⟩ := v₀
  exact ⟨_,_,(cp _ xt _ _).mpr c,t⟩

theoremₛ panel (xt : M.mem x θ) (yt : M.mem y θ)
    (s : PanelGraph_d D U V H R x y i a b e g) :
    PanelGraph_d D U V H S x y i a b e g := by
  obtain ⟨_,_,_,_,cx,cy,t⟩ := s.2.1
  refine ⟨s.src,⟨_,_,_,_,(cp _ xt _ _).mpr cx,(cp _ yt _ _).mpr cy,t⟩,?_⟩
  intro u v h
  obtain ⟨_,_,_,_,p,m,_,_,l,r,q⟩ := s.read h
  exact ⟨_,_,_,_,p,m,_,_,cp.at_row xt l,r,cp.at_row yt q⟩

end Copies_d

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ same_pair (cp : Copies_d θ R S) (z₀ : GeneratedPair_d D U V H R y t) :
    GeneratedPair_d D U V H S y t := by
  obtain ⟨_,_,k,_,_,_,_,h⟩ := z₀
  exact ⟨_,_,k,_,_,_,_,cp.panel (ctx.terminal h.src.rect.left) (ctx.terminal h.src.rect.right) h⟩

theoremₛ same_registry (cp : Copies_d θ R S) (yt : M.mem y θ)
    (c : GeneratedCell_d D U V H R y w A) : GeneratedCell_d D U V H S y w A := by
  rcases c with h|⟨o,⟨_,d⟩,r⟩
  · exact .inl h
  exact .inr ⟨o,⟨_,(cp _ yt _ _).mpr d⟩,fun _ =>
    (r _).trans ⟨ctx.same_pair cp,ctx.same_pair cp.back⟩⟩

end LimitProjection

theoremₛ PanelLimit.unique (ctx : PanelLimit Z D N U V H L θ R E)
    (other : PanelLimit Z D N U V H L θ S F) : Copies_d θ E F := by
  have cp := ctx.same_rows ctx.cols other.cols
  intro y yt w A
  constructor
  · intro t
    obtain ⟨_,_,c⟩ := ctx.cell yt
    have d := ctx.same_registry cp.back yt (other.table.2 _ yt _ _ t)
    obtain ⟨rfl,rfl⟩ := ctx.same_generated yt d (ctx.table.2 _ yt _ _ c)
    exact c
  intro t
  obtain ⟨_,_,c⟩ := other.cell yt
  have d := ctx.same_registry cp yt (ctx.table.2 _ yt _ _ t)
  obtain ⟨rfl,rfl⟩ := other.same_generated yt d (other.table.2 _ yt _ _ c)
  exact c

end InfinitaryCombinatorics.Jensen.MorassTwo
