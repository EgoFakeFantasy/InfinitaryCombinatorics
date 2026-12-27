import MorassTwoIncidenceCode

/-! # Recovering the proper incidence relations

A horizontal edge needs four slots. The two unused coordinates are
filled by the corresponding row numbers. The recovered statements
range over all legal inputs, since proper rows are narrow on both
sides of the projection.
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

namespace Tags
variable (idx : Tags Z κ J r s t)
variable (code : IncidenceCode_d κ J r s t D U V C)
variable (other : IncidenceCode_d κ J r s t D' U' V' C)
include idx code other

theoremₛ rectangle (ctx : AtTop Z κ θ D U V L) (jk : M.mem j κ)
    (rect : Rect_d V i a u j b v) : Rect_d V' i a u j b v := by
  have ik := ctx.ord.transitive _ jk _ rect.left.lt
  have jl := ctx.top.down ctx.hl jk
  obtain ⟨a₀,b₀⟩ := ctx.top.pts jl rect.left
  obtain ⟨u₀,v₀⟩ := ctx.top.pts jl rect.right
  have f := idx.fact code other idx.first ik (ctx.early_level ik a₀) (ctx.early_level ik u₀)
    jk (ctx.early_level jk b₀) (ctx.early_level jk v₀) (.inl ⟨rfl,rect⟩)
  rcases f with ⟨_,h⟩|⟨eq,_⟩|⟨eq,_⟩
  · exact h
  · exact (idx.rs eq).elim
  exact (idx.rt eq).elim

theoremₛ edge (ctx : AtTop Z κ θ D U V L) (jk : M.mem j κ)
    (e : Edge_d D i a j b) : Edge_d D' i a j b := by
  have ik := ctx.ord.transitive _ jk _ e.lt
  obtain ⟨a₀,b₀⟩ := ctx.low.pts jk e
  have f := idx.fact code other idx.second ik (ctx.early_label ik a₀) ik
    jk (ctx.early_label jk b₀) jk (.inr (.inl ⟨rfl,e⟩))
  rcases f with ⟨eq,_⟩|⟨_,h⟩|⟨eq,_⟩
  · exact (idx.rs eq.symm).elim
  · exact h
  exact (idx.st eq).elim

theoremₛ action (ik : M.mem i κ) (ak : M.mem a κ) (uk : M.mem u κ)
    (jk : M.mem j κ) (bk : M.mem b κ) (vk : M.mem v κ)
    (move : LaterMark_d U i a u j b v) : LaterMark_d U' i a u j b v := by
  have f := idx.fact code other idx.third ik ak uk jk bk vk (.inr (.inr ⟨rfl,move⟩))
  rcases f with ⟨eq,_⟩|⟨eq,_⟩|⟨_,h⟩
  · exact (idx.rt eq.symm).elim
  · exact (idx.st eq.symm).elim
  exact h

theoremₛ match_steps (src : AtTop Z κ θ D U V L) (dst : AtTop Z κ θ D' U' V' L') :
    SharedSteps Z κ θ D U V L D' U' V' L' :=
  ⟨src,dst,
    fun _ jk _ _ _ _ _ => ⟨idx.rectangle code other src jk,idx.rectangle other code dst jk⟩,
    fun jk => ⟨idx.edge code other src jk,idx.edge other code dst jk⟩,
    fun ik ak uk jk bk vk => ⟨idx.action code other ik ak uk jk bk vk,
      idx.action other code ik ak uk jk bk vk⟩⟩

end Tags

end InfinitaryCombinatorics.Jensen.MorassTwo
