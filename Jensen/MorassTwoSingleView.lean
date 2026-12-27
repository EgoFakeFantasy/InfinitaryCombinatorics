import MorassTwoResetBound

/-! # One upper extension for all continuous projections

For a fixed upper table with cofinal resets, continuous targets
have the same widths and ordinary arrows up to and including the
limit. No equality of the unused parts of their set codes is needed.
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

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ same_old (w : Projects_d U W H) (jh : M.mem j H) :
    Map_d V i j f ↔ Map_d W i j f := by
  by_cases ij : M.mem i j
  · obtain ⟨_,_,c⟩ := ctx.up.1.cell (ctx.ord.transitive _ jh _ ij)
    obtain ⟨_,_,d⟩ := ctx.up.1.cell jh
    exact (ctx.view.2.2 _ jh _ ij _ _ _ _ c d f).trans (w.2.2 _ jh _ ij _ _ _ _ c d f).symm
  exact ⟨fun h => (ij h.1).elim,fun h => (ij h.1).elim⟩

theoremₛ same_limit (other : LimitProjection Z D N U W H L' θ)
    (cof : CofinalRows_d U H θ) (moves : BottomMoves_d U H) :
    Map_d V i H f ↔ Map_d W i H f := by
  rw [ctx.old_iff cof moves,other.old_iff cof moves]
  exact ⟨fun ⟨_,l,h⟩ => ⟨_,l,(ctx.same_old other.view l).mp h⟩,
    fun ⟨_,l,h⟩ => ⟨_,l,(ctx.same_old other.view l).mpr h⟩⟩

theoremₛ same_view (other : LimitProjection Z D N U W H L' θ)
    (cof : CofinalRows_d U H θ) (moves : BottomMoves_d U H) (gh : M.SuccessorOf G H)
    (v : Projects_d T V G) : Projects_d T W G := by
  have sub : M.MemberSubset G L' := by
    intro i ig
    rcases pred_cases Z gh ig with rfl|ih
    · exact other.hl
    exact other.top.down other.hl ih
  refine ⟨⟨fun _ m => other.top.cell (sub _ m),fun _ m => other.top.diag.1.2 _ (sub _ m)⟩,?_,?_⟩
  · intro j jg a A c
    obtain ⟨_,d⟩ := v.2.1 _ jg _ _ c
    rcases pred_cases Z gh jg with rfl|jh
    · obtain ⟨_,e⟩ := ctx.last
      obtain ⟨rfl,_⟩ := ctx.top.diag.1.eq ctx.hl d e
      exact other.last
    obtain ⟨_,e⟩ := ctx.cell jh d
    exact other.view.2.1 _ jh _ _ e
  intro j jg i ij a A b B c d f
  have eq : Map_d V i j f ↔ Map_d W i j f := by
    rcases pred_cases Z gh jg with rfl|jh
    · exact ctx.same_limit other cof moves
    exact ctx.same_old other.view jh
  exact eq.symm.trans (v.2.2 _ jg _ ij _ _ _ _ c d f)

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
