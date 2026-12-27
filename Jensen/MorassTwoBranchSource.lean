import MorassTwoBeforeBranch

/-! # First differences in a right move

Below the entrance every input is fixed. On the tail the larger
horizontal value leaves a gap, so the interval reflection theorem
finds the missing input. No condition on the entrance map is needed.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ fixed_hit (q : SquareLeg_d D a m i j u v f g)
    (fix : FixedBelow_d D c m) (ic : M.mem i c) (lab : Label_d D u t) :
    DifferenceHit_d D m i t := by
  obtain rfl := ctx.em.level_eq (.inr (ctx.old q)) (fix.1 _ ic) q.2.2.1
  exact ⟨_,lab,fix.2.1 _ ic _ lab⟩

theoremₛ right_differences (right : Right_d D a b c m) : TracksDifference_d D a m := by
  intro j _ i u v f g e r t p₀ p₁ first
  have vn := ctx.target p₀.1 p₀.2.2.2.1
  have g₀ := ctx.image p₀
  have g₁ := ctx.image p₁
  obtain ⟨_,_,ty,_⟩ := first.1
  have lab := (ctx.low.bounds vn g₀ ty).1
  have cases : Le_d c i ∨ M.mem i c := by
    rcases (ctx.low.ord.mem ctx.src).compare_eq_l Z.1 right.1 (ctx.old p₀) with eq|h|h
    · exact .inl (.inl eq)
    · exact .inl (.inr h)
    exact .inr h
  rcases cases.symm with ic|ci
  · exact ctx.fixed_hit p₀ right.2.1 ic lab
  have un := ctx.low.down vn g₀.1
  obtain ⟨_,_,cu⟩ := ctx.low.cell un
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  rcases first.gap Z (ctx.low.arrow vn cu cv g₀) (ctx.low.arrow vn cu cv g₁)
      (ctx.low.row un cu).1 (ctx.low.row vn cv).1 with gap|gap
  · obtain ⟨_,l,p,_⟩ := ctx.reflect_tail p₀ right.2.2.1 ci gap
    exact ⟨_,l,p⟩
  obtain ⟨_,l,p,_⟩ := ctx.reflect_tail p₁ right.2.2.1 ci gap
  exact ⟨_,l,p⟩

end GapFrame

end InfinitaryCombinatorics.Jensen.MorassTwo
