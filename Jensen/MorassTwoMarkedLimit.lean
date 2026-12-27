import MorassTwoFinalComparison

/-! # Completing a chain of entrance maps

The comparison arrows between old marks need not be part of the input.
They can be recovered while a label is pending. At the terminal row there
need no longer be a pending label.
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

set_predicate GrowingLimit_d / morassTwoGrowingLimit_m (F θ i X Q t) in M :=
  ⟪Map_d(F,i,θ,t) ∧ Within_d(X,t) ∧ GapUnion_d(Q,t) ∧
    ∀ a s, rd_entry0_sat_l(a,s,Q) → ∃ f, GrowingMap_d(F,i,X,a,θ,s,t,f)⟫

theoremₛ ProgressChain.limit (ctx : ProgressChain Z D θ i X Q) (base : Base Z ω κ)
    (tk : M.mem θ κ) (width : NarrowLevels_d D θ κ) (jt : M.SuccessorOf J θ) :
    ∃ F t, LowerFront_d κ D θ F J ∧ GrowingLimit_d F θ i X Q t := by
  obtain ⟨_,_,c⟩ := ctx.comparisons
  obtain ⟨F,U,d⟩ := c.transport.realize base tk width c.freeze c.row_bounds jt
  have a : Assembled Z D θ i X Q _ _ F J U := ⟨c,d.completed c.transport⟩
  obtain ⟨t,m,h⟩ := a.common
  refine ⟨F,t,d.1,m,a.within m h,a.union_iff m h,?_⟩
  intro b s p
  obtain ⟨f,u⟩ := a.at_row p
  exact ⟨f,growingMap_iff.mpr (a.final_comparison m h p u)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
