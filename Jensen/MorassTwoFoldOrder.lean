import MorassTwoFoldColumn

/-! # The shared order on columns and horizontal paths

Both comparisons reduce to the ordinary order of the two labels at
one common later stage. In particular the matching is one-to-one.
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

namespace Fold
variable (chain : Fold Z D N U V H p J S R)
include chain

theoremₛ comparison (a : LinkedColumn_d D U p N J S R r q)
    (b : LinkedColumn_d D U p N J S R s t) : ColumnLt_d r s ↔ Below_d D q t := by
  obtain ⟨_,_,_,_,kv,kw,h,g,v,w⟩ := chain.common a b
  exact (chain.col.test a.1 b.1 kv kw).trans (h.strict_iff chain.line g v w).symm

theoremₛ same_column (a : LinkedColumn_d D U p N J S R r q)
    (b : LinkedColumn_d D U p N J S R s q) : r = s := by
  obtain ⟨_,_,_,_,kv,kw,h,_,v,w⟩ := chain.common a b
  obtain rfl := h.1.eq v w
  exact a.1.ext Z b.1 kv kw

theoremₛ same_path (a : LinkedColumn_d D U p N J S R r q)
    (b : LinkedColumn_d D U p N J S R r t) : q = t := by
  obtain ⟨_,_,_,_,kv,kw,h,g,v,w⟩ := chain.common a b
  obtain rfl := chain.col.value a.1 kv kw
  exact h.unique chain.line g v w

theoremₛ path_minimum (h : ColumnMin_d D U p) : CarrierMin_d D N S R := by
  rintro A all ⟨q,qa⟩
  obtain ⟨X,cols⟩ := chain.col.column_set
  obtainₛ B, read := ⟪r ∈ X | ∃ t ∈ A, LinkedColumn_d(D,U,p,N,J,S,R,r,t)⟫
  have entry {r t} (ta : M.mem t A) (d : LinkedColumn_d D U p N J S R r t) : M.mem r B :=
    (read _).mpr ⟨(cols _).mpr d.1,t,ta,d⟩
  obtain ⟨_,u⟩ := chain.from_path (all _ qa)
  obtain ⟨r,m,least⟩ := h B (fun _ b => (cols _).mp ((read _).mp b).1) ⟨_,entry qa u⟩
  obtain ⟨_,t,ta,a⟩ := (read r).mp m
  refine ⟨t,ta,?_⟩
  intro v va
  obtain ⟨s,b⟩ := chain.from_path (all _ va)
  rcases chain.col.column_cmp a.1 b.1 with rfl|l|l
  · exact .inl (chain.same_path a b)
  · exact .inr ((chain.comparison a b).mp l)
  exact (least s (entry va b) l).elim

end Fold

end InfinitaryCombinatorics.Jensen.MorassTwo
