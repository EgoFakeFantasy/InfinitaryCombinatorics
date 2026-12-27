import MorassTwoGapOrder
import MorassTwoLimitBindings

/-! # Ordinal labels on moving marks

Only the points where a leg jumps must be named. The table may acquire new labels
at any stage. An old label keeps its order and follows its physical image.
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

set_predicate OrderGuide_d / morassTwoOrderGuide_m (D S R α G) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧
    (∀ i ∈ S, ∀ z x, Cell_d(G,i,z,x) → z ∈ α ∧ Pt_d(D,i,x)) ∧
    (∀ i ∈ S, ∀ z x l y, Cell_d(G,i,z,x) → Cell_d(G,i,l,y) → (z ∈ l ↔ x ∈ y)) ∧
    (∀ i ∈ S, ∀ j ∈ S, ∀ f, Map_d(R,i,j,f) → ∀ z x y,
      Cell_d(G,i,z,x) → rd_entry0_sat_l(x,y,f) → Cell_d(G,j,z,y)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ f, Map_d(R,i,j,f) → ∀ x, ArrowGap_d(f,x) →
      ∃ z, Cell_d(G,i,z,x)⟫

set_predicate GuideRank_d / morassTwoGuideRank_m (D θ S R G p z) in M :=
  ⟪∃ i x, Rider_d(D,θ,S,R,i,p) ∧ rd_entry0_sat_l(i,x,p) ∧ Cell_d(G,i,z,x)⟫

theoremₛ GapRider_d.rank (h : GapRider_d D θ S R p) (guide : OrderGuide_d D S R α G) :
    ∃ z, M.mem z α ∧ GuideRank_d D θ S R G p z := by
  obtain ⟨i,j,f,x,r,js,m,ix,g⟩ := h
  obtain ⟨z,c⟩ := guide.2.2.2.2 _ r.2.1 _ js _ m _ g
  exact ⟨z,(guide.2.1 _ r.2.1 _ _ c).1,i,x,r,ix,c⟩

theoremₛ OrderGuide_d.later (guide : OrderGuide_d D S R α G)
    (ctx : Transport Z D θ S R) (r : Rider_d D θ S R i p)
    (ix : Rd_entry_d i x p) (c : Cell_d G i z x) (js : M.mem j S) (ij : M.mem i j) :
    ∃ y, Rider_d D θ S R j p ∧ Rd_entry_d j y p ∧ Cell_d G j z y := by
  obtain ⟨_,m⟩ := ctx.pick r.2.1 js ij
  obtain ⟨_,jy⟩ := r.1.get (ctx.sub _ js)
  exact ⟨_,r.later ctx js ij,jy,guide.2.2.2.1 _ r.2.1 _ js _ m _ _ _ c
    (r.2.2 _ js _ _ _ m ix jy)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
