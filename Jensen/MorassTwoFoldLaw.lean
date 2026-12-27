import MorassTwoFoldLimit

/-! # The chain comparison and the actual row in ZF

No well-order assumption is imposed on paths when comparing the two
orders. For identification of the whole incoming family the horizontal
chain has to satisfy the row bound.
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

set_predicate FoldLaw_d / morassTwoFoldLaw_m () in M :=
  ⟪∀ D N U V H L θ p J S R, ProjectionAt_d(D,N,U,V,H,L,θ) →
    Ancestors_d(V,H,N,p) → FoldRows_d(D,U,H,p,N,J,S,R) →
    (ColumnMin_d(D,U,p) ↔ CarrierMin_d(D,N,S,R)) ∧
    (ColumnMin_d(D,U,p) ↔ ∃ α G, OrderGuide_d(D,S,R,α,G)) ∧
    ∀ C Q E A F G κ, RowBounds_d(D,S,R) → Formula.satisfies_isSuccessor_iff(C,N) →
      InducedLimit_d(D,U,V,H,θ,Q,E,A) → Formula.satisfies_isOrdinal_iff(G) →
      Diagram_d(F,G) → θ ∈ G → Copies_d(θ,E,F) → NarrowLevels_d(F,G,κ) →
        ∃ K, LinkedRow_d(κ,D,U,p,N,J,S,R,C,F,Q,K)⟫

def foldLaw : Sentence := ⟨morassTwoFoldLaw_m,morassTwoFoldLaw_m_freeClosed⟩

theoremₛ foldLaw_models (Z : M.Models ZF) : M.SatisfiesSentence foldLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoFoldLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ p J S R t a r
  have ctx := (projectionAt_iff Z).mp t
  have chain : Fold Z D N U V H p J S R := ⟨ctx.along a,r⟩
  exact ⟨chain.minimum_iff,chain.guide_iff,
    fun _ _ _ _ _ _ _ b bn h o d => ctx.linked a r b bn h ⟨o,d⟩⟩

theoremₛ foldLaw_derives : Derives ZF foldLaw :=
  of_models .extensionality fun _ => foldLaw_models

theoremₛ foldLaw_in_L_derives : Derives ZF (inL foldLaw) :=
  in_L _ fun _ h => foldLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
