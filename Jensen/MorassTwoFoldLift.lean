import MorassTwoFoldLaw

/-! # A projected lift with the horizontal registry in place

The upper registry has one possible jump value, the first new coordinate.
The lower guide controls only the corresponding cofinal horizontal chain.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FoldLift_d / morassTwoFoldLift_m () in M using I :=
  ⟪∀ ω κ D N U V H L θ C G W p J S R Y X B,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    SmallStart_d(κ,D,N,U,V,H,L,θ) → Formula.satisfies_isSuccessor_iff(C,N) →
    Formula.satisfies_isSuccessor_iff(G,θ) → Formula.satisfies_isSuccessor_iff(W,H) →
    LimitArrows_d(V,H,Y,X,B) → OneJumpValue_d(B,N) → Ancestors_d(V,H,N,p) →
    FoldRows_d(D,U,H,p,N,J,S,R) → RowBounds_d(D,S,R) →
    ((∃ α A, OrderGuide_d(D,S,R,α,A)) ↔ ∃ Q E A F T K,
      SmallLift_d(κ,D,U,V,H,θ,G,W,Q,E,A,F,T) ∧ LinkedRow_d(κ,D,U,p,N,J,S,R,C,F,Q,K))⟫

def foldLift : Sentence := ⟨morassTwoFoldLift_m,morassTwoFoldLift_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
