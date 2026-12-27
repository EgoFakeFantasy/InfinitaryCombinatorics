import MorassTwoMarkedLimit

/-! # One step and one proper limit for prescribed gaps

The successor clause adds the least missing label. At a proper limit of
partial solutions the new entrance realizes their union, with the upper
panels chosen independently of the chain.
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
set_predicate GrowingLaw_d / morassTwoGrowingLaw_m () in M using I :=
  ⟪∀ ω κ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    (∀ D N U H j a i X s L, Tower_d(κ,D,N,U,H,j,a) → Map_d(D,i,a,s) →
      EntranceLabels_d(D,i,X) → Within_d(X,s) → (∃ x, Pending_d(X,s,x)) →
      TwoLevels_d(a) → Formula.satisfies_isSuccessor_iff(L,H) →
      ∃ E K T b t f, Tower_d(κ,E,K,T,L,H,b) ∧ Keeps_d(D,U,j,E,T) ∧
        BottomMove_d(T,j,H) ∧ Within_d(X,t) ∧ GrowingMap_d(E,i,X,a,b,s,t,f)) ∧
    ∀ D θ U H J G, OpenTower_d(κ,D,θ,U,H) → Rooted_d(U,H) →
      BottomMoves_d(U,H) → Formula.satisfies_isSuccessor_iff(J,θ) →
      Formula.satisfies_isSuccessor_iff(G,H) →
      ∃ V R E A, CommonPanels_d(D,θ,U,H,G,V,R,E,A) ∧ ∀ i X Q,
        PendingRows_d(D,θ,i,X,Q) → ∃ F T t, GrowingLimit_d(F,θ,i,X,Q,t) ∧
          FrontCompletion_d(κ,D,θ,U,H,F,J,T,G,V,A)⟫

def growingLaw : Sentence := ⟨morassTwoGrowingLaw_m,morassTwoGrowingLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
