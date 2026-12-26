import MorassTwoRealizes

/-! # Exact projection through a limit with cofinal resets

The construction works over every legal choice of lower endpoint.
It also gives the lower direct union when none is specified.
Neither assertion bounds the number of codes in the last row.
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


set_predicate ResetLaw_d / morassTwoResetLaw_m () in M :=
  ⟪∀ D N U V H L θ J G, ProjectionAt_d(D,N,U,V,H,L,θ) → ResetsAt_d(V,H) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    Formula.satisfies_isLimitOrdinal_iff(θ) ∧
    ((∃ R E A F T, ResetLift_d(D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ AllMin_d(D,U,V,H,θ)) ∧
    ∀ R E A F, InducedLimit_d(D,U,V,H,θ,R,E,A) → Diagram_d(F,J) → Copies_d(θ,E,F) →
      ∃ T, ProjectedEnd_d(F,U,V,A,H,θ,J,G,T)⟫

set_predicate BoundedResetLaw_d / morassTwoBoundedResetLaw_m () in M :=
  ⟪∀ ω D N U V H L θ J G, Formula.satisfies_isOmega_iff(ω) → BoundedOmega_d(ω,H) →
    ProjectionAt_d(D,N,U,V,H,L,θ) → ResetsAt_d(V,H) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    ∃ R E A F T, ResetLift_d(D,U,V,H,θ,J,G,R,E,A,F,T)⟫

def resetLaw : Sentence := ⟨morassTwoResetLaw_m,morassTwoResetLaw_m_freeClosed⟩

def boundedResetLaw : Sentence :=
  ⟨morassTwoBoundedResetLaw_m,morassTwoBoundedResetLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
