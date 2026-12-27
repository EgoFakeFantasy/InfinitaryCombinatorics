import MorassTwoExposedLaw
import MorassTwoSmallLiftLaw

/-! # Lifting at a sparse limit

The existential conclusion includes the lower diagram, its last row,
and the actual upper extension. The selected terminal maps may have more
than one source.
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
set_predicate ExposureTest_d / morassTwoExposureTest_m () in M using I :=
  ⟪∀ ω κ D N U V H L θ J G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → SmallStart_d(κ,D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    ((∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ ExposedJumps_d(D,U,V,H,θ)) ∧
    (∀ X, GapCover_d(V,H,θ,X) →
      ((∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ SparseMin_d(D,U,V,H,θ,X))) ∧
    ∀ S Q K e p, LimitArrows_d(V,H,S,Q,K) → OneJumpValue_d(K,e) → Ancestors_d(V,H,e,p) →
      ((∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ ColumnMin_d(D,U,p))⟫

def exposureTest : Sentence := ⟨morassTwoExposureTest_m,morassTwoExposureTest_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
