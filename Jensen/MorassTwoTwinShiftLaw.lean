import MorassTwoTwinFront
import MorassTwoShiftLaw

/-! # A two-column criterion for lifting a prescribed projected limit

Only the upper column still needs its vertical minimum test. The lower
column is tested by a guide on the horizontal maps, and its order is
identified inside any lift with row bounds.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate TwinTest_d / morassTwoTwinTest_m
    (κ D N U H J P Q L V θ ξ X K p q S R) in M using I :=
  ⟪TwinFront_d(κ,D,N,U,H,J,P,Q,L,V,θ,ξ,X,K,p,q) ∧ ShiftTable_d(D,N,U,P,S,R) ∧
    FoldRows_d(D,U,H,p,N,J,S,R) ∧
    (AllMin_d(D,U,V,H,θ) ↔ ColumnMin_d(D,U,p) ∧ ColumnMin_d(D,U,q)) ∧
    ∀ G, Formula.satisfies_isSuccessor_iff(G,θ) →
      (((∃ α B, OrderGuide_d(D,S,R,α,B)) ∧ ColumnMin_d(D,U,q)) ↔ ∃ Y E A F T,
        SmallLift_d(κ,D,U,V,H,θ,G,L,Y,E,A,F,T) ∧
        ∀ C, Formula.satisfies_isSuccessor_iff(C,N) → RowBounds_d(D,S,R) →
          ∃ W, LinkedRow_d(κ,D,U,p,N,J,S,R,C,F,Y,W))⟫

set_predicate TwinShiftLaw_d / morassTwoTwinShiftLaw_m () in M using I :=
  ⟪∀ ω κ D N U H J P Q L, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,N,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → TwinShift_d(U,H,N,J,P,Q) →
    Formula.satisfies_isSuccessor_iff(L,H) →
      ∃ V θ ξ X K p q S R, TwinTest_d(κ,D,N,U,H,J,P,Q,L,V,θ,ξ,X,K,p,q,S,R)⟫

end

def twinShiftLaw : Sentence := ⟨morassTwoTwinShiftLaw_m,morassTwoTwinShiftLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
