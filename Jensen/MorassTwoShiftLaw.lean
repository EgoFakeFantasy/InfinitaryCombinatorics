import MorassTwoShiftRows

/-! # The horizontal criterion for one moving level

The input gives only pairwise shifts in the old upper diagram.
Both the projected terminal row and the horizontal transport are
outputs. A guide tests the lift itself. A horizontal image bound
additionally identifies its entire new row.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ShiftTest_d / morassTwoShiftTest_m (κ D N U H J P L V θ X K p S R) in M using I :=
  ⟪ShiftFront_d(κ,D,N,U,H,J,P,L,V,θ,X,K,p) ∧ ShiftTable_d(D,N,U,P,S,R) ∧
    FoldRows_d(D,U,H,p,N,J,S,R) ∧
    ∀ G, Formula.satisfies_isSuccessor_iff(G,θ) →
      ((∃ α B, OrderGuide_d(D,S,R,α,B)) ↔ ∃ Q E A F T,
        SmallLift_d(κ,D,U,V,H,θ,G,L,Q,E,A,F,T) ∧
        ∀ C, Formula.satisfies_isSuccessor_iff(C,N) → RowBounds_d(D,S,R) →
          ∃ W, LinkedRow_d(κ,D,U,p,N,J,S,R,C,F,Q,W))⟫

set_predicate ShiftLaw_d / morassTwoShiftLaw_m () in M using I :=
  ⟪∀ ω κ D N U H J P L, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,N,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → Shift_d(U,H,N,J,P) →
    Formula.satisfies_isSuccessor_iff(L,H) →
      ∃ V θ X K p S R, ShiftTest_d(κ,D,N,U,H,J,P,L,V,θ,X,K,p,S,R)⟫

end

def shiftLaw : Sentence := ⟨morassTwoShiftLaw_m,morassTwoShiftLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
