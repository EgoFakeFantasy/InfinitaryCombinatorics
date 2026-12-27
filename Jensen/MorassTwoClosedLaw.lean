import MorassTwoClosedMarks
import MorassTwoWindowLaw

/-! # Object assertion for the two simultaneous terminal pullbacks

The two coverage conditions ensure that every desired terminal
label has an earlier occurrence. At any earlier site there is one
upper comparison witnessing the two squares at once.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TwinLimitLaw_d / morassTwoTwinLimitLaw_m () in M using I :=
  ⟪∀ ω κ D N U H J P Q A B δ γ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,N,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → TwinMarked_d(D,N,U,H,J,P,Q,A,B,δ,γ) →
    MarksOnto_d(P,A,δ) → MarksOnto_d(Q,B,γ) →
      ∃ F T ξ g h, TwinLimit_d(κ,D,N,U,H,P,Q,A,B,δ,γ,F,T,ξ,g,h)⟫

def twinLimitLaw : Sentence :=
  ⟨morassTwoTwinLimitLaw_m,morassTwoTwinLimitLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
