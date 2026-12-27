import MorassTwoPersistentMarks
import MorassTwoLateChoice

/-! # The terminal spectrum with late and permanent gaps

The first conclusion works over a supplied terminal plan. The
second forgets the plan and measures exactly the possible lengths
of an increasing list of permanently skipped values.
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

set_predicate LateGapLaw_d / morassTwoLateGapLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    (∀ γ Γ B, TerminalPlan_d(κ,θ,γ,Γ,B) →
      ∃ F V ξ g q d, LateDiagram_d(κ,θ,B,F,V,ξ,g,q,d)) ∧
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
      (γ ∈ θ ↔ ∃ F V ξ g q d, LateTop_d(κ,θ,γ,F,V,ξ,g,q,d))⟫

end

def lateGapLaw : Sentence := ⟨morassTwoLateGapLaw_m,morassTwoLateGapLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
