import MorassTwoReducedEnd

/-! # Small exact lifts in the object language

The smallness hypotheses concern the given part of the two tables.
The new lower widths and the last upper family are conclusions.
The version over a prescribed extension takes its widths as input.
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


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallStart_d / morassTwoSmallStart_m (κ D N U V H L θ) in M using I :=
  ⟪ProjectionAt_d(D,N,U,V,H,L,θ) ∧ ResetsAt_d(V,H) ∧ H ∈ κ ∧ θ ∈ κ ∧
    NarrowLevels_d(D,N,κ) ∧ ∀ j ∈ H, Light_d(κ,U,j)⟫

set_predicate SmallEnd_d / morassTwoSmallEnd_m (κ F U V H θ J G A T) in M using I :=
  ⟪ProjectedEnd_d(F,U,V,A,H,θ,J,G,T) ∧ ReducedEnd_d(F,U,H,T) ∧ Tower_d(κ,F,J,T,G,H,θ)⟫

set_predicate SmallLift_d / morassTwoSmallLift_m (κ D U V H θ J G R E A F T) in M using I :=
  ⟪InducedLimit_d(D,U,V,H,θ,R,E,A) ∧ DirectLower_d(E,θ,F) ∧
    SmallEnd_d(κ,F,U,V,H,θ,J,G,A,T)⟫

set_predicate SmallLiftLaw_d / morassTwoSmallLiftLaw_m () in M using I :=
  ⟪∀ ω κ D N U V H L θ J G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → SmallStart_d(κ,D,N,U,V,H,L,θ) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    ((∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ AllMin_d(D,U,V,H,θ)) ∧
    (BoundedOmega_d(ω,H) → ∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ∧
    ∀ R E A F, InducedLimit_d(D,U,V,H,θ,R,E,A) → Diagram_d(F,J) → Copies_d(θ,E,F) →
      NarrowLevels_d(F,J,κ) → ∃ T, SmallEnd_d(κ,F,U,V,H,θ,J,G,A,T)⟫

end

def smallLiftLaw : Sentence :=
  ⟨morassTwoSmallLiftLaw_m,morassTwoSmallLiftLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
