import MorassTwoCrownAction

/-! # The spectrum of markings at height κ

The iff only observes an embedded ordinal on the κ row. The construction also
handles arbitrary continuous plans and extends any of their existing site tables.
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
set_predicate CrownLaw_d / morassTwoCrownLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    (∀ δ, Formula.satisfies_isOrdinal_iff(δ) →
      (δ ∈ θ ↔ ∃ F W g, MarkAtKappa_d(κ,θ,δ,F,W,g)) ∧
      (δ ∈ θ → ∃ Γ B, TerminalPlan_d(κ,θ,δ,Γ,B))) ∧
    ∀ δ Γ B, TerminalPlan_d(κ,θ,δ,Γ,B) →
      (∃ P E T J Y L F W g, Crown_d(κ,θ,δ,B,P,E,T,J,Y,L,F,W,g)) ∧
      ∀ D U i x f P E T J Y, SiteSequence_d(κ,B,D,U,i,x,f,κ,P) →
        SiteTable_d(κ,B,P,E,T,J,Y) → ∃ L F W g,
          Crown_d(κ,θ,δ,B,P,E,T,J,Y,L,F,W,g) ∧ SiteRule_d(θ,B,D,U,i,x,f,P,κ,F,W,κ,κ,g)⟫

def crownLaw : Sentence :=
  ⟨morassTwoCrownLaw_m,morassTwoCrownLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
