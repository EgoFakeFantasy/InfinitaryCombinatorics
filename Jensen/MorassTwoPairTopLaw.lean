import MorassTwoPairCap

/-! # The joint spectrum at the critical stage

The comparison systems and any earlier tables may be prescribed.
The spectrum forgets the maps only after the common endpoint has
been formed. No condition on the relative sizes of δ and γ is needed.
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
set_predicate PairTopLaw_d / morassTwoPairTopLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    (∀ δ γ, Formula.satisfies_isOrdinal_iff(δ) → Formula.satisfies_isOrdinal_iff(γ) →
      ((δ ∈ θ ∧ γ ∈ θ) ↔ ∃ F V ξ g q, PairTop_d(κ,θ,δ,γ,F,V,ξ,g,q))) ∧
    ∀ δ γ Γ Λ B C, TerminalPlan_d(κ,θ,δ,Γ,B) → TerminalPlan_d(κ,θ,γ,Λ,C) →
      (∃ a P E T F V ξ g q, PairSequence_d(κ,B,C,a,κ,P) ∧ PairTable_d(κ,κ,B,C,P,E,T) ∧
        PairCap_d(κ,θ,B,C,P,E,T,F,V,ξ,g,q)) ∧
      ∀ a P E T, PairSequence_d(κ,B,C,a,κ,P) → PairTable_d(κ,κ,B,C,P,E,T) →
        ∃ F V ξ g q, PairCap_d(κ,θ,B,C,P,E,T,F,V,ξ,g,q)⟫

def pairTopLaw : Sentence := ⟨morassTwoPairTopLaw_m,morassTwoPairTopLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
