import MorassTwoForestPast

/-! # The branching realization theorem

The input has only ordinal widths and comparison maps. The theorem
constructs a starting tower for it and allows any specified admissible
start. Every prescribed change is visible in the same two tables.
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
set_predicate ForestLaw_d / morassTwoForestLaw_m () in M using I :=
  ⟪∀ ω κ Γ B, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → ForestPlan_d(κ,Γ,B) →
    (∃ D U i x f, InitialSite_d(κ,B,Γ,D,U,i,x,f)) ∧
    ∀ D U i x f, InitialSite_d(κ,B,Γ,D,U,i,x,f) →
      ∃ P E T, SiteSequence_d(κ,B,D,U,i,x,f,Γ,P) ∧ ForestTable_d(κ,Γ,B,P,E,T)⟫

def forestLaw : Sentence :=
  ⟨morassTwoForestLaw_m,morassTwoForestLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
