import MorassTwoPairNext
import MorassTwoPairChoice
import MorassTwoPairTotal

/-! # Object statement for simultaneous continuous realization

Both diagrams may start with any small ordinal. The first clause
provides an initial pair. The second constructs the sequence and
its common tables above any prescribed valid initial pair.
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
set_predicate PairLaw_d / morassTwoPairLaw_m () in M using I :=
  ⟪∀ ω κ Γ B C, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    OrdinalPlan_d(κ,Γ,B) → OrdinalPlan_d(κ,Γ,C) →
    (∃ a, InitialPair_d(κ,B,C,Γ,a)) ∧
    ∀ a, InitialPair_d(κ,B,C,Γ,a) → ∃ P E T,
      PairSequence_d(κ,B,C,a,Γ,P) ∧ PairTable_d(κ,Γ,B,C,P,E,T)⟫

def pairLaw : Sentence := ⟨morassTwoPairLaw_m,morassTwoPairLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
