import MorassTwoAnchorClosure

/-! # A prescribed ordinal inside the gaps of one horizontal map

The terminal row and the two marks are produced by the same
ordinal diagram. Every input to the lower mark lands at a gap
of the distinguished horizontal map. The converse uses the width
of that very tower.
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

set_predicate AnchorTop_d / morassTwoAnchorTop_m (κ θ γ F V ξ g q d) in M using I :=
  ⟪PairTop_d(κ,θ,γ,γ,F,V,ξ,g,q) ∧ Leg_d(F,κ,ξ,d) ∧ Product_d(g,d,q) ∧ MarkGaps_d(g,d)⟫

set_predicate AnchoredDiagram_d / morassTwoAnchoredDiagram_m (κ θ B F V ξ g q d) in M using I :=
  ⟪∃ a r P E T R, PairSequence_d(κ,B,B,a,κ,P) ∧ PairTable_d(κ,κ,B,B,P,E,T) ∧
    AnchorSites_d(B,a,r,P) ∧ PairCap_d(κ,θ,B,B,P,E,T,F,V,ξ,g,q) ∧
    FinalRungs_d(κ,B,B,P,F,V,ξ,g,q,R) ∧ AnchorPath_d(B,P,F,V,κ,ξ,g,q,d)⟫

set_predicate AnchorLaw_d / morassTwoAnchorLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    (∀ γ Γ B, TerminalPlan_d(κ,θ,γ,Γ,B) →
      ∃ F V ξ g q d, AnchoredDiagram_d(κ,θ,B,F,V,ξ,g,q,d)) ∧
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
      (γ ∈ θ ↔ ∃ F V ξ g q d, AnchorTop_d(κ,θ,γ,F,V,ξ,g,q,d))⟫

end

def anchorLaw : Sentence := ⟨morassTwoAnchorLaw_m,morassTwoAnchorLaw_m_freeClosed⟩

theoremₛ AnchoredDiagram_d.top (h : AnchoredDiagram_d (pairs Z) κ θ B F V ξ g q d)
    (plan : TerminalPlan_d κ θ γ Γ B) : AnchorTop_d (pairs Z) κ θ γ F V ξ g q d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cap,_,leg,mul,gaps,_⟩ := h
  exact ⟨cap.top plan plan,leg,mul,gaps⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
