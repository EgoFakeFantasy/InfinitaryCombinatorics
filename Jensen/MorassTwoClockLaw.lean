import MorassTwoClockDiagram

/-! # A fixed tower realizing every terminal plan of a given length

The chosen tower, its upper and lower levels, and the horizontal
arrow are fixed before the new plan is supplied. Its schedule and
table may depend on that plan.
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

set_predicate ClockFamily_d / morassTwoClockFamily_m (κ θ γ F ξ d q) in M :=
  ⟪StemFamily_d(F,κ,ξ,d) ∧ ∀ Γ C, TerminalPlan_d(κ,θ,γ,Γ,C) →
    ∃ p t R, TimedPlan_d(C,κ,γ,F,ξ,d,q,p,t,R)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ClockTower_d / morassTwoClockTower_m (κ θ γ F V ξ g q d) in M using I :=
  ⟪LateTop_d(κ,θ,γ,F,V,ξ,g,q,d) ∧ ClockFamily_d(κ,θ,γ,F,ξ,d,q)⟫

set_predicate ClockLaw_d / morassTwoClockLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
      ((∀ F V ξ g q d, LateTop_d(κ,θ,γ,F,V,ξ,g,q,d) → ClockFamily_d(κ,θ,γ,F,ξ,d,q)) ∧
        (γ ∈ θ ↔ ∃ F V ξ g q d, ClockTower_d(κ,θ,γ,F,V,ξ,g,q,d)))⟫

end

def clockLaw : Sentence := ⟨morassTwoClockLaw_m,morassTwoClockLaw_m_freeClosed⟩

theoremₛ LateTop_d.family (h : LateTop_d (pairs Z) κ θ γ F V ξ g q d)
    (base : Base Z ω κ) (ot : M.IsOrdinal θ) (og : M.IsOrdinal γ) :
    ClockFamily_d κ θ γ F ξ d q := by
  obtain ⟨⟨_,ctx⟩,hits⟩ := h.timing ot
  have leg := h.1.2.1
  exact ⟨stem_family ctx.st ctx.ξn leg,fun _ _ => ctx.realize base og leg hits⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
