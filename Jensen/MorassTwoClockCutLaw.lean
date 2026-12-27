import MorassTwoClockProfile

/-! # Transferring late gaps to all intermediate limit levels

The existence statement quantifies over the tower first and
over the next plan second. The transfer statement applies to
every clock for that plan, without any additional choices of
physical levels or any change in the given horizontal maps.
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

set_predicate ClockRefinement_d / morassTwoClockRefinement_m (C κ F ξ d q p) in M using I :=
  ⟪ClockTraces_d(C,κ,F,ξ,q,p) ∧ ∃ S, EndpointProfiles_d(C,κ,F,ξ,d,q,p,S)⟫

set_predicate ClockCutLaw_d / morassTwoClockCutLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ γ, Formula.satisfies_isOrdinal_iff(γ) →
      ((∀ F V ξ g q d Γ C p, LateTop_d(κ,θ,γ,F,V,ξ,g,q,d) →
          TerminalPlan_d(κ,θ,γ,Γ,C) → SlotClock_d(C,κ,F,ξ,q,p) →
          ClockRefinement_d(C,κ,F,ξ,d,q,p)) ∧
        (γ ∈ θ ↔ ∃ F V ξ g q d, LateTop_d(κ,θ,γ,F,V,ξ,g,q,d) ∧
          ∀ Γ C, TerminalPlan_d(κ,θ,γ,Γ,C) →
          ∃ p t R, TimedPlan_d(C,κ,γ,F,ξ,d,q,p,t,R) ∧ ClockRefinement_d(C,κ,F,ξ,d,q,p)))⟫

end

def clockCutLaw : Sentence := ⟨morassTwoClockCutLaw_m,morassTwoClockCutLaw_m_freeClosed⟩

theoremₛ LateTop_d.refine_clock (h : LateTop_d (pairs Z) κ θ γ F V ξ g q d)
    (ot : M.IsOrdinal θ) (plan : TerminalPlan_d κ θ γ Γ C)
    (clock : SlotClock_d C κ F ξ q p) : ClockRefinement_d (pairs Z) C κ F ξ d q p := by
  obtain ⟨⟨_,ctx⟩,hits⟩ := h.timing ot
  have endpoints : ClockEndpoints Z κ θ γ Γ C F _ ξ d g q p :=
    ⟨ctx,plan,h.1.2.1,h.1.1.1.2.2,h.1.2.2.1,clock⟩
  obtain ⟨_,tab⟩ := endpoints.table
  exact ⟨clock.traces ctx (plan.2.2.1.1.mem plan.1.predecessor_mem),_,endpoints.profiles tab hits⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
