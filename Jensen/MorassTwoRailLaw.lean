import MorassTwoFinalRungs

/-! # Horizontal continuity on paired towers

The transport and history laws require only ZF once the tower is given.
ZFC supplies the two cones and simultaneously realizes the complete
horizontal fibre.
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

set_predicate RailLaw_d / morassTwoRailLaw_m () in M using I :=
  ⟪(∀ κ Γ B C a P F V, Formula.satisfies_isOrdinal_iff(κ) →
      OrdinalPlan_d(κ,Γ,B) → OrdinalPlan_d(κ,Γ,C) →
      PairSequence_d(κ,B,C,a,Γ,P) → PairTable_d(κ,Γ,B,C,P,F,V) → PairRungs_d(B,C,P,F,V)) ∧
    ∀ κ θ δ γ Γ Λ B C a P E T F V ξ g q, Formula.satisfies_isOrdinal_iff(θ) →
      Formula.satisfies_isLimitOrdinal_iff(κ) →
      TerminalPlan_d(κ,θ,δ,Γ,B) → TerminalPlan_d(κ,θ,γ,Λ,C) →
      PairSequence_d(κ,B,C,a,κ,P) → PairCap_d(κ,θ,B,C,P,E,T,F,V,ξ,g,q) →
      ∃ R, FinalRungs_d(κ,B,C,P,F,V,ξ,g,q,R)⟫

set_predicate HorizontalLimitLaw_d / morassTwoHorizontalLimitLaw_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∀ δ γ Γ Λ B C, TerminalPlan_d(κ,θ,δ,Γ,B) → TerminalPlan_d(κ,θ,γ,Λ,C) →
    ∃ a P E T F V ξ g q R, PairSequence_d(κ,B,C,a,κ,P) ∧ PairTable_d(κ,κ,B,C,P,E,T) ∧
      PairCap_d(κ,θ,B,C,P,E,T,F,V,ξ,g,q) ∧ FinalRungs_d(κ,B,C,P,F,V,ξ,g,q,R)⟫

end

def railLaw : Sentence := ⟨morassTwoRailLaw_m,morassTwoRailLaw_m_freeClosed⟩

def horizontalLimitLaw : Sentence :=
  ⟨morassTwoHorizontalLimitLaw_m,morassTwoHorizontalLimitLaw_m_freeClosed⟩

theoremₛ PairTable_d.rungs (tab : PairTable_d (pairs Z) κ Γ B C P F V)
    (ok : M.IsOrdinal κ) (one : OrdinalPlan_d κ Γ B) (two : OrdinalPlan_d κ Γ C)
    (run : PairRun Z κ B C P Γ) : PairRungs_d B C P F V := by
  have up : UpperDiagram Z F κ V κ :=
    ⟨⟨ok,tab.1.1⟩,ok,tab.1.2.2.1,tab.1.2.2.2.2.1.1⟩
  exact run.rungs one two up tab.2.1 fun _ _ _ _ _ _ _ _ s => (run.state s).1.1.1.small ok

theoremₛ railLaw_models (Z : M.Models ZF) : M.SatisfiesSentence railLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRailLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  constructor
  · intro _ _ _ _ _ _ _ _ ok one two seq tab
    exact tab.rungs ok one two seq.run
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ot lim one two seq cap
  exact cap.rungs ot lim one two seq.run

theoremₛ railLaw_derives : Derives ZF railLaw :=
  of_models .extensionality fun _ => railLaw_models

theoremₛ railLaw_in_L_derives : Derives ZF (inL railLaw) :=
  in_L _ fun _ h => railLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
