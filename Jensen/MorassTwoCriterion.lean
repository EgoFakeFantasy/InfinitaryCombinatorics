import MorassTwoLastTable

/-! # Object-language targets for the last-row construction

`fill` keeps the given lower diagram and every old upper cell.
`reduction` and `boundedStatement` retain both Hartogs numbers.
The proofs by interpretation in arbitrary ZFC models are in
`InfinitaryCombinatorics.Constructible.MorassTwoCriterion`.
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

set_predicate Fill_d / morassTwoFill_m () in M using I :=
  ⟪∀ ω κ θ H D U V, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Formula.satisfies_isSuccessor_iff(H,θ) → Diagram_d(D,H) → Proper_d(D,U,V,κ,θ) →
    ∃ T F, Append_d(U,κ,T,θ,F) ∧ Upper_d(κ,θ,D,T)⟫

set_predicate BoundedSystem_d / morassTwoBoundedSystem_m (κ θ μ D) in M using I :=
  ⟪Simplified_d(θ,μ,D) ∧ Low_d(κ,D) ∧ ∃ U V, Proper_d(D,U,V,κ,θ)⟫

set_predicate Reduction_d / morassTwoReduction_m () in M using I :=
  ⟪∀ ω κ θ μ D, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    (BoundedSystem_d(κ,θ,μ,D) ↔ ∃ T, System_d(κ,θ,μ,D,T))⟫

set_predicate BoundedLaw_d / morassTwoBoundedLaw_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ ω ∈ κ) → Formula.satisfies_isRegularCardinal_iff(κ) →
    hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) → ∃ D, BoundedSystem_d(κ,θ,μ,D)⟫

end

def fill : Sentence := ⟨morassTwoFill_m,morassTwoFill_m_freeClosed⟩

def reduction : Sentence := ⟨morassTwoReduction_m,morassTwoReduction_m_freeClosed⟩

def boundedStatement : Sentence := ⟨morassTwoBoundedLaw_m,morassTwoBoundedLaw_m_freeClosed⟩

theoremₛ boundedStatement_iff (Z : M.Models ZF) :
    M.SatisfiesSentence boundedStatement ↔ ∀ ω κ θ μ, M.IsOmega ω →
      M.IsUncountableCardinal (pairs Z) ω κ → M.IsRegularCardinal (pairs Z) κ →
      M.IsHartogsNumber (pairs Z) θ κ → M.IsHartogsNumber (pairs Z) μ θ →
      ∃ D, BoundedSystem_d (pairs Z) κ θ μ D := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoBoundedLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
