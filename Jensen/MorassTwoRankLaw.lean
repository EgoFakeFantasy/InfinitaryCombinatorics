import MorassTwoCollectRanks

/-! # Object-language forms of the individual rank criterion

The equivalence is with a large atlas *on an induced limit*. Only the
implication to a complete system is asserted. The sentence rankGoal
asserts the outstanding existence of arbitrarily high positions.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate RankConclusion_d / morassTwoRankConclusion_m (κ θ μ) in M using I :=
  ⟪(UnboundedRanks_d(κ,θ,μ) ↔ ∃ Q, Simultaneous_d(κ,θ,Q)) ∧
    (UnboundedRanks_d(κ,θ,μ) → ExistsTwo_d(κ,θ,μ))⟫

set_predicate RankLaw_d / morassTwoRankLaw_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    SmallPower_d(κ,θ) → RankConclusion_d(κ,θ,μ)⟫

set_predicate RankCriterion_d / morassTwoRankCriterion_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    RankConclusion_d(κ,θ,μ)⟫

set_predicate RankGoal_d / morassTwoRankGoal_m () in M using I :=
  ⟪∀ ω κ θ μ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) → hartogs_sat_l(μ,θ) →
    UnboundedRanks_d(κ,θ,μ)⟫

end

def rankLaw : Sentence := ⟨morassTwoRankLaw_m,morassTwoRankLaw_m_freeClosed⟩

def rankCriterion : Sentence := ⟨morassTwoRankCriterion_m,morassTwoRankCriterion_m_freeClosed⟩

def rankGoal : Sentence := ⟨morassTwoRankGoal_m,morassTwoRankGoal_m_freeClosed⟩

theoremₛ rankGoal_iff (Z : M.Models ZF) :
    M.SatisfiesSentence rankGoal ↔ ∀ ω κ θ μ, M.IsOmega ω → M.mem ω κ →
      M.IsRegularCardinal (pairs Z) κ → M.IsHartogsNumber (pairs Z) θ κ →
      M.IsHartogsNumber (pairs Z) μ θ → UnboundedRanks_d (pairs Z) κ θ μ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := morassTwoRankGoal_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
