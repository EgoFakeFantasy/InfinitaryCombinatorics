import MorassTwoChargedIntervals
import MorassTwoPanelLaw
import MorassTwoSmallLiftLaw

/-! # Building the two limits from late interval comparisons

The induced diagram and its atlas need only ZF. A small tower
extension additionally uses the size assumptions and choice. Neither
construction assumes boundedness of countable sets in the stage index.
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

set_predicate RowIntervalLaw_d / morassTwoRowIntervalLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) → RowIntervals_d(D,U,V,H,θ) →
    ∃ R E A, InducedLimit_d(D,U,V,H,θ,R,E,A)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate IntervalLiftLaw_d / morassTwoIntervalLiftLaw_m () in M using I :=
  ⟪∀ ω κ D N U V H L θ J G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → SmallStart_d(κ,D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) → RowIntervals_d(D,U,V,H,θ) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    ∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)⟫

def rowIntervalLaw : Sentence := ⟨morassTwoRowIntervalLaw_m,morassTwoRowIntervalLaw_m_freeClosed⟩

def intervalLiftLaw : Sentence := ⟨morassTwoIntervalLiftLaw_m,morassTwoIntervalLiftLaw_m_freeClosed⟩

theoremₛ LimitProjection.from_intervals (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (test : RowIntervals_d D U V H θ) :
    ∃ R E A, InducedLimit_d D U V H θ R E A :=
  ctx.induce_iff.mpr (ctx.all_intervals ln test)

theoremₛ rowIntervalLaw_models (Z : M.Models ZF) : M.SatisfiesSentence rowIntervalLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRowIntervalLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ h
  exact ((projectionAt_iff Z).mp h).from_intervals

theoremₛ rowIntervalLaw_derives : Derives ZF rowIntervalLaw :=
  of_models .extensionality fun _ => rowIntervalLaw_models

theoremₛ rowIntervalLaw_in_L_derives : Derives ZF (inL rowIntervalLaw) :=
  in_L _ fun _ h => rowIntervalLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
