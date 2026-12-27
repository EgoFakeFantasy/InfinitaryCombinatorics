import MorassTwoTerminalGaps

/-! # Two simultaneous limits with prescribed transports

First select the common upper panels. Quantify over the cofinal
systems of lower maps afterwards. Each system gives one lower
row, one upper row and the whole commuting family of terminal maps.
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

set_predicate TransportBehavior_d / morassTwoTransportBehavior_m () in M :=
  ⟪∀ κ D θ S R J F U, Transport_d(D,θ,S,R) → FrozenGaps_d(S,R) →
    TransportEnd_d(κ,D,θ,S,R,J,F,U) → LimitBehavior_d(D,θ,S,R,F,U)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TransportLift_d / morassTwoTransportLift_m () in M using I :=
  ⟪∀ ω κ D θ U H J G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,θ,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → Formula.satisfies_isSuccessor_iff(J,θ) →
    Formula.satisfies_isSuccessor_iff(G,H) →
    ∃ V Q E A, CommonPanels_d(D,θ,U,H,G,V,Q,E,A) ∧ ∀ S R,
      Transport_d(D,θ,S,R) → FrozenGaps_d(S,R) → RowBounds_d(D,S,R) →
      ∃ F B T, TransportEnd_d(κ,D,θ,S,R,J,F,B) ∧ LimitBehavior_d(D,θ,S,R,F,B) ∧
        FrontCompletion_d(κ,D,θ,U,H,F,J,T,G,V,A)⟫

def transportBehavior : Sentence :=
  ⟨morassTwoTransportBehavior_m,morassTwoTransportBehavior_m_freeClosed⟩

theoremₛ transportBehavior_models (Z : M.Models ZF) : M.SatisfiesSentence transportBehavior := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTransportBehavior_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro κ D θ S R J F U t freeze end'
  exact (end'.completed ((transport_iff Z).mp t)).behavior freeze

theoremₛ transportBehavior_derives : Derives ZF transportBehavior :=
  of_models .extensionality fun _ => transportBehavior_models

theoremₛ transportBehavior_in_L_derives : Derives ZF (inL transportBehavior) :=
  in_L _ fun _ h => transportBehavior_models (lZF h)

def transportLift : Sentence := ⟨morassTwoTransportLift_m,morassTwoTransportLift_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
