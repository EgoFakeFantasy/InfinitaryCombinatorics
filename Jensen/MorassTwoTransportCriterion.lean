import MorassTwoGuideRider

/-! # Two tests for a well-ordered transport

The first test ignores paths that never witness a gap. The second
asks for a coherent partial labelling of the rows by a single ordinal.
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

set_predicate TransportCriterion_d / morassTwoTransportCriterion_m () in M :=
  ⟪∀ D θ S R, Transport_d(D,θ,S,R) →
    (CarrierMin_d(D,θ,S,R) ↔ GapRiderMin_d(D,θ,S,R)) ∧
    (GapRiderMin_d(D,θ,S,R) ↔ ∃ α G, OrderGuide_d(D,S,R,α,G))⟫

def transportCriterion : Sentence :=
  ⟨morassTwoTransportCriterion_m,morassTwoTransportCriterion_m_freeClosed⟩

theoremₛ transportCriterion_models (Z : M.Models ZF) :
    M.SatisfiesSentence transportCriterion := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTransportCriterion_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D θ S R t
  have ctx := (transport_iff Z).mp t
  exact ⟨ctx.gap_minimum_iff,ctx.guide_iff.symm⟩

theoremₛ transportCriterion_derives : Derives ZF transportCriterion :=
  of_models .extensionality fun _ => transportCriterion_models

theoremₛ transportCriterion_in_L_derives : Derives ZF (inL transportCriterion) :=
  in_L _ fun _ h => transportCriterion_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
