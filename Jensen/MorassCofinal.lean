import MorassPrescriptions

/-! # Terminal extension from a large family of partial branches

The hypotheses only refer to the lower diagram and the prescribed
coordinates. In particular no straightening or enumeration is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CofinalTop_d / cofinalTop_m () in M using I :=
  ⟪∀ ω κ θ D U, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) → Separated_d(D,κ,U) →
    ¬ Formula.satisfies_cardinalLessOrEqual_iff(U,κ) →
    ∃ E A, Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def cofinalTop : Sentence := ⟨cofinalTop_m,cofinalTop_m_freeClosed⟩

theoremₛ cofinalTop_models (H : M.Models ZFC) : M.SatisfiesSentence cofinalTop := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (cofinalTop_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ D U hw wk reg ht d width r big
  exact r.complete ⟨H,hw,wk,reg⟩ ht d width big

theoremₛ cofinalTop_derives : Derives ZFC cofinalTop :=
  of_models (.zf .extensionality) fun _ => cofinalTop_models

theoremₛ cofinalTop_in_L_derives : Derives ZF (inL cofinalTop) :=
  in_L _ fun _ h => cofinalTop_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
