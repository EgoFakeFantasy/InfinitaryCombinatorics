import MorassContinuousCrossing

/-! # Endpoint theorems for crossings

A bounded trace gives a companion at its supremum. Cofinal
earlier comparisons from a larger seed give a comparison from
that seed to the same endpoint.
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
set_predicate CrossingEndpoints_d / crossingEndpoints_m () in M using I :=
  ⟪∀ ω T A κ β i X, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    ω ∈ κ → Formula.satisfies_isLimitOrdinal_iff(κ) → SmallLimit_d(ω,κ,β) →
    i ∈ κ → Formula.satisfies_isLimitOrdinal_iff(i) → Crossing_d(ω,A,κ,β,i,X) →
    (¬ CofinalTrace_d(β,X) →
      ∃ δ ∈ β, SmallLimit_d(ω,κ,δ) ∧ TraceSup_d(β,X,δ) ∧
        ∃ Q, Crossing_d(ω,A,κ,δ,i,Q) ∧ ∀ x, (x ∈ δ ∧ x ∈ Q) ↔ (x ∈ β ∧ x ∈ X)) ∧
    ∀ a ∈ κ, Incl_d(i,a) → FrequentBelow_d(ω,A,κ,β,X,a) →
      ∃ Y, Incl_d(X,Y) ∧ Crossing_d(ω,A,κ,β,a,Y)⟫

def crossingEndpoints : Sentence := ⟨crossingEndpoints_m,crossingEndpoints_m_freeClosed⟩

theoremₛ crossingEndpoints_models (Z : M.Models ZF) : M.SatisfiesSentence crossingEndpoints := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (crossingEndpoints_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A κ β i X hw tr arr wk kl sm ik il h
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  exact ⟨h.companion arc sm wk kl ik il,fun _ ak ia => h.continuous arc sm wk kl ik ia ak⟩

theoremₛ crossingEndpoints_derives : Derives ZF crossingEndpoints :=
  of_models .extensionality fun _ => crossingEndpoints_models

theoremₛ crossingEndpoints_in_L_derives : Derives ZF (inL crossingEndpoints) :=
  in_L _ fun _ h => crossingEndpoints_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass
