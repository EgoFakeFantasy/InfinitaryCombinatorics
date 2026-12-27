import MorassTwoExposedLabels

/-! # Testing only the projected gap values in ZF

The unrestricted predicate uses only the projection. The two more
concrete tests use a cover by terminal maps or a transport registry.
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

set_predicate ExposedLaw_d / morassTwoExposedLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) →
    (AllMin_d(D,U,V,H,θ) ↔ ExposedJumps_d(D,U,V,H,θ)) ∧
    (∀ T, GapCover_d(V,H,θ,T) → (AllMin_d(D,U,V,H,θ) ↔ SparseMin_d(D,U,V,H,θ,T))) ∧
    ∀ S R K e p, LimitArrows_d(V,H,S,R,K) → OneJumpValue_d(K,e) →
      Ancestors_d(V,H,e,p) → (AllMin_d(D,U,V,H,θ) ↔ ColumnMin_d(D,U,p))⟫

def exposedLaw : Sentence := ⟨morassTwoExposedLaw_m,morassTwoExposedLaw_m_freeClosed⟩

theoremₛ exposedLaw_models (Z : M.Models ZF) : M.SatisfiesSentence exposedLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoExposedLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ t ln
  have c := (projectionAt_iff Z).mp t
  exact ⟨c.exposed_iff ln,fun _ => c.sparse_iff ln,fun _ _ _ _ _ => c.single_iff ln⟩

theoremₛ exposedLaw_derives : Derives ZF exposedLaw :=
  of_models .extensionality fun _ => exposedLaw_models

theoremₛ exposedLaw_in_L_derives : Derives ZF (inL exposedLaw) :=
  in_L _ fun _ h => exposedLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
