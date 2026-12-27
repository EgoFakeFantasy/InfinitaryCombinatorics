import MorassTwoTwinBridge

/-! # The simultaneous two-coordinate extension law

The marks and order embeddings at the two source coordinates are arbitrary.
The inequality between coordinates is the only interaction in the inputs.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TwinLaw_d / morassTwoTwinLaw_m () in M using I :=
  ⟪∀ ω κ D N U H i a x z σ τ β γ f p s t,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    Tower_d(κ,D,N,U,H,i,a) → Rooted_d(U,H) → x ∈ z → z ∈ a →
    Formula.satisfies_isOrdinal_iff(σ) → Formula.satisfies_isOrdinal_iff(τ) →
    β ∈ κ → γ ∈ κ → RowMark_d(D,x,σ,f) → RowMark_d(D,z,τ,p) →
    Arrow_d(σ,β,s) → Arrow_d(τ,γ,t) → ∃ F W k y w g q,
      TwinBridge_d(κ,D,U,i,a,x,z,f,p,β,γ,s,t,F,W,k,y,w,g,q)⟫

def twinLaw : Sentence :=
  ⟨morassTwoTwinLaw_m,morassTwoTwinLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
