import MorassTwoChangeBridge

/-! # Extending arbitrary small comparisons at a moving level

The old and new index orders may be any ordinals below the
regular cardinal. No continuity or surjectivity is imposed on a
single successor comparison.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ChangeLaw_d / morassTwoChangeLaw_m () in M using I :=
  ⟪∀ ω κ D N U H i a x σ β f t, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Tower_d(κ,D,N,U,H,i,a) → Rooted_d(U,H) → x ∈ a →
    Formula.satisfies_isOrdinal_iff(σ) → β ∈ κ → RowMark_d(D,x,σ,f) → Arrow_d(σ,β,t) →
      ∃ F W l y g, ChangeBridge_d(κ,D,U,i,a,x,f,β,t,F,W,l,y,g)⟫

def changeLaw : Sentence := ⟨morassTwoChangeLaw_m,morassTwoChangeLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
