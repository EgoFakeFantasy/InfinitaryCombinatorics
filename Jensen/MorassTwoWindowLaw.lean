import MorassTwoWindowStep
import MorassTwoMarkedFront

/-! # Two split moves and a lift at their cofinal limit

The extension keeps the actual split witnesses, including the
intermediate coordinate. For a cofinal run covering the tail, the
limit statement constructs the lifted tower directly. It requires no
separate well-foundedness assumptions about vertical columns.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate WindowStep_d / morassTwoWindowStep_m () in M using I :=
  ⟪∀ ω κ D N U H i a x z σ τ β γ f p s t,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    Tower_d(κ,D,N,U,H,i,a) → Rooted_d(U,H) → x ∈ z → z ∈ a →
    Formula.satisfies_isOrdinal_iff(σ) → Formula.satisfies_isOrdinal_iff(τ) →
    β ∈ κ → γ ∈ κ → RowMark_d(D,x,σ,f) → RowMark_d(D,z,τ,p) →
    Arrow_d(σ,β,s) → Arrow_d(τ,γ,t) → ∃ F W k y w g q,
      TwinBridge_d(κ,D,U,i,a,x,z,f,p,β,γ,s,t,F,W,k,y,w,g,q) ∧
      TwinWindow_d(F,W,i,k,x,y,z,w,f,p)⟫

set_predicate WindowLift_d / morassTwoWindowLift_m () in M using I :=
  ⟪∀ ω κ D N U H J P Q A B δ γ L, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,N,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → TwinMarked_d(D,N,U,H,J,P,Q,A,B,δ,γ) →
    Formula.satisfies_isSuccessor_iff(L,H) →
      ∃ V θ ξ R K p q G Y E C F T,
        TwinFront_d(κ,D,N,U,H,J,P,Q,L,V,θ,ξ,R,K,p,q) ∧
        Formula.satisfies_isSuccessor_iff(G,θ) ∧ SmallLift_d(κ,D,U,V,H,θ,G,L,Y,E,C,F,T)⟫

set_predicate WindowLaw_d / morassTwoWindowLaw_m () in M using I :=
  ⟪WindowStep_d() ∧ WindowLift_d()⟫

end

def windowLaw : Sentence := ⟨morassTwoWindowLaw_m,morassTwoWindowLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
