import MorassTwoEarlierMarks

/-! # The common branch statement

The old row may be the final row of the source. With the
full set of gaps a single selected table works for all old
incoming arrows and for all bounded target markings.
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
set_predicate RoomLaw_d / morassTwoRoomLaw_m () in M using I :=
  ⟪∀ ω κ D N U H h a i u A α X, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,h,a) → Rooted_d(U,H) →
    Le_d(i,a) → Cell_d(D,i,u,A) → α ∈ κ → (∀ z ∈ X, z ∈ u) →
    ∃ F K W R k l b c w m n, CommonBranch_d(κ,D,U,h,a,i,u,α,X,F,K,W,R,k,l,b,c,w,m,n) ∧
      (Same_d(X,u) → ∃ j g P, Leg_d(W,h,j,g) ∧ CarriesAt_d(F,a,g,i,b,m) ∧
        MarkTable_d(u,w,α,m,P) ∧ FactorsInto_d(F,i,b,u,w,α,m,g,P)) ∧
      ∀ Q, ∃ G T, TowerExtension_d(κ,Q,F,W,l,G,T)⟫

def roomLaw : Sentence := ⟨morassTwoRoomLaw_m,morassTwoRoomLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
