import MorassTwoFreeFront

/-! # An arbitrary admissible lower row and its next entrance

The upper family is chosen once for a given lower row. Only the
following right step depends on which incoming lower map is used.
All earlier levels that see its source share that same entrance.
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

set_predicate LowerFront_d / morassTwoLowerFront_m (κ D θ F J) in M :=
  ⟪Formula.satisfies_isSuccessor_iff(J,θ) ∧ Diagram_d(F,J) ∧
    Copies_d(θ,D,F) ∧ NarrowLevels_d(F,J,κ)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate AfterFront_d / morassTwoAfterFront_m
    (κ D θ U H F J T G i t B K S P b m) in M using I :=
  ⟪TowerStep_d(κ,F,J,T,G,H,θ,i,t,B,K,S,P,b,m) ∧
    (∀ j ∈ H, ∀ a X, Cell_d(U,j,a,X) → i ∈ a → Installed_d(B,S,j,H,G,a,θ,b,i,t,m)) ∧
    ∀ W L, ProjectionAt_d(D,θ,U,W,H,L,θ) → G ∈ L → SplitIndex_d(W,H,G,θ,i) →
      Projects_d(S,W,P)⟫

set_predicate FrontCompletion_d / morassTwoFrontCompletion_m
    (κ D θ U H F J T G V A) in M using I :=
  ⟪SmallEnd_d(κ,F,U,V,H,θ,J,G,A,T) ∧
    (∀ W L, ProjectionAt_d(D,θ,U,W,H,L,θ) → Projects_d(T,W,G)) ∧
    ∀ i t, Map_d(F,i,θ,t) → ∃ B K S P b m, AfterFront_d(κ,D,θ,U,H,F,J,T,G,i,t,B,K,S,P,b,m)⟫

set_predicate FreeFrontLaw_d / morassTwoFreeFrontLaw_m () in M using I :=
  ⟪∀ ω κ D θ U H G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → OpenTower_d(κ,D,θ,U,H) →
    Rooted_d(U,H) → BottomMoves_d(U,H) → Formula.satisfies_isSuccessor_iff(G,H) →
    ∃ V R E A, CommonPanels_d(D,θ,U,H,G,V,R,E,A) ∧
      ∀ F J, LowerFront_d(κ,D,θ,F,J) → ∃ T, FrontCompletion_d(κ,D,θ,U,H,F,J,T,G,V,A)⟫

end

theoremₛ CommonPanels_d.finish (panels : CommonPanels_d D θ U H G V R E A)
    (base : Base Z ω κ) (out : SmallEnd_d (pairs Z) κ F U V H θ J G A T) :
    FrontCompletion_d (pairs Z) κ D θ U H F J T G V A := by
  have view {W L} (w : ProjectionAt_d D θ U W H L θ) : Projects_d T W G :=
    panels.2.2.2.2.2 _ _ w _ out.1.2.2.2.1
  refine ⟨out,fun _ _ => view,?_⟩
  intro i t leg
  obtain ⟨B,K,S,P,b,m,step⟩ := out.2.2.step base leg
  refine ⟨B,K,S,P,b,m,step,?_,?_⟩
  · intro j jh a X c ia
    obtain ⟨_,add⟩ := out.1.1
    exact step.install out.2.2 base jh ((add.1 _ jh _ _).mpr c) ia leg
  intro W L w gl idx
  have st := ((projectionAt_iff Z).mp w).top
  obtain ⟨_,_,d⟩ := st.cell gl
  exact (step.matches ⟨out.2.2,view w⟩ st gl d idx).2

def freeFrontLaw : Sentence := ⟨morassTwoFreeFrontLaw_m,morassTwoFreeFrontLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
