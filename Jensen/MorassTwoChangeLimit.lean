import MorassTwoMarkedActions

/-! # Closing a cone of small comparisons

A cover of an ordinal by the abstract comparisons suffices for
one marked physical extension. No bound on the cofinality from
below and no separate horizontal guide are required.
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
set_predicate ChangeLimit_d / morassTwoChangeLimit_m
    (κ D N U H P A δ F T h) in M using I :=
  ⟪TowerAt_d(κ,F,T,H) ∧ Pt_d(T,H,N) ∧ Copies_d(N,D,F) ∧ Copies_d(H,U,T) ∧
    EndMarks_d(P,A,F,T,H,N,δ,h)⟫

theoremₛ ShiftTest_d.close_marks (s₀ : ShiftTest_d (pairs Z) κ D N U H J P L V θ X K p S R)
    (ok : M.IsOrdinal κ) (od : M.IsOrdinal δ) (cone : MarkCone_d D N U H J P A δ) :
    ∃ F T h, ChangeLimit_d (pairs Z) κ D N U H P A δ F T h := by
  have ctx := s₀.line cone
  have proj := (projectionAt_iff Z).mp s₀.1.1.1
  obtain ⟨_,_,gt⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) proj.target
  obtain ⟨_,_,cn⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ctx.up.low.ord
  obtain ⟨_,labels⟩ := ctx.labels
  obtain ⟨_,_,_,F,T,lift,link⟩ := (s₀.2.2.2 _ gt).mp ⟨δ,_,ctx.guide labels od⟩
  obtain ⟨_,row⟩ := link _ cn ctx.bounds
  obtain ⟨h,t⟩ := s₀.marks ok od cone lift row
  obtain ⟨_,add⟩ := lift.2.2.1.1
  exact ⟨F,T,h,lift.2.2.2.2.at_index ok,⟨θ,_,add.last,s₀.1.2.2.2.1⟩,
    row.1.1.1.2.2.1,add.1,t⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ChangeLimitLaw_d / morassTwoChangeLimitLaw_m () in M using I :=
  ⟪∀ ω κ D N U H J P A δ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    OpenTower_d(κ,D,N,U,H) → Rooted_d(U,H) → BottomMoves_d(U,H) →
    Formula.satisfies_isOrdinal_iff(δ) → MarkCone_d(D,N,U,H,J,P,A,δ) →
      ∃ F T h, ChangeLimit_d(κ,D,N,U,H,P,A,δ,F,T,h)⟫

def changeLimitLaw : Sentence :=
  ⟨morassTwoChangeLimitLaw_m,morassTwoChangeLimitLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
