import MorassTwoPairCode
import MorassTwoSiteLaw

/-! # Rules for the recursion along two continuous diagrams

Every earlier pair compares by a single upper leg. Only the
immediate predecessor has to supply an interval of actual splits.
Continuity is imposed on the shared clock at nonzero limits.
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

set_predicate PairLink_d / morassTwoPairLink_m (B C l D U i x f z p h E V j y g w q) in M :=
  ⟪i ∈ j ∧ Keeps_d(D,U,i,E,V) ∧ (∀ a A, Cell_d(U,i,a,A) → a ∈ y) ∧
    (Formula.satisfies_isSuccessor_iff(h,l) →
      (∃ r ∈ j, BottomMove_d(V,i,r)) ∧ TwinWindow_d(E,V,i,j,x,y,z,w,f,p)) ∧
    ∀ s t, Map_d(B,l,h,s) → Map_d(C,l,h,t) → TwinArc_d(E,V,i,j,x,y,z,w,f,g,p,q,s,t)⟫

set_predicate PairPast_d / morassTwoPairPast_m (B C P h E V j y g w q) in M :=
  ⟪(∀ l ∈ h, ∀ D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) →
      PairLink_d(B,C,l,D,U,i,x,f,z,p,h,E,V,j,y,g,w,q)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(h) → ∀ k ∈ j,
      ∃ l ∈ h, ∃ D U i x f z p, PairAt_d(P,l,D,U,i,x,f,z,p) ∧ k ∈ i)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate PairState_d / morassTwoPairState_m (κ B C l D U i x f z p) in M using I :=
  ⟪SiteState_d(κ,B,l,D,U,i,x,f) ∧ x ∈ z ∧ Pt_d(U,i,z) ∧
    ∀ τ A, Cell_d(C,l,τ,A) → RowMark_d(D,z,τ,p)⟫

set_predicate PairRule_d / morassTwoPairRule_m (κ B C a P h E V j y g w q) in M using I :=
  ⟪PairState_d(κ,B,C,h,E,V,j,y,g,w,q) ∧ PairPast_d(B,C,P,h,E,V,j,y,g,w,q) ∧
    (Formula.satisfies_isEmpty_iff(h) → PairCode_d(a,E,V,j,y,g,w,q))⟫

set_predicate NextPair_d / morassTwoNextPair_m (κ B C a P b) in M using I :=
  ⟪∃ h E V j y g w q, Formula.satisfies_isDomain_iff(h,P) ∧ PairCode_d(b,E,V,j,y,g,w,q) ∧
    PairRule_d(κ,B,C,a,P,h,E,V,j,y,g,w,q)⟫

set_predicate PairSequence_d / morassTwoPairSequence_m (κ B C a Γ P) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(P,Γ) ∧
    ∀ h ∈ Γ, ∃ E V j y g w q, PairAt_d(P,h,E,V,j,y,g,w,q) ∧
      PairRule_d(κ,B,C,a,P,h,E,V,j,y,g,w,q)⟫

set_predicate InitialPair_d / morassTwoInitialPair_m (κ B C Γ a) in M using I :=
  ⟪∀ e ∈ Γ, Formula.satisfies_isEmpty_iff(e) → ∃ D U i x f z p,
    PairCode_d(a,D,U,i,x,f,z,p) ∧ PairState_d(κ,B,C,e,D,U,i,x,f,z,p)⟫
end

theoremₛ PairState_d.second (s : PairState_d (pairs Z) κ B C h D U i x f z p) :
    SiteState_d (pairs Z) κ C h D U i z p := ⟨s.1.1,s.1.2.1,s.2.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
