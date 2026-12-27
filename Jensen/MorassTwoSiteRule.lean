import MorassTwoSiteRecord

/-! # The recursion invariant for marked sites

At each stage every earlier comparison must be realized in the
current diagram. At a successor a bottom move separates the last two
sites. Physical stage indices are continuous at limits.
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

set_predicate SiteLink_d / morassTwoSiteLink_m (B l D U i x f h E V j y g) in M :=
  ⟪i ∈ j ∧ Keeps_d(D,U,i,E,V) ∧ (∀ a A, Cell_d(U,i,a,A) → a ∈ y) ∧
    (Formula.satisfies_isSuccessor_iff(h,l) → ∃ r ∈ j, BottomMove_d(V,i,r)) ∧
    ∀ t, Map_d(B,l,h,t) → Change_d(E,V,i,x,f,j,y,g,t)⟫

set_predicate SitePast_d / morassTwoSitePast_m (B P h E V j y g) in M :=
  ⟪(∀ l ∈ h, ∀ D U i x f, SiteAt_d(P,l,D,U,i,x,f) →
      SiteLink_d(B,l,D,U,i,x,f,h,E,V,j,y,g)) ∧
    (Formula.satisfies_isLimitOrdinal_iff(h) → ∀ k ∈ j,
      ∃ l ∈ h, ∃ D U i x f, SiteAt_d(P,l,D,U,i,x,f) ∧ k ∈ i)⟫

set_predicate SameSite_d / morassTwoSameSite_m (D U i x f E V j y g) in M :=
  ⟪Same_d(D,E) ∧ Same_d(U,V) ∧ Same_d(i,j) ∧ Same_d(x,y) ∧ Same_d(f,g)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SiteState_d / morassTwoSiteState_m (κ B h D U i x f) in M using I :=
  ⟪TowerAt_d(κ,D,U,i) ∧ Rooted_d(U,κ) ∧ Pt_d(U,i,x) ∧
    ∀ σ A, Cell_d(B,h,σ,A) → RowMark_d(D,x,σ,f)⟫

set_predicate SiteRule_d / morassTwoSiteRule_m (κ B D U i x f P h E V j y g) in M using I :=
  ⟪SiteState_d(κ,B,h,E,V,j,y,g) ∧ SitePast_d(B,P,h,E,V,j,y,g) ∧
    (Formula.satisfies_isEmpty_iff(h) → SameSite_d(D,U,i,x,f,E,V,j,y,g))⟫

set_predicate NextSite_d / morassTwoNextSite_m (κ B D U i x f P z) in M using I :=
  ⟪∃ h E V j y g, Formula.satisfies_isDomain_iff(h,P) ∧ SiteCode_d(z,E,V,j,y,g) ∧
    SiteRule_d(κ,B,D,U,i,x,f,P,h,E,V,j,y,g)⟫

set_predicate SiteSequence_d / morassTwoSiteSequence_m (κ B D U i x f Γ P) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(P,Γ) ∧
    ∀ h ∈ Γ, ∃ E V j y g, SiteAt_d(P,h,E,V,j,y,g) ∧ SiteRule_d(κ,B,D,U,i,x,f,P,h,E,V,j,y,g)⟫
end

end InfinitaryCombinatorics.Jensen.MorassTwo
