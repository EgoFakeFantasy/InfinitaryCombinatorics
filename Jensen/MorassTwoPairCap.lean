import MorassTwoPairGrowth

/-! # A shared endpoint for two marked tracks

The physical times and the first coordinate both converge to κ. The
second mark lies strictly higher. All earlier comparison legs are
read in the final tables, including comparisons between two old sites.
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

set_predicate PairCap_d / morassTwoPairCap_m (κ θ B C P E T F V ξ g q) in M using I :=
  ⟪Copies_d(κ,E,F) ∧ Copies_d(κ,T,V) ∧ PairRecord_d(B,C,P,F,V) ∧
    PairState_d(θ,B,C,κ,F,V,κ,κ,g,ξ,q) ∧ PairPast_d(B,C,P,κ,F,V,κ,κ,g,ξ,q)⟫

set_predicate PairTop_d / morassTwoPairTop_m (κ θ δ γ F V ξ g q) in M using I :=
  ⟪MarkAtKappa_d(κ,θ,δ,F,V,g) ∧ κ ∈ ξ ∧ Pt_d(V,κ,ξ) ∧ RowMark_d(F,ξ,γ,q)⟫
end

theoremₛ PairCap_d.top (cap : PairCap_d (pairs Z) κ θ B C P E T F V ξ g q)
    (one : TerminalPlan_d κ θ δ Γ B) (two : TerminalPlan_d κ θ γ Λ C) :
    PairTop_d (pairs Z) κ θ δ γ F V ξ g q := by
  obtain ⟨_,a⟩ := one.2.2.2
  obtain ⟨_,b⟩ := two.2.2.2
  obtain ⟨_,_,_,⟨⟨top,_,pt,m⟩,kx,px,n⟩,_⟩ := cap
  exact ⟨⟨top,pt,m _ _ a⟩,kx,px,n _ _ b⟩

theoremₛ PairCap_d.arc (cap : PairCap_d (pairs Z) κ θ B C P E T F V ξ g q)
    (site : PairAt_d P l D U i x f z p) (s₀ : Map_d B l κ s) (t₀ : Map_d C l κ t) :
    TwinArc_d F V i κ x κ z ξ f g p q s t :=
  (cap.2.2.2.2.1 _ s₀.1 _ _ _ _ _ _ _ site).2.2.2.2 _ _ s₀ t₀

theoremₛ PairTop_d.small (top : PairTop_d (pairs Z) κ θ δ γ F V ξ g q)
    (base : Base Z ω θ) (od : M.IsOrdinal δ) (og : M.IsOrdinal γ) :
    M.mem δ θ ∧ M.mem γ θ := by
  obtain ⟨m,_,⟨_,_,c,xa⟩,w,_,e,b⟩ := top
  obtain ⟨_,_,u,_⟩ := m.1.top c
  have xn := (u.upper base.ord).low.down u.2.1.predecessor_mem xa
  have wt := u.2.2.2.1 _ xn _ _ e
  have few : Few_d (pairs Z) θ γ :=
    ⟨w,wt,q,fn0_function_l (ZF.modelsKP Z) b.1,fun _ _ _ => b.inj Z og⟩
  exact ⟨m.small base od,few.below base.reg.isCardinal og⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
