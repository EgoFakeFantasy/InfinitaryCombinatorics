import MorassTwoStretchOrder

/-! # Ordered interpolation on a right branch

Both clauses refer to an arbitrary internal ordinal embedding
out of the row. The second records its installation as well as
the freedom to continue the tower through the proper stages.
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

theoremₛ Tower_d.install_interpolation (src : Tower_d (pairs Z) κ D N U H h a)
    (base : Base Z ω κ) (ia : M.mem i a) (hk : M.mem h k)
    (mid : Tower_d (pairs Z) κ E A T L k b) (keep : Keeps_d D U h E T)
    (it : Interpolates_d E i b α t m g) (gaps : ExactCuts_d X t) :
    ∃ F K W R l c n,
      CutWitness_d (pairs Z) κ D U h a i X F K W R k l b c m n ∧
      Interpolates_d F i b α t m g := by
  obtain ⟨_,_,_,_,_,_,step⟩ := mid.step base it.1
  have add := step.keeps mid
  obtain ⟨_,ch⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨_,ck⟩ := mid.2.2.2.2.2.2.2.1
  have install := step.install mid base hk ((keep.1 _ (.inl rfl) _ _).mpr ch) ia it.1
  exact ⟨_,_,_,_,_,_,_,⟨hk,mid.2.2.2.2.2.1,step.2.2.2,
    keep.compose add (mid.at_index base.ord) (.inr hk),
    ⟨_,(add.1 _ (.inl rfl) _ _).mpr ck⟩,install,it.exact_cuts gaps⟩,
    it.copy (add.copies mid).1 mid.2.1.predecessor_mem⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate InterpolationLaw_d / morassTwoInterpolationLaw_m () in M using I :=
  ⟪∀ ω κ D N U H h a i u A α t, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Tower_d(κ,D,N,U,H,h,a) → Rooted_d(U,H) →
    i ∈ a → Cell_d(D,i,u,A) → α ∈ κ → Arrow_d(u,α,t) →
    (∃ E K T L k b m g, h ∈ k ∧ Tower_d(κ,E,K,T,L,k,b) ∧
      Keeps_d(D,U,h,E,T) ∧ Interpolates_d(E,i,b,α,t,m,g)) ∧
    ∃ F K W R k l b c m n g X, CutWitness_d(κ,D,U,h,a,i,X,F,K,W,R,k,l,b,c,m,n) ∧
      ExactCuts_d(X,t) ∧ Interpolates_d(F,i,b,α,t,m,g) ∧
      ∀ P, ∃ G T, TowerExtension_d(κ,P,F,W,l,G,T)⟫

def interpolationLaw : Sentence :=
  ⟨morassTwoInterpolationLaw_m,morassTwoInterpolationLaw_m_freeClosed⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
