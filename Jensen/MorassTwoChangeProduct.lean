import MorassTwoChangeMarks

/-! # Composition of squares with exact gaps

A gap in the second physical arrow can affect the composite only
at a point already hit by the first one. The pullback condition
therefore supplies its old abstract coordinate.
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

theoremₛ MarkChange_d.compose (p₀ : MarkChange_d t f g m) (q₀ : MarkChange_d s g h n)
    (Z : M.Models ZF) (ob : M.IsOrdinal β) (oc : M.IsOrdinal γ)
    (ov : M.IsOrdinal v) (ow : M.IsOrdinal w)
    (af : Arrow_d σ u f) (at' : Arrow_d σ β t) (as' : Arrow_d β γ s) (ar : Arrow_d σ γ r)
    (am : Arrow_d u v m) (an' : Arrow_d v w n) (ad : Arrow_d u w d)
    (upper : Product_d t s r) (lower : Product_d m n d) : MarkChange_d r f h d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i x k z ix ik xz
    obtain ⟨_,ij⟩ := at'.get (ar.fn.bound_l ik).1
    obtain ⟨_,jk⟩ := as'.get (at'.fn.bound_l ij).2
    obtain rfl := ar.eq ik (upper _ _ _ ij jk)
    obtain ⟨_,xy⟩ := am.get (ad.fn.bound_l xz).1
    obtain ⟨_,yz⟩ := an'.get (am.fn.bound_l xy).2
    obtain rfl := ad.eq xz (lower _ _ _ xy yz)
    exact q₀.1 _ _ _ _ (p₀.1 _ _ _ _ ix ij xy) jk yz
  · intro x k z xz kz
    obtain ⟨_,xy⟩ := am.get (ad.fn.bound_l xz).1
    obtain ⟨_,yz⟩ := an'.get (am.fn.bound_l xy).2
    obtain rfl := ad.eq xz (lower _ _ _ xy yz)
    obtain ⟨_,jy,jk⟩ := q₀.2.1 _ _ _ yz kz
    obtain ⟨_,ix,ij⟩ := p₀.2.1 _ _ _ xy jy
    exact ⟨_,ix,upper _ _ _ ij jk⟩
  · intro i x ix gap
    obtain ⟨_,ik,_⟩ := id gap
    obtain ⟨_,ij⟩ := at'.get (ar.fn.bound_l ik).1
    rcases gap.factors Z at' as' ar oc upper ij with a|a
    · exact (p₀.2.2.1 _ _ ix a).lift_first am an' ad ov lower
    obtain ⟨_,xy⟩ := am.get (af.fn.bound_l ix).2
    exact (q₀.2.2.1 _ _ (p₀.1 _ _ _ _ ix ij xy) a).lift_last am an' ad lower xy
  intro x gap
  obtain ⟨_,xz,_⟩ := id gap
  obtain ⟨_,xy⟩ := am.get (ad.fn.bound_l xz).1
  rcases gap.factors Z am an' ad ow lower xy with a|a
  · obtain ⟨_,ix,b⟩ := p₀.2.2.2 _ a
    exact ⟨_,ix,b.lift_first at' as' ar ob upper⟩
  obtain ⟨_,jy,b⟩ := q₀.2.2.2 _ a
  obtain ⟨_,ix,ij⟩ := p₀.2.1 _ _ _ xy jy
  exact ⟨_,ix,b.lift_last at' as' ar upper ij⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
