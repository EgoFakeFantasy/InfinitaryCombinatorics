import MorassWindowRestriction

/-! # All smaller carriers through one chart

The lower recovery and cut tests are independent of which
presentation of a layer is used. Their conjunction still factors
in both directions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LowerFamily_d / lowerFamilyMorass_m (ω A κ β X i) in M using I :=
  ⟪∀ η ∈ β, η ∈ X → κ ∈ η → ∀ V N D R F,
    Layer_d(ω,η,V,N) → Level_d(A,V,N,D,R,F) →
    LowerTests_d(ω,κ,V,D,R,F,X,i)⟫

theoremₛ LowerFamily_d.factor (big : LowerFamily_d (pairs Z) ω A κ β X i)
    (win : SpanChart Z ω T A κ β U L X P S j i δ)
    (cp : Copies_d j Y Q) (ai : M.MemberSubset a i) :
    LowerFamily_d (pairs Z) ω A κ β Y a ↔ LowerFamily_d (pairs Z) ω A i δ Q a := by
  have c := win.chart
  constructor
  · intro h ξ xd xq ix V N D R F v b
    obtain ⟨η,hy,e⟩ := cp.2 _ xq
    have hb := (win.tr.2 _ _ e).mpr xd
    have hx := c.src e
    have kh := (c.mem win.ki e).mpr ix
    obtain ⟨V',N',D',R',F',v',b'⟩ := win.lower hb hx kh
    obtain ⟨V₀,N₀,D₀,R₀,F₀,_,_,u,g,_,ctx⟩ := win.restrict hb e kh v' b'
    obtain ⟨rfl,rfl⟩ := v.unique u
    obtain ⟨_,rfl,rfl,rfl⟩ := win.arc.hierarchy.unique b g
    exact ((big η hb hx kh _ _ _ _ _ v' b').factor ctx cp ai).mp
      (h η hb hy kh _ _ _ _ _ v' b')
  intro h η hb hy kh V N D R F v b
  obtain ⟨ξ,xq,e⟩ := cp.1 _ hy
  obtain ⟨_,_,_,_,_,_,_,u,g,_,ctx⟩ := win.restrict hb e kh v b
  exact ((big η hb (c.src e) kh _ _ _ _ _ v b).factor ctx cp ai).mpr
    (h ξ ((win.tr.2 _ _ e).mp hb) xq ((c.mem win.ki e).mp kh) _ _ _ _ _ u g)

end InfinitaryCombinatorics.Jensen.Morass
