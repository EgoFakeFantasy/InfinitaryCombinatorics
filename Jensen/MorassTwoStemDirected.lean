import MorassTwoStemFactor

/-! # Cofinal common factors through the prescribed prefixes

A pair of arbitrary arrows, even if neither respects the fixed
prefix, has a common last factor that does respect it. The last
factor can start at any sufficiently late intermediate level.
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

theoremₛ Stem_d.absorb (v : Stem_d F κ ξ d b h) (st : Stage Z F N) (ξn : M.mem ξ N)
    (lim : M.IsLimitOrdinal b) (leg : Leg_d F a b m) :
    ∃ r, M.mem r b ∧ M.mem a r ∧ ∀ c, M.mem r c → M.mem c b →
      ∃ u n, Leg_d F a c u ∧ StemLeg_d F κ ξ d c b n ∧ Product_d u n m := by
  have bn := v.le.inside st.ord ξn
  obtain ⟨_,l,ar,_,_,_,w,s,t,e,z⟩ := leg_factor_above st bn lim leg.1 leg v.1
  have r₀ := v.pull st ξn t w z
  have whole : StemLeg_d F κ ξ d _ b _ := ⟨w,_,_,r₀,v,z⟩
  refine ⟨_,l,ar,?_⟩
  intro c rc cb
  obtain ⟨_,_,p,q,mul⟩ := st.factor bn rc cb w
  have cn := st.down bn cb
  obtain ⟨_,u,x⟩ := st.compose cn s p
  exact ⟨_,_,u,(whole.split st ξn p q mul).2,leg_product_left st cn s p u x mul e⟩

theoremₛ Stem_d.common (v : Stem_d F κ ξ d b h) (st : Stage Z F N) (ξn : M.mem ξ N)
    (lim : M.IsLimitOrdinal b) (f₀ : Leg_d F i b f) (g₀ : Leg_d F j b g) :
    ∃ r, M.mem r b ∧ ∀ c, M.mem r c → M.mem c b → ∃ u w n,
      Leg_d F i c u ∧ Leg_d F j c w ∧ StemLeg_d F κ ξ d c b n ∧
        Product_d u n f ∧ Product_d w n g := by
  have bn := v.le.inside st.ord ξn
  obtain ⟨_,_,_,_,_,_,m,s,t,e,z⟩ := leg_factor_above st bn lim v.1.1 f₀ g₀
  obtain ⟨_,l,_,after⟩ := v.absorb st ξn lim m
  refine ⟨_,l,?_⟩
  intro c rc cb
  obtain ⟨_,_,p,n,mul⟩ := after c rc cb
  have cn := st.down bn cb
  obtain ⟨_,u,x⟩ := st.compose cn s p
  obtain ⟨_,w,y⟩ := st.compose cn t p
  exact ⟨_,_,_,u,w,n,leg_product_left st cn s p u x mul e,
    leg_product_left st cn t p w y mul z⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
