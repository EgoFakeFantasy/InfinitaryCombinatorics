import MorassTwoStemLeg
import MorassTwoPanelFactors

/-! # All compatible arrows factor through every intermediate level

When a composite carries a prefix to the next one, its factors
carry the corresponding intermediate prefix. No choices of
preferred connecting arrows are needed.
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

theoremₛ Stem_d.pull (v : Stem_d F κ ξ d b g) (st : Stage Z F N) (ξn : M.mem ξ N)
    (l : Leg_d F κ a f) (p₀ : Leg_d F a b m) (mul : Product_d f m g) :
    Stem_d F κ ξ d a f := by
  rcases v.2 with ⟨rfl,rfl⟩|⟨_,n,e⟩
  · exact ⟨l,.inr ⟨_,p₀,mul⟩⟩
  obtain ⟨_,r,z⟩ := st.compose ξn p₀ n
  exact ⟨l,.inr ⟨_,r,leg_product_right st ξn p₀ n r mul e z⟩⟩

theoremₛ Stem_d.factor (v : Stem_d F κ ξ d b g) (st : Stage Z F N) (ξn : M.mem ξ N)
    (ka : M.mem κ a) (ab : M.mem a b) :
    ∃ f m, Stem_d F κ ξ d a f ∧ StemLeg_d F κ ξ d a b m ∧ Product_d f m g := by
  obtain ⟨_,_,l,p,h⟩ := st.factor (v.le.inside st.ord ξn) ka ab v.1
  have u := v.pull st ξn l p h
  exact ⟨_,_,u,⟨p,_,_,u,v,h⟩,h⟩

theoremₛ StemLeg_d.compose (first : StemLeg_d F κ ξ d a b m)
    (last : StemLeg_d F κ ξ d b c n) (st : Stage Z F N) (ξn : M.mem ξ N)
    (d₀ : Leg_d F κ ξ d) (r₀ : Leg_d F a c r)
    (prod : Product_d m n r) : StemLeg_d F κ ξ d a c r := by
  obtain ⟨l,_,_,u,v,p⟩ := first
  obtain ⟨t,_,_,v',w,h⟩ := last
  obtain rfl := v.unique v' st ξn d₀
  exact ⟨r₀,_,_,u,w,leg_product_right st (w.le.inside st.ord ξn) l t r₀ p h prod⟩

theoremₛ StemLeg_d.split (whole : StemLeg_d F κ ξ d a c r)
    (st : Stage Z F N) (ξn : M.mem ξ N) (m₀ : Leg_d F a b m) (n₀ : Leg_d F b c n)
    (prod : Product_d m n r) : StemLeg_d F κ ξ d a b m ∧ StemLeg_d F κ ξ d b c n := by
  obtain ⟨_,_,_,u,w,h⟩ := whole
  have bn := st.down (w.le.inside st.ord ξn) n₀.1
  obtain ⟨_,l,mul⟩ := st.compose bn u.1 m₀
  have z := leg_product_left st bn u.1 m₀ l mul prod h
  have v := w.pull st ξn l n₀ z
  exact ⟨⟨m₀,_,_,u,v,mul⟩,n₀,_,_,v,w,z⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
