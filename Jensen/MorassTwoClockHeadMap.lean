import MorassTwoClockHead

/-! # The endpoint lists commute on the entire stem family

All columns use the original endpoint list q at the target. Choose
any one common last factor for the calculation. Agreement at a
shared image makes the answer independent of this choice.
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

theoremₛ EndpointList_d.read (s₀ : EndpointList_d F a ξ σ m q s)
    (ctx : Timing Z κ γ F N ξ q) (am : Arrow_d σ γ m)
    (leg : Leg_d F a ξ n) (hits : HitsMarks_d q n)
    (ix : Rd_entry_d i x s) (il : Rd_entry_d i l m) (ly : Rd_entry_d l y q) :
    Rd_entry_d x y n := by
  obtain ⟨_,_,_,aq⟩ := ctx.mark
  obtain ⟨_,_,u,v,h⟩ := s₀.2 _ _ ix
  obtain rfl := am.eq u il
  obtain rfl := aq.eq v ly
  obtain ⟨_,e⟩ := hits _ _ ly
  exact (ctx.st.uniq ctx.ξn ⟨_,leg,e⟩ h) ▸ e

set_predicate EndpointSquare_d / morassTwoEndpointSquare_m (r s t n) in M :=
  ⟪∀ i j x z, rd_entry0_sat_l(i,j,r) → rd_entry0_sat_l(i,x,s) →
    rd_entry0_sat_l(j,z,t) → rd_entry0_sat_l(x,z,n)⟫

theoremₛ EndpointList_d.between (s₀ : EndpointList_d F a ξ σ m q s)
    (t₀ : EndpointList_d F b ξ β u q t) (ctx : Timing Z κ γ F N ξ q)
    (leg : Leg_d F κ ξ d) (hits : HitsMarks_d q d)
    (am : Arrow_d σ γ m) (prod : Product_d r u m)
    (bξ : M.mem b ξ) (step : StemLeg_d F κ ξ d a b n) :
    EndpointSquare_d r s t n := by
  have st := ctx.st
  obtain ⟨_,_,_,_,stem,_⟩ := id step
  obtain ⟨_,_,_,tail,_⟩ := (Stem_d.last leg).factor st ctx.ξn stem.1.1 bξ
  obtain ⟨_,whole,v⟩ := st.compose ctx.ξn step.1 tail.1
  have all := (step.compose tail st ctx.ξn leg whole v).hits st ctx.ξn leg hits
  intro i j x z ij ix jz
  obtain ⟨_,_,jl,ly,zy⟩ := t₀.2 _ _ jz
  have xy := s₀.read ctx am whole all ix (prod _ _ _ ij jl) ly
  obtain ⟨_,xx,h⟩ := st.mid ctx.ξn step.1 tail.1 whole v xy
  exact (st.uniq ctx.ξn ⟨_,tail.1,h⟩ zy) ▸ xx

end InfinitaryCombinatorics.Jensen.MorassTwo
