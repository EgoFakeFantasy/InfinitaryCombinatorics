import MorassTwoClockSection

/-! # The ancestors of the original marks at one clock level

The marks used for exact pullbacks are chosen at birth. Here we
keep the original endpoints as well. Their ancestors form a
second increasing list indexed by the same plan row.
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

set_predicate EndpointList_d / morassTwoEndpointList_m (F b ξ σ m q s) in M :=
  ⟪RowMark_d(F,b,σ,s) ∧
    ∀ i x, rd_entry0_sat_l(i,x,s) → ∃ l y, rd_entry0_sat_l(i,l,m) ∧
      rd_entry0_sat_l(l,y,q) ∧ Edge_d(F,b,x,ξ,y)⟫

theoremₛ EndpointList_d.unique (h : EndpointList_d F b ξ σ m q s)
    (h' : EndpointList_d F b ξ σ m q r) (ctx : Timing Z κ γ F N ξ q)
    (am : Arrow_d σ γ m) : s = r := by
  obtain ⟨_,_,_,u⟩ := h.1
  obtain ⟨_,_,_,v⟩ := h'.1
  obtain ⟨_,_,_,aq⟩ := ctx.mark
  apply graph_eq Z u.fn v.fn
  intro i x z ix iz
  obtain ⟨_,_,a₀,k,l₀⟩ := h.2 _ _ ix
  obtain ⟨_,_,b₀,w,t₀⟩ := h'.2 _ _ iz
  obtain rfl := am.eq a₀ b₀
  obtain rfl := aq.eq k w
  exact ctx.st.uniq ctx.ξn l₀ t₀

theoremₛ endpoint_list (ctx : Timing Z κ γ F N ξ q)
    (old : RowMark_d F κ γ g) (leg : Leg_d F κ ξ d) (mul : Product_d g d q)
    (kb : M.mem κ b) (bξ : M.mem b ξ) (am : Arrow_d σ γ m) :
    ∃ s, EndpointList_d F b ξ σ m q s ∧
      ∀ f, Stem_d F κ ξ d b f → HitsMarks_d s f := by
  have st := ctx.st
  have bn := st.down ctx.ξn bξ
  obtain ⟨f,_,a₀,n,prod⟩ := st.factor ctx.ξn kb bξ leg
  have stem : Stem_d F κ ξ d b f := ⟨a₀,.inr ⟨_,n,prod⟩⟩
  obtain ⟨_,_,ck,ag⟩ := old
  obtain ⟨r,ar,rm⟩ := arrow_product Z am ag
  have src : RowMark_d F κ σ r := ⟨_,_,ck,ar⟩
  obtain ⟨s,t,sf⟩ := src.along st bn a₀
  obtain ⟨_,_,cb,as'⟩ := id t
  have read := fun {i x} (ix : Rd_entry_d i x s) =>
    sf.middle ar.fn (st.arrow bn ck cb a₀).fn as'.fn ix
  refine ⟨s,⟨t,?_⟩,?_⟩
  · intro i x ix
    obtain ⟨_,h,e⟩ := read ix
    obtain ⟨_,il,k⟩ := rm.middle am.fn ag.fn ar.fn h
    obtain ⟨_,xy⟩ := st.get ctx.ξn n (st.bounds bn a₀ e).2
    exact ⟨_,_,il,mul _ _ _ k (prod _ _ _ e xy),_,n,xy⟩
  intro f' v
  obtain rfl := v.unique stem st ctx.ξn leg
  intro i x ix
  obtain ⟨_,_,e⟩ := read ix
  exact ⟨_,e⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
