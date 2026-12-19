import MorassPatchTop

/-! # Local comparison in place of a directedness hypothesis

For a chart ending at a given label, only compare to later charts
containing that label. A single joint occurrence of two labels is
enough, even if it is below both source rows.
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

set_predicate Anchor_d / anchor_m (D R i F t) in M :=
  ⟪(∃ x, rd_entry0_sat_l(x,t,F)) ∧
    ∀ j G y, i ∈ j → rd_entry0_sat_l(j,G,R) → rd_entry0_sat_l(y,t,G) →
      Refines_d(D,i,F,j,G)⟫

set_predicate LocalCharts_d / localCharts_m (D h R S) in M :=
  ⟪(∀ i F, rd_entry0_sat_l(i,F,R) → i ∈ h ∧
       (∀ x y t u, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(y,u,F) →
         (Same_d(x,y) ↔ Same_d(t,u))) ∧
       ∃ t ∈ S, Anchor_d(D,R,i,F,t)) ∧
    (∀ t ∈ S, ∀ l ∈ h, ∃ j y, l ∈ j ∧ Places_d(R,t,j,y)) ∧
    ∀ t ∈ S, ∀ u ∈ S, ∃ i F x y, rd_entry0_sat_l(i,F,R) ∧
      rd_entry0_sat_l(x,t,F) ∧ rd_entry0_sat_l(y,u,F)⟫

namespace LocalCharts_d
variable (charts : LocalCharts_d D h R S) (ctx : Limit Z D h)
include charts ctx

theoremₛ joint (m : Rd_entry_d i F R) (n : Rd_entry_d j G R) :
    ∃ k H, Rd_entry_d k H R ∧ Refines_d D i F k H ∧ Refines_d D j G k H := by
  obtain ⟨ih,_,t,mt,_,a⟩ := charts.1 _ _ m
  obtain ⟨jh,_,u,mu,_,b⟩ := charts.1 _ _ n
  obtain ⟨_,_,_,_,e,p,q⟩ := charts.2.2 t mt u mu
  obtain ⟨lh,_,v,mv,_,c⟩ := charts.1 _ _ e
  obtain ⟨_,wh,iw,jw⟩ := ctx.above ih jh
  obtain ⟨_,rh,wr,lr⟩ := ctx.above wh lh
  obtain ⟨k,_,rk,H,d,s⟩ := charts.2.1 v mv _ rh
  have kh := (charts.1 _ _ d).1
  obtain ⟨_,_,lift⟩ := c _ _ _ (ctx.earlier kh rk lr) d s
  obtain ⟨_,_,x⟩ := lift _ _ p
  obtain ⟨_,_,y⟩ := lift _ _ q
  have wk := ctx.earlier kh rk wr
  exact ⟨k,H,d,a _ _ _ (ctx.earlier kh wk iw) d x,b _ _ _ (ctx.earlier kh wk jw) d y⟩

theoremₛ directed (ne : ∃ t, M.mem t S) : Patches_d D h R S := by
  obtain ⟨t,mt⟩ := ne
  refine ⟨?_,?_,?_,fun _ _ _ _ m n => charts.joint ctx m n⟩
  · intro u mu
    obtain ⟨_,_,_,_,m,p,_⟩ := charts.2.2 _ mu _ mt
    exact ⟨_,_,_,m,p⟩
  · intro i ih
    obtain ⟨_,_,l,_,m,_⟩ := charts.2.1 t mt i ih
    exact ⟨_,_,l,m⟩
  intro i F m
  obtain ⟨ih,b,_⟩ := charts.1 _ _ m
  exact ⟨ih,b⟩

end LocalCharts_d

end InfinitaryCombinatorics.Jensen.Morass
