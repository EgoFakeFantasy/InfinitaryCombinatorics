import MorassTwoSiteNext

/-! # Supremum of the physical upper stages

The site index can jump ahead at successors. Use the actual
supremum of the chosen indices at limit stages.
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

set_predicate BeforeSite_d / morassTwoBeforeSite_m (P l j) in M :=
  ⟪∃ D U i x f, SiteAt_d(P,l,D,U,i,x,f) ∧ j ∈ i⟫

set_predicate SiteHeight_d / morassTwoSiteHeight_m (P Γ H) in M :=
  ⟪∀ j, j ∈ H ↔ ∃ l ∈ Γ, BeforeSite_d(P,l,j)⟫

structure SiteClock (Z : M.Models ZF) (κ B P Γ H : M.Domain) : Prop
    extends SiteRun Z κ B P Γ where
  lim : M.IsLimitOrdinal Γ
  height : SiteHeight_d P Γ H

theoremₛ SiteRun.clock (ctx : SiteRun Z κ B P Γ) (ok : M.IsOrdinal κ)
    (lim : M.IsLimitOrdinal Γ) :
    ∃ H, SiteClock Z κ B P Γ H ∧ M.MemberSubset H κ := by
  obtainₛ H, r := ⟪j ∈ κ | ∃ l ∈ Γ, BeforeSite_d(P,l,j)⟫
  refine ⟨H,⟨ctx,lim,?_⟩,fun _ m => ((r _).mp m).1⟩
  intro j
  refine (r _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,_,_,_,_,_,p,l⟩ := h
  exact ok.transitive _ ((ctx.tower p).small ok) _ l

namespace SiteClock
variable (ctx : SiteClock Z κ B P Γ H)
include ctx

theoremₛ inside (p₀ : SiteAt_d P l D U i x f) : M.mem i H := by
  obtain ⟨h,hh,lh⟩ := ctx.lim.2.2 _ (p₀.index ctx.seq)
  obtain ⟨_,_,_,_,_,q,_⟩ := ctx.atSite _ hh
  exact (ctx.height _).mpr ⟨h,hh,_,_,_,_,_,q,(ctx.link p₀ q lh).1⟩

theoremₛ ord : M.IsOrdinal H := by
  apply KP.ordinal_of_transitive_l (ZF.modelsKP Z)
  · intro j jh k kj
    obtain ⟨l,lh,_,_,_,_,_,p,ji⟩ := (ctx.height _).mp jh
    exact (ctx.height _).mpr ⟨l,lh,_,_,_,_,_,p,(ctx.tower p).ord.transitive _ ji _ kj⟩
  intro j jh
  obtain ⟨_,_,_,_,_,_,_,p,ji⟩ := (ctx.height _).mp jh
  exact (ctx.tower p).ord.mem ji

theoremₛ limit : M.IsLimitOrdinal H := by
  obtain ⟨_,lh⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ lh
  refine ⟨ctx.ord,⟨_,ctx.inside p⟩,?_⟩
  intro j jh
  obtain ⟨_,_,_,_,_,_,_,q,l⟩ := (ctx.height _).mp jh
  exact ⟨_,ctx.inside q,l⟩

end SiteClock

end InfinitaryCombinatorics.Jensen.MorassTwo
