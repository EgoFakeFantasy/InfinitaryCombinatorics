import MorassTwoSiteClock

/-! # Synchronizing the two ordinal lengths

Regularity bounds the supremum of a short run. At length κ strict
increase suffices for cofinality, even if the recursion skips levels.
The least-counterexample argument is internal to the model.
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

namespace SiteClock
variable (ctx : SiteClock Z κ B P Γ H)
include ctx

theoremₛ small (base : Base Z ω κ) (gk : M.mem Γ κ) : M.mem H κ := by
  let ρ : Env M 1 := ⟨fun _ => P,fun _ => P⟩
  let φ : BinarySchema 1 := {code := closedₛ morassTwoBeforeSite_m (.bound 2) (.bound 1) .newest}
  have read l j : φ.denote ρ l j ↔ BeforeSite_d P l j :=
    readₛ morassTwoBeforeSite_sat_l Z.1 ..
  apply Few_d.below _ base.reg.isCardinal ctx.ord
  apply base.cover φ ρ (few_mem Z gk)
  · intro l lg X cut
    obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ lg
    apply (few_mem Z ((ctx.tower p).small base.ord)).sub
    intro j m
    obtain ⟨_,_,_,_,_,q,ji⟩ := (read _ _).mp ((cut _).mp m).2
    obtain ⟨_,_,rfl,_⟩ := p.eq q ctx.seq
    exact ji
  intro j jh
  obtain ⟨l,lg,q⟩ := (ctx.height _).mp jh
  exact ⟨l,lg,(read _ _).mpr q⟩

theoremₛ dominates (p : SiteAt_d P l D U i x f) : Le_d l i := by
  obtainₛ X, read := ⟪h ∈ Γ | ∃ E V j y g, SiteAt_d(P,h,E,V,j,y,g) ∧ j ∈ h⟫
  apply Classical.byContradiction
  intro bad
  have lg := p.index ctx.seq
  have il := Le_d.lt_of_not_rev Z (ctx.tower p).ord (ctx.seq.1.mem lg) bad
  obtain ⟨h,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨l,(read _).mpr ⟨lg,_,_,_,_,_,p,il⟩⟩
  obtain ⟨hg,_,_,j,_,_,q,jh⟩ := (read _).mp m
  have jg := ctx.seq.1.transitive _ hg _ jh
  obtain ⟨_,_,_,_,_,v,_⟩ := ctx.atSite _ jg
  exact min j ((read _).mpr ⟨jg,_,_,_,_,_,v,(ctx.link v q jh).1⟩) jh

theoremₛ full (same : Γ = κ) : H = κ := by
  subst Γ
  apply Z.1.eq_of_same_members
  intro j
  constructor
  · intro jh
    obtain ⟨_,_,_,_,_,_,_,p,ji⟩ := (ctx.height _).mp jh
    exact ctx.seq.1.transitive _ ((ctx.tower p).small ctx.seq.1) _ ji
  intro jk
  obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ jk
  exact (ctx.dominates p).inside ctx.ord (ctx.inside p)

end SiteClock

end InfinitaryCombinatorics.Jensen.MorassTwo
