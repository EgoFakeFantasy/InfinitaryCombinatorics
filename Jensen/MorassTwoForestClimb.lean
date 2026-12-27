import MorassTwoForestPrune

/-! # Cofinality after dropping unrelated branches

Find a later specified source first in the input order, then use
strict increase of the stages and of the lower coordinates.
No continuity of the numerical widths is used.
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

namespace SiteIndex
variable (ctx : SiteIndex Z κ B P Γ H E N T J Y)
include ctx

theoremₛ next_incoming (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ)
    (p : SiteAt_d P l D U i x f) :
    ∃ j y, LeadsTo_d P B Γ j y ∧ M.mem i j ∧ M.mem x y := by
  obtain ⟨_,_,m,lh⟩ := plan.often gl ctx.lim (p.index ctx.seq)
  obtain ⟨_,_,_,_,_,q,_⟩ := ctx.atSite _ m.1
  exact ⟨_,_,⟨_,_,_,_,_,q,m⟩,(ctx.link p q lh).1,ctx.increasing p q lh⟩

theoremₛ prune (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    ∃ I R, IncomingSites Z κ B P Γ H E N T I R := by
  let I := pairs Z
  obtainₛ S, read := ⟪i ∈ H | ∃ x, LeadsTo_d(P,B,Γ,i,x)⟫
  have hit {i x} (e : LeadsTo_d P B Γ i x) : M.mem i S ∧ Rd_entry_d i x Y := by
    obtain ⟨_,_,_,_,_,p,_⟩ := id e
    exact ⟨(read _).mpr ⟨ctx.inside p,_,e⟩,ctx.hit p⟩
  obtainₛ R, fn, check := ⟪i ∈ S ↦ x ∈ N | LeadsTo_d(P,B,Γ,i,x)⟫ using I
  case unique => exact fun _ _ _ _ p q => ctx.arrow.eq (hit p).2 (hit q).2
  case bound => exact fun _ _ _ p => (ctx.arrow.fn.bound_l (hit p).2).2
  have look i x : Rd_entry_d i x R ↔ LeadsTo_d P B Γ i x :=
    (check _ _).trans ⟨And.right,fun p => ⟨(hit p).1,p⟩⟩
  have ar : Arrow_d S N R := ⟨fn0_of_function_l (ZF.modelsKP Z) fn,
    fun _ _ _ _ ix jy => ctx.arrow.strict (hit ((look _ _).mp ix)).2 (hit ((look _ _).mp jy)).2⟩
  refine ⟨S,R,ctx.toSiteUnion,⟨ar,fun _ m => ((read _).mp m).1,?_,?_⟩,look⟩
  · intro k kh
    obtain ⟨_,_,_,_,_,_,_,p,ki⟩ := (ctx.height _).mp kh
    obtain ⟨_,_,e,ij,_⟩ := ctx.next_incoming plan gl p
    have jh := ((read _).mp (hit e).1).1
    exact ⟨_,(hit e).1,(ctx.ord.mem jh).transitive _ ij _ ki⟩
  intro z zn
  obtain ⟨_,_,_,_,_,_,p,zx⟩ := ctx.higher zn
  obtain ⟨_,_,e,_,xy⟩ := ctx.next_incoming plan gl p
  have yn := (ctx.arrow.fn.bound_l (hit e).2).2
  exact ⟨_,_,(look _ _).mpr e,(ctx.lower.mem yn).transitive _ xy _ zx⟩

end SiteIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
