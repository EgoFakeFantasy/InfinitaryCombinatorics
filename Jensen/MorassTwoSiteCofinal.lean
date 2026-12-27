import MorassTwoSiteUnion

/-! # Two cofinal projections of the site index

The projection to the upper diagram and the map to the selected lower
coordinates each have cofinal range.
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

theoremₛ hit (p : SiteAt_d P l D U i x f) : Rd_entry_d i x Y :=
  (ctx.entry _ _).mpr ⟨_,_,_,_,p⟩

theoremₛ climb : Climb_d H N J Y := by
  refine ⟨ctx.arrow,?_,?_,?_⟩
  · intro i ij
    obtain ⟨_,_,_,_,_,p⟩ := (ctx.selected _).mp ij
    exact ctx.inside p
  · intro k kh
    obtain ⟨_,_,_,_,_,_,_,p,ki⟩ := (ctx.height _).mp kh
    exact ⟨_,(ctx.selected _).mpr ⟨_,_,_,_,_,p⟩,ki⟩
  intro z zn
  obtain ⟨_,_,_,_,_,_,p,zx⟩ := ctx.higher zn
  exact ⟨_,_,ctx.hit p,zx⟩

theoremₛ shift (plan : OrdinalPlan_d κ Γ B) : Shift_d T H N J Y := by
  refine ⟨ctx.climb,?_⟩
  intro i j x y ix jy ij
  obtain ⟨_,_,_,_,p⟩ := (ctx.entry _ _).mp ix
  obtain ⟨_,_,_,_,q⟩ := (ctx.entry _ _).mp jy
  obtain ⟨_,t⟩ := plan.leg (q.index ctx.seq) ((ctx.strict p q).mpr ij)
  obtain ⟨_,m,_⟩ := ctx.change p q t
  exact m.1

end SiteIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
