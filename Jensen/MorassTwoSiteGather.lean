import MorassTwoSiteTower

/-! # Unions of marked tower segments

Both the proper-limit step and the completed run use the same union
of the lower and upper tables. The two cases have different laws at
their upper boundary.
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

structure SiteUnion (Z : M.Models ZF) (κ B P Γ H E N T : M.Domain) : Prop
    extends SiteClock Z κ B P Γ H where
  ok : M.IsOrdinal κ
  lower : M.IsOrdinal N
  spans : Spans_d E T H
  cof : CofinalRows_d T H N
  past : ∀ l D U i x f, SiteAt_d P l D U i x f → Keeps_d D U i E T

namespace SiteClock
variable (ctx : SiteClock Z κ B P Γ H)
include ctx

theoremₛ gather (ok : M.IsOrdinal κ) :
    ∃ E T R, TowerUnion Z κ R H E T ∧
      ∀ l D U i x f, SiteAt_d P l D U i x f → Keeps_d D U i E T := by
  obtain ⟨R,tc,a⟩ := ctx.towers ok
  obtain ⟨E,T,b⟩ := tc.gather
  exact ⟨E,T,R,⟨tc,b,ctx.limit⟩,fun _ _ _ _ _ _ p =>
    b _ (ctx.inside p) _ _ (a _ _ _ _ _ _ p)⟩

theoremₛ short (base : Base Z ω κ) (gk : M.mem Γ κ) :
    ∃ E N T, OpenTower_d (pairs Z) κ E N T H ∧ SiteUnion Z κ B P Γ H E N T := by
  obtain ⟨E,T,_,u,kept⟩ := ctx.gather base.ord
  obtain ⟨N,h⟩ := u.proper_limit base (ctx.small base gk)
  exact ⟨E,N,T,h,ctx,base.ord,h.2.2.2.1.1,u.spans base.ord,
    h.2.2.2.2.2.2.2.2.1,kept⟩

end SiteClock

theoremₛ SiteClock.finish (ctx : SiteClock Z κ B P κ κ) :
    ∃ E T, ProperTables_d (pairs Z) κ E T ∧ SiteUnion Z κ B P κ κ E κ T := by
  obtain ⟨E,T,_,u,kept⟩ := ctx.gather ctx.ord
  exact ⟨E,T,u.complete ctx.ord rfl,ctx,ctx.ord,ctx.ord,u.spans ctx.ord,
    u.full_height ctx.ord rfl,kept⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
