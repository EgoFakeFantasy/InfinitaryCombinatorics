import MorassTwoSiteCofinal
import MorassTwoForestPlan

/-! # Selecting the actual incoming branches at a limit

The last vertex can omit earlier unrelated marks. Keep precisely
the pairs whose abstract source has a specified leg into the limit.
Both projections must still be cofinal.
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

set_predicate LeadsTo_d / morassTwoLeadsTo_m (P B Γ i x) in M :=
  ⟪∃ l D U f b, SiteAt_d(P,l,D,U,i,x,f) ∧ Map_d(B,l,Γ,b)⟫

structure IncomingSites (Z : M.Models ZF) (κ B P Γ H E N T J Y : M.Domain) : Prop
    extends SiteUnion Z κ B P Γ H E N T where
  climb : Climb_d H N J Y
  lookup : ∀ i x, Rd_entry_d i x Y ↔ LeadsTo_d P B Γ i x

theoremₛ SiteIndex.incoming (ctx : SiteIndex Z κ B P Γ H E N T J Y)
    (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    IncomingSites Z κ B P Γ H E N T J Y := by
  refine ⟨ctx.toSiteUnion,ctx.climb,?_⟩
  intro i x
  constructor
  · intro ix
    obtain ⟨_,_,_,_,p⟩ := (ctx.entry _ _).mp ix
    obtain ⟨_,m⟩ := plan.leg gl (p.index ctx.seq)
    exact ⟨_,_,_,_,_,p,m⟩
  rintro ⟨_,_,_,_,_,p,_⟩
  exact ctx.hit p

theoremₛ IncomingSites.hit (ctx : IncomingSites Z κ B P Γ H E N T J Y)
    (p : SiteAt_d P l D U i x f) (m : Map_d B l Γ b) : Rd_entry_d i x Y :=
  (ctx.lookup _ _).mpr ⟨_,_,_,_,_,p,m⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
