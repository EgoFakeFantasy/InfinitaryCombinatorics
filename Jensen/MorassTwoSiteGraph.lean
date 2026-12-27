import MorassTwoSiteLimitMaps

/-! # An internal graph of the legs of the limit cone

Replacement codes the width, the old marking and the comparison into
the limit. The graph characterizes all marked sites in both directions.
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

theoremₛ SiteRun.build_graph (run : SiteRun Z κ X P Γ)
    (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) (arrow : Arrow_d J N Y)
    (legs : ∀ i, M.mem i J → ∃ x σ f b, SiteLeg_d P B Γ i x σ f b)
    (hit : ∀ l D U i x f t, SiteAt_d P l D U i x f → Map_d B l Γ t → Rd_entry_d i x Y) :
    ∃ L, SiteGraph_d P B Γ Y L := by
  let I := pairs Z
  obtainₛ X', _range, L, fn, read := ⟪i ∈ J ↦ z | ∃ x σ f b r,
    kpair_sat_l(z,σ,r) ∧ kpair_sat_l(r,f,b) ∧ SiteLeg_d(P,B,Γ,i,x,σ,f,b)⟫ using I
  case total =>
    intro i ij
    obtain ⟨x,σ,f,b,p⟩ := legs _ ij
    obtain ⟨r,k⟩ := I.total f b
    obtain ⟨_,v⟩ := I.total σ r
    exact ⟨_,x,σ,f,b,r,v,k,p⟩
  case unique =>
    rintro _ _ _ _ ⟨_,_,_,_,_,a,c,p⟩ ⟨_,_,_,_,_,d,e,q⟩
    obtain ⟨_,rfl,rfl,rfl⟩ := p.eqOnSchedule q run plan gl
    obtain rfl := kpair_unique_l M Z.1 c e
    exact kpair_unique_l M Z.1 a d
  refine ⟨L,fun _ _ _ => fn.1.2 _ _ _,?_⟩
  intro i x σ f b
  constructor
  · rintro ⟨ix,r,⟨_,iz,v⟩,k⟩
    obtain ⟨_,_,_,_,_,_,a,c,p⟩ := (read _ _).mp iz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M v a
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k c
    obtain ⟨_,_,_,_,e,_,t⟩ := id p
    exact arrow.eq (hit _ _ _ _ _ _ _ e t) ix ▸ p
  intro p
  obtain ⟨_,_,_,_,e,_,t⟩ := id p
  have ij := (arrow.fn.bound_l (hit _ _ _ _ _ _ _ e t)).1
  obtain ⟨r,k⟩ := I.total f b
  obtain ⟨_,v⟩ := I.total σ r
  exact ⟨hit _ _ _ _ _ _ _ e t,r,⟨_,(read _ _).mpr ⟨ij,x,σ,f,b,r,v,k,p⟩,v⟩,k⟩

namespace IncomingSites
variable (ctx : IncomingSites Z κ B P Γ H E N T J Y)
include ctx

theoremₛ graph (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    ∃ L, SiteGraph_d P B Γ Y L :=
  ctx.toSiteRun.build_graph plan gl ctx.climb.1 (fun _ => ctx.leg plan gl)
    (fun _ _ _ _ _ _ _ => ctx.hit)

end IncomingSites

theoremₛ SiteIndex.plan_graph (ctx : SiteIndex Z κ X P Γ H E N T J Y)
    (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) : ∃ L, SiteGraph_d P B Γ Y L := by
  refine ctx.toSiteRun.build_graph (plan.forest Z) gl ctx.arrow ?_
    (fun _ _ _ _ _ _ _ s _ => ctx.hit s)
  intro i ij
  obtain ⟨_,_,_,_,_,s⟩ := (ctx.selected _).mp ij
  have lg := s.index ctx.seq
  obtain ⟨_,_,c⟩ := plan.rows.cell (plan.1.transitive _ gl _ lg)
  obtain ⟨_,m⟩ := plan.leg gl lg
  exact ⟨_,_,_,_,_,_,_,_,s,c,m⟩

namespace SiteIndex
variable (ctx : SiteIndex Z κ B P Γ H E N T J Y)
include ctx

theoremₛ graph (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    ∃ L, SiteGraph_d P B Γ Y L :=
  (ctx.incoming plan gl).graph (plan.forest Z) gl

end SiteIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
