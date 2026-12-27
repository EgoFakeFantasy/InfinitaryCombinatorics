import MorassTwoForestClimb

/-! # The data at a site seen from a later limit

Index each limit leg by the physical stage of its source. The source
record and the original ordinal plan determine the whole label.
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

set_predicate SiteLeg_d / morassTwoSiteLeg_m (P B Γ i x σ f b) in M :=
  ⟪∃ l D U C, SiteAt_d(P,l,D,U,i,x,f) ∧ Cell_d(B,l,σ,C) ∧ Map_d(B,l,Γ,b)⟫

set_predicate SiteGraph_d / morassTwoSiteGraph_m (P B Γ Y L) in M :=
  ⟪SingleValued_d(L) ∧ ∀ i x σ f b, MarkSite_d(Y,L,i,x,σ,f,b) ↔ SiteLeg_d(P,B,Γ,i,x,σ,f,b)⟫

theoremₛ SiteLeg_d.eqOnSchedule (p : SiteLeg_d P B Γ i x σ f b) (q : SiteLeg_d P B Γ i y β g c)
    (ctx : SiteRun Z κ X P Γ) (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    x = y ∧ σ = β ∧ f = g ∧ b = c := by
  obtain ⟨_,_,_,_,s,u,m⟩ := p
  obtain ⟨_,_,_,_,t,v,n⟩ := q
  obtain rfl := ctx.same_time s t
  have d := s.eq t ctx.seq
  exact ⟨d.2.2.2.1,(plan.rows.eq (plan.1.transitive _ gl _ m.1) u v).1,
    d.2.2.2.2,plan.unique gl m n⟩

theoremₛ SiteLeg_d.eqOnForest (p : SiteLeg_d P B Γ i x σ f b) (q : SiteLeg_d P B Γ i y β g c)
    (ctx : SiteRun Z κ B P Γ) (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    x = y ∧ σ = β ∧ f = g ∧ b = c :=
  p.eqOnSchedule q ctx plan gl

theoremₛ SiteLeg_d.eq (p : SiteLeg_d P B Γ i x σ f b) (q : SiteLeg_d P B Γ i y β g c)
    (ctx : SiteRun Z κ B P Γ) (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) :
    x = y ∧ σ = β ∧ f = g ∧ b = c :=
  p.eqOnForest q ctx (plan.forest Z) gl

theoremₛ IncomingSites.leg (ctx : IncomingSites Z κ B P Γ H E N T J Y)
    (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) (ij : M.mem i J) :
    ∃ x σ f b, SiteLeg_d P B Γ i x σ f b := by
  obtain ⟨_,ix⟩ := ctx.climb.1.get ij
  obtain ⟨l,_,_,_,_,p,t⟩ := (ctx.lookup _ _).mp ix
  obtain ⟨_,_,cl⟩ := plan.rows.cell (plan.1.transitive _ gl _ t.1)
  exact ⟨_,_,_,_,l,_,_,_,p,cl,t⟩

theoremₛ SiteIndex.leg (ctx : SiteIndex Z κ B P Γ H E N T J Y)
    (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) (ij : M.mem i J) :
    ∃ x σ f b, SiteLeg_d P B Γ i x σ f b :=
  (ctx.incoming plan gl).leg (plan.forest Z) gl ij

end InfinitaryCombinatorics.Jensen.MorassTwo
