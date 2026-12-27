import MorassTwoSiteGraph

/-! # The ordinal plan supplies the limit cone

The leg equations follow from composition in the input diagram.
Joint surjectivity is used exactly for the last clause of MarkCone.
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

namespace IncomingSites
variable (ctx : IncomingSites Z κ B P Γ H E N T J Y)
include ctx

theoremₛ cone (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ)
    (cg : Cell_d B Γ δ C) (s : SiteGraph_d P B Γ Y L) :
    MarkCone_d E N T H J Y L δ := by
  refine ⟨ctx.climb,s.1,?_,?_,?_,?_⟩
  · intro i ij
    obtain ⟨_,_,_,_,p⟩ := ctx.leg plan gl ij
    exact ⟨_,_,_,_,(s.2 _ _ _ _ _).mpr p⟩
  · intro _ _ _ _ _ p
    obtain ⟨_,_,_,_,e,c,m⟩ := (s.2 _ _ _ _ _).mp p
    exact ⟨ctx.ok.mem (plan.small (plan.1.transitive _ gl _ m.1) c),
      ctx.mark e c,plan.arrow gl c cg m⟩
  · intro _ _ _ _ _ _ _ _ _ _ p q ij
    obtain ⟨_,_,_,_,e,c,m⟩ := (s.2 _ _ _ _ _).mp p
    obtain ⟨_,_,_,_,v,d,n⟩ := (s.2 _ _ _ _ _).mp q
    have hl := plan.1.transitive _ gl _ n.1
    obtain ⟨_,t,mul⟩ := plan.factor gl m n ((ctx.strict e v).mpr ij)
    exact ⟨_,plan.arrow hl c d t,mul,ctx.change e v t⟩
  intro z zd
  obtain ⟨_,_,_,m,dz⟩ := plan.covers gl ctx.lim cg zd
  obtain ⟨_,_,_,_,_,p,_⟩ := ctx.atSite _ m.1
  obtain ⟨_,_,c⟩ := plan.rows.cell (plan.1.transitive _ gl _ m.1)
  exact ⟨_,_,_,_,_,_,(s.2 _ _ _ _ _).mpr ⟨_,_,_,_,p,c,m⟩,dz⟩

end IncomingSites

namespace SiteIndex
variable (ctx : SiteIndex Z κ B P Γ H E N T J Y)
include ctx

theoremₛ cone (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ)
    (cg : Cell_d B Γ δ C) (s : SiteGraph_d P B Γ Y L) :
    MarkCone_d E N T H J Y L δ :=
  (ctx.incoming plan gl).cone (plan.forest Z) gl cg s

end SiteIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
