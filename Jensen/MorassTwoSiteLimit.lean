import MorassTwoSiteCone

/-! # Reading the next state at a limit

The limiting coordinate is the supremum of the old widths. Every
earlier mark acts on it via its prescribed comparison, and the new
tower agrees with each earlier tower through the old endpoint.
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

theoremₛ close (plan : ForestPlan_d κ Λ B) (gl : M.mem Γ Λ) (cg : Cell_d B Γ δ C)
    (s : SiteGraph_d P B Γ Y L) (done : ChangeLimit_d (pairs Z) κ E N T H Y L δ F W g) :
    SiteRule_d (pairs Z) κ B D' U' i' x' f' P Γ F W H N g := by
  obtain ⟨top,pt,low,up,mk,act⟩ := done
  obtain ⟨_,lg⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,_,p,old,_⟩ := ctx.atSite _ lg
  have root := (ctx.preserve p low up).1.rooted old.2.1 Z ctx.ok (old.1.small ctx.ok) ctx.ok
  refine ⟨⟨top,root,pt,fun _ _ c => (plan.rows.eq gl cg c).1 ▸ mk⟩,⟨?_,?_⟩,
    fun empty => (empty _ lg).elim⟩
  · intro l lh D U i x f q
    refine ⟨ctx.inside q,ctx.preserve q low up,?_,?_,?_⟩
    · intro a A ci
      exact ctx.cof.1 _ (ctx.inside q) _ _ (((ctx.keeps q).1 _ (.inl rfl) _ _).mpr ci)
    · exact fun hl => (Fine.no_succ Z ctx.lim hl).elim
    intro b m
    obtain ⟨_,_,cl⟩ := plan.rows.cell (plan.1.transitive _ gl _ lh)
    exact act _ _ _ _ _ ((s.2 _ _ _ _ _).mpr ⟨_,_,_,_,q,cl,m⟩)
  exact fun _ _ kh => (ctx.height _).mp kh

end IncomingSites

namespace SiteIndex
variable (ctx : SiteIndex Z κ B P Γ H E N T J Y)
include ctx

theoremₛ close (plan : OrdinalPlan_d κ Λ B) (gl : M.mem Γ Λ) (cg : Cell_d B Γ δ C)
    (s : SiteGraph_d P B Γ Y L) (done : ChangeLimit_d (pairs Z) κ E N T H Y L δ F W g) :
    SiteRule_d (pairs Z) κ B D' U' i' x' f' P Γ F W H N g :=
  (ctx.incoming plan gl).close (plan.forest Z) gl cg s done

end SiteIndex

end InfinitaryCombinatorics.Jensen.MorassTwo
