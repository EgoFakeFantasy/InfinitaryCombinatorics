import MorassTwoPairWindows

/-! # All earlier legs reappear after closing the two columns

The new lower coordinate is the old lower supremum. The second lies
strictly above it. The limit construction supplies the same two point
marks for all earlier sites, including nonconsecutive ones.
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

theoremₛ PairIndex.close_limit (ctx : PairIndex Z κ B C P Γ R S X Y H E N T J L W)
    (one : OrdinalPlan_d κ Λ B) (two : OrdinalPlan_d κ Λ C)
    (gl : M.mem Γ Λ) (cg : Cell_d B Γ δ A) (dg : Cell_d C Γ γ D')
    (s : SiteGraph_d R B Γ L G) (t : SiteGraph_d S C Γ W K)
    (done : TwinLimit_d (pairs Z) κ E N T H L W G K δ γ F V ξ g q) :
    PairRule_d (pairs Z) κ B C a P Γ F V H N g ξ q := by
  obtain ⟨top,nx,⟨_,_,c,xt⟩,low,up,mk,mk',act⟩ := done
  have site := ctx.first
  obtain ⟨_,_,dst,_⟩ := top.top c
  have nt := ((dst.upper site.ok).stages.ord dst.2.2.2.2.2.1.predecessor_mem c).transitive _ xt _ nx
  obtain ⟨_,lg⟩ := site.lim.2.1
  obtain ⟨_,_,_,_,_,p,old,_⟩ := site.atSite _ lg
  have root := (site.preserve p low up).1.rooted old.2.1 Z site.ok (old.1.small site.ok) site.ok
  refine ⟨⟨⟨top,root,⟨_,_,c,nt⟩,fun _ _ d => (one.rows.eq gl cg d).1 ▸ mk⟩,
    nx,⟨_,_,c,xt⟩,fun _ _ d => (two.rows.eq gl dg d).1 ▸ mk'⟩,⟨?_,?_⟩,
    fun empty => (empty _ lg).elim⟩
  · intro l lh D U i x f z r v
    have b := ctx.lower v
    refine ⟨site.inside b,site.preserve b low up,?_,?_,?_⟩
    · intro _ _ d
      exact site.cof.1 _ (site.inside b) _ _ (((site.keeps b).1 _ (.inl rfl) _ _).mpr d)
    · exact fun hl => (Fine.no_succ Z site.lim hl).elim
    intro _ _ u e
    have ll := one.1.transitive _ gl _ lh
    obtain ⟨_,_,ca⟩ := one.rows.cell ll
    obtain ⟨_,_,da⟩ := two.rows.cell ll
    exact act _ _ _ _ _ _ _ _ _ ((s.2 _ _ _ _ _).mpr ⟨_,_,_,_,b,ca,u⟩)
      ((t.2 _ _ _ _ _).mpr ⟨_,_,_,_,ctx.upper v,da,e⟩)
  intro _ k kh
  obtain ⟨_,lh,_,_,_,_,_,b,l⟩ := (site.height _).mp kh
  obtain ⟨_,_,v⟩ := (ctx.left _ _ _ _ _ _).mp b
  exact ⟨_,lh,_,_,_,_,_,_,_,v,l⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
