import MorassTwoSiteRule

/-! # Reading a coherent segment of the site recursion

Use the restriction of the recursive sequence at a limit and the
entire sequence interchangeably for comparisons of earlier stages.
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

structure SiteRun (Z : M.Models ZF) (κ B P Γ : M.Domain) : Prop where
  seq : M.IsSequenceOfLength (pairs Z) P Γ
  atSite : ∀ h, M.mem h Γ → ∃ D U i x f, SiteAt_d P h D U i x f ∧
    SiteState_d (pairs Z) κ B h D U i x f ∧ SitePast_d B P h D U i x f

theoremₛ SiteSequence_d.run (e : SiteSequence_d (pairs Z) κ B D U i x f Γ P) :
    SiteRun Z κ B P Γ := by
  refine ⟨e.1,?_⟩
  intro h hh
  obtain ⟨_,_,_,_,_,p,v,w,_⟩ := e.2 _ hh
  exact ⟨_,_,_,_,_,p,v,w⟩

namespace SiteRun
variable (ctx : SiteRun Z κ B P Γ)
include ctx

theoremₛ state (p₀ : SiteAt_d P h D U i x f) :
    SiteState_d (pairs Z) κ B h D U i x f ∧ SitePast_d B P h D U i x f := by
  obtain ⟨_,_,_,_,_,q,s⟩ := ctx.atSite _ (p₀.index ctx.seq)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p₀.eq q ctx.seq
  exact s

theoremₛ tower (p₀ : SiteAt_d P h D U i x f) : TowerAt_d (pairs Z) κ D U i :=
  (ctx.state p₀).1.1

theoremₛ link (p₀ : SiteAt_d P l D U i x f) (q₀ : SiteAt_d P h E V j y g)
    (lh : M.mem l h) : SiteLink_d B l D U i x f h E V j y g :=
  (ctx.state q₀).2.1 _ lh _ _ _ _ _ p₀

theoremₛ same_time (p₀ : SiteAt_d P l D U i x f) (q₀ : SiteAt_d P h E V i y g) :
    l = h := by
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z) i
  rcases ctx.seq.1.compare_eq_l Z.1 (p₀.index ctx.seq) (q₀.index ctx.seq) with eq|l|l
  · exact eq
  · exact (ir (ctx.link p₀ q₀ l).1).elim
  exact (ir (ctx.link q₀ p₀ l).1).elim

theoremₛ strict (p₀ : SiteAt_d P l D U i x f) (q₀ : SiteAt_d P h E V j y g) :
    M.mem l h ↔ M.mem i j := by
  refine ⟨fun lh => (ctx.link p₀ q₀ lh).1,?_⟩
  intro ij
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases ctx.seq.1.compare_eq_l Z.1 (p₀.index ctx.seq) (q₀.index ctx.seq) with rfl|l|l
  · obtain ⟨_,_,rfl,_⟩ := p₀.eq q₀ ctx.seq
    exact (ir _ ij).elim
  · exact l
  exact (ir _ ((ctx.tower q₀).ord.transitive _ ij _ (ctx.link q₀ p₀ l).1)).elim

end SiteRun

end InfinitaryCombinatorics.Jensen.MorassTwo
